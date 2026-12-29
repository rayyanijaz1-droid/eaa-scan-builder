/**
 * main.js — EAA-Scan desktop (Electron) main process.
 *
 * Serves the bundled UI (demo.html) via a custom `app://` protocol and
 * implements the same `/api/fetch-page?url=...` endpoint that the
 * Cloudflare Pages function implements (public http/https only,
 * private/localhost IPs blocked, max 2 redirects, 15s timeout, 2MB cap).
 */
const { app, BrowserWindow, protocol, ipcMain, shell, Menu } = require('electron');
const path = require('path');
const fs = require('fs');

// ---------------------------------------------------------------- SSRF guard + fetch (ported from site/_worker.js)
const MAX_BYTES = 2 * 1024 * 1024;
const TIMEOUT_MS = 15000;
const MAX_REDIRECTS = 2;
const UA = 'EAA-Scan/1.4 (+https://eaa-scan.pages.dev; accessibility pre-flight)';

function isPrivate(hostname) {
  const h = hostname.toLowerCase().replace(/^\[|\]$/g, '');
  if (h === 'localhost' || h.endsWith('.localhost') || h.endsWith('.local') || h.endsWith('.internal')) return true;
  const m4 = h.match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/);
  if (m4) {
    const p = m4.slice(1).map(Number);
    if (p.some(n => n > 255)) return true;
    const [a, b] = p;
    if (a === 10) return true;
    if (a === 127) return true;
    if (a === 0) return true;
    if (a === 169 && b === 254) return true;
    if (a === 172 && b >= 16 && b <= 31) return true;
    if (a === 192 && b === 168) return true;
    if (a === 100 && b >= 64 && b <= 127) return true;
    if (a === 192 && b === 0 && (p[2] === 0 || p[2] === 2)) return true;
    if (a === 198 && (b === 18 || b === 19)) return true;
    if (a >= 224) return true;
    return false;
  }
  if (h.includes(':')) {
    if (h === '::1' || h === '::') return true;
    if (h.startsWith('fe80:') || h.startsWith('fc') || h.startsWith('fd')) return true;
    const v4m = h.match(/::ffff:(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/);
    if (v4m) return isPrivate(v4m.slice(1).join('.'));
    return false;
  }
  return false;
}

function badResponse(status, msg) {
  return { status, json: { ok: false, error: msg } };
}

async function fetchApiPage(target) {
  if (!target) return badResponse(400, 'Missing ?url=');
  if (target.length > 2048) return badResponse(400, 'URL is too long.');
  let u;
  try { u = new URL(target); } catch { return badResponse(400, 'That is not a valid URL.'); }
  if (u.protocol !== 'http:' && u.protocol !== 'https:') return badResponse(400, 'Only http/https URLs are allowed.');
  if (u.username || u.password) return badResponse(400, 'URLs with credentials are not allowed.');
  const port = u.port ? Number(u.port) : (u.protocol === 'https:' ? 443 : 80);
  if (port !== 80 && port !== 443) return badResponse(400, 'Only standard web ports are allowed.');
  if (isPrivate(u.hostname)) return badResponse(400, 'Local or private network addresses are not allowed.');

  let current = u.toString();
  for (let i = 0; i <= MAX_REDIRECTS; i++) {
    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), TIMEOUT_MS);
    let res;
    try {
      res = await fetch(current, {
        redirect: 'manual',
        signal: controller.signal,
        headers: { 'User-Agent': UA, 'Accept': 'text/html,application/xhtml+xml,*/*;q=0.8' }
      });
    } catch (e) {
      clearTimeout(timer);
      return badResponse(502, (e && e.name === 'AbortError') ? 'The page took too long to respond (15s limit).' : 'Could not fetch that page.');
    }
    clearTimeout(timer);

    if (res.status >= 300 && res.status < 400) {
      const loc = res.headers.get('location');
      if (!loc) return badResponse(502, 'The page redirected without a location.');
      let next;
      try { next = new URL(loc, current); } catch { return badResponse(400, 'The page redirected to an invalid URL.'); }
      if (next.protocol !== 'http:' && next.protocol !== 'https:') return badResponse(400, 'Redirect to a non-web URL is not allowed.');
      const nport = next.port ? Number(next.port) : (next.protocol === 'https:' ? 443 : 80);
      if (nport !== 80 && nport !== 443) return badResponse(400, 'Redirect to a non-standard port is not allowed.');
      if (isPrivate(next.hostname)) return badResponse(400, 'Redirect to a local/private address is not allowed.');
      if (i === MAX_REDIRECTS) return badResponse(502, 'Too many redirects.');
      current = next.toString();
      continue;
    }

    if (!res.ok) return badResponse(502, 'The page returned HTTP ' + res.status + '.');
    const ctype = (res.headers.get('content-type') || '').toLowerCase();
    if (ctype && !(ctype.includes('text/html') || ctype.includes('application/xhtml') || ctype.includes('text/plain'))) {
      return badResponse(415, 'That URL is not an HTML page (content-type: ' + ctype.split(';')[0] + ').');
    }
    const chunks = [];
    let total = 0;
    const reader = res.body.getReader();
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      total += value.byteLength;
      if (total > MAX_BYTES) {
        try { reader.cancel(); } catch {}
        return badResponse(413, 'Page is too large to scan (over 2 MB). Save the page HTML and use the paste option instead.');
      }
      chunks.push(value);
    }
    let html = '';
    if (total > 0) {
      const arr = new Uint8Array(total);
      let off = 0;
      for (const c of chunks) { arr.set(c, off); off += c.byteLength; }
      html = new TextDecoder('utf-8', { fatal: false }).decode(arr);
    }
    return { status: 200, json: { ok: true, url: current, bytes: total, html } };
  }
  return badResponse(502, 'Too many redirects.');
}

// ---------------------------------------------------------------- app:// protocol
const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.png': 'image/png',
  '.svg': 'image/svg+xml',
  '.ico': 'image/x-icon',
  '.txt': 'text/plain; charset=utf-8'
};

protocol.registerSchemesAsPrivileged([{ scheme: 'app', privileges: { standard: true, secure: true, supportFetchAPI: true } }]);

// protocol.handle needs the default session, so it must run after app is ready.
function registerAppProtocol() {
  protocol.handle('app', async (request) => {
    const u = new URL(request.url);
    const p = decodeURIComponent(u.pathname);
    if (p.startsWith('/api/fetch-page')) {
      const target = u.searchParams.get('url') || '';
      const r = await fetchApiPage(target);
      return new Response(JSON.stringify(r.json), {
        status: r.status,
        headers: { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' }
      });
    }
    let rel = p.replace(/^\/+/, '') || 'demo.html';
    if (rel.includes('..') || rel.includes('\\')) return new Response('Forbidden', { status: 403 });
    try {
      const data = await fs.promises.readFile(path.join(__dirname, rel));
      return new Response(data, { headers: { 'content-type': MIME[path.extname(rel).toLowerCase()] || 'application/octet-stream' } });
    } catch {
      return new Response('Not found', { status: 404 });
    }
  });
}

// ---------------------------------------------------------------- desktop evidence folder
function reportsRoot() {
  return path.join(app.getPath('documents'), 'EAA-Scan Reports');
}

function safeName(s) {
  return String(s || '').replace(/[^a-zA-Z0-9._-]/g, '_').slice(0, 80) || 'report';
}

ipcMain.handle('eaa:save-evidence', async (_event, ref, files) => {
  const dir = path.join(reportsRoot(), safeName(ref));
  fs.mkdirSync(dir, { recursive: true });
  const written = [];
  for (const f of (Array.isArray(files) ? files : [])) {
    const name = safeName(f && f.name);
    if (!name || name === '.' || name === '..') continue;
    const dest = path.join(dir, name);
    fs.writeFileSync(dest, Buffer.from(String((f && f.base64) || ''), 'base64'));
    written.push(name);
  }
  return { ok: true, dir, files: written };
});

ipcMain.handle('eaa:open-reports-folder', async () => {
  const dir = reportsRoot();
  fs.mkdirSync(dir, { recursive: true });
  const err = await shell.openPath(dir);
  return { ok: !err, dir, error: err || null };
});

// ---------------------------------------------------------------- window
app.whenReady().then(() => {
  registerAppProtocol();
  Menu.setApplicationMenu(null);
  const win = new BrowserWindow({
    width: 1300,
    height: 840,
    minWidth: 1024,
    minHeight: 680,
    title: 'EAA-Scan — Accessibility Pre-Flight Diagnostic',
    icon: path.join(__dirname, 'assets', 'icon.ico'),
    autoHideMenuBar: true,
    show: false,
    backgroundColor: '#f6f8fb',
    webPreferences: {
      contextIsolation: true,
      nodeIntegration: false,
      sandbox: true,
      preload: path.join(__dirname, 'preload.js')
    }
  });
  win.once('ready-to-show', () => win.show());
  win.loadURL('app://app/demo.html');
});

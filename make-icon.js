/**
 * make-icon.js — deterministic, dependency-free generator for assets/icon.ico
 * Used by the Windows build so the installer and Start Menu shortcut get a real icon.
 */
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');

const S = 256;
const px = Buffer.alloc(S * S * 4);
function put(x, y, c, a = 255) {
  if (x < 0 || y < 0 || x >= S || y >= S) return;
  const i = (y * S + x) * 4;
  const na = a / 255, oa = px[i + 3] / 255;
  const out = na + oa * (1 - na);
  if (!out) return;
  for (let k = 0; k < 3; k++) px[i + k] = Math.round((c[k] * na + px[i + k] * oa * (1 - na)) / out);
  px[i + 3] = Math.round(out * 255);
}
function distSeg(x, y, ax, ay, bx, by) {
  const dx = bx - ax, dy = by - ay, t = Math.max(0, Math.min(1, ((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy || 1)));
  return Math.hypot(x - (ax + t * dx), y - (ay + t * dy));
}
function roundRect(x, y, x0, y0, x1, y1, r) {
  const cx = Math.max(x0 + r, Math.min(x1 - r, x));
  const cy = Math.max(y0 + r, Math.min(y1 - r, y));
  return Math.hypot(x - cx, y - cy) <= r;
}
const TEAL = [23, 88, 75], WHITE = [255, 255, 255], GREEN = [23, 136, 99];
for (let y = 0; y < S; y++) {
  for (let x = 0; x < S; x++) {
    if (roundRect(x, y, 4, 4, S - 5, S - 5, 54)) put(x, y, TEAL);
    if (roundRect(x + .5, y + .5, 12, 12, S - 13, S - 13, 48) && !roundRect(x + .5, y + .5, 17, 17, S - 18, S - 18, 44)) put(x, y, [70, 158, 136], 130);
    // accessibility figure
    if (Math.hypot(x - 128, y - 70) <= 21) put(x, y, WHITE);
    if (roundRect(x, y, 118, 99, 138, 157, 8)) put(x, y, WHITE);
    if (distSeg(x, y, 72, 119, 184, 119) <= 9) put(x, y, WHITE);
    if (distSeg(x, y, 128, 150, 89, 202) <= 9) put(x, y, WHITE);
    if (distSeg(x, y, 128, 150, 167, 202) <= 9) put(x, y, WHITE);
    // check badge
    const bd = Math.hypot(x - 196, y - 196);
    if (bd <= 39) put(x, y, WHITE);
    if (bd >= 34 && bd <= 39) put(x, y, TEAL);
    if (distSeg(x, y, 181, 197, 191, 207) <= 5 || distSeg(x, y, 191, 207, 213, 185) <= 5) put(x, y, GREEN);
  }
}
function crc32(buf) {
  let c = ~0;
  for (const b of buf) { c ^= b; for (let i = 0; i < 8; i++) c = (c >>> 1) ^ (0xEDB88320 & -(c & 1)); }
  return ~c >>> 0;
}
function chunk(type, data) {
  const t = Buffer.from(type), len = Buffer.alloc(4), crc = Buffer.alloc(4);
  len.writeUInt32BE(data.length); crc.writeUInt32BE(crc32(Buffer.concat([t, data])));
  return Buffer.concat([len, t, data, crc]);
}
function png(size) {
  const out = Buffer.alloc(size * size * 4), f = S / size;
  for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) {
    let r = 0, g = 0, b = 0, a = 0, n = 0;
    for (let yy = 0; yy < f; yy++) for (let xx = 0; xx < f; xx++) {
      const i = ((Math.floor(y * f + yy) * S) + Math.floor(x * f + xx)) * 4;
      r += px[i]; g += px[i + 1]; b += px[i + 2]; a += px[i + 3]; n++;
    }
    const o = (y * size + x) * 4;
    out[o] = Math.round(r / n); out[o + 1] = Math.round(g / n); out[o + 2] = Math.round(b / n); out[o + 3] = Math.round(a / n);
  }
  const ihdr = Buffer.alloc(13); ihdr.writeUInt32BE(size, 0); ihdr.writeUInt32BE(size, 4); ihdr[8] = 8; ihdr[9] = 6;
  const raw = Buffer.alloc((size * 4 + 1) * size);
  for (let y = 0; y < size; y++) out.copy(raw, y * (size * 4 + 1) + 1, y * size * 4, (y + 1) * size * 4);
  return Buffer.concat([Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr), chunk('IDAT', zlib.deflateSync(raw)), chunk('IEND', Buffer.alloc(0))]);
}
const sizes = [256, 128, 64, 48, 32, 16].map(size => ({ size, data: png(size) }));
const dir = Buffer.alloc(6 + sizes.length * 16);
dir.writeUInt16LE(1, 2); dir.writeUInt16LE(sizes.length, 4);
let off = dir.length;
sizes.forEach((s, i) => {
  const o = 6 + i * 16;
  dir[o] = s.size === 256 ? 0 : s.size; dir[o + 1] = s.size === 256 ? 0 : s.size;
  dir.writeUInt16LE(1, o + 4); dir.writeUInt16LE(32, o + 6); dir.writeUInt32LE(s.data.length, o + 8); dir.writeUInt32LE(off, o + 12);
  off += s.data.length;
});
const outPath = path.join(__dirname, 'assets', 'icon.ico');
fs.mkdirSync(path.dirname(outPath), { recursive: true });
fs.writeFileSync(outPath, Buffer.concat([dir, ...sizes.map(s => s.data)]));
console.log('Generated', outPath);

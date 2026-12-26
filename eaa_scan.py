#!/usr/bin/env python3
"""
EAA-Scan v1.0 — European Accessibility Act Web & PDF Pre-Flight Diagnostic.
Zero third-party dependencies. Pure Python 3.8+ standard library.

Deterministically checks a live URL (or saved HTML file) and PDF files against
EN 301 549 / WCAG 2.1 AA legal-blocker checks, and produces:
  - EAA-Diagnostic-Report.pdf   (dated evidence report, traffic-light score)
  - EAA-Remediation-Tracker.csv (assignable fix tracker)
  - EAA-Accessibility-Statement.md (filled, based on actual findings)
  - EAA-Priority-Checklist.md, EAA-PDF-Remediation-SOP.md, EAA-Vendor-RFI.md

Usage:
  python3 eaa_scan.py --url https://shop.example.com --company "Acme GmbH" \
      --contact accessibility@acme.de --country Germany --out ./acme-report
  python3 eaa_scan.py --html page.html --pdf terms.pdf --out ./report
  python3 eaa_scan.py --demo --out ./demo-report
"""

import argparse
import csv
import datetime as dt
import ipaddress
import os
import re
import socket
import sys
import textwrap
import urllib.error
import urllib.parse
import urllib.request
import zlib
from html.parser import HTMLParser

VERSION = "1.0"
MAX_HTTP_BYTES = 5 * 1024 * 1024   # per fetched HTML/PDF page
MAX_PDF_BYTES = 15 * 1024 * 1024   # per PDF inspected locally
MAX_TEXT_FIELD = 600              # cap untrusted text echoed into reports
CSV_FORMULA_PREFIX = ("=", "+", "-", "@", "\t", "\r")
STMT_WORDS = [
    "accessibility", "barrierefreiheit", "accessibilite", "accessibilité",
    "tillganglighet", "tillgänglighet", "toegankelijkheid", "accesibilidad",
    "accessibilita", "accessibilità", "saavutettavuus", "dostepnosc",
    "dostępność", "pristupnost", "a11y",
]
AUTHORITIES = {
    "germany": "MLBF (Marktüberwachungsstelle der Länder für die Barrierefreiheit)",
    "france": "DGCCRF / Ministère de l'Économie",
    "sweden": "PTS (Post- och telestyrelsen)",
    "netherlands": "ACM (Autoriteit Consument & Markt)",
    "spain": "Secretaría de Estado de Digitalización e Inteligencia Artificial",
    "italy": "AgID (Agenzia per l'Italia Digitale)",
    "belgium": "Service Public Fédéral Économie",
    "poland": "Ministerstwo Cyfryzacji",
    "finland": "Traficom",
    "ireland": "National Disability Authority",
    "austria": "BMDW / digitale Barrierefreiheit",
}

SEV_ORDER = {"Blocker": 0, "High": 1, "Medium": 2, "Low": 3}


class Finding:
    def __init__(self, check_id, severity, title, clause, where, detail, fix):
        self.check_id = check_id
        self.severity = severity
        self.title = cap_text(title, 200)
        self.clause = clause
        self.where = cap_text(where, 200)
        self.detail = cap_text(detail)
        self.fix = fix

    def as_dict(self):
        return {
            "Check": self.check_id,
            "Severity": self.severity,
            "Issue": self.title,
            "EN 301 549 / WCAG": self.clause,
            "Location": self.where,
            "Detail": self.detail,
            "Fix": self.fix,
        }


# --------------------------------------------------------------------------- #
# HTML parsing
# --------------------------------------------------------------------------- #

class AuditParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.lang = None
        self.title = ""
        self.in_title = False
        self.viewport = ""
        self.imgs = []
        self.controls = []
        self.labels_for = set()
        self.label_wrappers = 0
        self.interactives = []
        self.open_interactive = []
        self.label_depth = 0
        self.wrapped_controls = 0
        self.headings = []
        self.iframes = []
        self.footer_links = []
        self.all_links = []
        self.in_footer = 0
        self.inline_styles = []
        self.stack = []
        self.script_style = 0
        self.pdf_links = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        tag = tag.lower()
        self.stack.append(tag)
        if tag in ("script", "style"):
            self.script_style += 1
        if tag == "html":
            self.lang = a.get("lang")
        elif tag == "title":
            self.in_title = True
        elif tag == "meta" and a.get("name", "").lower() == "viewport":
            self.viewport = a.get("content", "")
        elif tag == "footer":
            self.in_footer += 1
        elif tag == "a":
            href = a.get("href", "")
            text = a.get("aria-label", "") or a.get("title", "")
            self.all_links.append((href, text))
            if self.in_footer:
                self.footer_links.append((href, text))
            if re.search(r"\.pdf(\?|$)", href, re.I):
                self.pdf_links.append(href)
            entry = {"tag": "a", "attrs": a, "text": "", "img_alt": False}
            self.interactives.append(entry)
            self.open_interactive.append(entry)
        elif tag == "button":
            entry = {"tag": "button", "attrs": a, "text": "", "img_alt": False}
            self.interactives.append(entry)
            self.open_interactive.append(entry)
        elif tag == "img":
            self.imgs.append(a)
            if (a.get("alt") or "").strip():
                for entry in self.open_interactive:
                    entry["img_alt"] = True
        elif tag == "input":
            if a.get("type", "").lower() not in ("hidden", "submit", "button", "reset", "image"):
                self.controls.append(("input", a, self.label_depth > 0))
        elif tag in ("select", "textarea"):
            self.controls.append((tag, a, self.label_depth > 0))
        elif tag == "label":
            self.label_depth += 1
            if a.get("for"):
                self.labels_for.add(a["for"].strip())
            else:
                self.label_wrappers += 1
        elif tag == "iframe":
            self.iframes.append(a)
        elif re.fullmatch(r"h[1-6]", tag):
            self.headings.append(int(tag[1]))
        if a.get("style"):
            self.inline_styles.append((tag, a["style"], len(self.stack)))

    def handle_endtag(self, tag):
        tag = tag.lower()
        if tag == "title":
            self.in_title = False
        if tag in ("script", "style") and self.script_style:
            self.script_style -= 1
        if tag == "footer" and self.in_footer:
            self.in_footer -= 1
        if tag == "label" and self.label_depth:
            self.label_depth -= 1
        if tag in ("a", "button") and self.open_interactive:
            for i in range(len(self.open_interactive) - 1, -1, -1):
                if self.open_interactive[i]["tag"] == tag:
                    del self.open_interactive[i:]
                    break
        if self.stack:
            # pop to matching tag
            for i in range(len(self.stack) - 1, -1, -1):
                if self.stack[i] == tag:
                    del self.stack[i:]
                    break

    def handle_data(self, data):
        if self.script_style:
            return
        if self.in_title:
            self.title += data
        for entry in self.open_interactive:
            entry["text"] += data


def cap_text(s, limit=MAX_TEXT_FIELD):
    """Bound untrusted strings before they reach reports or CSV cells."""
    s = str(s or "")
    return s if len(s) <= limit else s[:limit] + "…[truncated]"


def csv_safe(v):
    """Neutralise spreadsheet formula injection in buyer-opened CSV trackers."""
    s = cap_text(v)
    return "'" + s if s.startswith(CSV_FORMULA_PREFIX) else s


def hex_to_rgb(s):
    s = s.strip().lstrip("#")
    if len(s) == 3:
        s = "".join(c * 2 for c in s)
    if len(s) == 6 and re.fullmatch(r"[0-9a-fA-F]{6}", s):
        return tuple(int(s[i:i + 2], 16) for i in (0, 2, 4))
    m = re.fullmatch(r"rgba?\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)", s, re.I)
    if m and all(0 <= int(x) <= 255 for x in m.groups()):
        return tuple(int(x) for x in m.groups())
    return None


def lum(rgb):
    def ch(c):
        c = c / 255.0
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4
    r, g, b = (ch(x) for x in rgb)
    return 0.2126 * r + 0.7152 * g + 0.0722 * b


def contrast(rgb1, rgb2):
    a, b = sorted((lum(rgb1), lum(rgb2)), reverse=True)
    return (a + 0.05) / (b + 0.05)


def audit_html(source, label="Homepage"):
    findings = []
    p = AuditParser()
    try:
        p.feed(source)
    except Exception as e:
        return [Finding("URL-00", "High", "HTML could not be parsed", "EN 301 549 §9", label,
                        f"Parser error: {e}", "Serve valid HTML5 with <!doctype html>.")]

    # URL-01 statement link
    stmt_links = [href for href, txt in p.all_links
                  if any(w in (href + " " + txt).lower() for w in STMT_WORDS)]
    footer_stmt = [href for href, txt in p.footer_links
                   if any(w in (href + " " + txt).lower() for w in STMT_WORDS)]
    if not stmt_links:
        findings.append(Finding(
            "URL-01", "Blocker", "No accessibility statement link found",
            "EAA Art. 6 / National transposition; EN 301 549 §9",
            label, "No link whose text or URL mentions accessibility/Barrierefreiheit/accessibilité.",
            "Publish an EAA accessibility statement and link it in the global footer with a working feedback contact."))
    elif not footer_stmt:
        findings.append(Finding(
            "URL-01", "Medium", "Accessibility statement not linked from footer",
            "EAA Art. 6 / National transposition",
            label, f"Statement candidate found ({stmt_links[0][:80]}) but not inside <footer>.",
            "Add a persistent footer link labelled 'Accessibility statement' / 'Barrierefreiheit' on every page."))

    # URL-02 lang
    if not p.lang or not re.fullmatch(r"[a-zA-Z]{2,3}(-[a-zA-Z0-9]{2,8})*", p.lang):
        findings.append(Finding(
            "URL-02", "High", "Missing or invalid document language",
            "EN 301 549 §9.3.1.1 / WCAG 3.1.1 (A)",
            label, f"<html lang> = {p.lang!r}",
            'Set the primary language on <html>, e.g. <html lang="de"> or <html lang="en">.'))

    # URL-03 title
    if not p.title.strip():
        findings.append(Finding(
            "URL-03", "Medium", "Empty or missing page <title>",
            "EN 301 549 §9.2.4.2 / WCAG 2.4.2 (A)",
            label, "No descriptive <title> element.",
            "Add a unique, descriptive <title> identifying the page and site."))

    # URL-04 zoom
    vp = p.viewport.lower()
    if "user-scalable=no" in vp or re.search(r"maximum-scale\s*=\s*1(\.0)?\b", vp):
        findings.append(Finding(
            "URL-04", "High", "Pinch-to-zoom disabled by viewport meta",
            "EN 301 549 §9.1.4.4 / WCAG 1.4.4 (A)",
            label, f"viewport={p.viewport!r}",
            'Remove user-scalable=no and maximum-scale=1; use <meta name="viewport" content="width=device-width, initial-scale=1">.'))

    # URL-05 images without alt
    no_alt = [a for a in p.imgs if "alt" not in a]
    if no_alt:
        examples = ", ".join((a.get("src", "") or "(no src)")[:60] for a in no_alt[:3])
        findings.append(Finding(
            "URL-05", "High", f"{len(no_alt)} <img> missing alt attribute",
            "EN 301 549 §9.1.1.1 / WCAG 1.1.1 (A)",
            label, f"Examples: {examples}",
            'Add concise descriptive alt="..." for meaningful images, or alt="" for purely decorative ones.'))

    # URL-06 unlabeled form controls
    unlabeled = []
    for tag, a, wrapped in p.controls:
        ident = a.get("id", "").strip()
        if wrapped or (ident and ident in p.labels_for) or a.get("aria-label", "").strip() \
                or a.get("aria-labelledby", "").strip() or a.get("title", "").strip():
            continue
        if tag == "input" and a.get("type", "").lower() == "submit":
            continue
        unlabeled.append(f"{tag}#{ident or '?'}" + (f"[name={a.get('name')}]" if a.get("name") else ""))
    if unlabeled:
        findings.append(Finding(
            "URL-06", "Blocker", f"{len(unlabeled)} form control(s) without a programmatic label",
            "EN 301 549 §9.1.3.1, §9.3.3.2 / WCAG 1.3.1, 3.3.2 (A)",
            label, "Examples: " + ", ".join(unlabeled[:5]),
            'Associate <label for="field-id"> with each input (or use aria-label). Checkout/login fields are top enforcement targets.'))

    # URL-07 interactive elements: keyboard order and accessible name
    bad_interactives = []
    for entry in p.interactives:
        tag, a = entry["tag"], entry["attrs"]
        named = any((a.get(k) or "").strip() for k in ("aria-label", "title", "aria-labelledby")) \
            or bool(entry["text"].strip()) or entry["img_alt"]
        if a.get("aria-hidden") == "true":
            bad_interactives.append(f"<{tag}>[aria-hidden=true] (focusable)")
        ti = str(a.get("tabindex", "")).strip()
        roving = (a.get("role") or "").lower() in (
            "tab", "option", "radio", "menuitem", "menuitemradio", "menuitemcheckbox", "gridcell", "treeitem")
        if re.fullmatch(r"-[1-9]\d*", ti) and not roving:
            bad_interactives.append(f"<{tag}>[tabindex={ti}] (removed from keyboard order)")
        elif re.fullmatch(r"[1-9]\d*", ti):
            bad_interactives.append(f"<{tag}>[tabindex={ti}] (breaks natural focus order)")
        if not named:
            bad_interactives.append(f"<{tag}>[no accessible name; {cap_text(a.get('href') or a.get('type') or 'control', 40)}]")
    if bad_interactives:
        findings.append(Finding(
            "URL-07", "High",
            f"{len(bad_interactives)} interactive element(s) with focus-order or accessible-name defects",
            "EN 301 549 §9.2.1.1, §9.4.1.2 / WCAG 2.1.1 (A), 2.4.3 (A), 4.1.2 (A)",
            label, "Examples: " + ", ".join(bad_interactives[:5]),
            "Give icon-only links/buttons an aria-label or visible text. Remove positive tabindex and "
            "aria-hidden from focusable controls; roving tabindex is acceptable only with arrow-key navigation."))

    # URL-08 heading hierarchy
    if not p.headings:
        findings.append(Finding(
            "URL-08", "Medium", "No heading elements found",
            "EN 301 549 §9.1.3.1, §9.2.4.6 / WCAG 1.3.1, 2.4.6 (A)",
            label, "No <h1>–<h6> in source.",
            "Structure content with one <h1> and nested <h2>–<h6> headings."))
    else:
        skips = []
        for prev, cur in zip(p.headings, p.headings[1:]):
            if cur > prev + 1:
                skips.append(f"H{prev} → H{cur}")
        if p.headings[0] != 1:
            skips.insert(0, f"starts at H{p.headings[0]}")
        if skips:
            findings.append(Finding(
                "URL-08", "Medium", "Broken heading hierarchy",
                "EN 301 549 §9.1.3.1 / WCAG 1.3.1 (A)",
                label, "; ".join(skips[:4]),
                "Use sequential heading levels (H1 → H2 → H3) without skipping levels."))

    # URL-09 iframes without title
    no_title = [a for a in p.iframes if not a.get("title", "").strip()]
    if no_title:
        findings.append(Finding(
            "URL-09", "High", f"{len(no_title)} <iframe> missing title",
            "EN 301 549 §9.4.1.2 / WCAG 2.4.1, 4.1.2 (A)",
            label, "Examples: " + ", ".join(a.get("src", "(no src)")[:60] for a in no_title[:3]),
            'Add a descriptive title="..." attribute to every iframe (payment widgets, maps, chat).'))

    # URL-10 inline style contrast check
    bad_contrast = []
    for tag, style, _ in p.inline_styles:
        fg = re.search(r"(?:^|;)\s*color\s*:\s*([^;]+)", style, re.I)
        bg = re.search(r"(?:^|;)\s*background(?:-color)?\s*:\s*([^;]+)", style, re.I)
        # Only assert a failure when both foreground and background are explicit inline values;
        # otherwise the background may come from external CSS (avoid false positives).
        if not (fg and bg):
            continue
        c1 = hex_to_rgb(fg.group(1))
        c2 = hex_to_rgb(bg.group(1))
        if c1 and c2:
            ratio = contrast(c1, c2)
            if ratio < 4.5:
                bad_contrast.append(f"<{tag}> {fg.group(1).strip()} on {bg.group(1).strip()} = {ratio:.2f}:1")
    if bad_contrast:
        findings.append(Finding(
            "URL-10", "Blocker", "Inline text contrast below 4.5:1",
            "EN 301 549 §9.1.4.3 / WCAG 1.4.3 (AA)",
            label, "; ".join(bad_contrast[:3]),
            "Darken foreground or lighten background until contrast ≥ 4.5:1 (large text ≥ 3:1). External CSS must be checked with axe DevTools."))

    return findings


# --------------------------------------------------------------------------- #
# PDF structural parsing (stdlib only)
# --------------------------------------------------------------------------- #

def pdf_scan(path):
    """Inspect a PDF's raw objects + inflated streams for EN 301 549 §10 checks."""
    findings = []
    try:
        if os.path.getsize(path) > MAX_PDF_BYTES:
            return [Finding("PDF-00", "High", "PDF exceeds safe size limit", "EN 301 549 §10",
                            os.path.basename(path), f"File larger than {MAX_PDF_BYTES // (1024*1024)} MB.",
                            "Split or compress the PDF before inspection.")]
        with open(path, "rb") as f:
            raw = f.read(MAX_PDF_BYTES + 1)
    except OSError as e:
        return [Finding("PDF-00", "High", "PDF could not be read", "EN 301 549 §10",
                        os.path.basename(path), str(e), "Provide a valid PDF file.")]

    name = f"PDF: {os.path.basename(path)}"
    if not raw.startswith(b"%PDF-"):
        return [Finding("PDF-00", "High", "Not a valid PDF", "EN 301 549 §10",
                        name, "Missing %PDF- header.", "Export as a standard PDF.")]

    # Collect raw dictionary objects + inflate FlateDecode streams
    objects = re.finditer(rb"(\d+)\s+\d+\s+obj\b(.*?)endobj", raw, re.S)
    dicts = [m.group(2) for m in objects]
    streams = []
    for body in dicts:
        s = re.search(rb"stream\r?\n(.*?)\r?\nendstream", body, re.S)
        if not s:
            continue
        data = s.group(1)
        if b"/FlateDecode" in body.split(b"stream")[0]:
            try:
                data = zlib.decompress(data)
            except zlib.error:
                try:
                    data = zlib.decompressobj().decompress(data)
                except zlib.error:
                    continue
        streams.append(data)
    all_bytes = b"\n".join(dicts + streams)

    marked = bool(re.search(rb"/MarkInfo\s*<<[^>]*?/Marked\s+true", all_bytes, re.S))
    if not marked:
        findings.append(Finding(
            "PDF-01", "Blocker", "PDF is not tagged (/Marked true missing)",
            "EN 301 549 §10.1.3.1 / PDF/UA (ISO 14289)",
            name, "No /MarkInfo << /Marked true >> in the PDF catalog.",
            "In Acrobat: Tools → Accessibility → Autotag Document, fix tags/reading order, then Full Check."))

    has_text = bool(re.search(rb"\bBT\b.{0,4000}?\b(?:Tj|TJ)\b", b"\n".join(streams), re.S)) \
        or bool(re.search(rb"/Font\b", all_bytes))
    if not has_text:
        findings.append(Finding(
            "PDF-02", "Blocker", "Image-only PDF with no OCR text layer",
            "EN 301 549 §10.1.4.5 / WCAG 1.1.1 (A)",
            name, "No text-drawing operators (BT/Tj/TJ) or /Font resources found.",
            "Run OCR (Acrobat: Tools → Scan & OCR → Recognize Text) before tagging."))

    if not re.search(rb"/Lang\s*\(", all_bytes):
        findings.append(Finding(
            "PDF-03", "High", "PDF language not declared (/Lang)",
            "EN 301 549 §10.3.1.1 / WCAG 3.1.1 (A)",
            name, "No /Lang entry in document catalog or Info dictionary.",
            "Set the document language (e.g. /Lang (de-DE)) in Acrobat: File → Properties → Advanced → Language."))

    title = re.search(rb"/Title\s*\(([^)]{1,300})\)", all_bytes)
    display_title = bool(re.search(rb"/DisplayDocTitle\s+true", all_bytes))
    if not title or not display_title:
        findings.append(Finding(
            "PDF-04", "High", "PDF title missing or not used as window title",
            "EN 301 549 §10.2.4.2 / WCAG 2.4.2 (A)",
            name, f"/Title={'yes' if title else 'no'}, /DisplayDocTitle={'yes' if display_title else 'no'}.",
            "Set a meaningful document Title and Initial View → Show: Document Title in Acrobat."))

    struct = bool(re.search(rb"/StructTreeRoot\b", all_bytes))
    headings = len(re.findall(rb"/H[1-6]\b", all_bytes))
    if marked and not struct:
        findings.append(Finding(
            "PDF-05", "Medium", "No logical structure tree (/StructTreeRoot)",
            "EN 301 549 §10.1.3.1",
            name, "Tagged flag set but no structure tree with H1–H6 headings.",
            "Use Acrobat Autotag Document, then correct heading levels in the Tags panel."))
    elif marked and headings == 0:
        findings.append(Finding(
            "PDF-05", "Medium", "No logical heading tags (H1–H6)",
            "EN 301 549 §10.1.3.1 / §10.1.3.2",
            name, "Structure tree found but zero /H1–/H6 heading tags.",
            "In the Tags panel, tag headings as <H1>, <H2>, <H3> in logical order."))

    figures = len(re.findall(rb"<Figure\b|/Figure\b", all_bytes))
    alts = len(re.findall(rb"/Alt\s*\(", all_bytes))
    if figures and alts < figures:
        findings.append(Finding(
            "PDF-06", "High", f"{figures - alts} of {figures} figure(s) missing /Alt text",
            "EN 301 549 §10.1.1.1 / WCAG 1.1.1 (A)",
            name, f"Found {figures} <Figure> tags and {alts} /Alt entries.",
            "Right-click each <Figure> in Acrobat Tags → Properties → Alternate Text; mark decorative art as Artifact."))

    return findings


# --------------------------------------------------------------------------- #
# Pure-Python PDF writer (multi-page, Helvetica, wrapped text)
# --------------------------------------------------------------------------- #

def pdf_escape(s):
    s = s.replace("\n", " ")
    # transliterate non-latin-1 chars so built-in Helvetica never breaks
    s = s.encode("latin-1", "replace").decode("latin-1")
    return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def make_pdf(path, pages, title="EAA-Scan Diagnostic Report", ref="", lang="en-US"):
    """Write a genuinely tagged, searchable, PDF/UA-oriented A4 report (595x842).

    Every text line is wrapped in a marked-content sequence (/BDC .. /EMC) and
    linked to a /StructElem (H1, H2 or P) with its /Pg page reference.
    """
    out = bytearray()
    out += b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n"
    offsets = [0]
    obj_count = 0

    def add_obj(body):
        nonlocal obj_count, out
        obj_count += 1
        offsets.append(len(out))
        out += f"{obj_count} 0 obj\n".encode("latin-1")
        out += body
        out += b"\nendobj\n"
        return obj_count

    font_reg = add_obj(b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>")
    font_bold = add_obj(b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>")
    # Content streams, then one object per page, then the /Pages tree.
    first_page_id = obj_count + 1 + len(pages)
    pages_obj_id = first_page_id + len(pages)
    blocks = []
    mcid = 0
    content_ids = []
    for pi, items in enumerate(pages):
        lines = []
        for x, y, size, bold, text in items:
            tag = "/H1" if (size >= 17 and bold) else ("/H2" if (size >= 12 and bold) else "/P")
            font = "F2" if bold else "F1"
            blocks.append((tag, first_page_id + pi, mcid))
            lines.append(f"{tag} << /MCID {mcid} >> BDC\n"
                         f"BT /{font} {size} Tf 1 0 0 1 {x:.1f} {y:.1f} Tm ({pdf_escape(text)}) Tj ET\nEMC")
            mcid += 1
        stream = "\n".join(lines).encode("latin-1")
        cid = add_obj(b"<< /Length " + str(len(stream)).encode() + b" >>\nstream\n" + stream + b"\nendstream")
        content_ids.append(cid)

    page_ids = []
    for cid in content_ids:
        pid = add_obj(
            f"<< /Type /Page /Parent {pages_obj_id} 0 R /MediaBox [0 0 595 842] "
            f"/Resources << /Font << /F1 {font_reg} 0 R /F2 {font_bold} 0 R >> >> "
            f"/Contents {cid} 0 R >>".encode())
        page_ids.append(pid)
    kids = " ".join(f"{i} 0 R" for i in page_ids)
    assert obj_count + 1 == pages_obj_id
    add_obj(f"<< /Type /Pages /Kids [{kids}] /Count {len(page_ids)} >>".encode())

    struct_root_id = obj_count + 1 + len(blocks)
    elem_ids = [add_obj(f"<< /Type /StructElem /S {tag} /P {struct_root_id} 0 R "
                        f"/Pg {pid} 0 R /K {block_id} >>".encode())
                for tag, pid, block_id in blocks]
    assert obj_count + 1 == struct_root_id
    add_obj(f"<< /Type /StructTreeRoot /K [{' '.join(f'{i} 0 R' for i in elem_ids)}] "
            f"/Lang ({pdf_escape(lang)}) >>".encode("latin-1"))
    cat_id = add_obj(
        f"<< /Type /Catalog /Pages {pages_obj_id} 0 R /MarkInfo << /Marked true >> "
        f"/Lang ({pdf_escape(lang)}) /StructTreeRoot {struct_root_id} 0 R "
        f"/ViewerPreferences << /DisplayDocTitle true >> >>".encode("latin-1"))
    doc_title = pdf_escape(title + (f" — {ref}" if ref else ""))
    info_id = add_obj(f"<< /Title ({doc_title}) /Producer (EAA-Scan v{VERSION}) >>".encode("latin-1"))
    xref = len(out)
    out += f"xref\n0 {obj_count + 1}\n0000000000 65535 f \n".encode()
    for off in offsets[1:]:
        out += f"{off:010d} 00000 n \n".encode()
    out += (f"trailer\n<< /Size {obj_count + 1} /Root {cat_id} 0 R /Info {info_id} 0 R >>\n"
            f"startxref\n{xref}\n%%EOF\n").encode("latin-1")
    with open(path, "wb") as f:
        f.write(out)


def build_report_pdf(path, meta, findings):
    date = meta["date"]
    score = meta["score"]
    status = meta["status"]
    pages = []
    cur = []
    y = 800

    def put(text, size=10, bold=False, x=42, indent=0):
        nonlocal y, cur
        if y < 58:
            pages.append(cur)
            cur = []
            y = 800
        width = 92 if indent else int(510 / (size / 10))
        for line in textwrap.wrap(text, width=width) or [""]:
            if y < 58:
                pages.append(cur)
                cur = []
                y = 800
            cur.append((x + indent, y, size, bold, line))
            y -= size + 4

    put("EAA-SCAN  |  DATED EVIDENCE REPORT", 17, True)
    y -= 4
    put("European Accessibility Act (Directive (EU) 2019/882) - EN 301 549 / WCAG 2.1 AA pre-flight", 9)
    put(f"Generated: {date}   |   EAA-Scan v{VERSION}   |   Ref: {meta['ref']}", 9)
    if meta["brand"]:
        put(f"Prepared by: {meta['brand']}", 9, True)
    if meta.get("license"):
        put(f"License / buyer ref: {meta['license']}", 9)
    y -= 8
    put(f"Scope: {meta['scope']}", 11, True)
    if meta["company"]:
        put(f"Organisation: {meta['company']}   |   Country: {meta['country']}", 10)
    put(f"Overall status: {status}   |   Readiness score: {score}/100", 12, True)
    counts = {s: sum(1 for f in findings if f.severity == s) for s in ("Blocker", "High", "Medium", "Low")}
    put("Blockers: %d   High: %d   Medium: %d   Low: %d" %
        (counts["Blocker"], counts["High"], counts["Medium"], counts["Low"]), 10)
    put("Legal context: EAA obligations applied from 28 June 2025 to products and e-commerce services "
        "placed on the EU market. Maintain this dated report as evidence of a documented compliance baseline "
        "and remediation plan. Automated pre-flight does not replace a full manual/assistive-technology audit.", 9)
    y -= 6
    top3 = [f for f in findings if f.severity in ("Blocker", "High")][:3]
    if top3:
        put("FIX FIRST (highest legal risk)", 11, True)
        for i, f in enumerate(top3, 1):
            put(f"{i}. [{f.severity}] {f.check_id} - {f.title}: {f.fix}", 9)
    y -= 8

    if not findings:
        put("No automated blockers detected on the scanned sources.", 11, True)
        put("Complete the manual Priority Checklist (keyboard-only checkout, screen reader, 200% zoom) "
            "before claiming conformance.", 9)
    else:
        put("FINDINGS (sorted by legal severity)", 12, True)
        for i, f in enumerate(findings, 1):
            y -= 4
            put(f"{i}. [{f.severity}] {f.check_id} - {f.title}", 10, True)
            put(f"Clause: {f.clause}", 9, indent=10)
            put(f"Location: {f.where}", 9, indent=10)
            put(f"Evidence: {f.detail}", 9, indent=10)
            put(f"Fix: {f.fix}", 9, indent=10)
    y -= 8
    put(f"Evidence ref {meta['ref']} · Generated {date}. After fixing issues, re-run the scan and keep both "
        "dated reports plus screenshots/Acrobat Full Check results as remediation proof.", 9)
    pages.append(cur)
    make_pdf(path, pages, title="EAA-Scan Diagnostic Report", ref=meta["ref"], lang="en-US")


# --------------------------------------------------------------------------- #
# Content assets
# --------------------------------------------------------------------------- #

PRIORITY_CHECKLIST = """# EAA Priority Checklist - Manual Verification (EN 301 549 / WCAG 2.1 AA)
Automated scans catch only part of the legal requirements. Complete these manual checks and record dates.

- [ ] Accessibility statement published, linked in global footer, with a working feedback email/form and response SLA.
- [ ] Complete checkout using ONLY keyboard: Tab / Shift+Tab / Enter / Space - from product page to order confirmation, zero focus traps.
- [ ] Visible focus indicator on every focusable element (:focus-visible outline, >= 3:1 contrast).
- [ ] Form errors identified in text (not colour alone) and linked to the field via aria-describedby.
- [ ] 200% browser zoom and 320px viewport width: no horizontal scrolling, no clipped checkout controls.
- [ ] Screen-reader pass on homepage, product page and checkout (NVDA + Firefox or VoiceOver + Safari).
- [ ] Meaningful images have concise alt text; decorative icons are hidden from assistive tech.
- [ ] Customer-facing PDFs (invoices, terms, manuals, catalogues) are tagged, OCR-readable, with Title and Language set.
- [ ] Third-party widgets (chat, reviews, cookie banner, payment iframe) tested - request VPAT/ACR from vendors.
- [ ] Dated evidence folder created: this report + screenshots + Acrobat Full Check HTML reports.

Note: Micro-enterprises (<10 staff AND <=EUR 2M turnover/balance sheet) are exempt from EAA *services*,
but not from product obligations. Check your national transposition law with qualified counsel.
"""

PDF_SOP = """# Acrobat PDF Tagging & Remediation SOP (EN 301 549 Section 10 / PDF-UA)

1. Run OCR if scanned: Tools -> Scan & OCR -> Recognize Text -> In This File. Never ship an image-only PDF.
2. Set document metadata and language:
   - File -> Properties -> Description: enter a clear Title.
   - File -> Properties -> Initial View -> Show: Document Title.
   - File -> Properties -> Advanced -> Reading Options -> Language: choose the document language.
3. Auto-tag base structure: Tools -> Accessibility -> Autotag Document.
4. Fix headings and reading order: View -> Show/Hide -> Navigation Panes -> Tags.
   Verify logical H1 -> H2 -> H3 nesting and that <P>, <L>, <Table> tags follow visual reading order.
5. Add alt text to figures: right-click each <Figure> tag -> Properties -> Alternate Text.
   Describe informative images; mark purely decorative images as Artifact.
6. Verify and keep dated evidence: Tools -> Accessibility -> Full Check.
   Fix failures; save the generated Accessibility Report HTML with the date next to this SOP.

Tip for Shopify/WooCommerce stores: invoice, packing-slip and receipt PDFs generated by apps are also
in scope. Ask your app vendor for a tagged PDF/UA template or generate tagged PDFs server-side.
"""

VENDOR_RFI = """# Vendor / Agency Accessibility RFI (send to theme, app and PDF vendors)

1. Can you supply a current VPAT / Accessibility Conformance Report mapped to EN 301 549 / WCAG 2.1 AA (or 2.2 AA)?
2. Which third-party apps, widgets or templates are EXCLUDED from your conformance claim?
3. How do you test keyboard navigation and screen-reader compatibility (NVDA / VoiceOver) before release?
4. What is your SLA for fixing legal-blocker accessibility defects (e.g. 14 days)?
5. Are generated PDFs (invoices, packing slips, receipts, catalogues) output as tagged PDF/UA with Title and Language?
6. Can you provide a dated accessibility statement snippet and a contact route for barrier reports?
"""


def build_statement(company, contact, country, date, findings, scope, license_ref=""):
    blockers = [f for f in findings if f.severity in ("Blocker", "High")]
    lims = "; ".join(f"{f.title.lower()} ({f.check_id}, {f.where})" for f in blockers[:5]) \
        if blockers else "no known automated blockers at the date of assessment"
    authority = AUTHORITIES.get(country.strip().lower(), "your national market surveillance authority")
    return f"""# Accessibility Statement for {company or '[Company Name]'}

Last updated: {date}
Diagnostic ref: {('EAA-Scan ' + license_ref) if license_ref else 'EAA-Scan pre-flight'}

{company or '[Company Name]'} is committed to ensuring digital accessibility for people with disabilities,
in accordance with the European Accessibility Act (Directive (EU) 2019/882) and applicable national law
{f'({country})' if country else ''}.

**Conformance status:** {scope or '[URL]'} is **partially conformant** with EN 301 549 / WCAG 2.1 Level AA,
based on an automated pre-flight diagnostic dated {date}. Automated testing does not cover all requirements;
manual verification is in progress.

**Known limitations:** {lims}. Remediation is tracked internally with target dates.

**Feedback and contact:** If you encounter an accessibility barrier, please contact
{contact or '[accessibility@company.com]'} or [phone number]. We aim to respond within 5 business days.

**Enforcement procedure:** If you are dissatisfied with our response, you may contact {authority},
or the enforcement body in your EU Member State.

---
This draft is generated from an EAA-Scan diagnostic. Review and tailor it with qualified legal counsel
before publication; do not claim full conformance without a complete manual and assistive-technology audit.
"""


# --------------------------------------------------------------------------- #
# Fetch helpers
# --------------------------------------------------------------------------- #

UA = ("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) "
      "Chrome/126.0 Safari/537.36")


def validate_url(url):
    """Allow only public http(s) URLs on standard ports (SSRF + credential guard)."""
    u = urllib.parse.urlparse(url)
    if u.scheme not in ("http", "https"):
        raise ValueError("Only http:// and https:// URLs are allowed")
    if u.username or u.password:
        raise ValueError("Credentials in URLs are not allowed")
    if u.port not in (None, 80, 443):
        raise ValueError("Only standard HTTP (80) and HTTPS (443) ports are allowed")
    host = u.hostname or ""
    if not host:
        raise ValueError("Missing hostname")
    if host.lower() in ("localhost", "localhost.localdomain") or host.lower().endswith(".localhost"):
        raise ValueError("Localhost targets are blocked")
    # Resolve DNS and reject loopback, private, link-local, reserved and metadata addresses.
    try:
        infos = socket.getaddrinfo(host, u.port or (443 if u.scheme == "https" else 80), type=socket.SOCK_STREAM)
    except socket.gaierror as e:
        raise ValueError(f"Could not resolve host: {e}")
    for info in infos:
        ip = ipaddress.ip_address(info[4][0])
        if (ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved
                or ip.is_multicast or ip.is_unspecified):
            raise ValueError("Private, loopback, link-local or reserved IP targets are blocked")
    return url


class SafeRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        validate_url(urllib.parse.urljoin(req.full_url, newurl))
        return super().redirect_request(req, fp, code, msg, headers, newurl)


_OPENER = urllib.request.build_opener(SafeRedirectHandler)


def bounded_read(resp, limit=MAX_HTTP_BYTES):
    data = resp.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"Response exceeds {limit // (1024 * 1024)} MB safety limit")
    return data


def fetch(url, timeout=12):
    validate_url(url)
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "text/html,application/pdf,*/*"})
    with _OPENER.open(req, timeout=timeout) as r:
        final = validate_url(r.geturl())
        return bounded_read(r), final


def demo_html():
    return """<!doctype html>
<html>
<head><title>CleanShop - Home</title>
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1">
</head>
<body>
<h1>Welcome</h1><h3>Featured</h3>
<img src="hero.jpg">
<a href="/cart" style="color:#cccccc;background-color:#ffffff">Cart</a>
<form><input type="email" name="email" placeholder="Email"><input type="submit" value="Go"></form>
<footer><a href="/shipping">Shipping</a></footer>
</body></html>"""


def _resource_dir():
    # PyInstaller frozen exe extracts to _MEIPASS
    base = getattr(sys, "_MEIPASS", None)
    if base:
        return base
    return os.path.dirname(os.path.abspath(__file__))

def serve_ui(port=8765):
    """Run a small local web app: serves the UI and scans URLs directly (no copy-paste)."""
    import http.server, json as _json, webbrowser, threading
    here = _resource_dir()
    index_path = os.path.join(here, "index.html")

    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *a): pass
        def _send(self, code, body, ctype="application/json; charset=utf-8"):
            b = body if isinstance(body, (bytes, bytearray)) else body.encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(b)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(b)
        def do_GET(self):
            u = urllib.parse.urlparse(self.path)
            if u.path in ("/", "/index.html"):
                try:
                    with open(index_path, "rb") as f: data = f.read()
                except OSError:
                    self._send(404, '{"ok":false,"error":"index.html not found next to eaa_scan.py"}'); return
                self._send(200, data, "text/html; charset=utf-8"); return
            if u.path == "/api/fetch-page":
                qs = urllib.parse.parse_qs(u.query)
                target = (qs.get("url") or [""])[0].strip()
                if not target:
                    self._send(400, _json.dumps({"ok":False,"error":"Missing ?url="})); return
                try:
                    validate_url(target)
                    data, final = fetch(target, timeout=15)
                    # cap already enforced by bounded_read; ensure html-like
                    ctype_guess = "text/html"
                    html = data.decode("utf-8", errors="replace")
                    if len(html) > MAX_HTTP_BYTES:
                        html = html[:MAX_HTTP_BYTES]
                    self._send(200, _json.dumps({"ok":True,"url":final,"bytes":len(data),"html":html}))
                except Exception as e:
                    self._send(502, _json.dumps({"ok":False,"error":cap_text(str(e), 300)}))
                return
            if u.path == "/api/health":
                self._send(200, _json.dumps({"ok":True,"version":VERSION})); return
            self._send(404, '{"ok":false,"error":"Not found"}')

    # bind localhost only
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", port), H)
    url = f"http://127.0.0.1:{port}/"
    print(f"EAA-Scan local app running at {url}")
    print("Close this window to stop.")
    try:
        threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    except Exception:
        pass
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()
    return 0


def build_parser():
    ap = argparse.ArgumentParser(description="EAA-Scan: EN 301 549 / WCAG 2.1 AA pre-flight diagnostic")
    ap.add_argument("--url", help="Live URL to scan (also crawls internal pages and linked PDFs)")
    ap.add_argument("--html", help="Local HTML file to scan")
    ap.add_argument("--pdf", action="append", default=[], help="Local PDF file to scan (repeatable)")
    ap.add_argument("--pages", type=int, default=2, help="Max internal pages to crawl (default 2)")
    ap.add_argument("--company", default="", help="Company name for the statement/report")
    ap.add_argument("--contact", default="", help="Accessibility feedback email")
    ap.add_argument("--country", default="", help="EU Member State for authority reference")
    ap.add_argument("--brand", default="", help="White-label agency/consultant name")
    ap.add_argument("--license", default="", help="Buyer licence / order reference stamped into reports")
    ap.add_argument("--out", default="eaa-report", help="Output directory")
    ap.add_argument("--demo", action="store_true", help="Run built-in sample scan")
    ap.add_argument("--json", action="store_true", help="Also write EAA-Diagnostic.json for integrations")
    ap.add_argument("--self-test", action="store_true", help="Run the built-in 11 security & quality tests")
    ap.add_argument("--version", action="store_true", help="Print version and exit")
    ap.add_argument("--serve", action="store_true", help="Open the local desktop scanner app (scan URLs directly, no copy-paste)")
    ap.add_argument("--port", type=int, default=8765, help="Local port for --serve (default 8765)")
    return ap


def run(args):
    findings = []
    scope_parts = []
    pdf_links = []

    if args.demo:
        findings += audit_html(demo_html(), "Demo storefront (sample HTML)")
        scope_parts.append("Demo storefront (sample HTML)")
    if args.html:
        try:
            if os.path.getsize(args.html) > MAX_HTTP_BYTES:
                raise ValueError(f"HTML file exceeds {MAX_HTTP_BYTES // (1024 * 1024)} MB limit")
            with open(args.html, encoding="utf-8", errors="replace") as f:
                src = f.read(MAX_HTTP_BYTES + 1)
        except (OSError, ValueError) as e:
            findings.append(Finding("HTML-00", "High", "Local HTML could not be read", "EN 301 549 §9",
                                    os.path.basename(args.html), str(e), "Provide a valid HTML file under 5 MB."))
            src = ""
        if src:
            findings += audit_html(src, os.path.basename(args.html))
            scope_parts.append(os.path.basename(args.html))
    if args.url:
        try:
            data, final_url = fetch(args.url)
            text = data.decode("utf-8", errors="replace")
            if "<html" not in text.lower() and not text.lstrip().startswith("<!"):
                print(f"Warning: {args.url} did not return HTML (first bytes: {data[:80]!r})", file=sys.stderr)
            else:
                findings += audit_html(text, final_url)
                scope_parts.append(final_url)
                parser = AuditParser()
                parser.feed(text)
                base = urllib.parse.urlparse(final_url)
                host = base.netloc.lower().replace("www.", "")
                for href, _ in parser.all_links:
                    full = urllib.parse.urljoin(final_url, href)
                    u = urllib.parse.urlparse(full)
                    if u.netloc.lower().replace("www.", "") != host:
                        continue
                    if re.search(r"\.pdf(\?|$)", full, re.I):
                        if full not in pdf_links:
                            pdf_links.append(full)
                    elif re.search(r"checkout|cart|basket|warenkorb|panier", full, re.I):
                        if full not in scope_parts and full != final_url:
                            scope_parts.append(full)
                # crawl up to --pages extra pages (homepage + checkout/page)
                extra = [u for u in scope_parts if u != final_url][:max(0, args.pages - 1)]
                for u in extra:
                    try:
                        d, fu = fetch(u)
                        findings += audit_html(d.decode("utf-8", errors="replace"), fu)
                    except Exception as e:
                        print(f"Warning: could not scan {u}: {e}", file=sys.stderr)
        except Exception as e:
            findings.append(Finding("URL-00", "High", "Live URL could not be fetched", "EN 301 549 §9",
                                    args.url, cap_text(str(e), 300),
                                    "Check the URL, TLS certificate, bot protection, or run --demo to test the tool offline."))
            scope_parts.append(args.url)

    # Linked PDFs (limit 3) + local PDFs
    for u in pdf_links[:3]:
        try:
            data, fu = fetch(u)
            tmp = os.path.join(args.out, "_dl_" + re.sub(r"\W+", "_", os.path.basename(u))[:60] + ".pdf")
            os.makedirs(args.out, exist_ok=True)
            with open(tmp, "wb") as f:
                f.write(data)
            findings += pdf_scan(tmp)
            scope_parts.append(fu)
            os.remove(tmp)
        except Exception as e:
            print(f"Warning: could not fetch PDF {u}: {e}", file=sys.stderr)
    for p in args.pdf:
        findings += pdf_scan(p)
        scope_parts.append(os.path.basename(p))

    findings.sort(key=lambda f: (SEV_ORDER.get(f.severity, 9), f.check_id))
    blockers = sum(1 for f in findings if f.severity == "Blocker")
    highs = sum(1 for f in findings if f.severity == "High")
    mediums = sum(1 for f in findings if f.severity == "Medium")
    score = max(0, 100 - blockers * 16 - highs * 7 - mediums * 3)
    status = "ACTION REQUIRED (Blockers)" if blockers else ("AT RISK" if highs else "BASELINE PASSED")
    now = dt.datetime.now()
    meta = {
        "date": now.strftime("%Y-%m-%d %H:%M %Z").strip() or now.isoformat(timespec="minutes"),
        "ref": "EAA-" + now.strftime("%Y%m%d-%H%M%S"),
        "company": args.company,
        "country": args.country,
        "brand": args.brand,
        "license": cap_text(args.license, 120),
        "scope": ", ".join(scope_parts[:8]),
        "score": score,
        "status": status,
    }

    os.makedirs(args.out, exist_ok=True)
    build_report_pdf(os.path.join(args.out, "EAA-Diagnostic-Report.pdf"), meta, findings)
    with open(os.path.join(args.out, "EAA-Remediation-Tracker.csv"), "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["Check", "Severity", "Issue", "EN 301 549 / WCAG", "Location",
                    "Detail", "Fix", "Owner", "Status", "Target Date", "Verified Date"])
        for finding in findings:
            w.writerow([csv_safe(x) for x in (
                finding.check_id, finding.severity, finding.title, finding.clause,
                finding.where, finding.detail, finding.fix, "", "Open", "", "")])
    with open(os.path.join(args.out, "EAA-Accessibility-Statement.md"), "w", encoding="utf-8") as f:
        f.write(build_statement(args.company, args.contact, args.country, meta["date"],
                                findings, meta["scope"], meta["license"]))
    for name, content in (("EAA-Priority-Checklist.md", PRIORITY_CHECKLIST),
                          ("EAA-PDF-Remediation-SOP.md", PDF_SOP),
                          ("EAA-Vendor-RFI.md", VENDOR_RFI)):
        with open(os.path.join(args.out, name), "w", encoding="utf-8") as f:
            f.write(content)
    with open(os.path.join(args.out, "README.txt"), "w", encoding="utf-8") as f:
        f.write(f"EAA-Scan v{VERSION} diagnostic output\nGenerated {meta['date']}\nRef {meta['ref']}\n"
                f"Licensed to: {meta['license'] or 'unspecified buyer'}\n\n"
                "1. EAA-Diagnostic-Report.pdf  - dated evidence report (keep for regulator/progress proof)\n"
                "2. EAA-Remediation-Tracker.csv - assign issues to your dev/agency and track fixes\n"
                "3. EAA-Accessibility-Statement.md - draft statement (review with counsel, then publish)\n"
                "4. EAA-Priority-Checklist.md - manual checks automation cannot perform\n"
                "5. EAA-PDF-Remediation-SOP.md - step-by-step Acrobat tagging workflow\n"
                "6. EAA-Vendor-RFI.md - questions for theme/app/PDF vendors\n\n"
                "Re-run after fixes to produce a new dated report as verification evidence.\n")

    if args.json:
        import json
        with open(os.path.join(args.out, "EAA-Diagnostic.json"), "w", encoding="utf-8") as f:
            json.dump({"meta": meta, "findings": [x.as_dict() for x in findings]}, f,
                      ensure_ascii=False, indent=2)

    print(f"\nEAA-Scan v{VERSION}: {status} | score {score}/100 | {len(findings)} findings "
          f"({blockers} blocker, {highs} high, {mediums} medium)")
    print("Output directory:", os.path.abspath(args.out))
    print("Next: open EAA-Remediation-Tracker.csv, assign fixes, then re-run for dated proof.\n")
    return 0


def wizard():
    """Guided mode for buyers who do not want to type command-line flags."""
    print("\n=== EAA-Scan guided diagnostic (offline reports, no data uploaded) ===")
    print("1. Scan a live store URL (crawls homepage, checkout & linked PDFs)")
    print("2. Scan a local HTML file and/or PDF files")
    print("3. Try the built-in demo storefront (no internet needed)")
    choice = input("\nChoose 1, 2 or 3 [1]: ").strip() or "1"
    argv = []
    if choice == "1":
        while True:
            url = input("Store URL (e.g. https://yourshop.de): ").strip()
            if not url:
                print("Please enter a URL, or choose option 3 for the demo.")
                continue
            try:
                validate_url(url)
                break
            except ValueError as e:
                print(f"  -> {e}. Try again (include https://).")
        argv += ["--url", url]
        out_hint = urllib.parse.urlparse(url).netloc.replace("www.", "").replace(".", "-")
    elif choice == "2":
        h = input("Path to HTML file (leave empty to skip): ").strip()
        p = input("Path to first PDF (leave empty to skip): ").strip()
        if not h and not p:
            print("Nothing to scan. Use option 3 for the demo.")
            return 1
        if h:
            argv += ["--html", h]
        if p:
            paths = [p] + [x.strip() for x in input("More PDFs, comma-separated (optional): ").strip().split(",") if x.strip()]
            for path in paths:
                argv += ["--pdf", path]
        out_hint = "local-scan"
    elif choice == "3":
        argv = ["--demo"]
        out_hint = "demo-report"
    else:
        print("Unknown option.")
        return 1

    company = input("Company name [Demo Store GmbH]: ").strip() or "Demo Store GmbH"
    country = input("EU country [Germany]: ").strip() or "Germany"
    contact = input("Accessibility feedback email [accessibility@company.com]: ").strip() or "accessibility@company.com"
    lic = input("Buyer licence / Gumroad order ref (optional): ").strip()
    out = input(f"Output folder [eaa-{out_hint}]: ").strip() or f"eaa-{out_hint}"
    argv += ["--company", company, "--country", country, "--contact", contact, "--out", out]
    if lic:
        argv += ["--license", lic]
    return run(build_parser().parse_args(argv))


def main():
    if len(sys.argv) == 1:
        # Double-click / no-arg: open the local app (easiest). Fall back to wizard on headless/error.
        try:
            return serve_ui()
        except Exception:
            try:
                return wizard()
            except (EOFError, KeyboardInterrupt):
                print("\nCancelled.")
                return 1
    ap = build_parser()
    args = ap.parse_args()
    if args.version:
        print(f"EAA-Scan v{VERSION} — EN 301 549 / WCAG 2.1 AA pre-flight diagnostic")
        return 0
    if args.serve:
        return serve_ui(args.port)
    if args.self_test:
        import unittest
        here = os.path.dirname(os.path.abspath(__file__))
        suite = unittest.defaultTestLoader.discover(os.path.join(here, "tests"), pattern="audit_test.py")
        result = unittest.TextTestRunner(verbosity=1).run(suite)
        return 0 if result.wasSuccessful() else 1
    if not (args.url or args.html or args.pdf or args.demo):
        ap.print_help()
        return 1
    return run(args)


if __name__ == "__main__":
    sys.exit(main())

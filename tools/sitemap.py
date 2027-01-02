#!/usr/bin/env python3
"""Sitemap entries of the pages one folder below a section, <section>/<slug>/, and of the PDFs there.

    python3 tools/sitemap.py witten|geomlib

New files are added, removed ones dropped; a file that git shows as changed gets today's date."""
import datetime, pathlib, re, subprocess, sys

WEB, section = pathlib.Path(__file__).resolve().parents[1], sys.argv[1]
changed = subprocess.run(["git", "status", "--porcelain", "-uall", section], cwd=WEB, capture_output=True, text=True, check=True).stdout
sm = WEB / "sitemap.xml"
s, today, out = sm.read_text(), datetime.date.today().isoformat(), []
entry = re.compile(rf"  <url><loc>https://www\.tarab\.ai/{section}/([^/<]+/[^/<]*)</loc><lastmod>([^<]*)</lastmod></url>\n")
old = dict(entry.findall(s))
for d in sorted(f.parent for f in (WEB / section).glob("*/index.html")):
    for f in [d / "index.html", *sorted(d.glob("*.pdf"))]:
        file = f"{d.name}/{f.name}"
        n = file.removesuffix("index.html")
        date = today if n not in old or f"{section}/{file}\n" in changed else old[n]
        out.append(f"  <url><loc>https://www.tarab.ai/{section}/{n}</loc><lastmod>{date}</lastmod></url>\n")
s = entry.sub("", s)
sm.write_text(s.replace("</urlset>", "".join(out) + "</urlset>"))
print(f"sitemap: {len(out)} pages and PDFs below {section}/")

#!/usr/bin/env python3
"""The preview images of single papers and parts of Geomlib: <out>/witten-<slug>.png, <out>/geomlib-<slug>.png.

    python3 tools/cards/pages.py SITE OUT [--new]        --new: only the images that do not exist yet

SITE is the folder in which tools/witten/paper.py and tools/geomlib/topic.py built their pages."""
import pathlib, re, sys

import cards

site, out = map(pathlib.Path, sys.argv[1:3])
rough = re.search(r'<svg width="0".*?</svg>', cards.witten, re.S)[0]
skip = lambda n: "--new" in sys.argv and (out / f"{n}.png").exists()
meta = lambda s, p: re.search(rf'<meta property="og:{p}" content="([^"]*)"', s)[1]

for f in sorted(site.glob("witten/*/index.html")):
    if skip(f"witten-{f.parent.name}"):
        continue
    s = f.read_text()
    fig = re.search(r'<svg class="chalk.*?</svg>', s, re.S)[0]
    cards.make(f"witten-{f.parent.name}", (meta(s, "title").replace("E₈", 'E<sub style="font-size:.6em;line-height:0">8</sub>'), "Bound states at threshold", rough + fig), out, "witten one")

for f in sorted(site.glob("geomlib/*/index.html")):
    if skip(f"geomlib-{f.parent.name}"):
        continue
    s = f.read_text()
    m = re.search(r'<div class="map">(<svg.*?</svg>)', s, re.S)[1]
    low = max(float(y) for y in re.findall(r'<circle cx="[\d.]+" cy="([\d.]+)"', m))
    h = min(1, 500 / low)                                   # a tall map flatter
    dots = [(float(x), float(y) * h) for x, y in re.findall(r'<circle cx="([\d.]+)" cy="([\d.]+)"', m)]
    x0, x1, y1 = min(x for x, _ in dots), max(x for x, _ in dots), max(y for _, y in dots)
    k = 560 / (x1 - x0)                                     # the columns closer together
    sx = lambda x: (float(x) - x0) * k + 10
    paths = re.findall(r'<path d="M([\d.]+) ([\d.]+)C[\d.]+ [\d.]+ [\d.]+ [\d.]+ ([\d.]+) ([\d.]+)"/>', m)
    fig = f'<svg class="map" viewBox="0 0 580 {y1 + 12}">' + "".join(
        f'<path d="M{sx(a):.1f} {b}C{(sx(a) + sx(c)) / 2:.1f} {b} {(sx(a) + sx(c)) / 2:.1f} {d} {sx(c):.1f} {d}"/>' for a, b, c, d in ((a, float(b) * h, c, float(d) * h) for a, b, c, d in paths)) + "".join(
        f'<circle cx="{sx(x):.1f}" cy="{y}" r="7"/>' for x, y in dots) + "</svg>"
    cards.make(f"geomlib-{f.parent.name}", (meta(s, "title").replace(" in Lean", ""), "Geomlib, a Lean library", fig), out, "geomlib one")

#!/usr/bin/env python3
"""Build geomlib/index.html from tools/geomlib/page.html and the library itself.

    python3 tools/geomlib/page.py [OUT]        OUT: another folder than the site, for a preview

The import graph and the number of lines are read from the clone at $GEOMLIB (default ~/devel/geomlib),
the table of theorems from its README. The sitemap entry of /geomlib/ gets today's date when the page changed."""
import datetime, functools, hashlib, html, json, os, pathlib, re, sys

from parts import PARTS as PAGES

HERE = pathlib.Path(__file__).resolve().parent
WEB = HERE.parents[1]
SITE = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else WEB
LIB = pathlib.Path(os.environ.get("GEOMLIB", pathlib.Path.home() / "devel/geomlib"))
# the bands of the graph; small folders share one
PARTS = ["Algebra", "LinearAlgebra MeasureTheory Topology", "Analysis", "Sobolev", "Forms", "Elliptic", "Operators",
         "Lattice Fourier Crystallographic", "Metric", "Lie", "Manifold", "Spectral", "Hodge", "Sheaves"]
PICK = [("Riemann–Roch", "Hodge/LineBundle"), ("Poincaré duality", "Hodge/PoincareDuality"),
        ("Künneth", "Hodge/DeRhamProduct"), ("De Rham’s theorem", "Sheaves/DeRhamComparison"),
        ("The Dirichlet problem", "Elliptic/Existence/Dirichlet"), ("Deligne’s splitting", "Sheaves/Deligne"),
        ("Bishop and Gromov", "Manifold/Riemannian/BishopGromov"), ("Killing and Hopf", "Manifold/Riemannian/KillingHopf"),
        ("Bieberbach", "Crystallographic/Bieberbach"), ("Cohn and Elkies", "Lattice/PeriodicPacking")]

TEX = {"b_n(N × M) = ∑ b_q(N) b_p(M)": r"b_n(N\times M)=\sum_{q+p=n}b_q(N)\,b_p(M)", "L²": "L^2", "Ric ≥ 0": r"\operatorname{Ric}\ge0", "E₈": "E_8", "Ext": r"\operatorname{Ext}",
       "dim H¹(M; ℝ) = 2g": r"\dim H^1(M;\mathbb R)=2g", "g": "g"}

imp, lines = {}, 0
for p in sorted((LIB / "Geomlib").rglob("*.lean")):
    s = p.read_text()
    lines += s.count("\n")
    imp[str(p.relative_to(LIB / "Geomlib"))[:-5]] = [m.replace(".", "/") for m in re.findall(r"^import Geomlib\.(\S+)", s, re.M)]
lines += (LIB / "Geomlib.lean").read_text().count("\n")


@functools.lru_cache(None)
def depth(n):
    return max((depth(m) + 1 for m in imp[n]), default=0)


# one band for each part; in a band the files of the same depth form a small block
X0, DX, D, MAX = 118, 35.5, 9.2, 8
y, pos, bands = 14, {}, []
for part in PARTS:
    cell = {}
    for n in imp:
        if n.split("/")[0] in part.split():
            cell.setdefault(depth(n), []).append(n)
    most = max(map(len, cell.values()))
    rows = max(min(MAX, most), -(-most // 3))          # at most three columns for one depth
    h = max(rows * D, 22, 16 * len(part.split()) + 8)
    for d, ns in cell.items():
        r = min(rows, len(ns))
        for k, n in enumerate(ns):
            pos[n] = (X0 + d * DX + (k // r) * D, y + h / 2 + (k % r - (r - 1) / 2) * D)
    bands.append((part, y, h, sum(map(len, cell.values()))))
    y += h + 15
W = X0 + (max(map(depth, imp)) + 1) * DX
names = list(imp); idx = {n: k for k, n in enumerate(names)}
edges = [(idx[a], idx[b]) for a in names for b in imp[a]]
f = lambda v: f"{v:.1f}".rstrip("0").rstrip(".")
assert set(pos) == set(imp), set(imp) - set(pos)
parts = len({n.split("/")[0] for n in imp if "/" in n})
own = {f: slug for slug, _, folders in PAGES for f in folders.split() if (SITE / "geomlib" / slug / "index.html").exists()}   # parts with a page
label = lambda t: f'<a href="{own[t]}/">{t}</a>' if t in own else t
svg = [f'<svg viewBox="0 0 {f(W)} {f(y)}" role="img" aria-label="Import graph of the library: {len(imp)} files in {parts} parts, {len(edges)} imports">']
for part, yy, h, c in bands:
    svg.append(f'<line x1="0" x2="{f(W)}" y1="{f(yy + h + 7.5)}" y2="{f(yy + h + 7.5)}"/>' + "".join(
        f'<text x="0" y="{f(yy + h / 2 + 1 + 16 * k - 8 * (len(part.split()) - 1))}">{label(t)}</text>' for k, t in enumerate(part.split()))
        + f'<text class="m" x="0" y="{f(yy + h / 2 + 16 + 8 * (len(part.split()) - 1))}">{c} files</text>')
svg.append('<g class="e">')
for a, b in edges:
    (x1, y1), (x2, y2) = pos[names[b]], pos[names[a]]
    m = (x2 - x1) * .5
    svg.append(f'<path d="M{f(x1)} {f(y1)}C{f(x1 + m)} {f(y1)} {f(x2 - m)} {f(y2)} {f(x2)} {f(y2)}"/>')
svg.append('</g><g class="n">')
for n in names:
    svg.append(f'<circle cx="{f(pos[n][0])}" cy="{f(pos[n][1])}" r="3"><title>{n}</title></circle>')
svg.append("</g></svg>")

rows = []
for l in (LIB / "README.md").read_text().split("## Some of the theorems")[1].split("\n## ")[0].splitlines():
    if l.startswith("| ") and "Name in Lean" not in l:
        a, b = l.strip("| ").split(" | ")
        a = html.escape(a, quote=False)
        a = re.sub(r"\*\*(.+?)\*\*", r"\1", a)
        a = re.sub(r"`(.+?)`", lambda m: f"${TEX[m[1]]}$", a).replace("'", "’")
        b = "<br>".join("<code>" + x.replace(".", ".<wbr>") + "</code>" for x in re.findall(r"`(.+?)`", b))
        rows.append(f"<tr><td>{a[0].upper() + a[1:]}</td><td>{b}</td></tr>")

data = json.dumps({"i": [[idx[m] for m in imp[n]] for n in names], "e": edges, "n": names}, separators=(",", ":"))
pick = "".join(f'<button type="button" data-f="{idx[n]}">{t}</button>' for t, n in PICK)
page = (HERE / "page.html").read_text()
for k, v in {"LINES": f"{lines // 1000 * 1000:,}", "FILES": str(len(imp)), "PICK": pick, "GRAPH": "".join(svg),
             "PARTS": '<h2>The parts</h2>\n<ul class="parts">' + "".join(f'<li><a href="{s}/">{n}</a></li>' for s, n, f in PAGES) + "</ul>\n" if own else "", "THEOREMS": "\n".join(rows), "DATA": data}.items():
    assert page.count(f"<!--{k}-->") == 1, k
    page = page.replace(f"<!--{k}-->", v)
# the version of the shared files, as tools/sync-papers.py sets it
page = re.sub(r"(\.\./assets/)(style\.css|site\.js)\?v=\w+", lambda m: f"{m[1]}{m[2]}?v=" + hashlib.sha256((WEB / "assets" / m[2]).read_bytes()).hexdigest()[:10], page)
out = SITE / "geomlib/index.html"
new = not out.exists() or out.read_text() != page
out.parent.mkdir(exist_ok=True); out.write_text(page)

if SITE != WEB:
    sys.exit()
sm = WEB / "sitemap.xml"; s = sm.read_text(); loc = "https://www.tarab.ai/geomlib/"
today = datetime.date.today().isoformat()
if loc not in s:
    s = s.replace("</urlset>", f"<url><loc>{loc}</loc><lastmod>{today}</lastmod></url>\n</urlset>")
elif new:
    s = re.sub(rf"(<loc>{re.escape(loc)}</loc>\s*<lastmod>)[^<]*", rf"\g<1>{today}", s)
sm.write_text(s)
print(f"geomlib: {len(imp)} files, {len(edges)} imports, {lines} lines, {len(rows)} theorems")

#!/usr/bin/env python3
"""Build witten/index.html: tools/witten/page.html with the list of papers put in at <!--PAPERS-->.

    python3 tools/witten/page.py [OUT]        OUT: another folder than the site, for a preview

The list of papers, their versions and DOIs come from the project's release files, $WITTEN/study/release
(papers.json, zenodo.json, zenodo.py; default ~/devel/witten), titles from the papers' LaTeX, page counts
from the published PDFs in the clone ~/devel/witten-papers.
The style and the scripts are witten/assets/witten.css and witten.js, edited by hand.
The sitemap entry of /witten/ gets today's date when the page or its assets changed (git)."""
import datetime, hashlib, html, json, os, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
RELEASE = pathlib.Path(os.environ.get("WITTEN", pathlib.Path.home() / "devel/witten")) / "study/release"
CLONE = pathlib.Path.home() / "devel/witten-papers"
sys.path.insert(0, str(RELEASE))
import zenodo as z

OUT = HERE.parents[1] / "witten"
P = {p["slug"]: p for p in json.loads((RELEASE / "papers.json").read_text())}
LAST = max([z.TAG] + [p["tag"] for p in P.values() if "tag" in p], key=lambda t: [int(x) for x in t[1:].split(".")])
TAG = f"{z.REPO}/blob/{LAST}/papers"
TREE = f"{z.REPO}/tree/{LAST}"
ST = z.load()

# slug: the result in one sentence
SAYS = {
 "one-bound-state": "For every $k$ and $N$: the $k$-th momentum mode of the centre of mass of $N$ M5-branes.",
 "bound-states-groups": "One state for each distinguished nilpotent orbit, as Kac and Smilga predicted.",
 "no-bound-states": "The question that Witten left open in 1995. If you read only one, read this.",
 "orientifold": "None or one, for all four types of orientifold plane.",
 "e8-wall": "128 states for $k$ odd, 120 for $k$ even: the $E_8$ of Hořava and Witten.",
 "sen": "Sen’s conjecture: one state for each coprime pair of charges, and no others.",
 "sen-groups": "The same for every compact simple group, root by root.",
 "hausel-all": "Odd degree: every $L^2$ harmonic form on the moduli space is $0$.",
 "hausel-even": "The moduli space is singular; every closed and coclosed $L^2$ form on its regular part is $0$.",
 "hausel": "Genus two: none. Five marked points: dimension $11$. Six: dimension $26$.",
 "domain-wall": "The supersymmetric three-cycle of 1997, for adjacent vacua a smooth, embedded solid torus.",
 "walls-any-two": "The three-cycle for any two of the $n$ vacua, at every radius of the circle.",
 "junction": "It cannot be smooth. For every large radius there is one with exactly one singular circle.",
 "thimbles": "The rotation interface to the power $N+1$ is a degree shift by 2, for all $N\\ge2$.",
 "note-2I-E8": "The published lists have 135 classes and 137 theories. There are 139 of each.",
 "hidden-dimensions": "For seven hidden dimensions without negative Ricci curvature, the lowest mass times the size is at most $8.7235$. On flat tori the question is that of packing spheres.",
 "proton-decay": "About ${5\\cdot10^{34}}$ years, if the superpartners weigh $3$ TeV: an estimate. The present limit is ${2.4\\cdot10^{34}}$ years.",
 "d0-black-hole": "The next coefficient of the energy, ${a_2=13.725}$, calculated from gravity and compared with simulations.",
}
FIG = {
 "qm": '''<svg class="chalk draw" viewBox="0 0 260 150" role="img" aria-label="The axis of the charge S: a massless bound state would sit at S at most 0, the massive ground states sit at S at least the rank">
<path class="c" d="M10 96C80 94 170 97 248 95M236 87L249 95L237 104"/><path class="c t" d="M104 86V106M168 86V106"/>
<path class="c dash" style="--d:3" stroke-dasharray="7 8" d="M16 76H102"/><path class="c h" style="--d:4;stroke-width:6" d="M168 76H240"/>
<text x="98" y="132">0</text><text x="150" y="132">rank</text><text x="238" y="132">S</text><text class="s" x="22" y="58">no state</text><text class="s o" x="160" y="58">massive</text></svg>''',
 "moduli": '''<svg class="chalk draw" viewBox="0 0 260 170" role="img" aria-label="Two monopoles far apart, joined by a long neck">
<path class="c" d="M124 66C104 62 96 22 56 24C18 26 8 60 10 86C12 118 34 142 62 138C96 134 102 104 126 102C152 104 160 136 196 138C230 138 250 112 250 84C250 52 232 24 198 24C160 24 150 62 124 66"/>
<path class="c dash" stroke-dasharray="5 7" d="M125 67C117 78 117 92 126 101"/><path class="c t" style="--d:3" d="M126 67C134 78 134 92 126 101"/>
<circle class="f h" cx="58" cy="82" r="5"/><circle class="f h" cx="198" cy="82" r="5"/><path class="c h t" style="--d:4" d="M70 82H186M78 76L69 82L78 88M178 76L187 82L178 88"/><text x="121" y="58">s</text></svg>''',
 "walls": '''<svg class="chalk draw" viewBox="0 0 260 220" role="img" aria-label="Three walls that meet along a line, with a singular circle at the centre">
<path class="c h" style="stroke-width:4" d="M130 112C131 80 129 44 130 12"/><path class="c h" style="--d:1;stroke-width:4" d="M130 112C104 128 70 146 40 166"/><path class="c h" style="--d:2;stroke-width:4" d="M130 112C158 128 190 147 220 165"/>
<path class="c" style="--d:4" d="M146 112C146 122 139 128 130 128C120 128 114 121 114 112C114 102 121 96 130 96C140 96 147 103 146 113"/>
<text x="42" y="84">vw = ζ₁</text><text x="160" y="84">vw = ζ₂</text><text x="98" y="196">vw = ζ₃</text></svg>''',
 "other": '''<svg class="chalk draw" viewBox="0 0 260 110" role="img" aria-label="The Dynkin diagram of E8">
<path class="c" d="M16 80C80 79 170 81 244 80"/><path class="c" style="--d:2" d="M92 80V32"/>
<g>'''+"".join(f'<circle class="f" style="--d:{2+i//2}" cx="{16+38*i}" cy="80" r="7"/>' for i in range(7))+'''<circle class="f h" style="--d:5" cx="92" cy="30" r="8"/></g><text x="196" y="42">E₈</text></svg>''',
 "mtheory": '''<svg class="chalk draw" viewBox="0 0 260 200" role="img" aria-label="Six equal circles packed around a seventh">
'''+"".join(f'<path class="c{" h" if i == 0 else ""}" style="--d:{i}" d="M{x-31} {y}a31 31 0 1 1 62 0a31 31 0 1 1 -62 0"/>' for i, (x, y) in
             enumerate([(130, 100), (194, 100), (162, 155), (98, 155), (66, 100), (98, 45), (162, 45)]))+'''</svg>''',
}
GROUPS = [
 ("qm", "Supersymmetric quantum mechanics", ["no-bound-states", "one-bound-state", "bound-states-groups", "orientifold", "e8-wall"]),
 ("moduli", "Moduli spaces", ["sen", "sen-groups", "hausel-all", "hausel-even", "hausel"]),
 ("walls", "Fivebranes", ["domain-wall", "walls-any-two", "junction"]),
 ("other", "Webs, and a finite group", ["thimbles", "note-2I-E8"]),
 ("mtheory", "M-theory, and a black hole", ["hidden-dimensions", "proton-decay", "d0-black-hole"]),
]
LEAN = {**dict.fromkeys(["no-bound-states", "one-bound-state", "bound-states-groups", "orientifold", "e8-wall"], "d0d4"),
        **dict.fromkeys(["sen", "sen-groups", "hausel-all", "hausel-even", "hausel"], "bridge"),
        **dict.fromkeys(["domain-wall", "walls-any-two", "junction"], "walls"), "thimbles": "thimbles", "note-2I-E8": "counts",
        **{s: s for s in ("hidden-dimensions", "proton-decay", "d0-black-hole")}}


def title(p):
    t = html.escape(z.title(p), quote=False).replace("'", "’")
    return re.sub(r"\^\(([^)]*)\)", r"<sup>\1</sup>", re.sub(r"\bE8\b", "E<sub>8</sub>", t)).replace("G₂", "G<sub>2</sub>")


def pages(p):
    f = CLONE / "papers" / p["slug"] / f"{p['slug']}.pdf"
    return int(re.search(r"Pages:\s+(\d+)", subprocess.run(["pdfinfo", str(f)], capture_output=True, text=True).stdout)[1])


def papers(site):
    from texts import TEXT
    out, total = [], 0
    for g, name, slugs in GROUPS:
        out.append(f'<section class="grp" id="{g}"><div><h3>{name}</h3><div class="fig">{FIG[g]}</div></div><ol>')
        for s in slugs:
            p, n, doi = P[s], pages(P[s]), z.concept(ST, s)
            total += n
            links = (" and ".join(" ".join(reversed(c["name"].split(", "))) for c in p["creators"]) + "<br>") if "creators" in p else ""
            links += f'<a href="{TAG}/{s}/{s}.pdf">PDF</a><a href="https://doi.org/{doi}">doi:{doi}</a>'
            if (CLONE / "papers" / s / "code").is_dir():
                links += f'<a href="{TREE}/papers/{s}/code">Programs</a>'
            if s == "note-2I-E8":
                links += f'<a href="{TREE}/papers/{s}">Programs</a>'
            links += f'<a href="{TREE}/lean/{LEAN[s]}">Lean</a>'
            if p.get("changes"):
                links += f'<a href="{z.REPO}/blob/{LAST}/CHANGES.md">Version {z.version(p)}: corrections</a>'
            own = TEXT[s].get("page", s)                                       # its own page, if paper.py has built it
            href = f"{own}/" if (site / "witten" / own / "index.html").exists() else f"{TAG}/{s}/{s}.pdf"
            out.append(f'<li id="{s}"><h4><a href="{href}">{title(p)}</a></h4><span class="pp">{n} pages</span>'
                       f'<p>{SAYS[s]}</p><p class="src">{links}</p></li>')
        out.append("</ol></section>")
    assert sorted(s for _, _, l in GROUPS for s in l) == sorted(P)
    return "\n".join(out), total


def main():
    root = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else OUT.parent
    body, total = papers(root)
    s = (HERE / "page.html").read_text().replace("<!--PAPERS-->", body).replace("<!--PAGES-->", str(total))
    for f in ("witten.css", "witten.js"):
        s = s.replace(f"assets/{f}", f"assets/{f}?v={hashlib.md5((OUT / 'assets' / f).read_bytes()).hexdigest()[:10]}")
    (root / "witten/index.html").write_text(s)
    if root == OUT.parent and subprocess.run(["git", "status", "--porcelain", "witten"], cwd=root, capture_output=True, text=True).stdout:
        sm, line = root / "sitemap.xml", f"  <url><loc>https://www.tarab.ai/witten/</loc><lastmod>{datetime.date.today()}</lastmod></url>\n"
        x = re.sub(r"  <url><loc>https://www\.tarab\.ai/witten/</loc>.*\n", "", sm.read_text())
        head, sep, tail = x.partition("  <url><loc>https://www.tarab.ai/music.html</loc>")
        assert sep, "sitemap.xml: no entry for music.html"
        sm.write_text(head + line + sep + tail)
    print(f"witten/index.html: {len(P)} papers, {total} pages")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Build witten/index.html: tools/witten/page.html with the list of papers put in at <!--PAPERS-->.

    python3 tools/witten/page.py

Titles come from the papers' LaTeX (zenodo.py), DOIs from zenodo.json, page counts from the PDFs.
The style and the scripts are witten/assets/witten.css and witten.js, edited by hand.
The sitemap entry of /witten/ gets today's date when the page or its assets changed (git)."""
import datetime, hashlib, html, json, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import zenodo as z

OUT = HERE.parents[1] / "witten"
TAG = f"{z.REPO}/blob/{z.TAG}/papers"
TREE = f"{z.REPO}/tree/{z.TAG}"
P = {p["slug"]: p for p in json.loads((HERE / "papers.json").read_text())}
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
}
GROUPS = [
 ("qm", "Supersymmetric quantum mechanics", ["no-bound-states", "one-bound-state", "bound-states-groups", "orientifold", "e8-wall"]),
 ("moduli", "Moduli spaces", ["sen", "sen-groups", "hausel-all", "hausel-even", "hausel"]),
 ("walls", "Fivebranes", ["domain-wall", "walls-any-two", "junction"]),
 ("other", "Webs, and a finite group", ["thimbles", "note-2I-E8"]),
]
LEAN = {**dict.fromkeys(["no-bound-states", "one-bound-state", "bound-states-groups", "orientifold", "e8-wall"], "d0d4"),
        **dict.fromkeys(["sen", "sen-groups", "hausel-all", "hausel-even", "hausel"], "bridge"),
        **dict.fromkeys(["domain-wall", "walls-any-two", "junction"], "walls"), "thimbles": "thimbles", "note-2I-E8": "counts"}


def title(p):
    t = html.escape(z.title(p), quote=False).replace("'", "’")
    return re.sub(r"\bE8\b", "E<sub>8</sub>", t)


def pages(p):
    f = z.WITTEN / "study" / p["folder"] / f"{p['slug']}.pdf"
    return int(re.search(r"Pages:\s+(\d+)", subprocess.run(["pdfinfo", str(f)], capture_output=True, text=True).stdout)[1])


def papers():
    out, total = [], 0
    clone = pathlib.Path.home() / "devel/witten-papers"
    for g, name, slugs in GROUPS:
        out.append(f'<section class="grp" id="{g}"><div><h3>{name}</h3><div class="fig">{FIG[g]}</div></div><ol>')
        for s in slugs:
            p, n, doi = P[s], pages(P[s]), z.concept(ST, s)
            total += n
            links = f'<a href="{TAG}/{s}/{s}.pdf">PDF</a><a href="https://doi.org/{doi}">doi:{doi}</a>'
            if (clone / "papers" / s / "code").is_dir():
                links += f'<a href="{TREE}/papers/{s}/code">Programs</a>'
            if s == "note-2I-E8":
                links += f'<a href="{TREE}/papers/{s}">Programs</a>'
            links += f'<a href="{TREE}/lean/{LEAN[s]}">Lean</a>'
            if p.get("changes"):
                links += f'<a href="{z.REPO}/blob/{z.TAG}/CHANGES.md">Version {z.version(p)}: corrections</a>'
            out.append(f'<li id="{s}"><h4><a href="{TAG}/{s}/{s}.pdf">{title(p)}</a></h4><span class="pp">{n} pages</span>'
                       f'<p>{SAYS[s]}</p><p class="src">{links}</p></li>')
        out.append("</ol></section>")
    assert sorted(s for _, _, l in GROUPS for s in l) == sorted(P)
    return "\n".join(out), total


def main():
    body, total = papers()
    s = (HERE / "page.html").read_text().replace("<!--PAPERS-->", body).replace("<!--PAGES-->", str(total))
    for f in ("witten.css", "witten.js"):
        s = s.replace(f"assets/{f}", f"assets/{f}?v={hashlib.md5((OUT / 'assets' / f).read_bytes()).hexdigest()[:10]}")
    (OUT / "index.html").write_text(s)
    # witten/bound-states/: a second address for sharing, with the same preview tags and its own og:url. X keeps the
    # preview of an address it has seen; this one opens /witten/.
    tags = re.search(r'<title>.*?</title>', s).group(0) + "\n" + "\n".join(re.findall(r'<meta (?:property="og:|name="(?:twitter:|description))[^>]*>', s))
    here = "https://www.tarab.ai/witten/"
    tags = tags.replace(f'property="og:url" content="{here}"', f'property="og:url" content="{here}bound-states/"')
    (OUT / "bound-states").mkdir(exist_ok=True)
    (OUT / "bound-states/index.html").write_text(
        f'<!DOCTYPE html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n{tags}\n'
        '<script>location.replace("/witten/")</script>\n</head>\n<body><p><a href="/witten/">Bound states at threshold</a></p></body>\n</html>\n')
    root = OUT.parent
    if subprocess.run(["git", "status", "--porcelain", "witten"], cwd=root, capture_output=True, text=True).stdout:
        sm, line = root / "sitemap.xml", f"  <url><loc>https://www.tarab.ai/witten/</loc><lastmod>{datetime.date.today()}</lastmod></url>\n"
        x = re.sub(r"  <url><loc>https://www\.tarab\.ai/witten/</loc>.*\n", "", sm.read_text())
        head, sep, tail = x.partition("  <url><loc>https://www.tarab.ai/music.html</loc>")
        assert sep, "sitemap.xml: no entry for music.html"
        sm.write_text(head + line + sep + tail)
    print(f"witten/index.html: {len(P)} papers, {total} pages")


if __name__ == "__main__":
    main()

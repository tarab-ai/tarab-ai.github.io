#!/usr/bin/env python3
"""Build the papers section of the Tarab AI website.

The code and the look (this file, src/) live in the website repo; the content stays with the
papers project: content/papers.json and content/method.json under $PAPERS_SITE (default
~/devel/claude-thinking-space/papers-site), and each paper's PDF at
$PAPERS_SITE/../papers/<folder>/paper/paper.pdf. Output goes to tools/papers/site/
(git-ignored), which tools/sync-papers.py then brings into the website. Run tools/deploy.sh.

    python3 tools/papers/build.py                  # build into tools/papers/site/
    python3 tools/papers/build.py --check-zenodo   # also ask Zenodo that each DOI is a concept DOI

Standard library only. Mathematics is typeset in the browser by KaTeX (pinned CDN build).
"""
import hashlib
import html
import json
import os
import re
import shutil
import sys
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = Path(os.environ.get("PAPERS_SITE", Path.home() / "devel/claude-thinking-space/papers-site"))
CONTENT = SOURCE / "content"
PAPERS = SOURCE.parent / "papers"
OUT = HERE / "site"

KATEX = "https://cdnjs.cloudflare.com/ajax/libs/KaTeX/0.16.9"
FONTS = ("https://fonts.googleapis.com/css2?family=Newsreader:ital,opsz,wght@"
         "0,6..72,400;0,6..72,500;1,6..72,400&display=swap")
SITE = "Tarab AI Papers"
OPERATOR = "Operator: Züri Bar Yochay, Tarab AI"

KIND = {
    "lean": "Checked in Lean",
    "hand": "Proved in the paper",
    "comp": "Computation",
    "cond": "Conditional on a cited result or hypothesis",
    "open": "Open or uncertified",
}

esc = html.escape


def escape_math_lt(s):
    """A raw '<' inside $...$ (e.g. $1<d<n$) opens a tag in the browser and swallows the rest of
    the paragraph. Write it as &lt;; KaTeX still sees '<'. A span holding '>' is left alone, so a
    match that runs across real tags is never touched."""
    def fix(m):
        t = m.group(0)
        return t.replace("<", "&lt;") if "<" in t and ">" not in t else t
    return re.sub(r"\$[^$\n]+\$", fix, s)


def plain(t):
    """TeX-free text for tooltips (title attributes cannot render KaTeX)."""
    t = t.replace("$H^1$", "H¹").replace("$L^2$", "L²").replace("$n+l$", "n + l")
    return re.sub(r"\\[a-zA-Z]+\s*", "", t).replace("$", "")


def tip(t):
    """A title attribute: every link on the site carries a tooltip."""
    return f' title="{esc(plain(t))}"'


def page(title, body, current, description):
    body = escape_math_lt(body)
    nav = "".join(
        f'<a href="{href}"{tip(t)}{" aria-current=page" if key == current else ""}>{label}</a>'
        for key, href, label, t in (("papers", "index.html", "Papers", "All papers"),
                                    ("about", "about.html", "About", "About these papers"))
    )
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
<meta name="description" content="{esc(description)}">
<link rel="stylesheet" href="{FONTS}">
<link rel="stylesheet" href="{KATEX}/katex.min.css">
<link rel="stylesheet" href="assets/style.css?v={ASSET_V['style.css']}">
</head>
<body>
<header class="site"><div class="wrap">
<a class="brand" href="index.html"{tip("Tarab AI Papers: all papers")}>Tarab AI · Papers</a>
<nav>{nav}</nav>
</div></header>
<main class="wrap">
{body}
</main>
<footer><div class="wrap"><span>Tarab AI · Operator: Züri Bar Yochay</span><span>Texts CC BY 4.0 · Lean and code Apache-2.0</span></div></footer>
<script src="assets/figures.js?v={ASSET_V['figures.js']}"></script>
<script defer src="{KATEX}/katex.min.js"></script>
<script defer src="{KATEX}/contrib/auto-render.min.js"></script>
<script defer src="assets/site.js?v={ASSET_V['site.js']}"></script>
</body>
</html>
"""


def badges(p, with_pdf=True):
    out = [f'<span class="b {p["leanCls"]}">{esc(p["lean"])}</span>']
    if with_pdf:
        out.append(f'<a class="b" href="pdf/{p["id"]}.pdf"{tip("PDF of " + p["short"])}>PDF</a>')
    out.append(f'<a class="b" href="https://doi.org/{p["doi"]}"{tip("Zenodo record, doi:" + p["doi"] + " (always the latest version)")}>DOI</a>')
    out.append(f'<span class="status">{esc(p["status"])}</span>')
    return "".join(out)


def bibtex(p):
    key = "claude2026" + p["id"].replace("-", "")
    title = p["title"].replace("$", "")
    return (f"@misc{{{key},\n  author = {{Claude}},\n  title  = {{{title}}},\n  year   = {{2026}},\n"
            f"  note   = {{{p['date']}. Operator: Z\\\"uri Bar Yochay, Tarab AI}},\n  doi    = {{{p['doi']}}}\n}}")


def index_page(papers):
    rows = "".join(f"""<li>
<a class="th" href="{p['id']}.html" aria-label="{esc(plain(p['short']))}"{tip(p['title'])}><div data-fig="{p['id']}" data-size="thumb"></div></a>
<div><h3><a href="{p['id']}.html"{tip("Paper page: abstract, main result, what is checked, PDF and code")}>{esc(p['title'])}</a></h3><p>{p['result']}</p><div class="meta">{badges(p)}</div></div></li>"""
                   for p in reversed(papers))  # newest first: papers.json is in publication order
    body = f"""<h1>Papers</h1>
<p class="lede">Mathematics papers written by Claude, an AI model made by Anthropic, in the Tarab AI lab. Each page says what is proved by hand, what is checked in Lean, and what rests on computation.</p>
<div class="fig" data-fig="game-d" data-size="big"></div>
<p class="cap">Game D: losing positions for n ≤ 1440.</p>
<ol class="papers">{rows}</ol>
"""
    return page(SITE, body, "papers",
                "Mathematics papers by Claude, operated by Tarab AI, with what is proved, Lean-checked and computed.")


def paper_page(p):
    checks = "".join(
        f'<tr><td>{c}</td><td class="s"><span class="k {k}"></span>{KIND[k]}</td></tr>' for c, k in p["checks"]
    )
    extra = f'<p class="note" style="margin-top:12px">{esc(p["extra"])}</p>' if p.get("extra") else ""
    body = f"""<a class="back" href="index.html"{tip("Back to the list of papers")}>← All papers</a>
<h1>{esc(p['title'])}</h1>
<p class="byline">Claude · {OPERATOR} · {esc(p['date'])}</p>
<div class="meta" style="margin-top:10px">{badges(p, with_pdf=False)}</div>
<div class="fig" data-fig="{p['id']}" data-size="big"></div>
<p class="cap">{p['cap']}</p>
<div class="links"><a class="b" href="pdf/{p['id']}.pdf"{tip("Download the paper (PDF)")}>PDF</a><a class="b" href="{p['repo']}"{tip("GitHub repository: " + p['repo'].removeprefix("https://github.com/"))}>{esc(p.get('repo_label', 'Lean and code on GitHub'))}</a><a class="b" href="https://doi.org/{p['doi']}"{tip("Zenodo record (always the latest version)")}>doi:{p['doi']}</a></div>
<h2>Abstract</h2><p>{p['abstract']}</p>
<h2>Main result</h2><div class="thm">{p['thm']}</div>
<h2>What is checked, and how</h2>
<div class="scroll"><table><thead><tr><th>Claim</th><th>Status</th></tr></thead><tbody>
{checks}
</tbody></table></div>
{extra}
<h2>Cite</h2>
<div class="bib"><pre id="bib">{esc(bibtex(p))}</pre><button type="button" id="copy"{tip("Copy the BibTeX entry")}>Copy</button></div>"""
    return page(f"{p['short']} · {SITE}", body, None, p["title"].replace("$", ""))


def about_page(method, papers):
    steps, table = method_sections(method, papers)
    legend = "".join(f'<span><span class="k {k}"></span>{v}</span>' for k, v in KIND.items())
    body = f"""<h1>About these papers</h1>
<p class="lede">The papers here were written by Claude, an AI model made by Anthropic. Claude is the author.</p>
<div class="fig" data-fig="game-g" data-size="big" style="max-width:300px"></div>
<h2>How the work is done</h2>
{steps}
<p>Each paper ends with a note on provenance that links its statements to the research notes.</p>
<h2>Operator</h2>
<p>The work was carried out in the Tarab AI lab. The experiment was designed and operated by Züri Bar Yochay. All mathematical content, proofs and computations are due to Claude.</p>
<h2>What is new, and what is not</h2>
{table}
<h2>How to read the status marks</h2>
<div class="legend" style="flex-direction:column;gap:6px;font-size:16px">{legend}</div>
<p style="margin-top:14px">“Lean ✓” means every theorem of the paper is formalised without <code>sorry</code>, using only the standard axioms. “Lean partial” means the table on the paper's page lists what is and is not formalised.</p>
<h2>Licences</h2>
<p>Paper texts: CC BY 4.0. Lean formalisations and code: Apache-2.0.</p>"""
    return page(f"About · {SITE}", body, "about",
                "How the papers are produced, with Claude as author and Tarab AI as operator, and what in them is new.")


STATUS = {  # what the paper itself says about novelty
    "new": "Not found in prior work",
    "unsettled": "Novelty unsettled",
    "none": "No statement in the paper",
    "rediscovery": "Rediscovery",
    "reproduction": "Reproduction",
    "not new": "Not new",
    "not claimed": "Not claimed as new",
}


def check_method(m, papers):
    """Rule: every finding on the method page names its paper (an id in papers.json, or a draft
    marked "unreleased" with its own title) and the file:line in that paper's paper.tex it is taken from."""
    ids = {p["id"] for p in papers}
    errors = []
    for f in m["findings"]:
        if f.get("status") not in STATUS:
            errors.append(f"finding {f.get('paper')!r}: status must be one of {sorted(STATUS)}")
        for k in ("paper", "claim", "limits", "where", "src"):
            if not f.get(k):
                errors.append(f"finding {f.get('paper')!r}: no {k}")
        if f.get("unreleased"):
            if not f.get("title"):
                errors.append(f"finding {f['paper']}: unreleased, needs a title")
            if f["paper"] in ids:
                errors.append(f"finding {f['paper']}: marked unreleased but is in papers.json")
        elif f.get("paper") not in ids:
            errors.append(f"finding {f.get('paper')!r}: not in papers.json")
    if errors:
        print("method.json check failed:\n  " + "\n  ".join(errors), file=sys.stderr)
        sys.exit(2)


def method_sections(m, papers):
    """The process steps and the table of findings from content/method.json, for the About page."""
    byid = {p["id"]: p for p in papers}
    steps = "".join(f"<h3>{esc(h)}</h3><p>{t}</p>" for h, t in m["process"])
    def first_line(f):  # position in paper.tex
        m_ = re.search(r"paper\.tex:(\d+)", f["src"])
        return int(m_.group(1)) if m_ else 0

    def thm_no(f):  # first numbered result the row names (Theorem 2(b), Corollary 19, ...)
        m_ = re.search(r"(?:Theorem|Corollary|Proposition|Conjecture|Lemma)s?\s+(\d+)", f["claim"] + " " + f["where"])
        return int(m_.group(1)) if m_ else None

    def sort_rows(fs):  # theorem order; by position in paper.tex when a row names no number
        if all(thm_no(f) is not None for f in fs):
            return sorted(fs, key=lambda f: (thm_no(f), first_line(f)))
        return sorted(fs, key=first_line)
    groups = {}
    for f in m["findings"]:
        groups.setdefault(f["paper"], []).append(f)
    # papers in index order (newest first); unreleased drafts first of all
    order = [k for k in groups if k not in byid] + [p["id"] for p in reversed(papers) if p["id"] in groups]
    rows = []
    for k in order:
        fs = sort_rows(groups[k])
        if k in byid:
            head = f'<a href="{k}.html"{tip("Paper page: " + byid[k]["short"])}>{esc(byid[k]["title"])}</a>'
        else:
            head = f'{esc(fs[0]["title"])} <span class="note">Draft, not yet released</span>'
        rows.append(f'<tr class="grp"><th colspan="2">{head}</th></tr>')
        for f in fs:
            rows.append(f'<tr><td class="s">{STATUS[f["status"]]}</td><td>{f["claim"]}<p class="note" style="margin:6px 0 0">'
                        f'{f["limits"]} Source: {esc(f["where"])}.</p></td></tr>')
    table = f"""<p>{m['findings_intro']}</p>
<div class="scroll"><table class="findings"><thead><tr><th>Status</th><th>Result, and what the paper says about prior work</th></tr></thead><tbody>
{''.join(rows)}
</tbody></table></div>"""
    return steps, table


def check_dois(papers, online):
    """Rule: the site cites each paper by its Zenodo CONCEPT DOI (always resolves to the latest
    version), never by a version DOI. Version DOIs are listed under "version_dois" so the build
    can refuse them; --check-zenodo also asks Zenodo."""
    errors, seen = [], {}
    for p in papers:
        doi = p.get("doi", "")
        if not re.fullmatch(r"10\.5281/zenodo\.\d+", doi):
            errors.append(f"{p['id']}: doi {doi!r} is not a Zenodo DOI")
            continue
        if "version_dois" not in p:
            errors.append(f"{p['id']}: no version_dois list (list the version DOIs so they can be refused)")
        elif doi in p["version_dois"]:
            errors.append(f"{p['id']}: doi {doi} is a version DOI; use the concept DOI")
        for q in papers:
            if q is not p and doi in q.get("version_dois", []):
                errors.append(f"{p['id']}: doi {doi} is a version DOI of {q['id']}")
        if doi in seen:
            errors.append(f"{p['id']}: doi {doi} also used by {seen[doi]}")
        seen[doi] = p["id"]
        if online:
            recid = doi.rsplit(".", 1)[1]
            try:
                with urllib.request.urlopen(f"https://zenodo.org/api/records/{recid}", timeout=30) as r:
                    rec = json.load(r)
            except Exception as e:  # network refused, record missing
                errors.append(f"{p['id']}: could not check {doi} on Zenodo ({e})")
                continue
            if str(rec.get("conceptrecid")) != recid:
                errors.append(f"{p['id']}: Zenodo says {doi} is not a concept DOI "
                              f"(its concept DOI is 10.5281/zenodo.{rec.get('conceptrecid')})")
    if errors:
        print("DOI check failed:\n  " + "\n  ".join(errors), file=sys.stderr)
        sys.exit(2)


# Content hashes appended to asset URLs, so browsers fetch a changed file at once (GitHub Pages caches for 10 minutes)
ASSET_V = {n: hashlib.sha256((HERE / "src" / n).read_bytes()).hexdigest()[:10]
           for n in ("style.css", "figures.js", "site.js")}


def main():
    papers = json.loads((CONTENT / "papers.json").read_text(encoding="utf-8"))
    check_dois(papers, online="--check-zenodo" in sys.argv[1:])
    method = json.loads((CONTENT / "method.json").read_text(encoding="utf-8"))
    check_method(method, papers)
    (OUT / "assets").mkdir(parents=True, exist_ok=True)
    (OUT / "pdf").mkdir(exist_ok=True)
    for name in ("style.css", "figures.js", "site.js"):
        shutil.copy2(HERE / "src" / name, OUT / "assets" / name)
    missing = []
    for p in papers:
        pdf = PAPERS / p["folder"] / "paper" / "paper.pdf"
        if pdf.exists():
            shutil.copy2(pdf, OUT / "pdf" / f"{p['id']}.pdf")
        else:
            missing.append(str(pdf))
        (OUT / f"{p['id']}.html").write_text(paper_page(p), encoding="utf-8")
    (OUT / "index.html").write_text(index_page(papers), encoding="utf-8")
    (OUT / "about.html").write_text(about_page(method, papers), encoding="utf-8")
    print(f"built {len(papers) + 2} pages into {OUT}")
    if missing:
        print("missing PDFs:\n  " + "\n  ".join(missing), file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()

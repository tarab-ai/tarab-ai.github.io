#!/usr/bin/env python3
"""Build one page per paper: <out>/witten/<slug>/index.html with the PDF next to it.

    python3 tools/witten/paper.py OUT [slug ...]

Title, abstract, version and DOI come from the release files (see page.py), the PDF from the clone
~/devel/witten-papers, the parts of Geomlib from the imports of the Lean files. What a person has to
write for each paper (question, theorem, what Lean proves, the drawing) is in texts.py."""
import collections, functools, html, json, pathlib, re, shutil, sys

import page as w
from texts import TEXT

sys.path.insert(0, str(w.HERE.parent / "geomlib"))
from parts import PARTS

LEANDIR = w.CLONE / "lean"
SITE = "https://www.tarab.ai"
MONTHS = "January February March April May June July August September October November December".split()

mods = {}
for f in LEANDIR.rglob("*.lean"):
    if ".lake" not in f.parts:
        root = LEANDIR / f.relative_to(LEANDIR).parts[0]
        mods[".".join(f.relative_to(root).with_suffix("").parts)] = re.findall(r"^(?:public )?import (\S+)", f.read_text(), re.M)


@functools.lru_cache(None)
def below(m):
    return frozenset({m}).union(*(below(i) for i in mods[m] if i in mods))


def library(pattern):
    """Files of Geomlib, by part, that the modules of a paper rest on."""
    if pattern is None:
        return []
    start = [m for m in mods if re.match(pattern, m)]
    assert start, pattern
    used = {m for s in start for m in below(s) if m.startswith("Geomlib.")}
    return collections.Counter(next(p[:2] for p in PARTS if m.split(".")[1] in p[2].split()) for m in sorted(used)).most_common()


def stamp(p):
    """(version, date) from the release stamp of the paper."""
    if "release" in p:
        m = re.search(r"\\date\{(\d+) (\w+) (\d{4})\}", w.z.all_tex(p))
        return w.z.version(p), int(m[1]), m[2], int(m[3])
    m = re.search(r"\\date\{Version ([0-9.]+), (\d+) (\w+) (\d{4})\}", w.z.all_tex(p))
    assert m[1] == w.z.version(p), p["slug"]
    return m[1], int(m[2]), m[3], int(m[4])


def abstract(p):
    """The abstract as zenodo.py makes it, with what that leaves over: accents, displayed formulas, numbers of theorems;
    its rule for the accent \\v would also take the letters \\varrho and \\vee apart."""
    tex, hide = w.z.tex, lambda s: re.sub(r"\\v(?=(?:ar[a-z]+|ee)(?![a-zA-Z]))", r"\\@v", s)
    macros = dict(w.z.MACROS)
    numbers = {"junction": {r"Theorem \ref{t:no} gives": "Theorem 1.1 gives"}}.get(p["slug"], {})
    def read(q):
        s = hide(tex(q))
        for a, b in numbers.items():
            assert a in s
            s = s.replace(a, b)
        return s
    w.z.tex = read
    w.z.MACROS.update({k: hide(v) for k, v in macros.items()})
    try:
        a = w.z.abstract(p)
    finally:
        w.z.tex = tex
        w.z.MACROS.update(macros)
    for x, y in (("\\@v", "\\v"), ("\\`e", "è"), ("\\[", "$$"), ("\\]", "$$"), ("'", "’")):
        a = a.replace(x, y)
    return re.sub(r'"([^"<>]*)"', r"“\1”", a)


def build(slug, out):
    p, t = w.P[slug], TEXT[slug]
    name = t.get("page", slug)                                                # the address of the page and of its PDF
    ttl, doi, n = w.title(p), w.z.concept(w.ST, slug), w.pages(p)
    plain = html.escape(re.sub(r"<[^>]+>", "", ttl), quote=True)
    ver, d, mon, yr = stamp(p)
    group = next(g for g in w.GROUPS if slug in g[2])

    parts = library(t["modules"])
    total = sum(c for _, c in parts)
    def part(q):
        return f'<a href="/geomlib/{q[0]}/">{q[1]}</a>' if (out / "geomlib" / q[0] / "index.html").exists() else q[1]
    lib = (f'The Lean files rest on {total} files of <a href="/geomlib/">Geomlib</a>: ' + ", ".join(f"{part(q)} ({c})" for q, c in parts) + "."
           if parts else "")
    file, thm, words = t["main"]
    main = f"{w.z.REPO}/blob/{w.LAST}/{file}"
    if thm:
        s = (w.CLONE / file).read_text()
        main += f"#L{s.count(chr(10), 0, re.search(rf'^theorem {re.escape(thm)}(?![A-Za-z0-9_])', s, re.M).start()) + 1}"

    people = [c["name"] for c in p.get("creators", [{"name": "Claude"}])]      # family name first, if there is one
    by = " and ".join(" ".join(reversed(a.split(", "))) for a in people)
    note = f"Version {ver}, {d} {mon} {yr}" + ("" if "creators" in p else ". Operator: Züri Bar Yochay, Tarab AI")
    key = people[0].split(",")[0].lower().replace(" ", "") + str(yr) + name.replace("-", "")
    bib = (f"@misc{{{key},\n  author = {{{' and '.join(a if ', ' in a else f'{{{a}}}' for a in people)}}},\n  title  = {{{html.unescape(plain)}}},\n"
           f"  year   = {{{yr}}},\n  note   = {{{note}}},\n  doi    = {{{doi}}}\n}}").replace("ü", '{\\"u}')
    ask = f'<blockquote>“{t["ask"]}”</blockquote><p class="src">{t["src"]}</p>' if "src" in t else f'<p>{t["ask"]}</p>'
    source = f"{w.TREE}/papers/{slug}"
    v = {
     "SLUG": name, "PLAIN": plain, "TITLE": re.sub(r"zero-energy|four-plane|four-fold|D[0-9]-branes", r'<span class="nb">\g<0></span>', ttl), "SHORT": html.escape(t["short"]), "LEDE": t["lede"],
     "SCHOLAR": "\n".join(f'<meta name="citation_author" content="{html.escape(a)}">' for a in people),
     "DATE": f"{yr}/{MONTHS.index(mon) + 1:02}/{d:02}", "DOI": doi, "GROUPID": group[0], "GROUP": group[1],
     "BY": f"{by} · Version {ver}, {d} {mon} {yr} · {n} pages",
     "FIG": t["fig"], "CAP": t["cap"], "ASK": ask, "HEAD": t.get("head", "The theorem"), "THM": t["thm"],
     "AFTER": f"<p>{t['after']}</p>" if t["after"] else "",
     "ABSTRACT": abstract(p), "PROVED": t["proved"], "ASSUMED": t["assumed"],
     "MAIN": f'<a href="{main}">{words}</a>', "LEAN": f"{w.TREE}/lean/{w.LEAN[slug]}",
     "TREE": source + "/code" if (w.CLONE / "papers" / slug / "code").is_dir() else source,
     "PROGRAMS": "Programs" if (w.CLONE / "papers" / slug / "code").is_dir() or slug == "note-2I-E8" else "Source",
     "LIB": lib, "BIB": html.escape(bib, quote=False),
     "MORE": "".join(f'<li><a href="../{TEXT[s].get("page", s)}/">{w.title(w.P[s])}</a></li>' for s in group[2] if s != slug),
    }
    page = (w.HERE / "paper.html").read_text()
    for k, x in v.items():
        assert f"<!--{k}-->" in page, k
        page = page.replace(f"<!--{k}-->", x)
    assert "<!--" not in page, re.search(r"<!--.{0,30}", page)[0]
    for f in ("witten.css", "witten.js"):
        page = page.replace(f"assets/{f}", f"assets/{f}?v={w.hashlib.md5((w.OUT / 'assets' / f).read_bytes()).hexdigest()[:10]}")
    dest = out / "witten" / name
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "index.html").write_text(page)
    shutil.copyfile(w.CLONE / "papers" / slug / f"{slug}.pdf", dest / f"{name}.pdf")
    print(f"witten/{name}/: {n} pages, {total} files of Geomlib")


if __name__ == "__main__":
    for s in sys.argv[2:] or TEXT:
        build(s, pathlib.Path(sys.argv[1]))

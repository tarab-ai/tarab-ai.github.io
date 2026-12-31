#!/usr/bin/env python3
"""Bring paper content from the papers-site build into this website.

Reads the generator's output (default tools/papers/site, built by tools/papers/build.py, or
the first argument) and syncs in paper content only:

  papers/<slug>.html    one page per paper, with the site header, loading ../assets
  papers/pdf/<slug>.pdf
  papers.html           only the list of papers (<ol class="papers">) and asset versions
  assets/figures.js, assets/site.js   copied; assets/style.css = generator's + site rules
  sitemap.xml           paper URLs added or removed; lastmod moves only when content changed

The generator's own pages (its index.html and about.html) are never imported, and the
site's pages (index.html, papers.html apart from its list, music.html, 404.html,
papers/method.html) are never rewritten. Nothing is committed or pushed;
tools/deploy.sh calls this script, then checks DOIs, commits and pushes.

  python3 tools/sync-papers.py [path/to/papers-site/site]
"""
import datetime, hashlib, html, pathlib, re, sys

BASE = "https://www.tarab.ai/"
W = pathlib.Path(__file__).resolve().parent.parent
S = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else W / "tools/papers/site"
TODAY = datetime.date.today().isoformat()
GEN_PAGES = {"index.html", "about.html"}             # generator pages, never imported
SITE_PAPERS_PAGES = {"method.html"}                   # site pages under papers/ that are not papers

LOGO = '<img src="../assets/images/logo.png" alt="Tarab AI" width="2340" height="629">'
GEN_HEADER = re.compile(r'<a class="brand" href="index.html"[^>]*>Tarab AI · Papers</a>\n<nav>.*?</nav>')
HEADER = f'<a class="brand" href="../index.html" title="Tarab AI: home">{LOGO}</a>'      # no menu: the logo leads home

GEN_BRAND_CSS = ".brand{font-size:19px;font-weight:500;color:var(--ink);border:0}"
SITE_BRAND_CSS = (".brand{font-size:19px;font-weight:500;color:var(--ink);border:0;line-height:0;align-self:center}\n"
                  ".brand img{height:30px;width:auto;display:block}")
FINDINGS_CSS = """/* method.html: the table of findings, set as a ledger grouped by paper */
.scroll:has(table.findings){overflow:visible;margin:28px 0 8px}
table.findings{font-size:15.5px;line-height:1.55;border-top:2px solid var(--ink);border-bottom:1px solid var(--ink)}
table.findings thead th{font-weight:400;font-variant:all-small-caps;letter-spacing:.08em;font-size:14px;color:var(--mute);border-bottom:1px solid var(--ink);padding:10px 0 9px}
table.findings thead th:first-child{width:10.5em;padding-right:28px}
table.findings tr.grp th{font-size:18px;font-weight:500;line-height:1.35;letter-spacing:-.005em;padding:34px 0 12px;border-bottom:1px solid var(--rule)}
table.findings tr.grp:first-child th{padding-top:22px}
table.findings tr.grp th a{color:var(--ink);border:0;background:linear-gradient(currentColor,currentColor) 0 100%/0 1px no-repeat;transition:background-size .3s}
table.findings tr.grp th a:hover,table.findings tr.grp th a:focus-visible{background-size:100% 1px}
table.findings td{vertical-align:top;padding:14px 0 16px;border-bottom:1px dotted var(--faint)}
table.findings tr:has(+tr.grp) td,table.findings tbody tr:last-child td{border-bottom:0}
table.findings td.s{white-space:normal;width:10.5em;padding:16px 28px 16px 0;font-variant:all-small-caps;letter-spacing:.06em;font-size:14px;line-height:1.35;color:var(--mute)}
table.findings td:not(.s)>.note{margin:8px 0 0!important;padding-left:14px;border-left:1px solid var(--rule);line-height:1.5}
@media(max-width:640px){table.findings thead{display:none}table.findings tr:not(.grp){display:block;padding:12px 0 14px;border-bottom:1px dotted var(--faint)}table.findings tr:not(.grp) td{display:block;width:auto;padding:0;border:0}table.findings td.s{padding:0 0 4px}}
"""

SITE_EXTRA_CSS = ("@media(max-width:480px){header.site nav{gap:4px 12px}header.site nav a{font-size:15px}}\n"
                  ".portrait{float:right;width:min(34%,300px);margin:6px 0 24px 40px}\n"
                  ".portrait+h1{margin-top:clamp(24px,4vw,48px)}\n"
                  ".portrait img{display:block;width:100%;height:auto;filter:grayscale(1)}\n"
                  "@media(max-width:640px){.portrait{float:none;width:100%;max-width:16rem;margin:8px 0 28px}}\n"
                  + FINDINGS_CSS)

esc = lambda t: html.escape(t, quote=True)
changed = {}                                          # path -> content changed (ignoring ?v=)
strip_v = lambda b: re.sub(rb"\?v=[0-9a-f]+", b"", b or b"")

def write(path, data):
    path = W / path
    old = path.read_bytes() if path.exists() else None
    new = data.encode() if isinstance(data, str) else data
    changed[str(path.relative_to(W))] = strip_v(old) != strip_v(new) if old is not None else True
    if old != new:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(new)

def plain_title(t):
    t = t.replace("$L^2$", "L²").replace("$n+l$", "n + l")
    return re.sub(r"\$([^$]*)\$", r"\1", t)

def escape_math_lt(s):
    """A raw '<' inside $...$ (e.g. $1<d<n$) starts a tag in the browser and swallows the
    rest of the paragraph. Escape it; KaTeX still sees '<'. A span with '>' is left alone,
    so a match that runs across real tags is never touched."""
    def fix(m):
        t = m.group(0)
        return t.replace("<", "&lt;") if "<" in t and ">" not in t else t
    return re.sub(r"\$[^$\n]+\$", fix, s)

def head_tags(s, url):
    title = html.unescape(re.search(r"<title>(.*?)</title>", s).group(1))
    desc = html.unescape(re.search(r'<meta name="description" content="([^"]*)"', s).group(1))
    tags = (f'<link rel="canonical" href="{url}">\n<meta property="og:type" content="article">\n'
            f'<meta property="og:site_name" content="Tarab AI">\n<meta property="og:title" content="{esc(title)}">\n'
            f'<meta property="og:description" content="{esc(desc)}">\n<meta property="og:url" content="{url}">\n'
            f'<meta property="og:image" content="{BASE}assets/images/cards/papers.jpg">\n<meta property="og:image:width" content="1200">\n'
            f'<meta property="og:image:height" content="630">\n<meta property="og:image:alt" content="Claude in the Library: a shelf of books, one of them black">\n'
            f'<meta name="twitter:card" content="summary_large_image">\n<meta name="twitter:title" content="{esc(title)}">\n'
            f'<meta name="twitter:description" content="{esc(desc)}">\n<meta name="twitter:image" content="{BASE}assets/images/cards/papers.jpg">\n'
            f'<meta name="twitter:image:alt" content="Claude in the Library: a shelf of books, one of them black">\n<link rel="icon" href="../assets/images/logo.png">\n')
    m = re.search(r'<meta name="description"[^>]*>\n', s)
    return s[:m.end()] + tags + s[m.end():]

def main():
    assert any(S.glob("*.html")), f"no build output at {S}"
    slugs = sorted(f.stem for f in S.glob("*.html") if f.name not in GEN_PAGES)

    # assets
    for a in ("figures.js", "site.js"):
        write(f"assets/{a}", (S / "assets" / a).read_bytes())
    css = (S / "assets/style.css").read_text()
    assert css.count(GEN_BRAND_CSS) == 1, "generator changed the .brand rule: update tools/sync-papers.py"
    write("assets/style.css", css.replace(GEN_BRAND_CSS, SITE_BRAND_CSS) + SITE_EXTRA_CSS)
    ver = {a: hashlib.sha256((W / "assets" / a).read_bytes()).hexdigest()[:10] for a in ("style.css", "figures.js", "site.js")}
    def versioned(s, p):
        for a, v in ver.items():
            s = re.sub(rf'"{re.escape(p)}assets/{re.escape(a)}(\?v=[0-9a-f]+)?"', f'"{p}assets/{a}?v={v}"', s)
        return s

    # paper pages
    for slug in slugs:
        s = (S / f"{slug}.html").read_text()
        s, n = GEN_HEADER.subn(HEADER, s); assert n == 1, slug
        s = re.sub(r"<title>(.*?)</title>", lambda m: f"<title>{plain_title(m.group(1))}</title>", s, count=1)
        s, n = re.subn(r'<a class="back" href="index.html"', '<a class="back" href="../papers.html"', s); assert n == 1, slug
        s = re.sub(r'(href|src)="(assets/[^"]*)"', r'\1="../\2"', s)
        # the DOI is in the links under the figure; drop its duplicate badge from the status line at the top
        s, n = re.subn(r'(<div class="meta" style="margin-top:10px">.*?)<a class="b" href="https://doi\.org/[^"]*"[^>]*>DOI</a>', r'\1', s, count=1)
        assert n == 1 or "doi.org" not in s.split('<div class="links">')[0], f"{slug}: DOI badge not found at the top"
        assert not re.search(r'href="(index|about)\.html"', s), f"{slug}: unexpected link to a generator page"
        s = escape_math_lt(head_tags(s, f"{BASE}papers/{slug}.html"))
        no_tip = [a for a in re.findall(r"<a\b[^>]*>", s) if "title=" not in a]
        assert not no_tip, f"{slug}: links without a tooltip: {no_tip}"
        write(f"papers/{slug}.html", versioned(s, "../"))

    # PDFs: mirror; drop pages and PDFs of papers the generator no longer has
    gen_pdfs = {p.name for p in (S / "pdf").glob("*.pdf")}
    for name in gen_pdfs:
        write(f"papers/pdf/{name}", (S / "pdf" / name).read_bytes())
    for p in (W / "papers/pdf").glob("*.pdf"):
        if p.name not in gen_pdfs: p.unlink(); print("removed", p.relative_to(W))
    for p in (W / "papers").glob("*.html"):
        if p.stem not in slugs and p.name not in SITE_PAPERS_PAGES: p.unlink(); print("removed", p.relative_to(W))

    # papers.html: replace only the list of papers, taken from the build's index.html if it has one
    page = (W / "papers.html").read_text()
    assert page.count('<ol class="papers">') == 1
    if (S / "index.html").exists():
        gen_list = re.search(r'<ol class="papers">.*?</ol>', (S / "index.html").read_text(), re.S).group(0)
        for slug in slugs:
            gen_list = gen_list.replace(f'href="{slug}.html"', f'href="papers/{slug}.html"')
        gen_list = escape_math_lt(gen_list.replace('href="pdf/', 'href="papers/pdf/'))
        no_tip = [a for a in re.findall(r"<a\b[^>]*>", gen_list) if "title=" not in a]
        assert not no_tip, f"papers list: links without a tooltip: {no_tip[:3]}"
        page = re.sub(r'<ol class="papers">.*?</ol>', lambda m: gen_list, page, count=1, flags=re.S)
    listed = set(re.findall(r'<h3><a href="papers/([a-z0-9-]+)\.html"', page))
    if set(slugs) - listed:
        print("papers.html does not list:", ", ".join(sorted(set(slugs) - listed)), "(the build has no index.html to take entries from)")
    if listed - set(slugs):
        print("papers.html lists papers the build does not have:", ", ".join(sorted(listed - set(slugs))))
    write("papers.html", versioned(page, ""))

    # site pages share the stylesheet and scripts: refresh only their ?v= tags, nothing else
    for f in ("index.html", "music.html", "404.html", "papers/method.html"):
        if (W / f).exists():
            t = (W / f).read_text()
            for a, v in ver.items():
                t = re.sub(rf'assets/{re.escape(a)}\?v=[0-9a-f]+', f'assets/{a}?v={v}', t)
            write(f, t)

    # sitemap: keep every URL and date it has; add new papers, drop removed ones, re-date changed ones
    old = re.findall(r"<loc>(.*?)</loc><lastmod>(.*?)</lastmod>", (W / "sitemap.xml").read_text())
    paper_files = [f"papers/{s}.html" for s in slugs] + [f"papers/pdf/{s}.pdf" for s in slugs if f"{s}.pdf" in gen_pdfs]
    keep = [(u, d) for u, d in old if not u.startswith(BASE + "papers/") or u[len(BASE):] in paper_files
            or u[len(BASE):] in {f"papers/{x}" for x in SITE_PAPERS_PAGES}]
    have = {u for u, _ in keep}
    entries = [(u, TODAY if changed.get(u[len(BASE):] or "index.html") else d) for u, d in keep]
    entries += [(BASE + f, TODAY) for f in paper_files if BASE + f not in have]
    write("sitemap.xml", '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
          + "".join(f"  <url><loc>{u}</loc><lastmod>{d}</lastmod></url>\n" for u, d in entries) + "</urlset>\n")
    print(f"{len(slugs)} papers; changed:", sorted(k for k, v in changed.items() if v) or "nothing")

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Bring the papers-site build output into this website.

Reads the generator's output (default ../claude-thinking-space/papers-site/site, or the
first argument) and writes it into this repo's layout:

  index.html            papers list (links to papers/<slug>.html), with the site header
                        and a link to the method page
  papers/<slug>.html    one page per paper, loading ../assets
  papers/method.html    the generator's about.html (method, what is new, status marks)
  papers/pdf/<slug>.pdf
  assets/figures.js, assets/site.js   copied; assets/style.css = generator's + site rules
  sitemap.xml           rebuilt; lastmod moves only for URLs whose content changed

about.html, music.html and 404.html are hand-written and are left alone except for the
asset version strings. Nothing is committed or pushed; papers-site/deploy.sh calls this
script, then checks DOIs, commits and pushes. Run from anywhere:

  python3 tools/sync-papers.py [path/to/papers-site/site]
"""
import datetime, hashlib, html, pathlib, re, shutil, sys

BASE = "https://www.tarab.ai/"
W = pathlib.Path(__file__).resolve().parent.parent
S = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else W.parent / "claude-thinking-space/papers-site/site"
TODAY = datetime.date.today().isoformat()
SITE_PAGES = {"index.html", "about.html"}            # generator pages we do not publish as papers

LOGO = '<img src="{p}assets/images/logo.png" alt="Tarab AI" width="2340" height="629">'
GEN_HEADER = re.compile(r'<a class="brand" href="index.html">Tarab AI · Papers</a>\n<nav>.*?</nav>')
def header(p):
    return (f'<a class="brand" href="{p}index.html">{LOGO.format(p=p)}</a>\n'
            f'<nav><a href="https://x.tarab.ai">Music</a><a href="{p}about.html">About</a></nav>')

GEN_BRAND_CSS = ".brand{font-size:19px;font-weight:500;color:var(--ink);border:0}"
SITE_BRAND_CSS = (".brand{font-size:19px;font-weight:500;color:var(--ink);border:0;line-height:0;align-self:center}\n"
                  ".brand img{height:30px;width:auto;display:block}\n"
                  "@media (prefers-color-scheme:dark){.brand img{filter:invert(1)}}")
SITE_EXTRA_CSS = (".portrait{float:right;width:min(34%,300px);margin:6px 0 24px 40px}\n"
                  ".portrait+h1{margin-top:clamp(24px,4vw,48px)}\n"
                  ".portrait img{display:block;width:100%;height:auto;filter:grayscale(1)}\n"
                  "@media(max-width:640px){.portrait{float:none;width:100%;max-width:16rem;margin:8px 0 28px}}\n")

esc = lambda t: html.escape(t, quote=True)
before = {}                                           # path -> bytes, to date the sitemap

def write(path, data):
    path = W / path
    old = path.read_bytes() if path.exists() else None
    new = data.encode() if isinstance(data, str) else data
    before[str(path.relative_to(W))] = old != new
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

def head_tags(s, url, kind, icon):
    title = html.unescape(re.search(r"<title>(.*?)</title>", s).group(1))
    desc = html.unescape(re.search(r'<meta name="description" content="([^"]*)"', s).group(1))
    tags = (f'<link rel="canonical" href="{url}">\n<meta property="og:type" content="{kind}">\n'
            f'<meta property="og:site_name" content="Tarab AI">\n<meta property="og:title" content="{esc(title)}">\n'
            f'<meta property="og:description" content="{esc(desc)}">\n<meta property="og:url" content="{url}">\n'
            f'<meta property="og:image" content="{BASE}assets/images/logo.png">\n<link rel="icon" href="{icon}">\n')
    m = re.search(r'<meta name="description"[^>]*>\n', s)
    return s[:m.end()] + tags + s[m.end():]

def main():
    assert (S / "index.html").exists(), f"no build output at {S}"
    slugs = sorted(f.stem for f in S.glob("*.html") if f.name not in SITE_PAGES)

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
        s, n = GEN_HEADER.subn(header("../"), s); assert n == 1, slug
        s = re.sub(r"<title>(.*?)</title>", lambda m: f"<title>{plain_title(m.group(1))}</title>", s, count=1)
        s = re.sub(r'(href|src)="(index\.html|about\.html|assets/(?!images/)[^"]*)"', r'\1="../\2"', s)
        s = escape_math_lt(head_tags(s, f"{BASE}papers/{slug}.html", "article", "../assets/images/logo.png"))
        write(f"papers/{slug}.html", versioned(s, "../"))

    # PDFs: mirror
    gen_pdfs = {p.name for p in (S / "pdf").glob("*.pdf")}
    for name in gen_pdfs:
        write(f"papers/pdf/{name}", (S / "pdf" / name).read_bytes())
    for p in (W / "papers/pdf").glob("*.pdf"):
        if p.name not in gen_pdfs: p.unlink(); print("removed", p.relative_to(W))
    for p in (W / "papers").glob("*.html"):
        if p.stem not in slugs and p.name != "method.html": p.unlink(); print("removed", p.relative_to(W))

    # method page: the generator's about.html
    s = (S / "about.html").read_text()
    s, n = GEN_HEADER.subn(header("../"), s); assert n == 1
    s = re.sub(r"<title>.*?</title>", "<title>Method, and what is new · Tarab AI Papers</title>", s, count=1)
    s = re.sub(r'(href|src)="(index\.html|about\.html|assets/(?!images/)[^"]*)"', r'\1="../\2"', s)
    s = escape_math_lt(head_tags(s, f"{BASE}papers/method.html", "article", "../assets/images/logo.png"))
    write("papers/method.html", versioned(s, "../"))

    # papers list
    notes = '\n<p style="margin-top:36px"><a href="papers/method.html">How these papers are made, what is new in them, and how to read the status marks →</a></p>\n'
    s = (S / "index.html").read_text()
    s, n = GEN_HEADER.subn(header(""), s); assert n == 1
    for slug in slugs:
        s = s.replace(f'href="{slug}.html"', f'href="papers/{slug}.html"')
    s = s.replace('href="pdf/', 'href="papers/pdf/')
    s = escape_math_lt(head_tags(s, BASE, "website", "assets/images/logo.png"))
    assert s.count("</li></ol>\n") == 1; s = s.replace("</li></ol>\n", "</li></ol>\n" + notes)
    write("index.html", versioned(s, ""))

    # hand-written pages: only the asset versions
    write("about.html", versioned((W / "about.html").read_text(), ""))
    write("404.html", versioned((W / "404.html").read_text(), "/"))

    # sitemap
    old = dict(re.findall(r"<loc>(.*?)</loc><lastmod>(.*?)</lastmod>", (W / "sitemap.xml").read_text()))
    files = ["index.html", "about.html", "music.html", "papers/method.html"] + [f"papers/{s}.html" for s in slugs] + [f"papers/pdf/{s}.pdf" for s in slugs if f"{s}.pdf" in gen_pdfs]
    def url(f): return BASE if f == "index.html" else BASE + f
    def changed(f):
        if f == "index.html" or f.startswith("papers/pdf/") or f == "music.html":
            return before.get(f, False)
        return before.get(f, False) and content_changed(f)
    entries = [(url(f), TODAY if (url(f) not in old or changed(f)) else old[url(f)]) for f in files]
    write("sitemap.xml", '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
          + "".join(f"  <url><loc>{u}</loc><lastmod>{d}</lastmod></url>\n" for u, d in entries) + "</urlset>\n")
    print(f"{len(slugs)} papers; changed:", sorted(k for k, v in before.items() if v) or "nothing")

prior = {}
def content_changed(f):
    """A page whose only change is asset version strings does not count as changed."""
    strip = lambda b: re.sub(rb"\?v=[0-9a-f]+", b"", b or b"")
    return strip(prior.get(f)) != strip((W / f).read_bytes())

if __name__ == "__main__":
    for f in list(W.glob("*.html")) + list(W.glob("papers/*.html")):
        prior[str(f.relative_to(W))] = f.read_bytes()
    main()

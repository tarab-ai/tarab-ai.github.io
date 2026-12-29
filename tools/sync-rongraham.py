#!/usr/bin/env python3
"""Bring the Ron Graham build into the website.

Reads tools/rongraham/site/ (built by tools/rongraham/build/build.py, or the first argument)
and makes rongraham/ an exact copy of it: changed files are written, new ones added, files the
build no longer makes are removed. .DS_Store is ignored on both sides.

sitemap.xml: every .html and .pdf under rongraham/ has an entry (an index.html as its folder's
URL). Entries keep their place and date; a changed file is dated today, a new one is added
with today's date, a removed one is dropped. Other entries of the sitemap are not touched.
Nothing is committed or pushed; tools/deploy.sh rongraham calls this script.

  python3 tools/sync-rongraham.py [path/to/build]
"""
import datetime, pathlib, re, sys

BASE = "https://www.tarab.ai/"
W = pathlib.Path(__file__).resolve().parent.parent
S = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else W / "tools/rongraham/site"
D = W / "rongraham"
TODAY = datetime.date.today().isoformat()


def files(root):
    return {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file() and p.name != ".DS_Store"}


def url(rel):
    return BASE + "rongraham/" + re.sub(r"(^|/)index\.html$", r"\1", rel)


def main():
    assert (S / "index.html").exists(), f"no build output at {S}"
    new, old = files(S), files(D) if D.exists() else set()
    changed = set()
    for rel in sorted(new):
        b = (S / rel).read_bytes()
        if rel not in old or (D / rel).read_bytes() != b:
            (D / rel).parent.mkdir(parents=True, exist_ok=True)
            (D / rel).write_bytes(b)
            changed.add(rel)
    removed = sorted(old - new)
    for rel in removed:
        (D / rel).unlink()
    for d in sorted((p for p in D.rglob("*") if p.is_dir()), key=lambda p: -len(p.parts)):
        if not any(p.name != ".DS_Store" for p in d.iterdir()):
            for p in d.iterdir():
                p.unlink()
            d.rmdir()

    pages = {url(r): r for r in new if r.endswith((".html", ".pdf"))}
    sm = W / "sitemap.xml"
    entries = re.findall(r"<loc>(.*?)</loc><lastmod>(.*?)</lastmod>", sm.read_text())
    mine = BASE + "rongraham/"
    out = [(u, TODAY if pages.get(u) in changed else d) for u, d in entries
           if not u.startswith(mine) or u in pages]
    have = {u for u, _ in out}
    out += [(u, TODAY) for u in sorted(pages) if u not in have]
    text = ('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
            + "".join(f"  <url><loc>{u}</loc><lastmod>{d}</lastmod></url>\n" for u, d in out) + "</urlset>\n")
    if text != sm.read_text():
        sm.write_text(text)
    print(f"rongraham: {len(new)} files; changed {len(changed)}, removed {len(removed)}"
          + (": " + ", ".join(sorted(changed | set(removed))[:12]) if changed or removed else ""))


if __name__ == "__main__":
    main()

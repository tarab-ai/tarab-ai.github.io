#!/usr/bin/env python3
"""Build one page per part of the library: <out>/geomlib/<slug>/index.html.

    python3 tools/geomlib/topic.py OUT [slug ...]

Read from the clone $GEOMLIB (default ~/devel/geomlib): the theorems from THEOREMS.md, the map of files
and its imports, and the statement shown in Lean, word for word. Every name links to its line on GitHub at
the commit of the clone. The papers that use a part are read from the imports in ~/devel/witten-papers.
The introduction and the featured theorem are in topics.py."""
import functools, hashlib, html, os, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
WEB = HERE.parents[1]
LIB = pathlib.Path(os.environ.get("GEOMLIB", pathlib.Path.home() / "devel/geomlib"))
sys.path.insert(0, str(HERE.parent / "witten"))
import page as w
import paper
from parts import PARTS
from tex import math
from topics import TEXT

SHA = subprocess.run(["git", "rev-parse", "HEAD"], cwd=LIB, capture_output=True, text=True, check=True).stdout.strip()
BLOB = f"https://github.com/tarab-ai/geomlib/blob/{SHA}"

src = {str(p.relative_to(LIB / "Geomlib"))[:-5]: p.read_text() for p in sorted((LIB / "Geomlib").rglob("*.lean"))}
imp = {n: [m.replace(".", "/") for m in re.findall(r"^import Geomlib\.(\S+)", s, re.M)] for n, s in src.items()}


@functools.lru_cache(None)
def declared(f):
    """[(full name, line)] of the declarations in a file, from its namespaces."""
    stack, out, text = [], [], re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), src[f], flags=re.S)
    for k, l in enumerate(text.splitlines(), 1):
        if m := re.match(r"(?:noncomputable )?(namespace|section)\b ?(\S*)", l):
            stack.append(m[2] if m[1] == "namespace" else "")
        elif re.match(r"end\b", l):
            stack.pop()
        elif m := re.match(r"(?:@\[[^\]]*\]\s*)*(?:(?:protected|nonrec|noncomputable) )*(?:theorem|lemma|def|structure|abbrev|class|instance) ([^\s:({\[]+)", l):
            out.append((".".join(x for x in stack + [m[1]] if x).rstrip("."), k))
    return out


def resolve(f, name, before):
    """Full name, line and file of a name as THEOREMS.md writes it; before is the full name that precedes it. Some rows
    also name theorems of other files."""
    D = [(*d, f) for d in declared(f)]
    if name[0] in "._":                                                        # .foo after A.bar is A.foo or A.bar.foo; _foo ends a name
        found = [d for d in D if d[0] in (before.rpartition(".")[0] + name, before + name)] or [d for d in D if d[0].endswith(name) or d[0] == name[1:]]
    else:
        found = [d for d in D if d[0] == name] or [d for d in D if d[0].endswith("." + name)]
    if len(found) > 1:
        print("  ambiguous:", f, name, [d[0] for d in found])
    if not found:
        whole = before.rpartition(".")[0] + name if name[0] == "." else name
        D = [(*d, g) for g in src for d in declared(g)]
        found = [d for d in D if d[0] == whole] or [d for d in D if d[0].endswith("." + whole.lstrip("."))] or [d for d in D if name[0] == "." and d[0].endswith(name)]
    if not found:
        print("  not found:", f, name, "after", before)
    return min(found, key=lambda d: len(d[0]), default=None)


def theorems(sections):
    """The rows of THEOREMS.md, section by section: the statement, and the names with links to their lines."""
    md, rows, before, count = (LIB / "THEOREMS.md").read_text(), [], "", 0
    for sec in sections:
        if len(sections) > 1:
            rows.append(f'<tr class="sec"><th colspan="2">{sec}</th></tr>')
        for l in md.split(f"\n## {sec}\n")[1].split("\n## ")[0].splitlines():
            if not l.startswith("| ") or l.startswith("| Statement"):
                continue
            a, names, file = l.strip("| ").split(" | ")
            f = re.search(r"Geomlib/(\S+)\.lean\)", file)[1]
            keep = []
            a = re.sub(r"`(.+?)`", lambda m: keep.append(math(m[1])) or f"\0{len(keep) - 1}\0", a)
            a = re.sub(r"\*\*(.+?)\*\*", r"\1", html.escape(a, quote=False)).replace("'", "’")
            a = re.sub(r"\0(\d+)\0([,;.:]?)", lambda m: f'<span class="nb">{keep[int(m[1])]}{m[2]}</span>' if m[2] and len(keep[int(m[1])]) < 60
                       else keep[int(m[1])] + m[2], a)                                    # no line break before the comma
            b = []
            for x in re.findall(r"`(.+?)`", names):
                if d := re.fullmatch(r"[^\s()]+", x) and resolve(f, x, before):
                    before, k, g = d
                    b.append(f'<a href="{BLOB}/Geomlib/{g}.lean#L{k}"><code>{before.replace(".", ".<wbr>").replace("_", "_<wbr>")}</code></a>')
                else:
                    b.append(f"<code>{html.escape(x, quote=False)}</code>")
            count += 1
            rows.append(f"<tr><td>{a[0].upper() + a[1:] if a[0].isalpha() else a}</td><td>{'<br>'.join(b)}</td></tr>")
    return rows, count


def statement(f, name):
    """A theorem's statement from the source, without its proof."""
    s = src[f]
    i = re.search(rf"^theorem {re.escape(name)}(?=\s)", s, re.M).start()
    t = s[i:re.compile(r" :=( by)?\n").search(s, i).start()]
    return html.escape(t, quote=False).replace("theorem ", "<b>theorem</b> ", 1)


NAMED = 35                                                                    # up to so many files the map shows their names


def chart(folders, lanes, star):
    """The files of a part: a column for each depth, a lane for each folder; star is the file of the theorem shown above."""
    F = [n for n in imp if n.split("/")[0] in folders]
    named = len(F) <= NAMED
    @functools.lru_cache(None)
    def under(n):
        return frozenset(m for m in imp[n] if m in F).union(*(under(m) for m in imp[n] if m in F))
    @functools.lru_cache(None)
    def depth(n):
        return max((depth(m) + 1 for m in imp[n] if m in F), default=0)
    E = [(m, n) for n in F for m in imp[n] if m in F]
    if not named:                                                              # without those that follow from others
        E = [(m, n) for m, n in E if not any(m in under(k) for k in imp[n] if k in F)]
    lane = lambda n: "/".join(n.split("/")[:-1]) if len(folders) > 1 else "/".join(n.split("/")[1:-1])
    assert {lane(n) for n in F} == set(lanes), {lane(n) for n in F}
    columns = max(map(depth, F)) + 1
    X0 = 190 if len(folders) > 1 or not named and len(lanes) > 1 else 124 if len(lanes) > 1 else 6
    W, DY, GAP, TALL = 1280, 34 if named else 15, 24, 14
    xs = [X0 + 8 + d * (W - X0 - 30) / (columns - 1) for d in range(columns)]   # for points without names
    y, pos, out = 8, {}, []
    for k, l in enumerate(lanes):
        cell = {}
        for n in sorted((n for n in F if lane(n) == l), key=depth):
            cell.setdefault(depth(n), []).append(n)
        h = max(map(len, cell.values()))
        h = (h + (named and len(cell) > 1) / 2 if named else min(h, TALL)) * DY
        for d, ns in sorted(cell.items()):
            if not named:                                                      # near the files that they import
                near = {n: [pos[m][1] for m in imp[n] if m in pos] for n in ns}
                ns.sort(key=lambda n: sum(near[n]) / len(near[n]) if near[n] else y + h / 2)
            if named:                                                          # every other column half a line lower
                low = len(cell) > 1 and (1 if d % 2 else -1) * DY / 4
                pos |= {n: (0, y + h / 2 + (i - (len(ns) - 1) / 2) * DY + low) for i, n in enumerate(ns)}
            else:                                                              # many points: several columns close together
                k2 = -(-len(ns) // TALL)
                rows = -(-len(ns) // k2)
                pos |= {n: (xs[d] + (i // rows) * 15, y + h / 2 + (i % rows - (min(rows, len(ns)) - 1) / 2) * DY) for i, n in enumerate(ns)}
        if len(lanes) > 1:
            name, _, sub = l.partition("/")
            lab = l if len(folders) == 1 else f'{name}<tspan x="0" dy="17">{sub}</tspan>' if sub else name
            out.append(f'<text class="l" x="0" y="{y + h / 2 + 5:g}">{lab}</text>')
        y += h + GAP
        if k < len(lanes) - 1:
            out.append(f'<line x1="0" x2="WIDTH" y1="{y - GAP / 2:g}" y2="{y - GAP / 2:g}"/>')
    if named:                                                                  # a column as far left as the names allow
        size = lambda n: len(n.split("/")[-1]) * 7.7 + 26
        for d in range(columns):
            here = [n for n in F if depth(n) == d]
            x = max([pos[m][0] + (size(m) if any(abs(pos[m][1] - pos[n][1]) < 12 for n in here) else 84) for m in F if depth(m) < d], default=X0)
            pos |= {n: (x, pos[n][1]) for n in here}
        W = max(pos[n][0] + size(n) for n in F)
    out = [l.replace("WIDTH", f"{W:g}") for l in out]
    for a, b in E:
        (x1, y1), (x2, y2) = pos[a], pos[b]
        m = min(70, (x2 - x1) / 2)
        out.append(f'<path d="M{x1:g} {y1:g}C{x1 + m:g} {y1:g} {x2 - m:g} {y2:g} {x2:g} {y2:g}"/>'.replace("e+0", ""))
    for n, (x, yy) in pos.items():
        name = n.split("/")[-1]
        label = (f'<text x="{x + 9:g}" y="{yy + 5:g}">{name}</text>' if named else "") + ("" if named else f"<title>{n}</title>")
        out.append(f'<a{" class=" + chr(34) + "star" + chr(34) if n == star else ""} href="{BLOB}/Geomlib/{n}.lean"><circle cx="{x:g}" cy="{yy:g}" r="{4 if named else 4.5}"/>{label}</a>')
    style = f' style="width:{W:.0f}px;min-width:{min(W, 1000):.0f}px"' if named else ' class="dots"'
    return F, named, f'<svg viewBox="-2 0 {W + 2:g} {y:g}"{style} role="img" aria-label="The {len(F)} files and their imports">' + "".join(out) + "</svg>"


def build(slug, out):
    t = TEXT[slug]
    folders = next(p[2] for p in PARTS if p[0] == slug).split()
    lanes = t.get("lanes", [""] if len(folders) == 1 else folders)
    F, named, svg = chart(folders, lanes, t["lean"][0])
    lines = sum(src[n].count("\n") for n in F)
    outside = {}
    for n in F:
        for m in imp[n]:
            if m not in F:
                outside.setdefault(m.split("/")[0], set()).add(m)
    far = ", ".join(f"{k} ({len(x)})" for k, x in sorted(outside.items(), key=lambda e: -len(e[1])))
    under = ("Each name is a file, each line an import: a file stands to the right of everything it uses. " if named else
             "Each point is a file and leads to its source; its name appears when you point at it. Lines are imports, and a file stands to the right of everything it uses. ")
    under += (f"From the rest of the library they import files of {far}." if far else "They import nothing from the rest of the library.")
    rows, count = theorems(t["section"])
    uses = []
    for s, x in paper.TEXT.items():                                            # the papers, by the number of files they rest on
        c = dict(paper.library(x["modules"])).get(next(p[:2] for p in PARTS if p[0] == slug), 0)
        if c:
            name = x.get("page", s)
            href = f"../../witten/{name}/" if (out / "witten" / name / "index.html").exists() else f"../../witten/#{s}"
            uses.append((-c, f'<li><a href="{href}">{w.title(w.P[s])}</a>: {c} file{"s" * (c > 1)}.</li>'))
    uses = "".join(x for _, x in sorted(uses, key=lambda e: e[0]))
    v = {
     "SLUG": slug, "TITLE": t["title"], "LEDE": t["lede"], "FILES": str(len(F)), "LINES": f"{round(lines, -3):,}",
     "TREE": "".join(f'<a href="https://github.com/tarab-ai/geomlib/tree/main/Geomlib/{f}">{"The files on GitHub" if len(folders) == 1 else f + " on GitHub"}</a>' for f in folders),
     "FORMULA": t["formula"], "SAY": t["say"], "LEAN": statement(*t["lean"]), "LEANFILE": f"{BLOB}/Geomlib/{t['lean'][0]}.lean",
     "UNDER": under, "MAP": svg, "ROWS": "\n".join(rows),
     "LAST": (f"<section><h2>Papers that use it</h2><ul>{uses}</ul></section>" if uses else "")
             + (f"<section><h2>What is not here</h2><p>{t['not']}</p></section>" if "not" in t else ""),
     "PARTS": "".join(f'<li aria-current="page">{name}</li>' if s == slug else f'<li><a href="../{s}/">{name}</a></li>' for s, name, _ in PARTS),
    }
    page = (HERE / "topic.html").read_text()
    for k, x in v.items():
        assert f"<!--{k}-->" in page, k
        page = page.replace(f"<!--{k}-->", x)
    assert "<!--" not in page
    page = re.sub(r"(/assets/)(style\.css|site\.js)", lambda m: f"{m[0]}?v=" + hashlib.sha256((WEB / "assets" / m[2]).read_bytes()).hexdigest()[:10], page)
    dest = out / "geomlib" / slug
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "index.html").write_text(page)
    print(f"geomlib/{slug}/: {len(F)} files, {lines} lines, {count} rows of theorems")


if __name__ == "__main__":
    for s in sys.argv[2:] or TEXT:
        build(s, pathlib.Path(sys.argv[1]))

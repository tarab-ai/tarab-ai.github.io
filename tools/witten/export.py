#!/usr/bin/env python3
"""Export the public repository tarab-ai/witten-papers from the private project ~/devel/witten.

    python3 tools/witten/export.py [DEST]        DEST default ~/devel/witten-papers (a clone; its .git is kept)

The repository holds the papers and their proofs, and nothing else:
  papers/<slug>/           the paper: its .tex sources and the PDF
  papers/<slug>/code/      the programs the paper names, with the local modules they import, the input
                           files they read, and each program's saved output (.out) where there is one
  lean/<name>/             the Lean proofs (LEAN below), each with its README: which theorem proves which claim,
                           and what is assumed. Paths between the projects are adapted to this repository
  lib/wlab/                the library that the cited programs import
  README.md, LICENSE*      from tools/witten/repo/

No notes, reports or working files (of Markdown only the README files of the Lean projects). Files are copied unchanged, except that absolute paths of the
private project become paths in this repository (in Python, relative to the program's own file).
The export refuses to finish if a file still names a local path, comes from sources/ or private/,
or is larger than 50 MB.
"""
import json, os, pathlib, re, shutil, sys

HERE = pathlib.Path(__file__).resolve().parent
WITTEN = pathlib.Path(os.environ.get("WITTEN", pathlib.Path.home() / "devel/witten"))
STUDY = WITTEN / "study"
DEST = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path.home() / "devel/witten-papers").resolve()
PAPERS = json.loads((HERE / "papers.json").read_text())

# a cited name that occurs at several places: the one the paper means
CHOICE = {("junction", "joints.py"): "deep/m-junction/existence/joints.py",
          ("junction", "paper_checks.py"): "deep/m-junction/gluing/paper_checks.py"}
# note-2I-E8 names folders of its own (lean-e8/, physics/...) as the place of its proofs
WHOLE_NOTE = {"note-2I-E8"}
# files a paper's proof needs beyond the closure: junction's checksums of the data that regenerate.sh makes
EXTRA = {"junction": ["deep/m-junction/existence/data.sha1"] +
         # the valid certificate outputs, which junction.tex names, and the programs that wrote them
         [f"deep/m-junction/referee/checks4/{n}" for n in ("recert.py", "recert_outer.py", "recert_mid.out", "recert_outer.out")]}
LEAN = {"geomlib": "lean/geomlib", "study/lean-core": "lean/core", "study/lean-bridge": "lean/bridge",
        "study/lean-walls": "lean/walls", "study/lean-counts": "lean/counts", "study/lean-d0d4": "lean/d0d4",
        "study/deep/webs-sun/lean": "lean/thimbles"}
# folders that a paper's text names as the place of its programs: every program in them is exported
FOLDERS = {"walls-any-two": ["deep/m-wall3/k-walls"], "thimbles": ["deep/webs-sun"]}   # top level only
PROGRAM = {".py", ".sh", ".c", ".gp", ".sage", ".jl", ".cpp", ".lean"}
LEANFILES = {"lakefile.toml", "lean-toolchain", "lake-manifest.json"}
MAX = 50 * 2**20
ABS = f"{WITTEN}/"

mapping = {"lib": "lib"}
mapping.update(LEAN)
copied = {}          # destination -> source


def copy(src, dst):
    if dst in copied:
        return
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)
    copied[dst] = src


def cited(p):
    """The programs that the paper's text names, as paths under study/."""
    note = STUDY / p["folder"]
    tex = "\n".join(f.read_text(errors="ignore") for f in note.glob("*.tex"))
    names = {m.replace("\\_", "_").split("/")[-1]
             for m in re.findall(r"([A-Za-z0-9_\\\-./]+\.(?:py|lean|sage|gp|jl|sh|c))\b", tex)}
    found = []
    for n in sorted(names):
        if (p["slug"], n) in CHOICE:
            found.append(STUDY / CHOICE[(p["slug"], n)])
            continue
        hits = [f for f in STUDY.rglob(n) if not ({"process", ".lake", "sources"} & set(f.parts))]
        near = [f for f in hits if note in f.parents] or hits
        if not near:
            sys.exit(f"{p['slug']}: cites {n}, which is not in the project")
        if len(near) > 1:
            sys.exit(f"{p['slug']}: {n} is ambiguous: {[str(f.relative_to(STUDY)) for f in near]}; add it to CHOICE")
        found.append(near[0])
    return found


def closure(files):
    """Add local imports, programs that shell scripts run, and input files that exist."""
    todo, done = list(files), set()
    while todo:
        f = todo.pop()
        if f in done or not f.is_file():
            continue
        done.add(f)
        if f.suffix not in PROGRAM:
            continue
        s = f.read_text(errors="ignore")
        if f.suffix == ".py":
            for a, b in re.findall(r"^\s*(?:from\s+([\w.]+)\s+import|import\s+([\w., ]+))", s, re.M):
                for mod in (a or b).replace(" ", "").split(","):
                    c = f.parent / (mod.split(".")[0] + ".py")
                    if c.exists():
                        todo.append(c)
        if f.suffix == ".sh":
            todo += [f.parent / n for n in re.findall(r"([\w-]+\.py)\b", s)]
        for lit in re.findall(r"[\"'`\s(=]([\w./-]+\.(?:npz|npy|json|csv|txt|tex|pkl|py))\b", s):
            c = (f.parent / lit).resolve()
            if c.is_file() and c.stat().st_size < MAX and "sources" not in c.parts and c.is_relative_to(STUDY):
                todo.append(c)
    return done


def dest_for(p, f):
    note = STUDY / p["folder"]
    if note in f.parents:
        return DEST / "papers" / p["slug"] / f.relative_to(note)
    for d in FOLDERS.get(p["slug"], []):          # a named folder that is not a whole deep/<top>
        if STUDY / d in f.parents and len(pathlib.Path(d).parts) > 2:
            mapping[f"study/{d}"] = f"papers/{p['slug']}/code"
            return DEST / "papers" / p["slug"] / "code" / f.relative_to(STUDY / d)
    rel = f.relative_to(STUDY / "deep")
    mapping[f"study/deep/{rel.parts[0]}"] = f"papers/{p['slug']}/code"
    return DEST / "papers" / p["slug"] / "code" / pathlib.Path(*rel.parts[1:])


def export_paper(p):
    note = STUDY / p["folder"]
    out = DEST / "papers" / p["slug"]
    mapping[f"study/{p['folder']}"] = f"papers/{p['slug']}"
    for f in note.glob("*.tex"):
        copy(f, out / f.name)
    copy(note / f"{p['slug']}.pdf", out / f"{p['slug']}.pdf")
    files = cited(p)
    if p["slug"] in WHOLE_NOTE:
        files += [f for f in note.rglob("*") if f.is_file() and ".lake" not in f.parts
                  and (f.suffix in PROGRAM or f.name in LEANFILES or f.name == "README.md" and "lean-e8" in f.parts)]
    files += [STUDY / x for x in EXTRA.get(p["slug"], [])]
    for d in FOLDERS.get(p["slug"], []):
        files += [f for f in (STUDY / d).iterdir() if f.is_file() and f.suffix in PROGRAM | {".out"}]
    for f in sorted(closure(files)):
        if f.suffix == ".md" and "lean-e8" not in f.parts or "sources" in f.parts or not (note in f.parents or STUDY / "deep" in f.parents):
            continue
        if "data" in f.relative_to(STUDY).parts[:-1]:
            continue                       # generated data: regenerate.sh makes it, data.sha1 checks it
        copy(f, dest_for(p, f))
        o = f.with_suffix(".out")
        if o.exists() and f.suffix in PROGRAM:
            copy(o, dest_for(p, o))


def export_lean():
    for s, d in LEAN.items():
        base = WITTEN / s
        for f in sorted(base.rglob("*")):
            rel = f.relative_to(base)
            if f.is_file() and not f.is_symlink() and not ({".lake", "build"} & set(rel.parts)) \
                    and (f.suffix in {".lean", ".sh"} or f.name in LEANFILES or f.name == "LICENSE"
                         or len(rel.parts) == 1 and re.fullmatch(r"README.*\.md", f.name)):
                copy(f, DEST / d / rel)


def export_lib():
    for f in sorted((WITTEN / "lib/wlab").rglob("*")):
        if f.is_file() and f.suffix in {".py", ".c"}:
            copy(f, DEST / "lib/wlab" / f.relative_to(WITTEN / "lib/wlab"))


def repo_path(tail):
    for s in sorted(mapping, key=len, reverse=True):
        if tail == s or tail.startswith(s + "/"):
            return mapping[s] + tail[len(s):]
    return None


TEXT = PROGRAM | {".out", ".txt", ".tex", ".toml", ".json", ".csv", ".md"}


def lake_paths(dst, s):
    """The folders of the other Lean projects, as seen from this one."""
    base = copied[dst].parent

    def fix(m):
        r = repo_path(os.path.relpath((base / m.group(2)).resolve(), WITTEN))
        if r is None:
            sys.exit(f"{dst}: requires {m.group(2)}, which is not exported")
        return f'{m.group(1)}"{os.path.relpath(DEST / r, dst.parent)}"'
    return re.sub(r'(^path = |"dir": )"([^"]+)"', fix, s, flags=re.M)


def rewrite(dst):
    if dst.suffix not in TEXT:
        return
    s = dst.read_text(errors="surrogateescape")
    t = re.sub(re.escape(ABS) + r"\.venv/bin/python3?(\s+-B)?(\s+-I)?", "python3", s)
    t = re.sub(re.escape(ABS) + r"\.venv/lib/python[0-9.]+/site-packages/", "<site-packages>/", t)
    here = dst.parent.relative_to(DEST)
    if dst.name in {"lakefile.toml", "lake-manifest.json"}:
        t = lake_paths(dst, t)
    if dst.suffix in {".lean", ".md"} and copied[dst].is_relative_to(WITTEN):
        # comments and READMEs name the papers and the other projects by their folders
        t = re.sub(r"(?<![\w/.-])study/[\w-]+(?:/[\w-]+)*", lambda m: repo_path(m.group(0)) or m.group(0), t)
    if dst.suffix == ".py":
        # the junction programs keep generated data in a scratch folder by default: use data/ beside them
        # the referee's recert programs import the junction programs from a copy of existence/: use existence/ itself
        t = t.replace("sys.path.insert(0,R+'prog')", "sys.path.insert(0,R)")
        t = re.sub(r"'/private/tmp/claude-[0-9]+/s/[0-9]+/scratchpad/junction-ref4/'",
                   "str(__import__('pathlib').Path(__file__).resolve().parents[2] / 'existence') + '/'", t)
        t = re.sub(r"([\"'])/private/tmp/claude-[0-9]+/s/[0-9]+/scratchpad/(existence|local-model)/\1",
                   "str(__import__('pathlib').Path(__file__).resolve().parent / 'data') + '/'", t)

        def py(m):
            q, tail = m.group(1), m.group(2).rstrip("/")
            r = repo_path(tail)
            if r is None:
                return m.group(0)
            return f"str(__import__('pathlib').Path(__file__).resolve().parent / {q}{os.path.relpath(r, here)}{q})"
        t = re.sub(r"([\"'])" + re.escape(ABS) + r"([^\"'\n]*)\1", py, t)
    t = re.sub(re.escape(ABS) + r"([A-Za-z0-9_./-]+)", lambda m: repo_path(m.group(1).rstrip("/")) or m.group(0), t)
    if t != s:
        dst.write_text(t, errors="surrogateescape")


def problems():
    bad = []
    pat = re.compile(r"/Users/|/private/(tmp|var)|/var/folders|scratchpad/|\.venv/bin|devel/witten\b")
    for d, s in copied.items():
        if s.is_relative_to(WITTEN) and ({"sources", "private", "process"} & set(s.relative_to(WITTEN).parts)):
            bad.append(f"{s}: not shareable")
        if d.stat().st_size > MAX:
            bad.append(f"{d}: larger than 50 MB")
        if d.suffix in TEXT:
            for i, line in enumerate(d.read_text(errors="replace").splitlines(), 1):
                if pat.search(line):
                    bad.append(f"{d.relative_to(DEST)}:{i}: {line.strip()[:110]}")
    return bad


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    for x in DEST.iterdir():
        if x.name != ".git":
            shutil.rmtree(x) if x.is_dir() else x.unlink()
    for p in PAPERS:
        export_paper(p)
    export_lean()
    export_lib()
    for f in (HERE / "repo").rglob("*"):
        if f.is_file() and f.name != ".DS_Store":
            copy(f, DEST / f.relative_to(HERE / "repo"))
    for d in list(copied):
        rewrite(d)
    (DEST / ".gitignore").write_text(".DS_Store\n__pycache__/\n.lake/\n*.aux\n*.log\ndata/\n")
    bad = problems()
    size = sum(d.stat().st_size for d in copied)
    print(f"exported {len(copied)} files, {size / 2**20:.1f} MB, to {DEST}")
    for p in PAPERS:
        n = sum(1 for d in copied if d.relative_to(DEST).parts[:2] == ("papers", p["slug"]))
        print(f"  papers/{p['slug']}: {n} files")
    for top in ("lean", "lib"):
        print(f"  {top}: {sum(1 for d in copied if d.relative_to(DEST).parts[0] == top)} files")
    if bad:
        print(f"REFUSED: {len(bad)} problems")
        for b in bad[:40]:
            print("  " + b)
        sys.exit(1)


if __name__ == "__main__":
    main()

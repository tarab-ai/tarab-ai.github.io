#!/usr/bin/env python3
"""Numbers quoted in writing/05-method.md, recomputed from the project files.

Standard library only. Read-only: the script never writes anything.

    python3 method-stats.py            # default root: the brain/ folder two levels up
    python3 method-stats.py --root /path/to/brain

Sections:
  1. corpus      corpus/catalog.jsonl (kinds, read status, pages, OCR pages)
  2. reading     tools/batches.json, zk/_log/batch-NN.md and batch-NN-checks.py
  3. notes       zk/{papers,results,...}: notes by type
  4. links       typed links ("- `type` -> [[...]] - why") by type and direction
  5. phase 3     verdicts of the adversarial verification, parsed from the status
                 cells of zk/_log/FINDINGS.md
  6. phase 4     literature-check verdicts, parsed from the same cells
  7. consistency cross-checks between the ledger, PLAN.md, V-files and L-files

The script ends with a PASS line if every consistency check holds, and exits 1 otherwise.
"""
import json
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
if "--root" in sys.argv:
    ROOT = Path(sys.argv[sys.argv.index("--root") + 1]).resolve()

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print(f"  !! CHECK FAILED: {msg}")


def pct(a, b):
    return f"{100.0 * a / b:.1f}%" if b else "n/a"


def head(t):
    print()
    print(t)
    print("-" * len(t))


# ---------------------------------------------------------------- 1. corpus
head("1. Corpus (corpus/catalog.jsonl)")
cat = [json.loads(l) for l in open(ROOT / "corpus/catalog.jsonl") if l.strip()]
print(f"catalog rows (PDF/HTML files): {len(cat)}")
print("by read status:", dict(Counter(r["read"] for r in cat).most_common()))
print("by kind:       ", dict(Counter(r["kind"] for r in cat).most_common()))
pages = sum(r["pages"] for r in cat)
ocr = sum(r["ocr_pages"] for r in cat)
print(f"pages: {pages}, OCR pages: {ocr} ({pct(ocr, pages)})")
for rd in ("deep", "dup", "light", "skip"):
    rr = [r for r in cat if r["read"] == rd]
    p = sum(r["pages"] for r in rr)
    o = sum(r["ocr_pages"] for r in rr)
    print(f"  {rd:5s}: {len(rr):3d} files, {p:5d} pages, {o:5d} OCR ({pct(o, p)})")
deep = [r for r in cat if r["read"] == "deep"]
any_ocr = sum(1 for r in deep if r["ocr_pages"] > 0)
all_ocr = sum(1 for r in deep if r["pages"] and r["ocr_pages"] == r["pages"])
print(f"deep files with at least one OCR page: {any_ocr} ({pct(any_ocr, len(deep))}); "
      f"entirely OCR: {all_ocr} ({pct(all_ocr, len(deep))})")
words = sum(r.get("words") or 0 for r in deep)
print(f"words in deep-read files (extracted text): {words:,}")
years = [r["year"] for r in cat if r.get("year")]
print(f"years: {min(years)}-{max(years)}")
src = ROOT.parent / "sources"
if src.is_dir():
    np_ = sum(1 for p in (src / "papers").iterdir() if p.is_file())
    no_ = sum(1 for p in (src / "other").iterdir() if p.is_file())
    err = sorted(p.name for p in (src / "other").iterdir() if re.search(r"errat", p.name, re.I))
    print(f"source files on disk: {np_} in sources/papers + {no_} in sources/other = {np_ + no_}")
    print(f"published-errata files in sources/other: {len(err)} ({', '.join(err)})")
    check(np_ == sum(1 for r in cat if r["read"] in ("deep", "dup")),
          "sources/papers holds exactly the deep + dup files")

# ---------------------------------------------------------------- 2. reading
head("2. Reading batches (tools/batches.json, zk/_log)")
batches = json.load(open(ROOT / "tools/batches.json"))
nb = len(batches)
inb = sum(len(v) for v in batches.values())
print(f"batches planned: {nb}, papers assigned: {inb}")
logdir = ROOT / "zk/_log"
logs = sorted(logdir.glob("batch-[0-9][0-9].md"))
chk = sorted(logdir.glob("batch-[0-9][0-9]-checks.py"))
print(f"batch logs: {len(logs)}, batch check scripts: {len(chk)}")
models = Counter()
for f in logs:
    m = re.search(r"^reader_model:\s*(\S+)", f.read_text(), re.M)
    models[m.group(1) if m else "(not recorded)"] += 1
print("reader_model field in logs:", dict(sorted(models.items())))
missing = [k for k in batches if not (logdir / f"batch-{k}.md").exists()]
print(f"batches without their own log: {missing}")
for k in missing:  # a merged batch must be covered by the previous log
    prev = logdir / f"batch-{int(k) - 1:02d}.md"
    check(prev.exists() and re.search(rf"\b{int(k)}\b", prev.read_text().split("\n")[0]),
          f"batch {k} is covered by the log of batch {int(k) - 1}")
for f in logs:
    check((logdir / (f.stem + "-checks.py")).exists(), f"{f.name} has a checks script")

# ---------------------------------------------------------------- 3. notes
head("3. Zettelkasten notes (zk/)")
ZK = ROOT / "zk"
folders = [("papers", "P-"), ("results", "R-"), ("techniques", "T-"), ("questions", "Q-"),
           ("objects", "O-"), ("people", "A-"), ("hubs", "H-")]
total = 0
for d, pre in folders:
    fs = list((ZK / d).glob("*.md"))
    bad = [f.name for f in fs if not f.name.startswith(pre)]
    total += len(fs)
    print(f"  {d:10s} {pre}  {len(fs):5d}")
    check(not bad, f"all notes in {d}/ start with {pre}")
print(f"  {'total':10s}     {total:5d}")

# ---------------------------------------------------------------- 4. links
head("4. Typed links (list items '- `type` ARROW [[target]] ...')")
LINK = re.compile(r"^\s*(?:[-*]|\d+\.)\s*`([a-z?-]+)`\s*(→|←|↔|->|<-)\s*(.*)$")
types, dirs, tout = Counter(), Counter(), Counter()
nowhy = Counter()  # outgoing links without a reason, by type
for d, _ in folders:
    for f in (ZK / d).glob("*.md"):
        for line in f.read_text().splitlines():
            m = LINK.match(line)
            if not m or "[[" not in m.group(3):
                continue
            t, arrow, rest = m.groups()
            arrow = {"->": "→", "<-": "←"}.get(arrow, arrow)
            types[t] += 1
            dirs[arrow] += 1
            if arrow == "→":
                tout[t] += 1
            # the "why": words left after removing the link targets
            why = re.sub(r"\[\[[^\]]*\]\]", "", rest)
            if arrow == "→" and len(re.findall(r"[A-Za-z]{2,}", why)) < 3:
                nowhy[t] += 1
nl = sum(types.values())
print(f"typed link lines: {nl}  (outgoing → {dirs['→']}, incoming ← {dirs['←']}, symmetric ↔ {dirs['↔']})")
print("  (incoming lines are back-references to outgoing ones; the outgoing count is the number of links)")
print(f"distinct link types used: {len(types)}")
CONV = ["uses", "generalizes", "special-case-of", "answers", "partially-answers", "poses", "re-proves",
        "same-object", "same-object?", "corrects", "analogous-to", "uncited-precedent", "could-apply-to"]
print(f"  {'type':18s} {'all lines':>9s} {'outgoing':>9s}")
for t in CONV:
    print(f"  {t:18s} {types[t]:9d} {tout[t]:9d}")
other = nl - sum(types[t] for t in CONV)
print(f"  {'(other types)':18s} {other:9d} {dirs['→'] - sum(tout[t] for t in CONV):9d}  "
      f"({len(types) - sum(1 for t in CONV if types[t])} non-standard types, e.g. "
      f"{', '.join(t for t, _ in types.most_common() if t not in CONV)[:80]}...)")
nw = sum(nowhy.values())
print(f"outgoing link lines with fewer than 3 words of reason: {nw} of {dirs['→']} ({pct(nw, dirs['→'])})")
print("  by type:", dict(nowhy.most_common(6)),
      "| hypothesis types:", {t: nowhy[t] for t in ("could-apply-to", "uncited-precedent", "same-object?")})

# ---------------------------------------------------------------- 5. ledger / phase 3
head("5. Ledger and Phase 3 verification (zk/_log/FINDINGS.md)")
ledger_text = (logdir / "FINDINGS.md").read_text()
rows = {}
for line in ledger_text.splitlines():
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if len(c) >= 5 and c[0].isdigit():
        rows[int(c[0])] = {"batch": c[1], "claim": c[2], "kind": c[3], "status": "|".join(c[4:])}
print(f"ledger rows: {len(rows)} (numbered {min(rows)}-{max(rows)})")
check(sorted(rows) == list(range(1, max(rows) + 1)), "ledger rows are numbered without gaps")

V_ORDER = ["CONFIRMED-WITH-CORRECTION", "CONFIRMED", "WEAKER", "REFUTED", "UNDECIDED"]
VRE = re.compile(r"\b(" + "|".join(V_ORDER) + r")\b")
p3 = {}
for n, r in rows.items():
    part = r["status"].split("‖")[0]
    m = re.search(r"\bV-(\d\d)\b", part)
    if not m:
        continue
    v = VRE.search(part)
    p3[n] = (m.group(1), v.group(1) if v else "NO VERDICT")
vc = Counter(v for _, v in p3.values())
print(f"rows with a Phase 3 verdict: {len(p3)}, in {len(set(k for k, _ in p3.values()))} runs")
for v in V_ORDER + ["NO VERDICT"]:
    lst = sorted(n for n, (_, x) in p3.items() if x == v)
    shown = "" if v in ("CONFIRMED", "CONFIRMED-WITH-CORRECTION") else f"  rows {lst}"
    print(f"  {v:26s} {vc[v]:3d}{shown}")
pointer = sorted(n for n in p3 if re.search(r"\(see #\d+\)\s*$", rows[n]["status"].split("‖")[0].strip()))
print(f"  of these, rows whose verdict only points to another row: {pointer}")
per_run = Counter(k for k, _ in p3.values())
print("  rows per run:", dict(sorted(per_run.items())))
not_ver = sorted(n for n in rows if n not in p3)
kinds_nv = Counter()
for n in not_ver:
    s = rows[n]["status"].split("‖")[0].strip().lower()
    key = ("reported" if s.startswith("reported") else "reproduced" if s.startswith("reproduced")
           else "priority-high" if "priority-high" in s else "other")
    kinds_nv[key] += 1
print(f"rows without Phase 3 verification: {len(not_ver)}  {dict(kinds_nv)}")
ca = sorted(n for n, r in rows.items() if "could-apply" in r["kind"])
print(f"ledger rows of kind could-apply: {len(ca)} {ca}; verified: {sorted(n for n in ca if n in p3)}")

# ---------------------------------------------------------------- 6. phase 4
head("6. Phase 4 literature check (status cells after '‖')")
L_ORDER = ["PARTLY-KNOWN", "NOT-FOUND", "EXTERNAL-CONFIRMED", "EXTERNAL-WRONG", "SUPERSEDED", "KNOWN"]
LRE = re.compile(r"(?<![A-Z-])(" + "|".join(L_ORDER) + r")\b")
p4 = {}
for n, r in rows.items():
    if "‖" not in r["status"]:
        continue
    part = r["status"].split("‖", 1)[1]
    m = re.search(r"\bL-(\d\d)\b", part)
    v = LRE.search(part)
    if re.match(r"\s*L-\d\d:\s*see #", part):
        verdict = "see other row"
    else:
        verdict = v.group(1) if v else "?"
    p4[n] = (m.group(1) if m else "?", verdict, part)
lc = Counter(v for _, v, _ in p4.values())
print(f"rows with a Phase 4 verdict: {len(p4)}, in runs {sorted(set(k for k, _, _ in p4.values()))}")
for v in L_ORDER + ["see other row", "?"]:
    if lc[v]:
        print(f"  {v:20s} {lc[v]:3d}  rows {sorted(n for n, (_, x, _) in p4.items() if x == v)}")
conf = Counter()
for n, (_, v, part) in p4.items():
    if v == "NOT-FOUND":
        m = re.search(r"NOT-FOUND\s*\(([a-z–-]+)", part)
        conf[(m.group(1).replace("–", "-").replace("medium-new", "medium") if m else "unstated")] += 1
print("  NOT-FOUND by stated confidence that the result is new:", dict(conf.most_common()))
check(lc["?"] == 0, "every Phase 4 cell has a recognisable verdict")
over = sorted(n for n, (_, v, _) in p4.items() if v in ("EXTERNAL-WRONG", "SUPERSEDED"))
print(f"Phase 3 verdicts overturned by Phase 4: rows {over} "
      f"(their Phase 3 verdicts: {[p3[n][1] for n in over if n in p3]})")

# ---------------------------------------------------------------- writing-phase corrections
head("Writing-phase corrections (end of FINDINGS.md)")
sec = ledger_text.split("## Writing-phase corrections", 1)
wc = [l for l in sec[1].splitlines() if l.startswith("- ")] if len(sec) == 2 else []
print(f"corrections recorded while writing the notes: {len(wc)}")
for l in wc:
    print("   ", l[:100])

# ---------------------------------------------------------------- 7. consistency
head("7. Consistency checks")
VD = ROOT / "zk/_verify"
LD = ROOT / "zk/_lit"
vfiles = sorted(VD.glob("V-[0-9][0-9].md"))
lfiles = sorted(LD.glob("L-[0-9][0-9].md"))
print(f"verification runs: {len(vfiles)} write-ups, {len(list(VD.glob('V-*-checks.py')))} check scripts; "
      f"literature runs: {len(lfiles)}")
for k in sorted(set(k for k, _ in p3.values())):
    check((VD / f"V-{k}.md").exists() and (VD / f"V-{k}-checks.py").exists(),
          f"V-{k}.md and V-{k}-checks.py exist")
for k in sorted(set(k for k, _, _ in p4.values()) - {"?"}):
    check((LD / f"L-{k}.md").exists(), f"L-{k}.md exists")
# rows assigned to a run in PLAN.md: discussed in the V-file exactly when the ledger has that run's verdict
plan = (VD / "PLAN.md").read_text()
assigned, dropped = 0, []
for m in re.finditer(r"^\|\s*V-(\d\d)\s*\|\s*([^|]+)\|", plan, re.M):
    k = m.group(1)
    txt = (VD / f"V-{k}.md").read_text()
    for num in map(int, re.findall(r"\d+", m.group(2))):
        assigned += 1
        in_file = re.search(rf"#{num}\b", txt) is not None
        in_ledger = num in p3 and p3[num][0] == k
        check(in_file == in_ledger, f"row #{num}: V-{k}.md and the ledger agree on whether it was verified")
        if not in_file:
            dropped.append(num)
print(f"rows assigned to runs in PLAN.md: {assigned}; assigned but not taken up by the run: {dropped}")
# every Phase 4 row appears in its L-file
for n, (k, v, _) in p4.items():
    if k != "?" and v != "see other row":
        check(re.search(rf"#{n}\b", (LD / f"L-{k}.md").read_text()) is not None,
              f"row #{n} appears in L-{k}.md")
# Phase 4 is meant to follow Phase 3 (PLAN.md: "for everything rated CONFIRMED or WEAKER")
no3 = sorted(n for n in p4 if n not in p3)
only3 = sorted(n for n in p3 if n not in p4)
print(f"rows with a Phase 3 verdict but no Phase 4 verdict: {len(only3)}")
print(f"rows lit-checked without a Phase 3 verdict (external attributions etc.): {no3}")
check(len(vfiles) == 11 and len(lfiles) == 4, "11 verification runs (V-11 added 2026-12-21) and 4 literature runs (L-04 added 2026-12-21)")
check(nb == 41 and len(logs) == 40, "41 batches, 40 logs (batches 40 and 41 share one log)")

print()
if FAIL:
    print(f"FAIL: {len(FAIL)} consistency check(s) failed")
    sys.exit(1)
print(f"PASS: method-stats — {len(cat)} catalog files, {len(deep)} deep, {total} notes, {nl} typed links, "
      f"{len(rows)} ledger rows, {len(p3)} Phase 3 verdicts, {len(p4)} Phase 4 verdicts")

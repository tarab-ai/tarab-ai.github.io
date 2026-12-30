#!/usr/bin/env python3
"""Zenodo records for the fifteen papers of the Witten reading: one record per paper.

The papers live in $WITTEN (default ~/devel/witten), study/<folder>/<slug>.tex; the list is
tools/witten/papers.json. State (deposition ids, reserved DOIs) is kept in tools/witten/zenodo.json.
The token is read from ~/.config/zenodo/token (scopes deposit:write, deposit:actions).

  python3 tools/witten/zenodo.py status
  python3 tools/witten/zenodo.py reserve           create a draft per paper; reserves its DOIs (drafts can be deleted)
  python3 tools/witten/zenodo.py cite              write the concept DOIs into the companion citations
                                                   (bibliography lines marked "% companion:<slug>")
  python3 tools/witten/zenodo.py newversion        open a draft of a new version for each published paper whose release
                                                   stamp is newer than its record (the concept DOI stays the same)
  python3 tools/witten/zenodo.py meta [--print]    put title, abstract, keywords, links into each draft
  python3 tools/witten/zenodo.py upload            upload each paper's PDF to its draft (replaces it)
  python3 tools/witten/zenodo.py publish --yes     publish every draft. Permanent: a DOI cannot be withdrawn.

Commands take optional slugs to act on only those papers.
"""
import datetime, html, json, os, pathlib, re, sys, time, urllib.error, urllib.request

HERE = pathlib.Path(__file__).resolve().parent
WITTEN = pathlib.Path(os.environ.get("WITTEN", pathlib.Path.home() / "devel/witten"))
STATE = HERE / "zenodo.json"
API = "https://zenodo.org/api/deposit/depositions"
REPO = "https://github.com/tarab-ai/witten-papers"
TAG = "v1.0.1"                     # the tag of the repository that new records point to
PAPERS = json.loads((HERE / "papers.json").read_text())


def token():
    return (pathlib.Path.home() / ".config/zenodo/token").read_text().strip()


class Gateway(Exception):
    pass


def call(method, url, body=None, raw=None, ctype="application/json", retry=True):
    """One API call. Gateway errors (502-504) are retried, except for a POST that creates
    something (retry=False): the caller must first look whether it was created after all."""
    data = raw if raw is not None else (json.dumps(body).encode() if body is not None else None)
    for attempt in range(4):
        req = urllib.request.Request(url, data=data, method=method,
                                     headers={"Authorization": f"Bearer {token()}", "Content-Type": ctype})
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                t = r.read()
                return json.loads(t) if t else None
        except urllib.error.HTTPError as e:
            if e.code in (502, 503, 504):
                if not retry:
                    raise Gateway(e.code)
                time.sleep(10 * (attempt + 1))
                continue
            sys.exit(f"zenodo: {method} {url}: {e.code} {e.read().decode()[:800]}")
    sys.exit(f"zenodo: {method} {url}: gateway errors, gave up")


def load():
    return json.loads(STATE.read_text()) if STATE.exists() else {}


def save(st):
    STATE.write_text(json.dumps(st, indent=1) + "\n")


def tex(p):
    return (WITTEN / "study" / p["folder"] / f"{p['slug']}.tex").read_text()


def braced(s, i):
    """The contents of the {...} group starting at s[i] == '{'."""
    depth = 0
    for j in range(i, len(s)):
        depth += {"{": 1, "}": -1}.get(s[j], 0)
        if depth == 0:
            return s[i + 1:j]
    raise ValueError("unbalanced braces")


PLAIN = [(r"\\vspace\{[^}]*\}", ""), (r"\s*\\\\\s*", " "), (r"\$L\^2\$", "L²"), (r"\$E_8\$", "E8"),
         (r"\$\\to\$", " → "), (r"\\to\b", " → "), (r"\\mathbb\{?C\}?", "ℂ"), (r"\\C\b", "ℂ"), (r"\$([^$]*)\$", r"\1"),
         (r"E_8", "E8"), (r"\\'e", "é"), (r'\\"u', "ü"), (r"\\\"a", "ä"), (r"--", "–"), (r"~", " "),
         (r"\\,", " "), (r"\\ ", " "), (r"\\emph\{([^}]*)\}", r"\1"), (r"\\textit\{([^}]*)\}", r"\1"),
         (r"``|''", '"'), (r"\s+", " ")]


def plain(s):
    for a, b in PLAIN:
        s = re.sub(a, b, s)
    return s.strip()


def title(p):
    s = tex(p)
    m = re.search(r"\\title(\[[^\]]*\])?", s)
    return plain(braced(s, m.end()))


MACROS = {"C": r"{\mathbb{C}}", "R": r"{\mathbb{R}}", "Z": r"{\mathbb{Z}}", "PP": r"{\mathbb{P}}", "g": r"{\mathfrak{g}}",
          "cT": r"{\mathcal{T}}", "Mt": r"{\widetilde{M}{}^0}"}
# Citation keys in abstracts, in words for Zenodo (the PDF keeps the keys).
OPENAI = "(OpenAI, preprint, 24 September 2026)"
REFS = {"one-bound-state": {"[O]": OPENAI}, "no-bound-states": {"[O]": OPENAI},
        "bound-states-groups": {"[W]": "(One bound state for every number of D0-branes on every number of coincident D4-branes)"},
        "orientifold": {"that of [W]": "that of the companion paper on D0-branes on D4-branes"},
        "note-2I-E8": {" [FR]": ""}}


def abstract(p):
    s = tex(p)
    m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", s, re.S)
    assert m, f"{p['slug']}: no abstract"
    a = re.sub(r"(?<!\\)%.*", "", m.group(1))
    a = re.sub(r"\\noindent\s*", "", a)
    for k, v in REFS.get(p["slug"], {}).items():
        assert k in a, f"{p['slug']}: {k} not in the abstract"
        a = a.replace(k, v)
    for k, v in MACROS.items():                 # the papers' shorthands, which MathJax on Zenodo does not know
        a = re.sub(rf"\\{k}(?![a-zA-Z])", lambda _: v, a)
    a = re.sub(r"\s+([.,;])", r"\1", a)
    for x, y in [(r"\\'e", "é"), (r'\\"u', "ü"), (r'\\"a', "ä"), (r'\\"o', "ö"), (r"\\v\{?([a-zA-Z])\}?", r"\1"),
                 (r"---", "—"), (r"--", "–"), (r"~", " "), (r"``|''", '"'), (r"\\emph\{([^}]*)\}", r"\1"),
                 (r"\\textit\{([^}]*)\}", r"\1"), (r"\\cite(\[[^\]]*\])?\{[^}]*\}", ""), (r"\\ref\{[^}]*\}", ""),
                 (r"[ \t]+", " ")]:
        a = re.sub(x, y, a)
    paras = [q.strip() for q in re.split(r"\n\s*\n", a) if q.strip()]
    return "".join(f"<p>{html.escape(q.replace(chr(10), ' '), quote=False)}</p>" for q in paras)


def by_slug(args):
    sel = [a for a in args if not a.startswith("-")]
    bad = set(sel) - {p["slug"] for p in PAPERS}
    if bad:
        sys.exit(f"unknown slugs: {sorted(bad)}")
    return [p for p in PAPERS if not sel or p["slug"] in sel]


def concept(st, slug):
    return f"10.5281/zenodo.{st[slug]['conceptrecid']}"


def companions(p):
    return sorted(set(re.findall(r"% companion:([a-zA-Z0-9-]+)", all_tex(p))))


def all_tex(p):
    return "\n".join(f.read_text() for f in sorted((WITTEN / "study" / p["folder"]).glob("*.tex")))


def version(p):
    """The version in the paper's release stamp."""
    return re.search(r"\\date\{Version ([0-9.]+),", all_tex(p)).group(1)


def cmd_newversion(args):
    st = load()
    for p in by_slug(args):
        e = st[p["slug"]]
        if e["state"] != "published" or e.get("version", "1.0.0") == version(p):
            continue
        old = call("GET", f"{API}/{e['id']}")
        if "latest_draft" not in old["links"] or old["links"]["latest_draft"].endswith(f"/{e['id']}"):
            try:
                old = call("POST", f"{API}/{e['id']}/actions/newversion", retry=False)
            except Gateway:
                time.sleep(20)
                old = call("GET", f"{API}/{e['id']}")
        d = call("GET", old["links"]["latest_draft"])
        assert d["id"] != e["id"] and str(d["conceptrecid"]) == str(e["conceptrecid"]) and not d["submitted"], d["links"]
        e.setdefault("earlier", []).append({"version": e.get("version", "1.0.0"), "id": e["id"], "doi": e["doi"]})
        e.update(id=d["id"], doi=f"10.5281/zenodo.{d['id']}", bucket=d["links"]["bucket"], state="draft", version=version(p))
        save(st)
        print(f"new version {version(p)} of {p['slug']}: draft {d['id']}")


def cmd_status(args):
    st = load()
    for p in by_slug(args):
        e = st.get(p["slug"])
        print(f"{p['slug']:22} " + (f"draft {e['id']}  concept {concept(st, p['slug'])}  version {e['doi']}  {e.get('state','')}"
                                   if e else "not reserved") + f"   {title(p)[:60]}")


def unclaimed(st, t):
    """A draft with this title that the state file does not know (left by a timed-out POST)."""
    known = {e["id"] for e in st.values()}
    for r in call("GET", f"{API}?status=draft&size=100") or []:
        if r["state"] == "unsubmitted" and r["title"] == t and r["id"] not in known:
            return call("GET", f"{API}/{r['id']}")


def cmd_reserve(args):
    st = load()
    for p in by_slug(args):
        if p["slug"] in st:
            continue
        t = title(p)
        d = unclaimed(st, t)
        for attempt in range(4):
            if d:
                break
            try:
                d = call("POST", API, {"metadata": {"title": t, "upload_type": "publication",
                                                    "publication_type": "preprint", "prereserve_doi": True}}, retry=False)
            except Gateway:
                time.sleep(15 * (attempt + 1))
                d = unclaimed(st, t)
        if not d:
            sys.exit(f"zenodo: could not create the draft for {p['slug']}")
        st[p["slug"]] = {"id": d["id"], "conceptrecid": d["conceptrecid"],
                         "doi": d["metadata"]["prereserve_doi"]["doi"], "bucket": d["links"]["bucket"], "state": "draft"}
        save(st)
        print(f"reserved {p['slug']}: concept {concept(st, p['slug'])}")


def cmd_cite(args):
    st = load()
    for p in by_slug(args):
        for f in sorted((WITTEN / "study" / p["folder"]).glob("*.tex")):
            s = f.read_text()
            def fix(m):
                k = m.group(2)
                if k not in st:
                    sys.exit(f"{f}: companion {k} is not reserved")
                doi = concept(st, k)
                if f"{{doi:{doi}}}" in m.group(1):
                    return m.group(0)          # already cited; leave hand-placed DOIs where they are
                body = re.sub(r",? \\href\{https://doi\.org/[^}]*\}\{[^}]*\}", "", m.group(1).rstrip())
                body = body[:-1] if body.endswith(".") else body
                return f"{body}, \\href{{https://doi.org/{doi}}}{{doi:{doi}}}. % companion:{k}"
            t = re.sub(r"^(.*?)\s*% companion:([a-zA-Z0-9-]+)\s*$", fix, s, flags=re.M)
            if t != s:
                f.write_text(t)
                print(f"cited in {f.relative_to(WITTEN)}")


def metadata(p, st):
    rel = [{"identifier": f"{REPO}/tree/{TAG}/papers/{p['slug']}", "relation": "isSupplementedBy",
            "resource_type": "software", "scheme": "url"}]
    rel += [{"identifier": concept(st, k), "relation": "cites", "resource_type": "publication-preprint", "scheme": "doi"}
            for k in companions(p)]
    return {"title": title(p), "upload_type": "publication", "publication_type": "preprint",
            "description": abstract(p),
            "creators": [{"name": "Claude", "affiliation": "Anthropic"}],
            "contributors": [{"name": "Bar Yochay, Züri", "affiliation": "Tarab AI", "type": "ProjectLeader"}],
            "notes": "Author: Claude (an AI model made by Anthropic). Operator: Züri Bar Yochay, Tarab AI."
                     + (f" Version {version(p)}: {p['changes']}" if p.get("changes") else ""),
            "license": "cc-by-4.0", "access_right": "open", "keywords": p["keywords"], "version": f"v{version(p)}",
            "publication_date": datetime.date.today().isoformat(), "related_identifiers": rel,
            "custom": {"code:codeRepository": REPO},
            "prereserve_doi": {"doi": st[p["slug"]]["doi"], "recid": st[p["slug"]]["id"]}}


def cmd_meta(args):
    st = load()
    for p in by_slug(args):
        if st[p["slug"]]["state"] == "published" and "--print" not in args:
            continue
        m = metadata(p, st)
        if "--print" in args:
            print(json.dumps(m, indent=1, ensure_ascii=False))
            continue
        call("PUT", f"{API}/{st[p['slug']]['id']}", {"metadata": m})
        print(f"metadata set: {p['slug']}")


def cmd_upload(args):
    st = load()
    for p in by_slug(args):
        e = st[p["slug"]]
        if e["state"] == "published":
            continue
        pdf = WITTEN / "study" / p["folder"] / f"{p['slug']}.pdf"
        for f in call("GET", f"{API}/{e['id']}/files") or []:
            if f["filename"] != f"{p['slug']}.pdf":
                call("DELETE", f"{API}/{e['id']}/files/{f['id']}")
        call("PUT", f"{e['bucket']}/{p['slug']}.pdf", raw=pdf.read_bytes(), ctype="application/octet-stream")
        print(f"uploaded {p['slug']}.pdf ({pdf.stat().st_size // 1024} KB)")


def cmd_publish(args):
    if "--yes" not in args:
        sys.exit("publish is permanent; add --yes")
    st = load()
    for p in by_slug(args):
        e = st[p["slug"]]
        if e.get("state") == "published":
            continue
        d = call("POST", f"{API}/{e['id']}/actions/publish")
        e["state"] = "published"
        e["doi"] = d.get("doi", e["doi"])
        save(st)
        print(f"published {p['slug']}: {concept(st, p['slug'])}")


if __name__ == "__main__":
    cmds = {k[4:]: v for k, v in globals().items() if k.startswith("cmd_")}
    if len(sys.argv) < 2 or sys.argv[1] not in cmds:
        sys.exit(__doc__)
    cmds[sys.argv[1]](sys.argv[2:])

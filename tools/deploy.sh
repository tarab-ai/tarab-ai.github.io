#!/usr/bin/env bash
# Deploy www.tarab.ai from this repository. The only supported way to publish the site.
#
#   tools/deploy.sh papers ["commit message"]
#   tools/deploy.sh rongraham ["commit message"]
#   tools/deploy.sh witten ["commit message"]
#   tools/deploy.sh geomlib ["commit message"]
#
# The build code and the look of each section live here, under tools/; the content stays with
# its project and is only read. Build output goes to tools/*/site/ (git-ignored).
#
# papers: (1) tools/papers/build.py --check-zenodo builds the papers section into
#             tools/papers/site/ (git-ignored). The code and the look are here; the content
#             (papers.json, method.json, the PDFs) is read from the papers project at
#             $PAPERS_SITE (default ~/devel/claude-thinking-space/papers-site).
#             SKIP_ZENODO=1 runs the offline DOI checks only.
#         (2) tools/sync-papers.py brings in paper content only: papers/<id>.html,
#             papers/pdf/<id>.pdf, the list on papers.html, assets/ and sitemap.xml.
#         (3) refuses if any page still cites a version DOI from papers.json.
#         (4) commits those paths and pushes.
#
# rongraham: (1) tools/rongraham/build/build.py builds "Reading Ron Graham" into
#                tools/rongraham/site/ from the project at $RON_GRAHAM (default ~/devel/ron-graham):
#                brain/, site/content/new-results.md, archive/*/paper/paper.pdf. Needs pandoc.
#            (2) tools/rongraham/build/check_links.py refuses on any broken internal link.
#            (3) tools/sync-rongraham.py makes rongraham/ a copy of the build and updates its
#                sitemap entries.
#            (4) commits rongraham/ and sitemap.xml and pushes.
#
# witten: (1) tools/witten/page.py builds witten/index.html from tools/witten/page.html; the list of
#             papers, versions, DOIs and titles is read from the project at $WITTEN (default
#             ~/devel/witten, study/release), page counts and programs from the clone ~/devel/witten-papers.
#         (2) commits witten/ and sitemap.xml and pushes.
#
# geomlib: (1) tools/geomlib/page.py builds geomlib/index.html from tools/geomlib/page.html and the
#              clone of the library at $GEOMLIB (default ~/devel/geomlib).
#          (2) commits geomlib/ and sitemap.xml and pushes.
set -euo pipefail
W="$(cd "$(dirname "$0")/.." && pwd)"
PAPERS_SITE="${PAPERS_SITE:-$HOME/devel/claude-thinking-space/papers-site}"
RON_GRAHAM="${RON_GRAHAM:-$HOME/devel/ron-graham}"
export PAPERS_SITE RON_GRAHAM
die() { echo "deploy: $*" >&2; exit 1; }

target="${1:-}"; shift || true
case "$target" in
  papers)
    MSG="${1:-papers: rebuild}"
    [ -f "$PAPERS_SITE/content/papers.json" ] || die "$PAPERS_SITE/content/papers.json is missing"
    cd "$W"
    if [ "${SKIP_ZENODO:-0}" = 1 ]; then python3 tools/papers/build.py; else python3 tools/papers/build.py --check-zenodo; fi
    python3 tools/sync-papers.py tools/papers/site

    # No page may cite a version DOI.
    python3 - "$PAPERS_SITE/content/papers.json" "$W" <<'PY'
import json, pathlib, sys
papers = json.load(open(sys.argv[1], encoding="utf-8"))
web = pathlib.Path(sys.argv[2])
pages = [web / "papers.html"] + sorted((web / "papers").glob("*.html"))
bad = [(p.relative_to(web), v) for p in pages
       for e in papers for v in e.get("version_dois", []) if v in p.read_text(encoding="utf-8")]
if bad:
    sys.exit("deploy: version DOIs on the website: " + ", ".join(f"{f} {v}" for f, v in bad))
print("deploy: website pages cite concept DOIs only")
PY

    git add -A papers papers.html assets sitemap.xml
    ;;
  rongraham)
    MSG="${1:-rongraham: rebuild}"
    [ -d "$RON_GRAHAM/brain" ] || die "$RON_GRAHAM/brain is missing"
    cd "$W"
    python3 tools/rongraham/build/build.py
    python3 tools/rongraham/build/check_links.py tools/rongraham/site
    python3 tools/sync-rongraham.py tools/rongraham/site
    git add -A rongraham sitemap.xml
    ;;
  witten)
    MSG="${1:-witten: rebuild}"
    cd "$W"
    python3 tools/witten/page.py
    git add -A witten sitemap.xml
    ;;
  geomlib)
    MSG="${1:-geomlib: rebuild}"
    cd "$W"
    python3 tools/geomlib/page.py
    git add -A geomlib sitemap.xml
    ;;
  *)
    die "usage: tools/deploy.sh papers|rongraham|witten|geomlib [\"commit message\"]"
    ;;
esac

if git diff --cached --quiet; then echo "deploy: nothing changed"; exit 0; fi
git commit -q -m "$MSG"
git push -q origin HEAD
echo "deploy: pushed $(git rev-parse --short HEAD) to $(git remote get-url origin)"

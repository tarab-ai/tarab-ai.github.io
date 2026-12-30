#!/bin/bash
# Builds the library geomlib and the Lean projects of the papers, and checks the axioms of every declaration:
# only propext, Classical.choice and Quot.sound may occur.
#
#   lean/check.sh                 all but the two below; about 20 minutes on an Apple M1 Max once Mathlib is there
#   lean/check.sh counts-e8       the counts 16 and 139 (LeanCountsE8, with E8Hom): 40 minutes, up to 16 GB of memory
#   lean/check.sh thimbles        the project of the thimbles paper
#
# Needs elan (https://github.com/leanprover/elan). Mathlib is fetched compiled, once, and shared by the projects.
set -u
cd "$(dirname "$0")" || exit 1; D="$PWD"
if [ ! -e geomlib/.lake/packages/mathlib ]; then (cd geomlib && lake exe cache get) || exit 1; fi
P="$(cd geomlib/.lake/packages && pwd -P)"
case "${1:-main}" in
  main) L="geomlib:Geomlib core:LeanCore bridge:LeanBridge walls:LeanWalls counts:LeanCounts d0d4:LeanD0D4" ;;
  counts-e8) L="counts:LeanCountsE8" ;;
  thimbles) L="thimbles:Thimbles thimbles:ThimblesModel thimbles:ThimblesProj thimbles:ThimblesRot thimbles:ThimblesProd thimbles:ThimblesSerre" ;;
  *) sed -n '2,10p' "$0"; exit 2 ;;
esac
fail=0
for x in $L; do
  dir="${x%%:*}"; lib="${x##*:}"; cd "$D/$dir" || exit 1
  mkdir -p .lake; [ -e .lake/packages ] || ln -s "$P" .lake/packages
  lake build "$lib" > ".lake/$lib.build.txt" 2>&1 || { echo "$lib: BUILD FAILED"; tail -20 ".lake/$lib.build.txt"; fail=1; continue; }
  cat > ".lake/$lib.ax.lean" <<LEAN
import $lib
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut n := 0
  let mut thms := 0
  let mut bad : Array Name := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless (\`$lib).isPrefixOf m do continue
    for info in d.constants do
      n := n + 1
      if info matches ConstantInfo.thmInfo _ then thms := thms + 1
      for a in ← liftCoreM (collectAxioms info.name) do
        unless #[\`\`propext, \`\`Classical.choice, \`\`Quot.sound].contains a do bad := bad.push info.name
  if n == 0 then throwError "nothing found"
  if bad.isEmpty then logInfo m!"$lib: {n} declarations, {thms} theorems, standard axioms only"
  else logError m!"$lib: OTHER AXIOMS in {bad}"
LEAN
  lake env lean ".lake/$lib.ax.lean" > ".lake/$lib.ax.txt" 2>&1 || fail=1
  sed 's/^.*\(info\|error\): //' ".lake/$lib.ax.txt"
done
[ $fail -eq 0 ] && echo "ALL PASSED" || echo "FAILED"
exit $fail

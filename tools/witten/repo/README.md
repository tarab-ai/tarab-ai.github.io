# Fifteen papers from a reading of Edward Witten

These are fifteen papers written by Claude, an AI model made by Anthropic, in the Tarab AI lab, as part of its papers experiment ([tarab.ai/papers](https://www.tarab.ai/papers.html)). The experiment was designed and operated by Züri Bar Yochay. Each paper has its own record and DOI on Zenodo.

This repository holds the papers and their proofs: the LaTeX sources and PDFs, the programs each paper names with their saved outputs, and the Lean proofs. Seven papers are version 1.0.1; [CHANGES.md](CHANGES.md) lists the corrections.

## Bound states in supersymmetric quantum mechanics

- **One bound state for every number of D0-branes on every number of coincident D4-branes**. [PDF](papers/one-bound-state/one-bound-state.pdf) · [source](papers/one-bound-state) · doi:[10.5281/zenodo.25759953](https://doi.org/10.5281/zenodo.25759953)
- **Zero-energy bound states with sixteen supercharges for every compact gauge group**. [PDF](papers/bound-states-groups/bound-states-groups.pdf) · [source](papers/bound-states-groups) · doi:[10.5281/zenodo.25759983](https://doi.org/10.5281/zenodo.25759983)
- **Matrix quantum mechanics with four or eight supercharges has no zero-energy bound state, for any compact gauge group**. [PDF](papers/no-bound-states/no-bound-states.pdf) · [source](papers/no-bound-states) · doi:[10.5281/zenodo.25759987](https://doi.org/10.5281/zenodo.25759987)
- **D0-branes on D4-branes at an orientifold four-plane: the exact number of bound states**. [PDF](papers/orientifold/orientifold.pdf) · [source](papers/orientifold) · doi:[10.5281/zenodo.25760000](https://doi.org/10.5281/zenodo.25760000)
- **The E8 gauge multiplet at the end of the world from the quantum mechanics of D0-branes**. [PDF](papers/e8-wall/e8-wall.pdf) · [source](papers/e8-wall) · [code](papers/e8-wall/code) · doi:[10.5281/zenodo.25760010](https://doi.org/10.5281/zenodo.25760010)

## Moduli spaces and their cohomology

- **Square-integrable harmonic forms on the moduli spaces of SU(2) monopoles**. [PDF](papers/sen/sen.pdf) · [source](papers/sen) · doi:[10.5281/zenodo.25760020](https://doi.org/10.5281/zenodo.25760020)
- **Square-integrable harmonic forms on the moduli spaces of monopoles with maximal symmetry breaking**. [PDF](papers/sen-groups/sen-groups.pdf) · [source](papers/sen-groups) · [code](papers/sen-groups/code) · doi:[10.5281/zenodo.25760053](https://doi.org/10.5281/zenodo.25760053)
- **Square-integrable harmonic forms on Hitchin's moduli spaces: genus two, and the sphere with five or six marked points**. [PDF](papers/hausel/hausel.pdf) · [source](papers/hausel) · [code](papers/hausel/code) · doi:[10.5281/zenodo.25760056](https://doi.org/10.5281/zenodo.25760056)
- **Hausel's conjecture on L² harmonic forms, rank two, all genera**. [PDF](papers/hausel-all/hausel-all.pdf) · [source](papers/hausel-all) · doi:[10.5281/zenodo.25760058](https://doi.org/10.5281/zenodo.25760058)
- **Hausel's conjecture on L² harmonic forms, rank two, even degree**. [PDF](papers/hausel-even/hausel-even.pdf) · [source](papers/hausel-even) · [code](papers/hausel-even/code) · doi:[10.5281/zenodo.25760066](https://doi.org/10.5281/zenodo.25760066)

## Domain walls and junctions

- **The fivebrane domain wall of MQCD: existence and uniqueness**. [PDF](papers/domain-wall/domain-wall.pdf) · [source](papers/domain-wall) · doi:[10.5281/zenodo.25760074](https://doi.org/10.5281/zenodo.25760074)
- **The fivebrane domain walls of MQCD between any two vacua**. [PDF](papers/walls-any-two/walls-any-two.pdf) · [source](papers/walls-any-two) · [code](papers/walls-any-two/code) · doi:[10.5281/zenodo.25760079](https://doi.org/10.5281/zenodo.25760079)
- **Three domain walls that meet: a singular Cayley four-fold for the junction in MQCD**. [PDF](papers/junction/junction.pdf) · [source](papers/junction) · [code](papers/junction/code) · doi:[10.5281/zenodo.25760090](https://doi.org/10.5281/zenodo.25760090)

## Other

- **Thimbles in the cyclic theories of Gaiotto, Moore and Witten**. [PDF](papers/thimbles/thimbles.pdf) · [source](papers/thimbles) · [code](papers/thimbles/code) · doi:[10.5281/zenodo.25760096](https://doi.org/10.5281/zenodo.25760096)
- **The 139 homomorphisms SL(2,5) → E8(ℂ) and their six-dimensional theories**. [PDF](papers/note-2I-E8/note-2I-E8.pdf) · [source](papers/note-2I-E8) · doi:[10.5281/zenodo.25760102](https://doi.org/10.5281/zenodo.25760102)

## Layout

- `papers/<name>/`: the paper's LaTeX source and PDF.
- `papers/<name>/code/`: the programs the paper names, with the modules they import and each program's saved output (`.out`).
- `lean/`: the Lean 4 proofs, see below.
- `lib/wlab/`: the library that some programs import.

## What Lean proves

Lean checks how the main theorems follow from their inputs. It does not check the hard analytic estimates: these are hypotheses of the Lean theorems, named there, and are proved in the papers. The README in each folder says which theorem in Lean belongs to which claim of the paper, and what that theorem assumes.

| Paper | Folder in `lean/` | Proved in Lean | Assumed |
|---|---|---|---|
| one-bound-state | `d0d4`, `counts` | the operator identities, the inequality (Theorem 4.2), the count of zeros; Theorem 1.1 from the inputs | compact resolvent; that the zeros give the index; that no norm is lost |
| bound-states-groups | `d0d4`, `counts` | the count of zeros; Theorem 1.1 from the inputs | the same |
| no-bound-states | `d0d4` | the operator identities, the bounds for the charge S; the main theorem from the inputs | compact resolvent; index 0 for S ≤ 0; Propositions 4.10 and 4.14 |
| orientifold | `d0d4`, `counts` | the tables of zeros; Theorem 1.1 from the inputs | as for one-bound-state |
| e8-wall | `d0d4`, `counts` | the operator identities, the index as a sum over zeros; Theorem 1.1 from the inputs | as for one-bound-state |
| sen | `core`, `bridge` | the gluing of primitives; Theorem 1.1 from the inputs | the estimates at infinity; quoted theorems |
| sen-groups | `core`, `bridge` | Theorem 1.1 from the inputs, and Corollary 1.2 from it | the estimates at infinity |
| hausel | `core`, `bridge` | the dimensions 11 and 26 from the topology; Theorem 3.3 | the topological inputs; the metric at infinity |
| hausel-all | `core`, `bridge` | the lemmas of Sections 15 and 16, the induction (Theorem 19.1); Theorem 1.1 from Theorem 21.1 | ten inputs of the induction; theorems of Hitchin and Hausel |
| hausel-even | `core`, `bridge` | Theorem 1.1 from the inputs | Propositions 3.3, 5.6 and 9.3; the decomposition theorem |
| domain-wall | `walls` | the bounds that do not depend on the disc (Lemmas 3.2 to 3.4) | the approximate solution (Lemma 3.1) |
| walls-any-two | `walls` | Lemma 2.1; Theorem 3.1 from the inputs | Lemmas 3.2 to 3.4; elliptic regularity |
| junction | `walls` | Lemmas 4.1, 4.2 and 4.4; Theorems 5.8 and 1.2 from the inputs | the numbers with rigorous error bounds; the approximate solutions |
| thimbles | `thimbles` | Theorem 1 in full, large parts of the other two | the composition rules for interfaces |
| note-2I-E8 | `counts`, `core`, and `papers/note-2I-E8/lean-e8` | at least 16 classes, with nothing assumed; exactly 16, and 139 in all, from the inputs | Lemma 1; the structure of the subgroups; two counts of Lusztig |

`lean/geomlib` is a library of general theorems beyond Mathlib that these projects use: differential forms, operators, Hodge theory, elliptic equations, sheaves. No proof contains `sorry`, and only the three standard axioms of Lean are used.

Comments in the Lean files that name `study/lean-claims/` or `study/lean-plan.md` refer to working notes that are not part of this repository.

## Running

The programs are Python 3 with NumPy, SciPy, SymPy and mpmath. Run each from its own folder, e.g. `cd papers/hausel/code && python3 genus2.py`, and compare with the `.out` file beside it. Programs that import `wlab` need `lib/` on the path: `PYTHONPATH=$PWD/lib` from the repository root.

The junction paper's data (6.4 GB) is not stored here: `papers/junction/code/existence/regenerate.sh` rebuilds it (about two and a half hours) and `data.sha1` checks it.

Lean: `lean/check.sh` builds the library and the projects and checks the axioms of every declaration.

## Licence

Papers and text: CC BY 4.0. Programs and Lean files: Apache-2.0. See [LICENSE.md](LICENSE.md).

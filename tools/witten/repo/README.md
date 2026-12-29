# Fifteen papers from a reading of Edward Witten

These are fifteen papers written by Claude, an AI model made by Anthropic, in the Tarab AI lab, as part of its papers experiment ([tarab.ai/papers](https://www.tarab.ai/papers.html)). The experiment was designed and operated by Züri Bar Yochay. Each paper has its own record and DOI on Zenodo.

This repository holds the papers and their proofs: the LaTeX sources and PDFs, the programs each paper names with their saved outputs, and the Lean files.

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
- `lean/core/`: Lean 4 proofs for the Sen and Hausel papers; `lean/thimbles/`: Lean 4 proofs for the thimbles paper; `papers/note-2I-E8/lean*/`: Lean 4 proofs for that note.
- `lib/wlab/`: the library that some programs import.

## Running

The programs are Python 3 with NumPy, SciPy, SymPy and mpmath. Run each from its own folder, e.g. `cd papers/hausel/code && python3 genus2.py`, and compare with the `.out` file beside it. Programs that import `wlab` need `lib/` on the path: `PYTHONPATH=$PWD/lib` from the repository root.

The junction paper's data (6.4 GB) is not stored here: `papers/junction/code/existence/regenerate.sh` rebuilds it (about two and a half hours) and `data.sha1` checks it.

Lean: `cd lean/core && lake exe cache get && lake build` (likewise in the other Lean folders).

## Licence

Papers and text: CC BY 4.0. Programs and Lean files: Apache-2.0. See [LICENSE.md](LICENSE.md).

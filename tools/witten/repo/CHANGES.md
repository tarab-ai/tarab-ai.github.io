# Changes

## 1.0.1, 31 December 2026

While the claims of the papers were proved in Lean, thirteen places were found to correct. They are in seven papers, which are now version 1.0.1. **One changes a statement: junction, Theorem 1.2 (b).** The others supply a missing reason, a reference or a more exact wording; no other result changes. The other eight papers remain version 1.0.0.

| Paper | Place | Correction |
|---|---|---|
| junction | **Theorem 1.2 (b)** and its proof | Version 1.0.0 said that the tangent cone is C_HL × ℝ at every point of the singular circle. That is wrong as written: at the point with Im s = aσ it is ρ_σ(C_HL) × ℝ, with ρ_σ(z, v, w) = (z, e^{iσ}v, e^{−iσ}w). The cones are congruent by the circle action, and nothing else depends on the old wording. |
| junction | Theorem 5.8, regularity | The immersion F is claimed to be C¹ in the coordinates (t, x), and its image to be smooth; version 1.0.0 called F itself smooth. |
| junction | Theorem 5.8, uniqueness | The inequality that gives uniqueness in the ball of radius 5.5·10⁻⁹ is added. |
| junction | Proposition 5.5 | The reason why the bound of the cubic term also bounds its trilinear form (Banach) is added. |
| junction | Lemma 4.4 | The reason why the integrals are finite at the cores is added. |
| junction | Lemma 5.7 | The bound c_T ≤ 2.68 for t ≤ 6, which was used, is now printed. |
| one-bound-state | Proposition 3.1 (1) | On the strings, rotations in su(2)_L act through their projection to the fields of the model. |
| one-bound-state | proof of Lemma 5.3 | The case κ = 0 is treated. |
| orientifold | proof of Lemma 4.2 | A reference to a formula of the companion paper is corrected. |
| e8-wall | proof of Theorem 3.1 | The reason why −1 ∈ O(k) acts with the sign that the proof uses is added. |
| sen | definition of K_∞ | The form is defined also for \|Z\| ≤ 1.6 t₀. |
| walls-any-two | set-up of Section 3 | L^p denotes the subspace of the data that have the symmetries. |
| hausel-all | Theorem 20.1 (i) | The form G is weakly closed and in L²; it can be taken smooth. |

New in `lean/`: the library `geomlib` and the projects `bridge`, `walls`, `counts`, `d0d4`.

## 1.0.0, 29 December 2026

The fifteen papers, their programs, and the first Lean proofs.

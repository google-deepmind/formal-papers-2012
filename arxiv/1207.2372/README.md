# Planar Symmetric Concave Central Configurations in Four-body Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chunhua Deng and Shiqing Zhang, *Planar Symmetric Concave Central Configurations in Four-body Problem* (`arXiv:1207.2372v1`).

## Scope

All compiled definitions, intermediate reductions, curve-analysis results, lemmas, and main theorems (Lemma 1.1, Theorems 1.1 and 1.2, Section 2–4 algebraic reductions, and Lemmas 4.1–4.3) are formalized and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` carriers.

Four minor compiled-source discrepancies in Section 4 (an omitted third open region `E` in the converse of Lemma 4.2 where `m₄, m₃ > 0` but `m₁ = m₂ < 0`, a sign typo `(c_y - s)` in Eqs. `(4.2)`–`(4.3)`, the curve typo `t = s + √(1 + t²)` for `p₄ = 0`, and the coordinate typo `(√3 / 3, 3)` for the triple intersection `(√3 / 3, √3)`) are documented in [Formalization Notes](#formalization-notes) together with formal counterexamples and adjusted formulations. Lemma 4.3 and Theorems 1.1 and 1.2 hold in full without weakening.

## Shared Mathematical Foundations

General planar concave four-body geometry and the cited Long–Sun (2002) symmetry theorem (Lemma 1.1) are formalized in `PaperLib.Dynamics.NBodyGeometry.PlanarConcave` (extending `PaperLib.Dynamics.NBody.Basic`, `PaperLib.Dynamics.Hamiltonian.CentralConfiguration`, and `PaperLib.Dynamics.NBodyGeometry.{Dziobek,PlanarConvex}`).

## Module Map

- [`Papers/arxiv_1207_2372.lean`](Papers/arxiv_1207_2372/): Umbrella module re-exporting all submodules in `namespace Papers.arxiv_1207_2372`.
- [`SymmetricConfig.lean`](Papers/arxiv_1207_2372/SymmetricConfig.lean): Canonical planar symmetric concave configuration `symConfig s t` (`q₀ = (-1, 0)`, `q₁ = (1, 0)`, `q₂ = (0, t)`, `q₃ = (0, s)`), collision-freeness and concavity (`0 < s < t`), Section 2 coordinate reduction (`CoordSystem`, `ReducedSystem`, `m₁ = m₂`, `c_x = 0`, Eqs. `(1.5)` and `(2.1)`–`(2.3)`), and Section 4 auxiliary functions `p1`–`p5`, `cyFormula`, `mass1Formula`, `mass3Formula`, `mass4Formula`, direct positivity `p5_pos` and `sub_cyFormula_pos` (`t - c_y > 0`), and exact sign criteria.
- [`CenterOfMassEqVertex.lean`](Papers/arxiv_1207_2372/CenterOfMassEqVertex.lean): Section 3 algebraic elimination (Eqs. `(3.1)`–`(3.7)`) and **Theorem 1.1** (`theorem_1_1`, `theorem_1_1_with_lam`, `isCentralConfigWith_barycenter_three_forces`), plus positive and negative witnesses.
- [`Regions.lean`](Papers/arxiv_1207_2372/Regions.lean): Section 4 open regions `regionA`, `regionB`, `regionC`, `regionD`, and supplementary `regionE`, explicit boundary characterizations, inclusions (`C ⊆ A`, `D ⊆ B`, `E ⊆ B`), openness, boundedness of `A, C, D`, explicit nonemptiness witnesses, and mutual disjointness.
- [`CurveAnalysis.lean`](Papers/arxiv_1207_2372/CurveAnalysis.lean): Parameterizations `p2CurveT`, `p2CurveS`, and `p4CurveT` of the implicit curves `p₂ = 0` and `p₄ = 0`, strict monotonicity, implicit ODE verification, asymptotes (`s → √3` as `t → +∞` and `p2CurveT s → +∞` as `s → √3⁻`), unique triple intersection `(√3 / 3, √3)` (`triple_intersection_unique`), and **Lemmas 4.1–4.3** (`lemma_4_1`, `lemma_4_2_of_mem`, repaired `lemma_4_2_iff`, `lemma_4_3`).
- [`MainResults.lean`](Papers/arxiv_1207_2372/MainResults.lean): **Lemma 1.1** (`lemma_1_1`, `lemma_1_1_of_mem_convexHull`), Section 4 algebraic equivalence (`reducedSystem_of_massFormulas`, `eq_massFormulas_of_reducedSystem`), **Theorem 1.2** (`theorem_1_2_regions`, `theorem_1_2`, `theorem_1_2_mass_formulas`, `theorem_1_2_iff`), combined classification `symConfig_centralConfig_iff`, and formalization notes counterexamples.

## Theorem Correspondence (`arXiv:1207.2372v1`)

| Paper item (`concave.tex`) | Lean declaration(s) |
|:--- |:--- |
| Lemma 1.1 (`concave.tex:83–91`) | `Papers.arxiv_1207_2372.lemma_1_1`, `Papers.arxiv_1207_2372.lemma_1_1_of_mem_convexHull` (via `Dynamics.NBodyGeometry.longSun_concave_symmetry`) |
| Section 2 reduction (`concave.tex:145–190`) | `Papers.arxiv_1207_2372.mass_zero_eq_mass_one_of_isCentralConfigWith`, `Papers.arxiv_1207_2372.barycenter_symConfig_apply_zero_of_isCentralConfigWith`, `Papers.arxiv_1207_2372.isCentralConfigWith_symConfig_iff_reduced` |
| Theorem 1.1 & Section 3 (`concave.tex:111–117`, `194–248`) | `Papers.arxiv_1207_2372.theorem_1_1`, `Papers.arxiv_1207_2372.theorem_1_1_with_lam` |
| Lemma 4.1 (`concave.tex:326–371`) | `Papers.arxiv_1207_2372.lemma_4_1`, `Papers.arxiv_1207_2372.p2_eq_zero_iff_eq_p2CurveT`, `Papers.arxiv_1207_2372.strictMonoOn_p2CurveT`, `Papers.arxiv_1207_2372.tendsto_fst_nhds_sqrt_three_of_p2_eq_zero` |
| Lemma 4.2 (`concave.tex:379–418`) | `Papers.arxiv_1207_2372.lemma_4_2_of_mem`, `Papers.arxiv_1207_2372.lemma_4_2_iff` (repaired; see `## Formalization Notes`), `Papers.arxiv_1207_2372.triple_intersection_unique` |
| Lemma 4.3 (`concave.tex:420–432`) | `Papers.arxiv_1207_2372.lemma_4_3` |
| Theorem 1.2 & Section 4 (`concave.tex:119–138`, `249–324`) | `Papers.arxiv_1207_2372.theorem_1_2_regions`, `Papers.arxiv_1207_2372.theorem_1_2`, `Papers.arxiv_1207_2372.theorem_1_2_mass_formulas`, `Papers.arxiv_1207_2372.theorem_1_2_iff`, `Papers.arxiv_1207_2372.symConfig_centralConfig_iff` |

## Formalization Notes

The following minor discrepancies in the compiled source of Chunhua Deng and Shiqing Zhang, *Planar Symmetric Concave Central Configurations in Four-body Problem* (`arXiv:1207.2372v1`, `concave.tex`) were identified and resolved during formalization. Every counterexample and amended statement below is formally proved under standard Lean axioms in `Papers/arxiv_1207_2372/`. None of these items affects the validity of Lemma 4.3, Theorem 1.1, or Theorem 1.2.

### 1. Omitted third region `E` in Lemma 4.2 (`concave.tex:379–380`)

- **Compiled statement**: Lemma 4.2 states that the region in `{t > s > 0}` where `m₄ > 0` and `m₃ > 0` is `C ∪ D` (citing "figure 3", though the regions `C` and `D` are depicted in Figure 5, `m4m3.eps`).
- **Note**: In region `B` (`t > √3`, `p₂ < 0`), `m₃ > 0` is equivalent to `p₃(s) · p₄(s, t) < 0`. Beside region `D` (`p₃ < 0` and `p₄ > 0`), this inequality is also satisfied on the unbounded open region `E = {(s, t) | √3 < s ∧ s + √(1 + s²) < t}` (`p₃ > 0` and `p₄ < 0`), where `m₄ > 0` and `m₃ > 0` while `m₁ = m₂ < 0`.
- **Counterexample**: `Papers.arxiv_1207_2372.erratum_lemma_4_2_counterexample` proves that at `(s, t, λ) = (2, 5, 1)` (satisfying `0 < s < t` and `0 < λ`), both `mass4Formula 1 2 5 > 0` and `mass3Formula 1 2 5 > 0`, yet `(2, 5) ∉ regionC ∪ regionD` (it lies in `regionE`, where `mass1Formula 1 2 5 < 0`).
- **Repair & downstream impact**: `Papers.arxiv_1207_2372.lemma_4_2_iff` establishes the exact equivalence `0 < m₄ ∧ 0 < m₃ ↔ (s, t) ∈ regionC ∪ regionD ∪ regionE` (alongside the forward inclusion `Papers.arxiv_1207_2372.lemma_4_2_of_mem` on `C ∪ D`). Since `m₁ = m₂ < 0` throughout `regionE`, imposing `m₁ = m₂ > 0` eliminates `regionE`, so Lemma 4.3 (`Papers.arxiv_1207_2372.lemma_4_3`) and Theorem 1.2 (`Papers.arxiv_1207_2372.theorem_1_2`, `theorem_1_2_iff`) hold verbatim on `C ∪ D`.

### 2. Sign typo `(c_y - s)` in Eqs. `(4.2)` and `(4.3)` (`concave.tex:261, 265`)

- **Compiled statement**: Multiplying the fourth equation of `(2.3)` by `t / √(1 + t²)³` is written in Eq. `(4.2)` (`concave.tex:261`) with right-hand side `λ(c_y - s) · t / √(1 + t²)³`, and the same sign is carried into Eq. `(4.3)` (`concave.tex:265`).
- **Note**: Because the left-hand side of `(4.2)` multiplies the fourth equation of `(2.3)` by `-t / √(1 + t²)³`, the right-hand side is `λ(s - c_y) · t / √(1 + t²)³`. The subsequent solved formula Eq. `(4.4)` (`concave.tex:269–270`) already uses the correct sign.
- **Counterexample**: `Papers.arxiv_1207_2372.erratum_eq_4_2_sign` exhibits the concrete positive-mass central configuration at `(s, t) = (1, 2) ∈ regionD` with `λ = 1` (satisfying all standing hypotheses of Section 4, including `c ≠ q₄`), proving that the corrected identity with `(1 - c_y)` holds while both `(4.2)` and `(4.3)` with `(c_y - 1)` fail.
- **Formalization**: `Papers.arxiv_1207_2372.eq_massFormulas_of_reducedSystem` derives Eq. `(4.4)` using the corrected sign.

### 3. Curve equation typo for `p₄ = 0` in the proof of Lemma 4.2 (`concave.tex:413`)

- **Compiled statement**: In the proof of Lemma 4.2 (`concave.tex:413`), the curve `p₄ = 0` is written as `t = s + √(1 + t²)`.
- **Note**: From `p₄(s, t) = √(1 + s²)³ - (t - s)³`, the zero locus is `t = s + √(1 + s²)`.
- **Counterexample**: `Papers.arxiv_1207_2372.erratum_p4_curve_typo` proves at the interior point `(3 / 4, 2)` (`0 < 3 / 4 < 2`) that `p4 (3 / 4) 2 = 0` while `2 ≠ 3 / 4 + √(1 + 2²)`.
- **Formalization**: `Papers.arxiv_1207_2372.p4_eq_zero_iff_eq_p4CurveT` establishes `p4 s t = 0 ↔ t = s + √(1 + s²)`, with monotonicity proved in `Papers.arxiv_1207_2372.strictMono_p4CurveT`.

### 4. Triple intersection coordinate typo `(√3 / 3, 3)` in the proof of Lemma 4.2 (`concave.tex:416`)

- **Compiled statement**: In the proof of Lemma 4.2 (`concave.tex:416`), the unique intersection of `p₁ = 0`, `p₂ = 0`, and `p₄ = 0` in `{t > s > 0}` is printed as `(√3 / 3, 3)`.
- **Note**: The line `p₁(t) = 0` is `t = √3`, so the unique triple intersection is `(√3 / 3, √3)` (as depicted in Figure 5, `m4m3.eps`, and as matches Theorem 1.1).
- **Counterexample**: `Papers.arxiv_1207_2372.erratum_triple_intersection_not_three` proves `p1 3 ≠ 0` and `p4 (√3 / 3) 3 ≠ 0`.
- **Formalization**: `Papers.arxiv_1207_2372.triple_intersection_unique` proves that on `0 < s < t`, `p1 t = 0 ∧ p2 s t = 0 ∧ p4 s t = 0 ↔ s = √3 / 3 ∧ t = √3`.

## Source & Attribution

- **Title**: *Planar Symmetric Concave Central Configurations in Four-body Problem*
- **Author(s)**: Chunhua Deng, Shiqing Zhang
- **Copyright**: Copyright © 2012 Chunhua Deng, Shiqing Zhang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1207.2372 (`arXiv:1207.2372v1`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

# An Invariant of Algebraic Curves from the Pascal Theorem (`arXiv:1201.1344v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`; zero `sorry`, zero custom axioms, zero megatheorems) of Zhongxuan Luo,
*"An Invariant of Algebraic Curves from the Pascal Theorem"* (`arXiv:1201.1344v1`, submitted
2012-01-06).

Every definition, proposition, theorem, corollary, remark, and worked example in
`Invariant_Luo_Final.tex` is formalized inside
`namespace Papers.arxiv_1201_1344` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Projectivization K (Fin 3 → K)`, `MvPolynomial (Fin 3) K`, `EuclideanSpace ℝ (Fin 2)`,
`Affine.Triangle`, `SimplexSpline`, `ContDiffOn`, `Matrix.rank`, `Module.finrank`). Two locally
repairable discrepancies in the source text are formally refuted over `ℝ` and proved in their
repaired forms (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *An Invariant of Algebraic Curves from the Pascal Theorem*
- **Author(s)**: Zhongxuan Luo
- **Copyright**: Copyright © 2012 Zhongxuan Luo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.1344 (`arXiv:1201.1344v1`); arXiv math.AG (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Modules under `Papers/arxiv_1201_1344/`:

| Module | Contents |
|---|---|
| `ProjectiveFoundations.lean` | Homogeneous coordinates, `affineToProj`, `dualLine`, `joinLine`, `meetPoint`, `IsConcurrent`, Definition 2.1 (`PlanarFigure.dual`), `curveZeroLocus`, `IsLineComponent`, `restrictToLine`. |
| `CharacteristicInvariant.lean` | `IsLineIntersections`, Definition 3.4 (`coordRatio`, `characteristicRatio`), Remark 3.5 (`projectiveCrossRatio`), `triangleCharacteristicProduct`, Proposition 3.1 (Menelaus invariant `-1`). |
| `ConicAndCurveInvariants.lean` | Definition 3.9 (`characteristicNumber`), reducible-curve multiplicativity (`characteristicNumber_mul`) + typo counterexample, Theorems 3.2, 4.1, and 4.4 (`(-1)^n`), Propositions 3.3 and 4.2. |
| `CharacteristicMapping.lean` | Definition 3.6 (`characteristicMap`), involutivity, affine midpoint symmetry, and Corollaries 3.7–3.8. |
| `PascalTheorem.lean` | Definition 3.10 (`pascalHexagonMeets`, `pascalMap`), classical Pascal theorem and Theorem 3.11 (+ alternative-vertex remark), Theorem 4.3 (cubic Pascal-type theorem), and repaired Theorem 4.5 for all $n \ge 3$. |
| `PascalExamples.lean` | Verification of Luo's worked real cubic example (`luoExample_cubic_pascal`) and real counterexample to the literal unguarded statement of Theorem 4.5 (`pascal_type_theorem_literal_counterexample`). |
| `CubicTangents.lean` | Formal gradients (`gradPoly`), projective transformations (`projAction`), `IsNonsingularPoint`, `tangentLine`, `IsTangentResidual`, `IsCubicFlex`, `AreCurvesTangentAt`. |
| `CubicTangentTheorems.lean` | Theorems 4.6, 4.7, and 4.8 (both Luo's characteristic-number proofs and unconditional algebraic proofs). |
| `CubicTangentWitnesses.lean` | Concrete smooth real cubic witnesses for `IsCubicFlex`, `IsTangentResidual`, `AreCurvesTangentAt`, and Theorems 4.6–4.8. |
| `BivariateSplines.lean` | Definition 5.1 (`polygonalSplineSpace`, `bivariateSplineSpace`), Theorem 5.2 (Wang's smoothing-cofactor characterization and dimension formula), `msConformalitySpace`, `msGlobalSyzygySpace`, and their isomorphism and `finrank` dichotomy. |
| `MorganScottTriangulation.lean` | Planar `MorganScottConfig` ($\Delta_{MS}$), conformality and domain coverage, 4-cell partition and Remark 5.6 ($S_1^0(\Delta)$ singularity criterion). |
| `GeneralizedMorganScott.lean` | `GeneralizedMorganScottConfig` ($\Delta_{MS}^\mu$ with $3\mu + 4$ triangles for all $\mu \ge 1$), conformality, and domain coverage. |
| `GeneralizedMorganScottSingularity.lean` | Cofactor isomorphisms and algebraic singularity dichotomies for $S_2^1(\Delta_{MS})$ (Theorem 5.5) and $S_{\mu+1}^\mu(\Delta_{MS}^\mu)$ (Theorem 5.7), with concrete rational-coordinate singular and non-singular witnesses. |
| `MorganScottDuality.lean` | Affine-to-projective line duality, Theorem 5.3 (Shi's concurrency criterion), Theorem 5.4 (Du–Shi–Wang conic criterion), Pascal duality equivalence, and the spline-duality proof of Theorem 3.2. |
| `MorganScottCubicDuality.lean` | Veronese cubic matrix $\mathbb{M}$ (Eq. 5.10), Theorem 5.8 ($\bar{\mathbb{P}}_3$ criterion), Remark 5.9 (general cubic criterion), Appendix 5.2 spline-duality proof of Theorem 4.1, and $\Delta_{MS}^2$ witnesses. |

## Paper-to-Lean Correspondence

| Paper Item (`Invariant_Luo_Final.tex`) | Primary Lean Declarations (`Papers.arxiv_1201_1344`) |
|---|---|
| Definition 2.1 (Duality of planar figure) (lines 229–234) | `PlanarFigure`, `PlanarFigure.dual`, `PlanarFigure.incident_dual_iff` |
| Proposition 3.1 (lines 277–304) | `line_coordRatio_mul_eq_neg_one`, `isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one` |
| Theorem 3.2 (lines 333–353) | `conic_characteristicNumber_eq_one`, `conic_characteristicRatio_mul_eq_one`, `MorganScottConfig.conic_characteristicNumber_eq_one_via_S21` |
| Proposition 3.3 (lines 361–364) | `exists_conic_through_six_iff_triangleCharacteristicProduct_eq_one`, `exists_conic_through_six_iff_characteristicRatio_mul_eq_one` |
| Proof of Pascal theorem (lines 368–391) | `pascal_theorem_iff` |
| Definition 3.4 (Characteristic ratio) (lines 397–407) | `coordRatio`, `characteristicRatio`, `characteristicRatio_of_isLineIntersections` |
| Remark 3.5 (lines 408–413) | `projectiveCrossRatio`, `projectiveCrossRatio_mk` |
| Definition 3.6 (Characteristic mapping) (lines 414–426) | `characteristicMap`, `characteristicMap_characteristicMap`, `characteristicMap_affineToProj` |
| Corollary 3.7 (lines 431–435) | `isCollinear_iff_isCollinear_characteristicMap` |
| Corollary 3.8 (lines 437–442) | `exists_conic_iff_exists_conic_characteristicMap`, `exists_conic_iff_exists_conic_characteristicMap_of_noThreeCollinear` |
| Definition 3.9 (Characteristic number) (lines 450–472) | `characteristicNumber`, `characteristicNumber_mul`, `characteristicNumber_mul_typo_counterexample` |
| Definition 3.10 (Pascal mapping) (lines 474–496) | `pascalHexagonMeets`, `pascalMap`, `altPascalMap` |
| Theorem 3.11 (Pascal theorem) (lines 514–518) | `pascalMap_collinear_iff`, `pascal_theorem_via_pascalMap`, `altPascalMap_collinear_iff` |
| Theorem 4.1 (lines 529–535) | `cubic_characteristicNumber_eq_neg_one`, `GeneralizedMorganScottConfig.cubic_characteristicNumber_eq_neg_one_via_S32` |
| Proposition 4.2 (lines 566–574) | `exists_cubic_differs_from_triangle_iff`, `exists_cubic_differs_from_triangle_iff_characteristicRatio_mul` |
| Theorem 4.3 (lines 577–616) | `cubic_pascal_theorem`, `cubic_pascal_theorem_ordered` |
| Worked cubic Pascal example (lines 630–656) | `luoExampleCubic`, `luoExampleConic`, `luoExample_cubic_pascal` |
| Theorem 4.4 (lines 661–664) | `characteristicNumber_eq_neg_one_pow`, `characteristicRatio_mul_eq_neg_one_pow` |
| Theorem 4.5 (Pascal type Theorem) (lines 668–680) | `pascal_type_theorem_repaired`, `pascal_type_theorem_isLineIntersections`, `pascal_type_theorem_literal_counterexample` |
| Theorem 4.6 (lines 685–705) | `cubic_tangent_residuals_collinear_via_characteristicNumber`, `cubic_tangent_residuals_collinear`, `real_cubic_tangent_residuals_witness` |
| Theorem 4.7 (lines 706–718) | `existsUnique_third_flex_on_line_joining_two_flexes`, `third_intersection_isCubicFlex_of_two_flexes`, `real_three_flexes_collinear`, `real_cubic_three_flexes_witness` |
| Theorem 4.8 (lines 722–726) | `cubic_tangent_residuals_collinear_of_tangent_conic_via_characteristicNumber`, `cubic_tangent_residuals_collinear_of_tangent_conic`, `real_cubic_tangent_conic_witness` |
| Definition 5.1 (lines 741–750) | `polygonalSplineSpace`, `bivariateSplineSpace` |
| Theorem 5.2 (lines 754–784) | `existsUnique_edge_cofactor_of_shared_edge`, `sum_edge_cofactors_cycle_eq_zero`, `mem_polygonalSplineSpace_of_edge_cofactors`, `finrank_bivariateSplineSpace_eq_choose_add` |
| Theorem 5.3 (lines 846–850) | `MorganScottConfig.finrank_S21_eq_seven_iff_isConcurrent`, `MorganScottConfig.finrank_S21_eq_six_iff_not_isConcurrent` |
| Theorem 5.4 (lines 851–859) | `MorganScottConfig.finrank_S21_eq_seven_iff_exists_conic`, `MorganScottConfig.exists_conic_dualRayPoints_iff_isConcurrent_via_pascal` |
| Theorem 5.5 (lines 884–891) | `MorganScottConfig.finrank_S21_eq_seven_iff`, `MorganScottConfig.finrank_S21_eq_six_iff` |
| Remark 5.6 (lines 900–909) | `MorganScottConfig.finrank_fourCells_S10_eq_four_iff`, `MorganScottConfig.finrank_fourCells_S10_eq_three_iff` |
| Theorem 5.7 (lines 926–936) | `GeneralizedMorganScottConfig.finrank_S_eq_choose_add_one_iff`, `GeneralizedMorganScottConfig.finrank_S_eq_choose_iff` |
| Theorem 5.8 (lines 963–1132) | `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_rank_veronese_eq_eight`, `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_exists_pBar3_cubic` |
| Remark 5.9 (lines 1133–1140) | `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_exists_cubic` |
| Appendix 5.2 Proof of Theorem 4.1 (lines 1142–1182) | `cubic_characteristicNumber_eq_neg_one_via_splineDuality` |

## Formalization Notes

All references below cite the staged LaTeX source
`Invariant_Luo_Final.tex` of Zhongxuan Luo,
*"An Invariant of Algebraic Curves from the Pascal Theorem"* (`arXiv:1201.1344v1`, submitted
2012-01-06). Both discrepancies below are minor and locally repairable; each literal
statement is refuted over `ℝ` under standard Lean axioms, and its sharp repair together with all
downstream theorems is formally proved.

### 1. Reducible-Curve Multiplicativity Formula (`Invariant_Luo_Final.tex`, lines 464–467)

- **Compiled statement**: Immediately after Definition 3.9, the paper writes that if $\Gamma_n$ is
  a reducible curve of degree $n = n_1 + n_2$ with components $\Gamma_{n_1}$ and $\Gamma_{n_2}$,
  then $\mathcal{K}_n(\Gamma_n) = \mathcal{K}_{n_1}(\Gamma_{n_1}) \cdot
  \mathcal{K}_{n_1}(\Gamma_{n_1})$.
- **Discrepancy**: The second factor repeats the subscript $n_1$ instead of $n_2$. Whenever $n_1$
  and $n_2$ have opposite parity, $\mathcal{K}_n(\Gamma_n) = (-1)^{n_1 + n_2} = -1$ whereas
  $\mathcal{K}_{n_1}(\Gamma_{n_1})^2 = ((-1)^{n_1})^2 = 1$.
- **Formal refutation**: `Papers.arxiv_1201_1344.characteristicNumber_mul_typo_counterexample`
  in `Papers/arxiv_1201_1344/ConicAndCurveInvariants.lean` constructs explicit real lines and a
  reducible cubic ($n_1 = 1$, $n_2 = 2$) with $\mathcal{K}_3(\Gamma_3) = -1 \neq 1 =
  \mathcal{K}_1(\Gamma_1) \cdot \mathcal{K}_1(\Gamma_1)$.
- **Formal repair**: `Papers.arxiv_1201_1344.characteristicNumber_mul` proves the intended
  multiplicativity identity $\mathcal{K}_{n_1 + n_2}(\Gamma_1 \cup \Gamma_2) =
  \mathcal{K}_{n_1}(\Gamma_1) \cdot \mathcal{K}_{n_2}(\Gamma_2)$ over any field `K`.

### 2. Missing Non-Component Hypothesis in Theorem 4.5 (`Invariant_Luo_Final.tex`, lines 668–680)

- **Compiled statement**: Theorem 4.5 states that for three non-concurrent lines $a, b, c$ and $n$
  points on each line ($3n$ points in total), those $3n$ points lie on an algebraic curve of degree
  $n$ if and only if the $3(n-1)$ points obtained by replacing six non-three-collinear points with
  their Pascal-mapping image lie on an algebraic curve of degree $n - 1$.
- **Discrepancy**: Unlike Definition 3.9, Proposition 4.2, and Theorem 4.3, the literal statement of
  Theorem 4.5 omits the hypothesis that none of the three lines $a, b, c$ is a component of the
  degree-$n$ curve (equivalently, for $n = 3$, that the cubic differs from $a \cdot b \cdot c = 0$,
  and likewise that none of $a, b, c$ is a component of the degree-$(n-1)$ curve). Without this
  hypothesis, every $3n$-tuple of points on $a, b, c$ automatically lies on the degenerate degree-$n$
  curve $a \cdot b \cdot c \cdot G = 0$ (for any degree-$(n-3)$ factor $G$), regardless of whether
  the $3(n-1)$ reduced points lie on a degree-$(n-1)$ curve.
- **Formal refutation**: `Papers.arxiv_1201_1344.pascal_type_theorem_literal_counterexample` in
  `Papers/arxiv_1201_1344/PascalExamples.lean` exhibits nine explicit real points (three per side of
  a non-concurrent triangle, off the vertices, with six in general position) lying on the cubic
  $a \cdot b \cdot c = 0$ whose six reduced points do not lie on any nonzero homogeneous conic.
- **Formal repair**: `Papers.arxiv_1201_1344.pascal_type_theorem_repaired` (together with
  `pascal_type_theorem_repaired_forward`, `pascal_type_theorem_isLineIntersections`, and
  `pascal_type_theorem_isLineIntersections_subset`) in `Papers/arxiv_1201_1344/PascalTheorem.lean`
  proves the equivalence for all $n \ge 3$ over any field `K` under the non-component condition
  (with multiplicity-counted intersections or pairwise distinct points off the vertices).

### Minor Typographical Notes (Non-Blocking)

For completeness, the following harmless typesetting slips in prose/proof lines do not affect the
stated theorems:
- Remark 3.5 (`Invariant_Luo_Final.tex`, line 411) prints the characteristic ratio of $p_1, p_2$ as
  $\frac{b_1 b_2}{a_2 b_2}$ rather than $\frac{b_1 b_2}{a_1 a_2}$ (Definition 3.4 at line 402 gives
  the intended formula).
- The worked example in Section 4 (`Invariant_Luo_Final.tex`, lines 652–654) computes the exact
  points $\chi_{(u,v)}(q_1), \chi_{(w,u)}(q_2), \chi_{(v,w)}(q_3)$ on line 652 and then prints
  permuted subscripts $\chi_{(u,w)}(q_1), \chi_{(v,u)}(q_2), \chi_{(w,v)}(q_3)$ on lines 653–654;
  `luoExample_cubic_pascal` verifies the exact points from line 652 on the conic at line 656.
- The proof of Theorem 4.6 (`Invariant_Luo_Final.tex`, lines 699 and 703) writes $\frac{c_i}{d_i}$
  where the coordinate ratio of $q_i = c_i v + d_i w$ is $\frac{d_i}{c_i}$.
- Theorem 5.8 (`Invariant_Luo_Final.tex`, line 957) prints $a = (a_1, a_3, a_3)$ instead of
  $a = (a_1, a_2, a_3)$.

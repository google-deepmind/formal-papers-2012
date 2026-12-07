# Metric Tensors for the Interpolation Error and its Gradient in $L^p$ Norm (`arXiv:1201.1632v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Xiaobo Yin and Hehu Xie, *Metric tensors for the interpolation
error and its gradient in $L^p$ norm* (`arXiv:1201.1632v1`), verified strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Metric tensors for the interpolation error and its gradient in $L^p$ norm*
- **Author(s)**: Xiaobo Yin, Hehu Xie (ordered as Hehu Xie and Xiaobo Yin in the LaTeX `\author`
  block)
- **Copyright**: Copyright © 2012 Xiaobo Yin, Hehu Xie (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.1632 (`arXiv:1201.1632v1`); arXiv math.NA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of
  CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Notes

This formalization covers all definitions, constructions, lemmas, theorems, and equidistribution
derivations in Sections 1–3 of `arXiv:1201.1632v1`, together with the analytical test domains,
test functions, smoothness, symmetric coordinate Hessians, regularized SPD metric tensors, and
Example 3 Poisson PDE identity from Section 4:

* **Statement discrepancies and repairs**: Six minor statement discrepancies in the compiled LaTeX
  source — Equations `(2.1)`, `(2.2)`, `(2.11)`, `(3.2)`, Section 3.1 lines 500–502, and Section 3.2
  lines 562–565 — are documented in [Formalization Notes](#formalization-notes), refuted in their
  literal printed form by verified counterexample theorems under the paper's standing hypotheses,
  and proved in sharp repaired form with all downstream results intact.
* **Unconditional `L^p` error estimates for sign-changing quadratic errors (Section 2.1,
  lines 308–312)**: Although Lemma 2.2 (`cnormequi`, Equation `(2.7)`) requires a nonnegative
  quadratic polynomial, `e = u - u_I` changes sign whenever the Hessian $H$ is indefinite. In
  `LpErrorEstimates.lean`, `interpError_Linf_le_nine_avg` establishes
  $\|e\|_{L^\infty(K)} \le 9 |K|^{-1} \|e\|_{L^1(K)}$ directly via Nadler's quadrature formula
  without sign hypotheses ($9 \le 12 = (d+1)(d+2)$), so `(2.8)`–`(2.11)` hold unconditionally for
  every quadratic function `u`.
* **Extensions of stated ranges**: Discrete $\ell^p$–$\ell^2$ equivalence (`dnormequi`,
  Lemma 2.1, `(2.4)`–`(2.6)`) includes $p = 2$ and all $a_j \ge 0$; continuous simplicial
  equivalence (`cnormequi`, Lemma 2.2, `(2.7)`) and `(2.8)`–`(2.14)` hold for all
  $d : \mathbb{N}$ (where dimension-general) and all $p \in (0, +\infty]$; and the $p \to +\infty$
  limit `(1.7)` is proved explicitly in `tendsto_monitorFunction_atTop`.
* **Cited external literature remarks and empirical numerical sections**:
  - Section 2's summary of Rippa (`[Rippa]`, lines 210–212, $L^p$ optimality for
    $1 \le p \le \infty$) and Section 3.4's summary of Chen–Sun–Xu (`[ChenSunXu]`, lines 615–627,
    asymptotic $L^p$ interpolation bound on quasi-uniform metric meshes) cite external literature
    results rather than proving theorems of this paper. Note that the Hessian-majorant claim for
    $\mathcal{H} = \alpha I + |H|$ noted at lines 626–627 is formally proved in
    `posSemidef_regAbsHessian_sub` and `posSemidef_regAbsHessian_add`.
  - Section 4's BAMG software runs, mesh plots, and convergence figures (Figures 2–8) and
    Section 5's prose conclusions are numerical-experiment and summary sections rather than formal
    claims, whereas Figure 1 (`Affine_map.eps`) and the analytical test functions (`Examples 1–3`)
    are formalized in full.

## Module Structure

All declarations live in `namespace Papers.arxiv_1201_1632` under `Papers/arxiv_1201_1632/`:

* [`QuadraticInterpolation.lean`](Papers/arxiv_1201_1632/QuadraticInterpolation.lean): cyclic edge
  vectors `triEdge`, quadratic functions `quadraticFun` bridged to
  `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2`, linear Lagrange interpolation
  `linearInterpolant`, `interpError`, barycentric representation, and Theorem 2.1
  (`error_estimate_H1`, `(2.3)`).
* [`ClassicalErrorBounds.lean`](Papers/arxiv_1201_1632/ClassicalErrorBounds.lean): repaired Nadler
  $L^2$ (`nadler_L2_error_sq`, `(2.1)`) and D'Azevedo–Simpson $L^\infty$
  (`dazevedoSimpson_Linf_error`, `(2.2)`) formulas, literal counterexamples
  (`nadler_literal_false`, `dazevedoSimpson_literal_false`), and `equilateralTriangle`.
* [`EquilateralOptimality.lean`](Papers/arxiv_1201_1632/EquilateralOptimality.lean):
  D'Azevedo–Simpson fixed-area stretched-circumradius lower bound
  (`dazevedoSimpson_equilateral_lower_bound`) and equilateral optimality
  (`dazevedoSimpson_equilateral_optimal`, Section 2, lines 201–210).
* [`NormEquivalence.lean`](Papers/arxiv_1201_1632/NormEquivalence.lean): Lemma 2.1 discrete
  $\ell^p$–$\ell^2$ norm equivalence (`dnormequi`, `(2.4)`–`(2.6)`), Agouzal–Vassilevski quadrature
  constants `agouzalConst` and `agouzalInvConst` (including $p \to +\infty$ limits), Lemma 2.2
  (`cnormequi`, `(2.7)`, all $d : \mathbb{N}$ and $p \in (0, +\infty]$), and `bubbleQuadFun`
  sanity checks.
* [`LpErrorEstimates.lean`](Papers/arxiv_1201_1632/LpErrorEstimates.lean): unconditional
  $L^\infty$–$L^1$ quadratic bound (`interpError_Linf_le_nine_avg`), elementwise $L^p$ estimates
  `(2.8)`–`(2.11)` (`relation1_p`, `relation2_1`, `relation2_p`, `error_estimate_Lp`,
  `error_estimate_Lp_literal_false`), and componentwise / Euclidean $W^{1,p}$ gradient estimates
  `(2.12)`–`(2.14)` (`gradComp_lower_p2`, `gradComp_upper_p2`, `grad_lp_l2_equiv`,
  `error_estimate_W1p`, `error_estimate_W1p_euclid`, `error_estimate_W1inf`).
* [`MonitorFunctions.lean`](Papers/arxiv_1201_1632/MonitorFunctions.lean): anisotropic monitor
  functions `monitorFunction` (`(1.5)`–`(1.7)`) and $p \to +\infty$ limit
  (`tendsto_monitorFunction_atTop`), spectral absolute value `absSymmMatrix`, regularized SPD
  Hessian `regAbsHessian` (`(3.3)`) with Loewner majorant bounds, unitary metric normalization
  `metricTensor` / `size_requirement_unitary_integral` (`(3.1)`), and comparison with
  Huang–Russell `huangRussellMonitor` (`(1.2)`–`(1.4)`).
* [`MetricAffineMap.lean`](Papers/arxiv_1201_1632/MetricAffineMap.lean): spectral factorization
  (`specR`, `eigDiag`, `sqrtDiag`, `invSqrtDiag`), affine metric transformation `metricAffineMap`
  and `mappedTriangle` (Figure 1), equilateral predicate `IsEquilateralTriangle`, repaired shape
  identity `inner_triEdge_eq_of_isEquilateralTriangle` (`(3.2)`), and `shape_literal_false`.
* [`MetricEquilateral.lean`](Papers/arxiv_1201_1632/MetricEquilateral.lean): Section 3.1/3.2
  equidistribution derivations of $M_{1,p}^n$ and $M_{0,p}^n$ (`w1p_quadFactor_eq_repaired_L502`,
  `w1p_equidistribution_C_K`, `lp_quadFactor_eq_repaired_L564`, `lp_equidistribution_C_K`) with
  literal disproofs (`w1p_L501_literal_false`, `lp_equilateral_L564_literal_false`), mesh
  normalization (`metricTensor_partition_normalization`), dimension-general Huang–Russell formula
  `(1.1)` (`huangRussellMonitorDim`), and non-isotropic witness `section3_joint_nonvacuity`.
* [`TestExamples.lean`](Papers/arxiv_1201_1632/TestExamples.lean): Section 4 analytical test
  domains and functions (`example1Fun`, `example2Fun`, `example3Fun`), $C^\infty$ regularity,
  symmetric Hessians, SPD regularized metrics (`regAbsHessian`, `practicalMonitor`), Example 3
  Poisson PDE identity (`neg_laplacian_example3Fun_eq`, `example3_poisson_at_eps_001`), and
  `section4_joint_nonvacuity`.

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1201_1632
```

## Formalization Notes

All references below are to the compiled LaTeX source
`Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex` of *Metric tensors
for the interpolation error and its gradient in $L^p$ norm* (`arXiv:1201.1632v1`).

Every item listed here is a minor, locally repairable statement discrepancy whose corrected version
and all downstream derivations are proved in `Papers/arxiv_1201_1632/` strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Each literal printed identity is also paired
with a verified counterexample theorem under the paper's standing hypotheses.

---

### 1. Equation `(2.1)` (Section 2, lines 189–191)

* **Compiled source statement**:
  $$\|u - u_I\|_{L^2(K)}^2 = \frac{|K|}{180}\bigl[(d_1 + d_2 + d_3)^2 + d_1 d_2 + d_2 d_3 + d_1 d_3\bigr],$$
  where $d_i = \ell_i \cdot H \ell_i$ and $H$ is the constant Hessian of a quadratic function $u$ on
  a triangle $K$.
* **Formalization note**:
  Exact barycentric integration (`FiniteElement.integral_barycentricCoord_pow_mul`) of
  $(u - u_I)(x) = -\frac{1}{2}(\lambda_1 \lambda_2 d_0 + \lambda_2 \lambda_0 d_1 + \lambda_0 \lambda_1 d_2)$
  yields the leading denominator $360$ and a minus sign before the cross terms:
  $$\|u - u_I\|_{L^2(K)}^2 = \frac{|K|}{360}\bigl[(d_0 + d_1 + d_2)^2 - (d_0 d_1 + d_1 d_2 + d_2 d_0)\bigr].$$
  Equivalently, $\frac{|K|}{360}(d_0^2 + d_1^2 + d_2^2 + d_0 d_1 + d_1 d_2 + d_2 d_0)$.
* **Counterexample and repair**:
  - Literal disproof: `Papers.arxiv_1201_1632.nadler_literal_counterexample` and
    `Papers.arxiv_1201_1632.nadler_literal_false` (`ClassicalErrorBounds.lean`), evaluated on the
    standard unit triangle (`Affine.Simplex.stdEuclideanSimplex 2`, area $1/2$) and
    $u(x) = \frac{1}{2}\|x\|^2$ ($H = I$, $(d_0, d_1, d_2) = (2, 1, 1)$), where the true squared $L^2$
    error is $11/720$ while the printed right-hand side evaluates to $42/720$.
  - Repaired theorem: `Papers.arxiv_1201_1632.nadler_L2_error_sq` (`ClassicalErrorBounds.lean`).

---

### 2. Equation `(2.2)` (Section 2, lines 197–199)

* **Compiled source statement**:
  For $u(x_1, x_2) = \lambda_1 x_1^2 + \lambda_2 x_2^2$ and
  $D_{ij} = \ell_i \cdot \mathrm{diag}(\lambda_1, \lambda_2)\ell_j$,
  $$\|(u - u_I)\|_{L^\infty(K)}^2 = \frac{D_{12} D_{23} D_{31}}{16 \lambda_1 \lambda_2 |K|^2}.$$
* **Formalization note**:
  Three typographical and hypothesis discrepancies appear in the printed display:
  1. The left-hand side is linear ($\|u - u_I\|_{L^\infty(K)}$), not squared, since the right-hand
     side equals the stretched circumradius squared $R_{\mathrm{stretch}}^2$ (which has quadratic
     units in $\ell$ and linear units in $\lambda$).
  2. The numerator uses the off-diagonal product $D_{12} D_{23} D_{31}$ instead of the diagonal
     product $D_{11} D_{22} D_{33}$ ($D_{00} D_{11} D_{22}$ in 0-based indexing).
  3. The required assumptions $\lambda_1, \lambda_2 > 0$ and stretched non-obtuseness
     ($D_{ij} \le 0$ for $i \ne j$, ensuring that the stretched circumcenter lies inside the stretched
     triangle) are omitted from the equation line.
* **Counterexample and repair**:
  - Literal disproof: `Papers.arxiv_1201_1632.dazevedoSimpson_literal_false_equilateral` and
    `Papers.arxiv_1201_1632.dazevedoSimpson_literal_false` (`ClassicalErrorBounds.lean`), evaluated
    on the equilateral triangle of side length $2$ with $\lambda_1 = \lambda_2 = 1$ (which satisfies
    $\lambda_1, \lambda_2 > 0$ and $D_{ij} = -2 \le 0$ for $i \ne j$), where
    $\|u - u_I\|_{L^\infty(K)}^2 = 16/9$ while the printed right-hand side equals $-1/6 < 0$.
  - Non-vacuity and repaired theorem: `Papers.arxiv_1201_1632.dazevedoSimpson_nonvacuous`,
    `Papers.arxiv_1201_1632.dazevedoSimpson_Linf_error` (`ClassicalErrorBounds.lean`), plus fixed-area
    equilateral optimality in `Papers.arxiv_1201_1632.dazevedoSimpson_equilateral_lower_bound` and
    `Papers.arxiv_1201_1632.dazevedoSimpson_equilateral_optimal` (`EquilateralOptimality.lean`).

---

### 3. Equation `(2.11)` (Section 2.1, lines 345–349)

* **Compiled source statement**:
  $$\|e\|_{L^p(K)}^2 \sim |K|^{\frac{2}{p}-1}\|e\|_{L^2(K)}^2 = \frac{|K|^{\frac{2}{p}}}{180}\Bigl[\Bigl(\sum_{i=1}^3 d_i\Bigr)^2 + d_1 d_2 + d_2 d_3 + d_1 d_3\Bigr].$$
* **Formalization note**:
  The equality step on lines 347–348 propagates the $1/180$ factor and $+$ sign from `(2.1)`. Replacing
  those with $1/360$ and $-$ gives the exact scaled $L^2$ quantity for all $p \in (0, +\infty]$.
* **Counterexample and repair**:
  - Literal disproof: `Papers.arxiv_1201_1632.error_estimate_Lp_literal_false`
    (`LpErrorEstimates.lean`).
  - Repaired theorem: `Papers.arxiv_1201_1632.error_estimate_Lp` (`LpErrorEstimates.lean`).

---

### 4. Equation `(3.2)` (Section 3.1, lines 475–478)

* **Compiled source statement**:
  $$|\hat{\ell}_i| = L \quad \text{and} \quad \cos \hat{\theta}_i = \frac{\hat{\ell}_{i+1} \cdot \hat{\ell}_{i+2}}{L^2} = \frac{1}{2}, \quad i = 1, 2, 3.$$
* **Formalization note**:
  Both Theorem 2.1 and Figure 1 orient the three edges $\hat{\ell}_1, \hat{\ell}_2, \hat{\ell}_3$
  cyclically around $\partial \hat{K}$ so that $\hat{\ell}_1 + \hat{\ell}_2 + \hat{\ell}_3 = 0$.
  Consequently, the angle between $\hat{\ell}_{i+1}$ and $\hat{\ell}_{i+2}$ is the exterior angle
  $2\pi/3$, while the interior angle $\hat{\theta}_i$ is between $-\hat{\ell}_{i+1}$ and
  $\hat{\ell}_{i+2}$. Therefore
  $$\frac{\hat{\ell}_{i+1} \cdot \hat{\ell}_{i+2}}{L^2} = -\frac{1}{2}, \qquad \cos \hat{\theta}_i = \frac{(-\hat{\ell}_{i+1}) \cdot \hat{\ell}_{i+2}}{L^2} = \frac{1}{2}.$$
  Because lines 489–491 square $\cos \hat{\theta}_i$, the $1/192$ factor at line 491 is unaffected.
* **Counterexample and repair**:
  - Literal disproof: `Papers.arxiv_1201_1632.shape_literal_false` (`MetricAffineMap.lean`).
  - Repaired theorem: `Papers.arxiv_1201_1632.inner_triEdge_eq_of_isEquilateralTriangle`
    (`MetricAffineMap.lean`).

---

### 5. Section 3.1 Trace/Determinant Factor (lines 500–502)

* **Compiled source statement**:
  $$\frac{L^4 |\hat{K}|^{\frac{2}{p}-2} \det(H_K)^{1-\frac{1}{p}}}{192 C_K^{1+\frac{2}{p}}} \sum_{i=1}^3 |\Lambda^{-1/2}\hat{\ell}_i|^2 = \frac{L^4 |\hat{K}|^{\frac{2}{p}-2} \det(H_K)^{1-\frac{1}{p}}}{192 C_K^{1+\frac{2}{p}}} \frac{\mathrm{tr}(H_K)}{\det(H_K)} = \frac{L^4 |\hat{K}|^{\frac{2}{p}-2} \det(H_K)^{-\frac{1}{p}}\mathrm{tr}(H_K)}{192 C_K^{1+\frac{2}{p}}}.$$
* **Formalization note**:
  For any equilateral triangle $\hat{K}$ of side length $L$, the cyclic edges satisfy the tight
  frame identity $\sum_{i=1}^3 \langle \hat{\ell}_i, v\rangle^2 = \frac{3}{2} L^2 \|v\|^2$
  (`Papers.arxiv_1201_1632.sum_sq_inner_of_isEquilateralTriangle`). Thus
  $$\sum_{i=1}^3 |\Lambda^{-1/2}\hat{\ell}_i|^2 = \frac{3}{2} L^2 (\lambda_0^{-1} + \lambda_1^{-1}) = \frac{3}{2} L^2 \frac{\mathrm{tr}(H_K)}{\det(H_K)},$$
  omitting $\frac{3}{2} L^2$ on line 501. Including it replaces $L^4/192$ by $L^6/128$ on line 502;
  the subsequent equidistribution formula for $M_{1,p}^n$ (`w1p_equidistribution_C_K`) absorbs this
  factor into the global scalar constant $c$ and is unaffected.
* **Counterexample and repair**:
  - Literal disproof: `Papers.arxiv_1201_1632.w1p_L501_literal_false` (`MetricEquilateral.lean`),
    evaluated on the equilateral triangle of side $L = 2$ and $H_K = I$ ($12 \ne 2$).
  - Repaired theorems: `Papers.arxiv_1201_1632.sum_norm_sq_invSqrtDiag_triEdge_eq` and
    `Papers.arxiv_1201_1632.w1p_quadFactor_eq_repaired_L502` (`MetricEquilateral.lean`).

---

### 6. Section 3.2 Equilateral $L^p$ Constant (lines 562–565)

* **Compiled source statement**:
  $$\frac{|K|^{\frac{2}{p}}}{180 C_K^2}\Bigl[\Bigl(\sum_{i=1}^3 |\hat{\ell}_i|^2\Bigr)^2 + \sum_{i=1}^3 (|\hat{\ell}_{i+1}||\hat{\ell}_{i+2}|)^2\Bigr] = \frac{L^4 |K|^{\frac{2}{p}}}{15 C_K^2} = \frac{L^4 |\hat{K}|^{\frac{2}{p}}}{15 C_K^{2+\frac{2}{p}}\det(H)^{\frac{1}{p}}}.$$
* **Formalization note**:
  Substituting $d_i = L^2 / C_K$ into the repaired Nadler formula `(2.1)` (`1/360` and `-`) yields
  $$\frac{|K|^{\frac{2}{p}}}{360 C_K^2}\bigl((3L^2)^2 - 3L^4\bigr) = \frac{6 L^4 |K|^{\frac{2}{p}}}{360 C_K^2} = \frac{L^4 |K|^{\frac{2}{p}}}{60 C_K^2} = \frac{L^4 |\hat{K}|^{\frac{2}{p}}}{60 C_K^{2+\frac{2}{p}}\det(H_K)^{\frac{1}{p}}}.$$
  The constant $1/15$ in line 564 is a direct consequence of the $1/180$ and $+$ sign in `(2.1)`.
  Downstream derivation of the monitor function $M_{0,p}^n$ (`lp_equidistribution_C_K`) absorbs the
  scalar factor into $c$ and is unaffected.
* **Counterexample and repair**:
  - Literal disproof: `Papers.arxiv_1201_1632.lp_equilateral_L564_literal_false`
    (`MetricEquilateral.lean`), verified on the equilateral triangle of side $L = 2$ with
    $C_K = 1$, $H_K = I$, $p = 2$, and $u(x) = \frac{1}{2}\|x\|^2$, where the true $L^2$ error
    squared equals $4\sqrt{3}/15$ rather than $16\sqrt{3}/15$.
  - Repaired theorem: `Papers.arxiv_1201_1632.lp_quadFactor_eq_repaired_L564`
    (`MetricEquilateral.lean`).

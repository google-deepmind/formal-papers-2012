# On the Sensitivity of Shape Fitting Problems (`arXiv:1209.4893`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kasturi Varadarajan and Xin Xiao, *On the Sensitivity of Shape
Fitting Problems* (`arXiv:1209.4893`). Every compiled definition, remark, lemma, corollary, and
theorem in `main.tex` (Definitions 1–5, Remark 1, Lemmas 1–2,
Corollary 1, and Theorems 1–12) is formalized without `sorry` inside
`namespace Papers.arxiv_1209_4893`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero megatheorems. Two statements in the source preprint
(Theorems 1 and 8) require minor qualifications documented with compiling counterexamples and
sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the Sensitivity of Shape Fitting Problems*
- **Author(s)**: Kasturi Varadarajan, Xin Xiao
- **Copyright**: Copyright © 2012 Kasturi Varadarajan and Xin Xiao
- **Source**: https://arxiv.org/abs/1209.4893 (`arXiv:1209.4893v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Dependencies

- **`Mathlib`**: Euclidean spaces (`EuclideanSpace ℝ (Fin d)`), affine subspaces, inner product
  spaces, orthogonal projections, Gram matrices and determinants, multivariate polynomials,
  compactness, and real powers/logarithms.
- **`TauCeti`**: `TauCeti.Analysis.InnerProductSpace.JohnEllipsoid` (used in `SubspaceApprox.lean`
  to construct $(\alpha, \beta, z)$-conditioned bases via John's ellipsoid).
- **`CslibFrontier`**: `CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp` (used in
  `CoresetSensitivity.lean` to establish sharp $O(\mathrm{VC}/\varepsilon^2)$
  $\varepsilon$-approximations without an extra $\log(1/\varepsilon)$ factor).

## Module Structure

- `Papers/arxiv_1209_4893.lean`: Umbrella module publicly re-exporting all 14 submodules.
- `Papers/arxiv_1209_4893/Defs.lean`: Shape fitting problems, $\varepsilon$-coresets, pointwise
  and total sensitivity, shattering and VC dimension, projections, relaxed triangle inequality,
  and $(j, k)$-projective clustering (Definitions 1–4).
- `Papers/arxiv_1209_4893/DimensionReduction.lean`: Projection sensitivity reduction (Theorem 3),
  relaxed triangle constants for $z$-th power Euclidean distance (Remark 1), exact invariance
  under passing to low-dimensional orthonormal coordinates (Theorem 4), and existence of optimal
  $(j, k)$-projective shapes.
- `Papers/arxiv_1209_4893/CoresetSensitivity.lean`: Sharp $\varepsilon$-approximation from
  `AgnosticVCSharp`, VC-dimension and shattering-dimension coreset theorems (Theorem 1 repairs),
  and the shattering-dimension counterexample.
- `Papers/arxiv_1209_4893/RealBezout.lean`: Self-contained real Bézout bound $(D + 1)^N$ for
  regular common zeros of multivariate polynomials.
- `Papers/arxiv_1209_4893/WarrenTheorem.lean`: Self-contained proof of Warren's 1968 sign-pattern
  theorem for real polynomials and quadratic shattering bounds.
- `Papers/arxiv_1209_4893/WarrenShattering.lean`: $k$-fold union range bounds and VC/shattering
  dimension upper bounds for $k$-median, $j$-subspace, and general $(j, k)$-projective clustering.
- `Papers/arxiv_1209_4893/LInftyCoreset.lean`: General $L_\infty$-coreset peeling lemma and
  sensitivity subadditivity.
- `Papers/arxiv_1209_4893/KMedian.lean`: Dimension-independent total sensitivity and
  $\varepsilon$-coreset bounds for $k$-median and $k$-means (Theorems 5–6).
- `Papers/arxiv_1209_4893/SubspaceApprox.lean`: $(\alpha, \beta, z)$-conditioned bases via John's
  ellipsoid (Definition 5, Lemma 1), hyperplane and dimension-dependent $j$-flat total sensitivity
  (Lemma 2, Corollary 1), dimension-independent $j$-flat total sensitivity (Theorem 10), and
  $j$-subspace $\varepsilon$-coresets (Theorem 11).
- `Papers/arxiv_1209_4893/KLine.lean`: Total sensitivity and $\varepsilon$-coreset bounds for
  $k$-line clustering (Theorem 2(a), Theorem 7, Theorem 9), plus the Theorem 8 tightness lower
  bound for $k \ge 2$ and counterexample for $k = 1$.
- `Papers/arxiv_1209_4893/IntegerGeometry.lean`: Integer coordinate height predicates, Gram
  matrix determinant identities, dimension-free distance and `OPT` lower bounds for integer point
  sets, and Cramer dyadic-band cardinality bounds.
- `Papers/arxiv_1209_4893/EdwardsVaradarajan.lean`: Barycentric interpolation, Edwards–Varadarajan
  $L_\infty$-coreset construction, polylogarithmic sensitivity recursion, and fixed-dimension
  integer $(j, k)$-projective clustering sensitivity (Theorem 2(b)).
- `Papers/arxiv_1209_4893/IntegerProjective.lean`: Coordinate-rounding reduction for high
  ambient dimensions and Theorem 12 (sensitivity bounds and unconditional $\varepsilon$-coresets
  for integer $(j, k)$-projective clustering).
- `Papers/arxiv_1209_4893/Witnesses.lean`: Non-degenerate intended-domain witnesses jointly
  inhabiting the main problem carriers, conditioned bases, and headline theorems.

## Formalized Results

All declarations below reside in `namespace Papers.arxiv_1209_4893`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:202`, `defn: epsiloncoreset`) | `ShapeFittingProblem.IsEpsCoreset` | `Defs.lean` |
| Definition 2 (`main.tex:211`, `defn:sensitivity`) | `ShapeFittingProblem.sensitivity`, `ShapeFittingProblem.totalSensitivity`, `ShapeFittingProblem.totalSensitivityFn` | `Defs.lean` |
| Definition 3 (`main.tex:232`, `defn:shatteringdim`) | `ShapeFittingProblem.shatteringDim`, `ShapeFittingProblem.rangeVCDim` | `Defs.lean` |
| Theorem 1 (`main.tex:244`, `ts:connectionbetweentotalsensitivityandcoreset`) | `exists_epsCoreset_of_vcDim`, `exists_epsCoreset_of_shatteringDim`, `feldman_langberg_shatteringDim_counterexample` | `CoresetSensitivity.lean` |
| Theorem 2(a) (`main.tex:262`, `thm:tsklinecenterintegerjkprojectiveclustering`) | `totalSensitivity_kLine_le`, `totalSensitivityFn_kLine_le` | `KLine.lean` |
| Theorem 2(b) (`main.tex:262`, `thm:tsklinecenterintegerjkprojectiveclustering`) | `totalSensitivity_integer_projective_fixedDim` | `EdwardsVaradarajan.lean` |
| Definition 4 (`main.tex:276`) | `ShapeFittingProblem.IsProjection`, `ShapeFittingProblem.projectMultiset` | `Defs.lean` |
| Theorem 3 (`main.tex:281`, `thm:tsprojectedpoints`) | `totalSensitivity_le_of_proj`, `sensitivity_eq_of_proj_cost_zero`, `sensitivity_le_of_proj_cost_pos`, `sensitivity_le_of_approxProj` | `DimensionReduction.lean` |
| Remark 1 (`main.tex:355`) | `powEuclideanDist_relaxedTriangle_lt_one`, `powEuclideanDist_relaxedTriangle_one_le`, `powEuclideanDist_relaxedTriangle` | `DimensionReduction.lean` |
| Theorem 4 (`main.tex:387`, `thm:dimensionreduction`) | `sensitivity_eq_coord_projective`, `exists_coord_subspace_projective` | `DimensionReduction.lean` |
| Theorem 5 (`main.tex:399`, `thm:kmediants`) | `totalSensitivity_kMedian_of_ge_one`, `totalSensitivity_kMedian_of_lt_one`, `totalSensitivity_kMedian_one`, `totalSensitivity_kMeans`, `totalSensitivityFn_kMedian_of_ge_one`, `totalSensitivityFn_kMedian_of_lt_one` | `KMedian.lean` |
| Theorem 6 (`main.tex:414`) | `exists_epsCoreset_kMedian` | `KMedian.lean` |
| Theorem 7 (`main.tex:424`, `thm:tsklinecenter`) | `totalSensitivity_kLine_le`, `totalSensitivityFn_kLine_le`, `multisetTotalSensitivity_kLine_explicit` | `KLine.lean` |
| Theorem 8 (`main.tex:438`) | `kLine_totalSensitivity_lower_bound`, `kLine_tightness_counterexample_k_one` | `KLine.lean` |
| Theorem 9 (`main.tex:451`) | `exists_epsCoreset_kLine` | `KLine.lean` |
| Definition 5 (`main.tex:498`) | `IsConditionedBasis` | `SubspaceApprox.lean` |
| Lemma 1 (`main.tex:502`, `lem:linearalgebraresult`) | `abs_mulVec_pow_le_of_isConditionedBasis`, `exists_isConditionedBasis` | `SubspaceApprox.lean` |
| Lemma 2 (`main.tex:550`, `lem: tshyperplane`) | `totalSensitivity_hyperplane`, `multisetTotalSensitivity_hyperplane` | `SubspaceApprox.lean` |
| Corollary 1 (`main.tex:579`, `coro:jsubspace`) | `totalSensitivity_jFlat_dimDependent`, `multisetTotalSensitivity_jFlat_dimDependent` | `SubspaceApprox.lean` |
| Theorem 10 (`main.tex:648`, `thm:jsubspacetotalsensitivity`) | `totalSensitivity_jFlat`, `multisetTotalSensitivity_jFlat` | `SubspaceApprox.lean` |
| Theorem 11 (`main.tex:659`) | `exists_epsCoreset_jFlat` | `SubspaceApprox.lean` |
| Theorem 12 (`main.tex:670`) | `totalSensitivity_integer_projective_general`, `totalSensitivity_integer_projective_of_polyDim`, `totalSensitivity_integer_projective`, `exists_epsCoreset_integer_projective` | `IntegerProjective.lean` |

## Formalization Notes

1. **Theorem 1 (`ts:connectionbetweentotalsensitivityandcoreset`, `main.tex:244-248`, `arXiv:1209.4893`)**:
   Under Definition 3 (`main.tex:232-241`), $\mathrm{dim}(P)$ is defined via the polynomial
   shattering growth bound $|\mathrm{ranges}(Q)| \le |Q|^{\mathrm{dim}(P)}$ for all $Q \subseteq P$
   with $|Q| \ge 2$. For general shape fitting problems, the VC dimension of the weighted range
   space can exceed $\mathrm{dim}(P)$ by a $\Theta(\log(\mathrm{dim}(P)))$ factor, so the literal
   bound $O((\mathfrak{S}_n / \varepsilon)^2 \mathrm{dim}(P))$ does not hold without an extra
   logarithmic factor in $\mathrm{dim}(P)$ (or replacing $\mathrm{dim}(P)$ by the range VC
   dimension). This is formalized by the counterexample
   `Papers.arxiv_1209_4893.feldman_langberg_shatteringDim_counterexample` (`CoresetSensitivity.lean`),
   alongside both sharp repairs:
   `Papers.arxiv_1209_4893.exists_epsCoreset_of_vcDim` (yielding size
   $O((\mathfrak{S}(P)/\varepsilon)^2 \cdot \mathrm{VC}(P))$) and
   `Papers.arxiv_1209_4893.exists_epsCoreset_of_shatteringDim` (yielding size
   $O((\mathfrak{S}(P)/\varepsilon)^2 \cdot \mathrm{dim}(P) \log(\mathrm{dim}(P)))$).
   All downstream coreset bounds in the paper (Theorems 6, 9, 11, and 12) hold verbatim without
   additional logarithmic factors, since `WarrenShattering.lean` bounds the range VC dimension
   directly.

2. **Theorem 8 (`main.tex:438-440`, `arXiv:1209.4893`)**:
   The statement asserts an $\Omega(\log n)$ total sensitivity lower bound for $k$-line clustering
   in $\mathbb{R}^2$ without restricting $k \ge 2$. For $k = 1$, $1$-line fitting is the $j = 1$
   case of Lemma 2 / Theorem 10, whose total sensitivity is bounded by an absolute constant
   ($\le 3^{3/2}$ for $z = 1$ in $\mathbb{R}^2$). The counterexample for $k = 1$ is formalized in
   `Papers.arxiv_1209_4893.kLine_tightness_counterexample_k_one`, and the sharp $\Omega(\log n)$
   lower bound for all $k \ge 2$ and $n \ge 2$ is proved in
   `Papers.arxiv_1209_4893.kLine_totalSensitivity_lower_bound` (`KLine.lean`).

3. **Theorem 10 proof text (`main.tex:655`, `arXiv:1209.4893`)**:
   In the proof body (`main.tex:655`), the bound for $z \in [1, 2)$ is written as $O(j^{2 + z/2})$,
   whereas the theorem statement (`main.tex:651`) and Corollary 1 give the sharper bound
   $O((j + 1)^{1 + z/2})$. We formalize the stated bound faithfully in
   `Papers.arxiv_1209_4893.totalSensitivity_jFlat` (`SubspaceApprox.lean`), using $(j + 1)$ so
   the statement also covers $j = 0$.

4. **Theorem 12 coordinate rounding (`main.tex:670-679`, `arXiv:1209.4893`)**:
   The proof sketch in `main.tex:676` omits the coordinate-rounding step for projecting integer
   points onto an orthonormal basis of the $O(jk)$-dimensional subspace $G$. Our formalization
   supplies the complete proof (`IntegerGeometry.lean`, `EdwardsVaradarajan.lean`,
   `IntegerProjective.lean`): the $\mathrm{OPT} = 0$ case is resolved with zero ambient-dimension
   dependence via a Cramer dyadic-band lemma, and the $\mathrm{OPT} > 0$ case combines a
   dimension-free Gram-determinant lower bound on $\mathrm{OPT}$ with rounding in an orthonormal
   basis of $G$. This yields:
   - `Papers.arxiv_1209_4893.totalSensitivity_integer_projective_general`:
     $O((\log((d + 2) n))^{f(k, j)})$ for all $d$ with constant independent of $d$;
   - `Papers.arxiv_1209_4893.totalSensitivity_integer_projective_of_polyDim`:
     $O((\log n)^{f(k, j)})$ with constant independent of $d$ whenever $d \le n^{c_0}$;
   - `Papers.arxiv_1209_4893.totalSensitivity_integer_projective`:
     $O_d((\log n)^{f(k, j)})$ for every fixed ambient dimension $d$, with exponent $f(k, j)$
     independent of $d$;
   - `Papers.arxiv_1209_4893.exists_epsCoreset_integer_projective`:
     an $\varepsilon$-coreset of size $O((\log n)^{2 f(k, j)} k (j + 1) d \varepsilon^{-2})$
     unconditionally for all ambient dimensions $d$, with constant independent of $d$.
   Throughout logarithmic bounds (Theorems 2, 7, 8, 9, and 12), we take $n = |P| \ge 2$ so that
   $\log n > 0$, and write $j + 1$ in place of $j$ so the formulas remain valid at $j = 0$.

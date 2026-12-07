# Completion of Quasi 2-Normed Spaces (`arXiv:1201.1319v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mehmet Kir and Mehmet Acikgoz, *"A study involving the completion of
quasi 2-normed space"*.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in
`main.tex` (Mehmet Kir and Mehmet Acikgoz, *"A study involving the
completion of quasi 2-normed space"*, `arXiv:1201.1319v1`, DOI `10.1155/2013/512372`), together
with the verified counterexamples and adjusted formulations formalized in `Papers/arxiv_1201_1319/` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Axiom `2N_4` Written as Equality (`main.tex:134`)

- **Compiled statement** (`Definition 1`, `main.tex:134`): Axiom `2N_4)` is printed as the equality
  $\|x + y, z\| = \|x, z\| + \|y, z\|$ for all $x, y, z \in X$.
- **Note**: Substituting $y = -x$ with any linearly independent pair $(x, z)$ gives
  $0 = 2 \|x, z\| > 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_1201_1319.not_forall_twoNorm_add_eq`: proves that no linear $2$-normed space
    `TwoNormedSpace ℝ X` satisfies `twoNorm ℝ (x + y) z = twoNorm ℝ x z + twoNorm ℝ y z` for all
    `x, y, z : X`.
  - `Papers.arxiv_1201_1319.not_forall_quasiTwoNorm_add_eq`: proves the analogous impossibility for
    every `QuasiTwoNormedSpace ℝ X`.
- **Formalization**: Formalized using the standard subadditivity inequality
  $\|x + y, z\| \le \|x, z\| + \|y, z\|$ in `NormedSpace.TwoNormedSpace`.

### 2. Example 1 Cross-Product Component Formula (`main.tex:156-157`)

- **Compiled statement** (`Example 1`, `main.tex:148-158`): For $x = a i + b j + c k$ and
  $y = d i + e j + f k$ in $E_3$, the $2$-norm is written as
  `|(bf - ce)^2 i + (cd - af)^2 j + (ae - db)^2 k|^{1/2}`.
- **Note**: Squaring the components inside the Euclidean norm and then taking the $1/2$ power
  produces $\bigl((bf - ce)^4 + (cd - af)^4 + (ae - db)^4\bigr)^{1/4}$, which differs from the
  Euclidean cross-product magnitude $\|x \times y\| = \sqrt{(bf - ce)^2 + (cd - af)^2 + (ae - db)^2}$.
- **Formal counterexample**:
  - `Papers.arxiv_1201_1319.exists_e3_literalCrossFormula_ne_twoNorm`: exhibits
    $x = e_0$ and $y = e_1 + e_2$ in `EuclideanSpace ℝ (Fin 3)` where the literal formula evaluates
    to $(\sqrt{2})^{1/2} = 2^{1/4}$ while `twoNorm ℝ x y` equals $\sqrt{2}$.
- **Formalization**: Formalized in `Papers.arxiv_1201_1319.e3_crossProduct_twoNorm` using the exact
  Euclidean cross-product norm `√((x 1 * y 2 - x 2 * y 1)^2 + (x 2 * y 0 - x 0 * y 2)^2 + (x 0 * y 1 - x 1 * y 0)^2)`.

### 3. Global Uniform Continuity in Both Variables (`main.tex:175-208`)

- **Compiled statement** (`Section 1`, unnumbered property 2, `main.tex:175-208`): Defines a
  $2$-norm to be uniformly continuous in both variables if for every $\varepsilon > 0$ there exists a
  neighborhood $U_\varepsilon$ of $0$ such that $|\|a, b\| - \|a', b'\|| < \varepsilon$ whenever
  $a - a' \in U_\varepsilon$ and $b - b' \in U_\varepsilon$, "independent of the choice of
  $a, a', b, b'$".
- **Note**: Because $\|(\delta u), (t v)\| - \|0, (t v)\| = \delta t \|u, v\|$, holding one
  pair equal ($b = b' = t v$) and scaling $t \to \infty$ makes the difference arbitrarily large for
  any fixed nonzero $a - a' = \delta u \in U_\varepsilon$ with $\|u, v\| > 0$. Thus no
  non-degenerate quasi $2$-normed space or linear $2$-normed space satisfies this global condition,
  making Theorems 3, 7, 9, 10, and 11 vacuously true under the literal phrasing.
- **Formal counterexamples**:
  - `Papers.arxiv_1201_1319.not_globallyUniformlyContinuous_quasiTwoNorm`: disproves the literal
    condition for every `QuasiTwoNormedSpace ℝ X`.
  - `Papers.arxiv_1201_1319.not_globallyUniformlyContinuous_twoNorm`: disproves the literal
    condition for every `TwoNormedSpace ℝ X`.
- **Formalization**: Replaced by two standard conditions from the linear $2$-normed completion literature
  (cf. Freese--Cho [1]): joint continuity at $(0, 0)$
  (`Papers.arxiv_1201_1319.IsContinuousAtZeroQuasiTwoNorm`) and uniform continuity on pairs of
  directionally bounded sets
  (`Papers.arxiv_1201_1319.IsUniformlyContinuousOnBoundedQuasiTwoNorm`), bundled as
  `Papers.arxiv_1201_1319.IsBoundedlyUniformlyContinuous`. Non-vacuity is verified on both the
  complete space `(EuclideanSpace ℝ (Fin 3), 2 * twoNorm)`
  (`isBoundedlyUniformlyContinuous_e3_twoMul`) and the incomplete infinite-dimensional $K = 2$ space
  `(ℕ →₀ ℝ, 2 * innerTwoNorm)` (`isBoundedlyUniformlyContinuous_finsupp_twoMul`).

### 4. Simultaneous Directional Approximation in Theorem 11's Proof (`main.tex:575-577`)

- **Compiled statement** (`Theorem 11` proof, `main.tex:575-576`): From $\overline{\widehat{X}_0} = \widehat{X}$,
  the proof writes $\|\widehat{a}_n - \widehat{c}_n, \widehat{b}\| < 1/n$ for each $n$ with
  $\widehat{c}_n \in \widehat{X}_0$ and applies the resulting inequality for arbitrary directions
  $\widehat{b} \in \widehat{X}$ (using an unsubscripted $\widehat{b}$ after introducing
  $\widehat{b}_n \in \widehat{X}_0$ on line 572, and without invoking continuity at $(0, 0)$ to
  pass from finitely many directions to all directions).
- **Note**: In any `QuasiTwoNormedSpace ℝ E`, distinct elements $x \ne y$ cannot satisfy
  $\|x - y, b\| < r$ simultaneously for all $b \in E$, because scaling a single separating vector
  $b$ forces $\|x - y, t b\| \ge r$.
- **Formal counterexample**:
  - `Papers.arxiv_1201_1319.not_forall_dir_quasiTwoNorm_lt_of_ne`: proves
    `¬ ∀ b : E, quasiTwoNorm ℝ (x - y) b < r` whenever `x ≠ y` and `0 < r`.
- **Formalization**: Formalized in `Papers.arxiv_1201_1319.complete_quasiTwoCompletion` by using
  `IsContinuousAtZeroQuasiTwoNorm X` to extract a finite dominating set `F : Finset X` and constant
  `C > 0` (`exists_finset_sum_bound_of_isContinuousAtZero`, lifted to `QuasiTwoCompletion X` in
  `completion_finset_sum_bound`), approximating `a n` by `embedCompletion (c n)` on the finite
  direction set `F`, proving that `c` is Cauchy in `X`, and deducing convergence of `a` to `[c]` in
  every direction `bHat`.

### 5. Minor Typographical and Notational Notes

- **Definition 2b (`main.tex:302`)**: Prints `\lim_{n,m\to\infty} \|x_n - x, z\| = 0`, where the
  index `m` does not occur in the expression; formalized as single-index convergence
  `Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x n - a) z) Filter.atTop (𝓝 0)` in `QuasiTwoTendsto`.
- **Theorem 4 (`main.tex:365, 383-384`)**: Writes "equivalence relation on $X$" instead of on the
  set of Cauchy sequences in $X$, and omits the factor $K$ on the second term as well as
  parentheses on lines 383--384; the formal proof in `equivalence_quasiCauchyEquiv` keeps `K`
  around the sum cleanly.
- **Theorem 7 (`main.tex:432-433`)**: Omits `\lim_{n\to\infty}` on the right-hand side of
  `\lim_{n\to\infty} \|x_n, y_n\| = \|a_n, b_n\|`; formalized as equality of the two limits in
  `tendsto_quasiTwoNorm_pair_congr` and `limUnder_quasiTwoNorm_pair_congr`.
- **Isometric subspace notation (`main.tex:535, 547`)**: Prints "Let $\widehat{X}$ be the subset of
  $X$..." instead of $\widehat{X}_0 \subseteq \widehat{X}$, and "$\widehat{X}_0$ and
  $\widehat{X}$ are isometrics" instead of $\widehat{X}_0$ and $X$; formalized accurately as the
  isometry between `E` and `LinearMap.range (embedCompletion (X := E))` in
  `areIsometricQuasiTwoNormed_range_embedCompletion`.
- **Theorem 3, 7, 9 scope wording (`main.tex:341, 427, 474`)**: Theorems 7 and 9 write "`2`-norm"
  and Theorems 4--6 and 8 write "linear `2`-normed space" while their proofs use the quasi
  `2`-norm constant $K \ge 1$ and Section 2 concerns quasi `2`-normed spaces. All corresponding
  Lean declarations are stated at full `PseudoQuasiTwoNormedSpace ℝ X` generality (or
  `QuasiTwoNormedSpace ℝ E` where injectivity of the embedding is needed).

## Source & Attribution

- **Title**: *A study involving the completion of quasi 2-normed space*
- **Author(s)**: Mehmet Kir, Mehmet Acikgoz
- **Copyright**: Copyright © 2012 Mehmet Kir, Mehmet Acikgoz (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.1319 (`arXiv:1201.1319v1`); DOI: https://doi.org/10.1155/2013/512372; International Journal of Analysis Volume 2013, Article ID 512372, 4 pages
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, examples, solution, and Theorems 1--11 of `main.tex`
(`arXiv:1201.1319v1`) are formalized in `namespace Papers.arxiv_1201_1319`, built on the
canonical shared carriers `NormedSpace.TwoNormedSpace`, `NormedSpace.PseudoQuasiTwoNormedSpace`,
and `NormedSpace.QuasiTwoNormedSpace` (`PaperLib.Analysis.Normed.TwoNormedSpace.{Basic,Examples,Quasi}`).

Four compiled source discrepancies—including the literal global uniform continuity condition in
Section 1, which is vacuous on every quasi `2`-normed space and linear `2`-normed space—are formally
disproved by counterexamples and amended via
`Papers.arxiv_1201_1319.IsBoundedlyUniformlyContinuous` (`IsContinuousAtZeroQuasiTwoNorm` and
`IsUniformlyContinuousOnBoundedQuasiTwoNorm`); see `## Formalization Notes`. Joint satisfiability of
all repaired completion hypotheses is proved on both the complete space
`(EuclideanSpace ℝ (Fin 3), 2 * twoNorm)` and the incomplete infinite-dimensional `K = 2` space
`(ℕ →₀ ℝ, 2 * innerTwoNorm)`.

## Module Overview

- `Papers/arxiv_1201_1319/Basic.lean`: Section 1 definitions and examples (`e3_crossProduct_twoNorm`,
  `twoMulQuasiTwoNormedSpace`), Theorem 1 (`addMulQuasiTwoNormedSpace`), Definitions 2--4,
  Theorem 2, bounded uniform continuity regularity (`IsBoundedlyUniformlyContinuous`), and Theorems
  3--6 and 8.
- `Papers/arxiv_1201_1319/Completion.lean`: Section 2 completion space `QuasiTwoCompletion X`,
  Theorem 7 (`tendsto_quasiTwoNorm_pair_congr`, `limUnder_quasiTwoNorm_pair_congr`), Theorem 9
  (`completionQuasiTwoNorm`, `quasiTwoCompletionPseudoQuasi`), canonical embedding `embedCompletion`,
  Theorem 10 (`denseRange_embedCompletion`, `closure_range_embedCompletion`), and Theorem 11
  (`complete_quasiTwoCompletion`, `complete_quasiTwoCompletion_of_isBoundedlyUniformlyContinuous`).
- `Papers/arxiv_1201_1319/WitnessesAndErrata.lean`: Counterexamples for source discrepancies in
  `## Formalization Notes` and non-vacuity witnesses on `EuclideanSpace ℝ (Fin 3)` and `ℕ →₀ ℝ`.

## Paper-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Definition 1 (`115-143`) | `NormedSpace.TwoNormedSpace`, `not_forall_twoNorm_add_eq` | `2N_4` `=` typo repaired to `≤` |
| Example 1 (`145-161`) | `e3_crossProduct_twoNorm`, `e3_isTwoBanachSpace`, `exists_e3_literalCrossFormula_ne_twoNorm` | Cross-product magnitude repaired |
| Quasi `2`-normed / pseudo `2`-normed (`165-173, 210-213`) | `NormedSpace.QuasiTwoNormedSpace`, `NormedSpace.PseudoQuasiTwoNormedSpace` | Shared canonical carriers |
| Uniform continuity in both variables (`175-208`) | `IsContinuousAtZeroQuasiTwoNorm`, `IsUniformlyContinuousOnBoundedQuasiTwoNorm`, `IsBoundedlyUniformlyContinuous`, `not_globallyUniformlyContinuous_quasiTwoNorm`, `not_globallyUniformlyContinuous_twoNorm` | Literal global condition vacuous; repaired on bounded sets + `(0, 0)` |
| Example 2 & Solution (`215-254`) | `twoMulQuasiTwoNormedSpace` | `‖x, y‖_q = 2 ‖x, y‖`, `K = 2` |
| Theorem 1 (`256-287`) | `addMulQuasiTwoNormedSpace` | `‖x, y‖_q = a ‖x, y‖ + b ‖x, y‖`, `K = a + b ≥ 1` |
| Definition 2 (`289-306`) | `IsQuasiTwoCauchySeq`, `QuasiTwoTendsto`, `IsCompleteQuasiTwoNormed` | Cauchy, convergence, completeness |
| Definition 3 (`308-331`) | `IsQuasiTwoIsometry`, `AreIsometricQuasiTwoNormed` | Isometries and isometric spaces |
| Theorem 2 (`333-338`) | `tendsto_twoNorm_of_cauchySeq` | Directional limit for linear `2`-normed Cauchy sequences |
| Theorem 3 (`340-345`) | `tendsto_quasiTwoNorm_pair_of_cauchySeq` | Exists `lim ‖x_n, y_n‖` under `IsUniformlyContinuousOnBoundedQuasiTwoNorm` |
| Definition 4 (`347-354`) | `QuasiCauchyEquiv` | Equivalence of Cauchy sequences |
| Theorem 4 (`363-390`) | `equivalence_quasiCauchyEquiv` | Equivalence relation |
| Theorem 5 (`392-400`) | `quasiCauchyEquiv_iff_forall_tendsto` | Limit characterization |
| Theorem 6 (`402-409`) | `quasiCauchyEquiv_add`, `quasiCauchyEquiv_smul` | Vector-space compatibility |
| Quotient space `\widehat{X}` (`411-424`) | `QuasiCauchySeq`, `quasiCauchySetoid`, `QuasiTwoCompletion` | Real vector space on equivalence classes |
| Theorem 7 (`426-435`) | `tendsto_quasiTwoNorm_pair_congr`, `limUnder_quasiTwoNorm_pair_congr` | Congruence of pair limits |
| Theorem 8 (`437-455`) | `isQuasiTwoCauchySeq_sub` | Differences of Cauchy sequences are Cauchy |
| Theorem 9 (`457-533`) | `completionQuasiTwoNorm`, `quasiTwoCompletionPseudoQuasi` | Induced pseudo quasi `2`-norm on `QuasiTwoCompletion X` |
| Isometric copy `\widehat{X}_0` (`535-549`) | `embedCompletion`, `isQuasiTwoIsometry_embedCompletion`, `areIsometricQuasiTwoNormed_range_embedCompletion` | Linear isometric embedding onto `LinearMap.range embedCompletion` |
| Theorem 10 (`551-555`) | `quasiTwoTendsto_embedCompletion_of_rep`, `denseRange_embedCompletion`, `closure_range_embedCompletion` | Density of `Set.range embedCompletion` in `QuasiTwoCompletion X` |
| Theorem 11 (`557-633`) | `complete_quasiTwoCompletion`, `complete_quasiTwoCompletion_of_isBoundedlyUniformlyContinuous`, `not_forall_dir_quasiTwoNorm_lt_of_ne` | Completeness of `QuasiTwoCompletion X` via finite dominating set `F` |
| Non-vacuity witnesses | `isBoundedlyUniformlyContinuous_e3_twoMul`, `isCompleteQuasiTwoNormed_e3_twoMul`, `isBoundedlyUniformlyContinuous_finsupp_twoMul`, `not_isCompleteQuasiTwoNormed_finsupp_twoMul`, `not_surjective_embedCompletion_finsupp_twoMul`, `complete_quasiTwoCompletion_finsupp_twoMul` | Joint satisfiability on complete (`E_3`) and incomplete (`ℕ →₀ ℝ`) `K = 2` spaces |

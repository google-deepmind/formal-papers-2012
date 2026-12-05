# Metrics and norms used for obtaining sparse solutions to underdetermined Systems of Linear Equations (`arXiv:1203.4579v2`)

Lean 4 formalization of Sections 1–4 of the paper by Leoni Dalla and George K. Papageorgiou (`arXiv:1203.4579v2`).

## Source & Attribution

- **Title**: *Metrics and norms used for obtaining sparse solutions to underdetermined Systems of Linear Equations*
- **Author(s)**: Leoni Dalla and George K. Papageorgiou
- **Copyright**: Copyright © 2012 Leoni Dalla and George K. Papageorgiou (retained by the authors under CC BY 3.0).
- **Source**: [https://arxiv.org/abs/1203.4579](https://arxiv.org/abs/1203.4579) (`arXiv:1203.4579v2`, submitted `2012-03-20`, last revised `2012-04-21`, DOI: `10.48550/arXiv.1203.4579`).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), canonical URL [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/), legal code [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed without warranties, and this adapted formalization is provided as-is without warranties of any kind (see Sections 5–6 of the CC BY 3.0 legal code at [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1203_4579/*.lean` and `README.md`) is an AI-generated adaptation translated from the LaTeX source of `arXiv:1203.4579v2`. Mathematical definitions, propositions, examples, and boundary refinements have been formalized in Lean 4 using `Mathlib` and `TauCeti`, with statement refinements, compiling counterexamples, and sharp amended statements documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers all formalizable mathematical content in Sections 1–4 of `arXiv:1203.4579v2`. Illustrative geographic travel maps in Section 2 (Figures 1–4) are non-mathematical narrative motivation, while the Hausdorff distance formula in Section 2 is formalized.
- **Boundary refinements**: Four statements in `arXiv:1203.4579v2` admit counterexamples at boundary cases ($r = 1$ and $r = 2$ in Section 3.2, $x, y \in X$ in Definition 8, and $n = 1$ in the discussion of Equation (13) in Section 4). For each, this repository commits both a formal counterexample and the sharp amended theorem; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Lean module | Main mathematical topics |
|:--- |:--- |:--- |
| §§1, 2, 3, 3.1 | [`Metrics.lean`](Papers/arxiv_1203_4579/Metrics.lean) | Support-count non-homogeneity (`hammingNorm`), Hausdorff distance on compact `K, A ⊆ ℝ`, `Papers.arxiv_1203_4579.IsMetricFun` and metric topology, balls/open/closed/bounded sets, discrete metric `Papers.arxiv_1203_4579.DiscreteMetric`, and `PiLp` product $p$-metrics ($1 \le p \le \infty$ vs $0 < p < 1$) |
| §3.2 | [`SparsityMetrics.lean`](Papers/arxiv_1203_4579/SparsityMetrics.lean) | Snowflake metric `Metric.Snowflaking`, $s \to 0^+$ limit ($\sigma_0$), usual `PiLp` monotonicity and unit-ball limit characterizations, `Papers.arxiv_1203_4579.sparsityMetricDist` and `Hamming` isometry ($d_0$), $\mathbb{R}^2$ closed-ball inclusions/limits (plus $r = 1$, $r = 2$ counterexamples and repairs), and mixed metric `WithLp p (Papers.arxiv_1203_4579.DiscreteMetric ℝ × ℝ)` |
| §4 | [`NormedSpaces.lean`](Papers/arxiv_1203_4579/NormedSpaces.lean) | Vector space axioms (`Papers.arxiv_1203_4579.IsVectorSpaceAxioms`), $[0, 1]$ convexity/concavity (plus Def. 8 $x, y \in X$ counterexample), `Papers.arxiv_1203_4579.IsNormFun` and translation-invariant/homogeneous metric correspondence, product $p$-norms, `Papers.arxiv_1203_4579.lpQuasiNorm` homogeneity/convexity/orthant concavity (plus $n = 1$ counterexamples and $n \ge 2$ failures), $d_{(\sigma_s; p)}$ non-homogeneity, and `Papers.arxiv_1203_4579.GaugeSpace` norm equivalence instantiated on `Papers.arxiv_1203_4579.openEllipsoidTwo` |

## Canonical Mathematical Representations

- **Metric products and snowflake spaces**: Cartesian product $p$-metrics use `Mathlib`'s `PiLp p X` and `WithLp p`; the power metric $\sigma_s(x, y) = |x - y|^s$ ($0 < s \le 1$) uses `Metric.Snowflaking ℝ s hs₀ hs₁`; the discrete metric $\sigma_0$ uses `Papers.arxiv_1203_4579.DiscreteMetric`; and the sparsity count $d_0$ is linked isometrically to `Hamming`.
- **$L^p$ monotonicity**: Antitonicity of `‖x‖_p` on finite $\mathbb{R}^n$ (`Papers.arxiv_1203_4579.piLp_real_norm_antitone`) reuses `Real.Lq_le_Lp_of_nonneg` from `TauCeti.Analysis.MeanInequalities`.
- **Minkowski functional equivalence**: The gauge norm equivalence in Section 4 (`Papers.arxiv_1203_4579.GaugeSpace`) equips `(X, ‖·‖_K)` with full `NormedAddCommGroup`, `NormedSpace ℝ`, unit open ball `K`, and a `ContinuousLinearEquiv` `X ≃L[ℝ] GaugeSpace ...`, verified on the concrete non-Euclidean open ellipse `Papers.arxiv_1203_4579.openEllipsoidTwo ⊆ EuclideanSpace ℝ (Fin 2)`.

## Formalization Notes

Notes on statement refinements and boundary clarifications encountered while formalizing `arXiv:1203.4579v2` (Leoni Dalla and George K. Papageorgiou, submitted `2012-03-20`, last revised `2012-04-21`).

### Boundary Refinements

#### 1. Closed-ball behavior in $\mathbb{R}^2$ at $r = 1$ (Section 3.2, Figure 7 discussion)

- **Source location**: Section 3.2, discussion of closed balls in $\mathbb{R}^2$ for $r \in [1, 2)$ (Equation (10) and Figure 7).
- **Note**: For $r \in [1, 2)$, the text states that no subset relation exists between $\widetilde{S}_{s'}(\mathbf{0}, r)$ and $\widetilde{S}_s(\mathbf{0}, r)$ for $0 < s' < s$, and that $\widetilde{S}_s(\mathbf{0}, r)$ decreases toward $\widetilde{S}_0(\mathbf{0}, r)$ as $s \to 0^+$. At the endpoint $r = 1$, strict forward inclusion $\widetilde{S}_{s'}(\mathbf{0}, 1) \subsetneq \widetilde{S}_s(\mathbf{0}, 1)$ holds for all $0 < s' < s \le 1$, because $|x_1|^{s'} + |x_2|^{s'} \le 1$ forces $|x_1|, |x_2| \le 1$ and hence $|x_1|^s + |x_2|^s \le |x_1|^{s'} + |x_2|^{s'} \le 1$. Moreover, $(2, 0)$ lies in $\widetilde{S}_0(\mathbf{0}, 1)$ ($d_0((2, 0), \mathbf{0}) = 1$), yet $d_s((2, 0), \mathbf{0}) = 2^s > 1$ for every $s > 0$, so $(2, 0) \notin \bigcup_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, 1)$.
- **Compiled counterexamples** ([`SparsityMetrics.lean`](Papers/arxiv_1203_4579/SparsityMetrics.lean)):
  - `Papers.arxiv_1203_4579.sparsityClosedBallTwo_ssubset_at_one`:
    `0 < s' → s' < s → sparsityClosedBallTwo s' 1 ⊂ sparsityClosedBallTwo s 1`
  - `Papers.arxiv_1203_4579.not_mem_iUnion_sparsityClosedBallTwo_at_one`:
    `∃ x ∈ discreteClosedBallTwo 1, x ∉ ⋃ s ∈ Set.Ioc 0 1, sparsityClosedBallTwo s 1` (witnessed by `![2, 0]`)
- **Sharp amended statements** ([`SparsityMetrics.lean`](Papers/arxiv_1203_4579/SparsityMetrics.lean)):
  - `Papers.arxiv_1203_4579.sparsityClosedBallTwo_incomparable_of_Ioo_one_two` (incomparability on $1 < r < 2$)
  - `Papers.arxiv_1203_4579.eventually_mem_sparsityClosedBallTwo_iff_of_Ioo_one_two` (eventual membership as $s \to 0^+$ equals $\widetilde{S}_0(\mathbf{0}, r)$ on $1 < r < 2$)

#### 2. Closed-ball union limit in $\mathbb{R}^2$ at $r = 2$ (Section 3.2, Figure 7 discussion)

- **Source location**: Section 3.2, discussion of closed balls in $\mathbb{R}^2$ for $r \in [2, +\infty)$ (Equation (10) and Figure 7).
- **Note**: For $r \in [2, +\infty)$, the text states that $\widetilde{S}_s(\mathbf{0}, r)$ increases as $s$ decreases and satisfies $\widetilde{S}_0(\mathbf{0}, r) = \bigcup_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, r)$. While strict reverse inclusion $\widetilde{S}_s(\mathbf{0}, r) \subsetneq \widetilde{S}_{s'}(\mathbf{0}, r)$ holds for all $r \ge 2$ and $0 < s' < s$, at $r = 2$ the point $(2, 2) \in \widetilde{S}_0(\mathbf{0}, 2) = \mathbb{R}^2$ satisfies $d_s((2, 2), \mathbf{0}) = 2 \cdot 2^s > 2$ for every $s > 0$, so $\bigcup_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, 2) \neq \widetilde{S}_0(\mathbf{0}, 2)$.
- **Compiled counterexample** ([`SparsityMetrics.lean`](Papers/arxiv_1203_4579/SparsityMetrics.lean)):
  - `Papers.arxiv_1203_4579.not_iUnion_sparsityClosedBallTwo_eq_at_two`:
    `(⋃ s ∈ Set.Ioc 0 1, sparsityClosedBallTwo s 2) ≠ discreteClosedBallTwo 2` (witnessed by `![2, 2]`)
- **Sharp amended statements** ([`SparsityMetrics.lean`](Papers/arxiv_1203_4579/SparsityMetrics.lean)):
  - `Papers.arxiv_1203_4579.sparsityClosedBallTwo_ssubset_rev_of_two_le` (strict reverse inclusion for $r \ge 2$)
  - `Papers.arxiv_1203_4579.iUnion_sparsityClosedBallTwo_eq_of_two_lt`
    (`(⋃ s ∈ Set.Ioc 0 1, sparsityClosedBallTwo s r) = discreteClosedBallTwo r` for $r > 2$)

#### 3. Quantifier domain in Definition 8 (Section 4)

- **Source location**: Section 4, Definition 8.
- **Note**: Definition 8 prints that $A \subseteq X$ is convex if for every pair $x, y \in X$ and $t \in [0, 1]$, $tx + (1 - t)y \in A$, quantifying over the ambient vector space $X$ rather than $A$. Taking $x, y \in X$ forces $A = X$; in particular, the convex interval $[0, 1] \subseteq \mathbb{R}$ fails the literal condition at $x = 2, y = 0, t = 1$.
- **Compiled counterexamples** ([`NormedSpaces.lean`](Papers/arxiv_1203_4579/NormedSpaces.lean)):
  - `Papers.arxiv_1203_4579.not_literal_def8_Icc_zero_one`:
    `Convex ℝ (Set.Icc 0 1) ∧ ¬ (∀ x y : ℝ, ∀ t ∈ Set.Icc 0 1, t * x + (1 - t) * y ∈ Set.Icc 0 1)`
  - `Papers.arxiv_1203_4579.literal_def8_eq_univ`: any `A ⊆ X` satisfying the ambient-space quantifier equals `Set.univ`
- **Sharp amended statement** ([`NormedSpaces.lean`](Papers/arxiv_1203_4579/NormedSpaces.lean)):
  - `Papers.arxiv_1203_4579.convex_iff_forall_mem_Icc` (quantifying over $x, y \in A$)

#### 4. Non-convexity and triangle-inequality failure of $f_p$ at $n = 1$ (Section 4, Equation (13))

- **Source location**: Section 4, Equation (13) and Figures 9–10 (continuing Section 3.2's standing convention $\mathbb{R}^n\ (n \ge 1)$).
- **Note**: The text states that $f_p(\mathbf{x}) = (\sum_{i=1}^n |x_i|^p)^{1/p}$ is convex only for $p \ge 1$, and that for $0 < p < 1$ the triangle inequality fails and closed balls are not convex. In dimension $n = 1$, however, $f_p(x) = |x_1|$ for every $p > 0$, so for $0 < p < 1$ on $\mathbb{R}^1$ it satisfies the triangle inequality, is convex on $\mathbb{R}^1$, and has convex closed balls.
- **Compiled counterexamples** ([`NormedSpaces.lean`](Papers/arxiv_1203_4579/NormedSpaces.lean)):
  - `Papers.arxiv_1203_4579.lpQuasiNorm_fin_one_eq_abs` (`lpQuasiNorm 1 p x = |x 0|` for `p > 0`)
  - `Papers.arxiv_1203_4579.lpQuasiNorm_fin_one_add_le` (triangle inequality on `Fin 1 → ℝ` for `p > 0`)
  - `Papers.arxiv_1203_4579.convexOn_lpQuasiNorm_fin_one` (convexity on `Fin 1 → ℝ` for `p > 0`)
  - `Papers.arxiv_1203_4579.convex_closedBall_lpQuasiNorm_fin_one` (closed-ball convexity on `Fin 1 → ℝ` for `p > 0`)
- **Sharp amended statements** ([`NormedSpaces.lean`](Papers/arxiv_1203_4579/NormedSpaces.lean)):
  - `Papers.arxiv_1203_4579.not_triangle_lpQuasiNorm_of_lt_one` (triangle failure for `2 ≤ n` and `0 < p < 1`)
  - `Papers.arxiv_1203_4579.not_convexOn_lpQuasiNorm_of_lt_one` and `Papers.arxiv_1203_4579.convexOn_lpQuasiNorm_univ_iff` (convexity iff `1 ≤ p` for `2 ≤ n` and `0 < p`)
  - `Papers.arxiv_1203_4579.not_convex_closedBall_lpQuasiNorm_of_lt_one` (closed-ball non-convexity for `2 ≤ n`, `0 < p < 1`, `0 < r`)

### Routine Standing Hypotheses

The following minor wording conventions are handled directly by standard explicit hypotheses in the formal statements:

- In Section 3, the closed-ball display for $\sigma_0$ writes $0 < r < 1$ and $r \ge 1$ (matching open balls with $r > 0$), while Definition 3 permits $r \ge 0$; `Papers.arxiv_1203_4579.closedBall_discreteMetric` covers the full range $0 \le r$ (`{x₀}` for $0 \le r < 1$).
- In Section 3.1 (Footnote 4), failure of the triangle inequality for $d_p$ when $0 < p < 1$ requires at least two distinct nontrivial coordinate spaces (`Papers.arxiv_1203_4579.not_triangle_piLp_of_lt_one`); for $n = 1$, `Papers.arxiv_1203_4579.triangle_piLp_fin_one_of_pos` satisfies the triangle inequality.

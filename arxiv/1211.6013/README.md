# Online Stochastic Optimization with Multiple Objectives (`arXiv:1211.6013v1`)

## Source & Attribution

- **Title**: *Online Stochastic Optimization with Multiple Objectives*
- **Author(s)**: Mehrdad Mahdavi, Tianbao Yang, Rong Jin
- **Copyright**: Copyright © 2012 Mehrdad Mahdavi, Tianbao Yang, Rong Jin (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1211.6013 (`arXiv:1211.6013v1`); arXiv cs.LG (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Mehrdad Mahdavi, Tianbao Yang, and Rong Jin, *Online Stochastic Optimization with Multiple Objectives* (`arXiv:1211.6013v1`), covering all theoretical definitions, reductions, primal-dual saddle-point convergence theorems, and dual multiplier bounds in Sections 2–4:

1. **Problem Setup and Algorithm 1 (`Defs.lean`)**: Defines the primal Hilbert-space ball $\mathcal{B} = \{w \in H : \|w\| \le R\}$, the dual box $[0, \lambda_1^0] \times \cdots \times [0, \lambda_m^0]$ and its radius $D = (\sum_{i=1}^m (\lambda_i^0)^2)^{1/2}$, the probability simplex $\Delta_m$, the constrained multi-objective problem (Eq. (1)), the expected and stochastic Lagrangians (Eq. (2)), saddle points (Eqs. (3)–(4)), the max-constraint Lagrangian (Eq. (7)), Algorithm 1's projected primal-dual updates, and the Hilbert metric-projection descent inequality.
2. **Reduction to Online Convex Optimization with Long-Term Constraints (`ReductionAnalysis.lean`)**: Formalizes Section 3, proving that any online convex optimization algorithm achieving $O(\sqrt{N})$ regret and $O(N^{3/4})$ cumulative constraint violation on the empirical constraint domain $\widehat{\mathcal{B}}$ yields $O(N^{-1/4})$ per-step violation without requiring uniform convergence (Assumption 1), and constructs an explicit separable Hilbert-space (`lp (fun _ : ℕ ↦ ℝ) 2`) counterexample showing uniform convergence can fail with constant gap $1$.
3. **Saddle-Point KKT Properties and One-Step Gap Bounds (`SaddleGapBounds.lean`)**: Proves feasibility, complementary slackness, and primal optimality of saddle points of $\bar{\mathcal{L}}$, derives objective regret and constraint violation bounds from ergodic saddle-point gaps, and establishes the one-step projected-gradient inequality with the martingale-difference error decomposition.
4. **High-Probability Convergence Rates (`HighProbabilityConvergence.lean`)**: Telescopes the one-step primal-dual inequality over $T$ rounds, applies Azuma-Hoeffding martingale concentration (Eq. (6)), proves the $O(1/\sqrt{T})$ high-probability regret and constraint-violation guarantees of Theorem 1 with the exact Azuma diameter $4G(R+D)$, and proves the sharpened exact zero-violation guarantee of Theorem 2 under constraint tightening.
5. **Max-Lagrangian Equivalence and Interior KKT Stationarity (`MaxLagrangianEquivalence.lean`)**: Establishes the simplex-maximum identity, proves the exact bidirectional correspondence between the multi-multiplier saddle-point problem (Eq. (2)), the simplex-weighted Lagrangian (Proposition 1), and the single-multiplier max-constraint Lagrangian (Eq. (7)) via geometric Hahn-Banach separation, and derives interior KKT stationarity.
6. **Proposition 1 and Dual Multiplier Upper Bounds (`DualMultiplierBounds.lean`)**: Formalizes Proposition 1 as an unconditional convex saddle-point correspondence (`proposition_1_correspondence`) together with its uniqueness equality (`max_lagrangian_dual_eq_sum_of_unique`), Assumption 3, the direct multiplier upper bounds $\lambda_a \le L / \tau$ and $\sum_{i=1}^m \lambda_i^* \le L / \tau$ (`max_lagrangian_dual_le_of_isMaxSaddlePoint`, `dual_multiplier_bound`, `dual_multiplier_bound_of_isSaddlePoint`) without any uniqueness or isolated-constraint hypothesis, and verification of Assumption 2 from Lipschitz gradient and constraint bounds.
7. **Counterexamples and Joint Non-Vacuity Witness (`ErrataAndWitnesses.lean`)**: Provides concrete counterexamples on canonical Euclidean spaces documenting the four analytical refinements in Theorems 1 and 2 and Proposition 1 (see `## Formalization Notes` below), alongside a 2D non-degenerate witness jointly satisfying all problem and regularity assumptions.

## Module Map

- `Papers/arxiv_1211_6013.lean`: Root export umbrella importing all modules below.
- `Papers/arxiv_1211_6013/Defs.lean`: Domains, Lagrangians, saddle points, Algorithm 1 iterates, and Hilbert projection inequality.
- `Papers/arxiv_1211_6013/ReductionAnalysis.lean`: Section 3 reduction analysis and Hilbert-space uniform-convergence counterexample (Assumption 1).
- `Papers/arxiv_1211_6013/SaddleGapBounds.lean`: KKT properties of saddle points (Eqs. (2)–(4)) and one-step gap bounds.
- `Papers/arxiv_1211_6013/HighProbabilityConvergence.lean`: Telescoping gap inequality, Azuma-Hoeffding bound (Eq. (6)), Theorem 1, and sharpened Theorem 2.
- `Papers/arxiv_1211_6013/MaxLagrangianEquivalence.lean`: Simplex-weighted and max-constraint Lagrangian equivalence (Eq. (7), Proposition 1) and interior KKT stationarity.
- `Papers/arxiv_1211_6013/DualMultiplierBounds.lean`: Proposition 1, Assumption 3, unconditional multiplier bounds $\lambda_a \le L/\tau$ and $\sum_{i=1}^m \lambda_i^* \le L/\tau$, and Assumption 2 verification.
- `Papers/arxiv_1211_6013/ErrataAndWitnesses.lean`: Counterexamples for Theorems 1 and 2 and Proposition 1, plus 2D joint non-vacuity witness.

## Formalization Notes

Section 5 of `arXiv:1211.6013v1` (*Conclusion and Open Questions*) is a brief prose conclusion discussing open questions on smoothness and strong convexity, with no formal theorems or proofs.

Four statements in `arXiv:1211.6013v1` admit explicit counterexamples under their literal preprint wording and are formalized together with their concrete counterexamples (`ErrataAndWitnesses.lean`) and sharp repaired statements (`MaxLagrangianEquivalence.lean`, `DualMultiplierBounds.lean`, `HighProbabilityConvergence.lean`):

1. **Azuma–Hoeffding martingale-difference constant in Theorem 1 (Eq. (5))**:
   The preprint sets $\mu(\delta) = \sqrt{2} G \sqrt{R^2 + D^2} + 2 G (R + D) \sqrt{2 \ln(1/\delta)}$ by bounding the martingale-difference increments $d_t = \langle w_t - w, \nabla_w \bar{\mathcal{L}}(w_t, \lambda_t) - \nabla_w \mathcal{L}_t(w_t, \lambda_t) \rangle - \langle \lambda_t - \lambda, \nabla_\lambda \bar{\mathcal{L}}(w_t, \lambda_t) - \nabla_\lambda \mathcal{L}_t(w_t, \lambda_t) \rangle$ by $G(R+D)$ (Azuma range $2G(R+D)$). Because $\|w_t - w\| \le 2R$ and $\|\nabla_w \bar{\mathcal{L}} - \nabla_w \mathcal{L}_t\| \le 2G$ (and analogously for the dual term), the tight increment bound is $|d_t| \le 4G(R+D)$, giving $4 G (R + D) \sqrt{2 \ln(1/\delta)}$.
   - Counterexample: `Papers.arxiv_1211_6013.errata_martingale_diff_factor_counterexample` ($R = 1$, $m = 0$, $G = 1$, attaining $|d_t| = 4 > 2 = 2G(R+D)$).
   - Repaired theorem: `Papers.arxiv_1211_6013.rateBound`, `Papers.arxiv_1211_6013.abs_martingaleDiffTerm_le`, and `Papers.arxiv_1211_6013.theorem_1`.

2. **Non-monotonicity of optimal dual multipliers under constraint tightening in Theorem 2**:
   In the proof of Theorem 2, tightening $\gamma_i$ to $\hat{\gamma}_i = \gamma_i - \frac{\mu(\delta)}{\theta\sqrt{T}}$ is claimed to satisfy $\tilde{\lambda}_i^* \le \lambda_i^*$, so that $\lambda_i^0 \ge \lambda_i^* + \theta$ would imply $\lambda_i^0 \ge \tilde{\lambda}_i^* + \theta$. However, tightening a convex constraint can strictly increase the optimal dual multiplier ($\tilde{\lambda}_i^* > \lambda_i^*$).
   - Counterexample: `Papers.arxiv_1211_6013.errata_tightened_multiplier_monotonicity_counterexample` ($\bar{f}_0(w) = \frac{1}{2}(w_0 - 1)^2$, $\bar{f}_1(w) = w_0$, $\gamma_1 = 0 \to -\varepsilon$, where $\lambda_1^* = 1 < 1 + \varepsilon = \tilde{\lambda}_1^*$).
   - Repaired theorem: `Papers.arxiv_1211_6013.theorem_2_repaired` explicitly assumes $\tilde{\lambda}_i^* + \theta \le \lambda_i^0$ for the tightened saddle point (automatically satisfied whenever $\lambda_i^0 \ge L/\tau + \theta$ under Assumption 3).

3. **Tightened gradient bound $G'$ and objective multiplier factor in Theorem 2**:
   Defining $\hat{\gamma}_i = \gamma_i - \frac{\mu(\delta)}{\theta\sqrt{T}}$ with the un-tightened constant $G$ fails to cancel the $+\mu'(\delta)/\sqrt{T}$ violation term when $G' > G$, and the objective-gap reduction through $\tilde{w}_*$ contributes $\sum_{i=1}^m (\lambda_i^* / \theta) \frac{\mu'(\delta)}{\sqrt{T}}$, which requires the factor $1 + (\sum_{i=1}^m \lambda_i^0)/\theta$ rather than $1 + \sum_{i=1}^m \lambda_i^0$ when $\theta < 1$.
   - Counterexample: `Papers.arxiv_1211_6013.errata_theorem2_tightening_gap_counterexample`.
   - Repaired theorem: `Papers.arxiv_1211_6013.tightenedThreshold` and `Papers.arxiv_1211_6013.theorem_2_repaired`.

4. **Non-unique optimal dual multipliers in Proposition 1**:
   Proposition 1 states that an optimal dual solution $\lambda_a$ of (7) and optimal dual multipliers $\lambda_*^i$ of (2) satisfy $\lambda_a = \sum_{i=1}^m \lambda_*^i$, treating the optimal dual solutions as unique. When multiple constraints are active at $w_*$ with non-unique dual optima, an arbitrary saddle point $(w_*, \lambda_a)$ of (7) and an arbitrary saddle point $(w_*, \lambda_*)$ of (2) need not satisfy $\lambda_a = \sum_{i=1}^m \lambda_*^i$, even for strictly convex smooth objectives with interior optimum, strict Slater feasibility, and Assumption 3. What holds unconditionally under convexity is the exact set correspondence between optimal dual multipliers of (7), sums $\sum_{i=1}^m \lambda_*^i$ over saddle points of (2), and simplex-weighted saddle points; equality $\lambda_a = \sum_{i=1}^m \lambda_*^i$ holds whenever $\lambda_a$ is unique, and the Section 4.2 upper bound $\sum_{i=1}^m \lambda_*^i \le L/\tau$ holds directly for every interior saddle point without any uniqueness hypothesis.
   - Counterexample: `Papers.arxiv_1211_6013.errata_prop1_nonunique_saddle_counterexample` ($\bar{f}_0(w) = \frac{1}{2}(w_0 - 1)^2$, $\bar{f}_1(w) = w_0$, $\bar{f}_2(w) = 2 w_0$, $\gamma_1 = \gamma_2 = 0$, $R = 2$, $w_* = 0$, $\tau = 1$, where $\lambda_a = 1/2$ is optimal for (7) and $\lambda_* = (1, 0)$ is optimal for (2), giving $\lambda_a = 1/2 \ne 1 = \sum_i \lambda_*^i$).
   - Exact correspondence & direct bounds: `Papers.arxiv_1211_6013.isMaxSaddlePoint_iff_exists_isSaddlePoint`, `Papers.arxiv_1211_6013.isMaxSaddlePoint_iff_exists_isSimplexSaddlePoint`, `Papers.arxiv_1211_6013.proposition_1_correspondence`, `Papers.arxiv_1211_6013.max_lagrangian_dual_eq_sum_of_unique`, and `Papers.arxiv_1211_6013.dual_multiplier_bound_of_isSaddlePoint`.

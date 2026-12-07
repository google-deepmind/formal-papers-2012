# Formalization of `arXiv:1211.4665v1` — Decentralized Joint Admission Control and Beamforming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Read against compiled TeX source `asilomar_revised_v2.tex` (`arXiv:1211.4665v1`, Hoi-To Wai and Wing-Kin Ma, *A Decentralized Method for Joint Admission Control and Beamforming in Coordinated Multicell Downlink*).

### 1. Rank-One vs. Rank-At-Most-One Constraint in `\eqref{eq:mcadm_l1e}` (`asilomar_revised_v2.tex:373, 382`)

- **Source location**: `asilomar_revised_v2.tex`, line 373 (`\eqref{eq:mcadm_l1e}`) and line 382.
- **Note**: In the $\ell_0$ JACoB formulation `\eqref{eq:mcadm}`, constraint `\eqref{eq:mcadm_l1e}` is written as $\mathrm{rank}(\bm{W}_q) = 1$ for all $q \in \{1, \dots, KM\}$, and line 382 states that $\bm{W}_q \succeq \bm{0}$ and $\mathrm{rank}(\bm{W}_q) = 1$ are equivalent to $\bm{W}_q = \bm{w}_q \bm{w}_q^H$. When user $q$ is not admitted in a congested system (the primary regime of interest in Section 3), the corresponding beamforming vector is $\bm{w}_q = \bm{0}$, yielding $\bm{W}_q = \bm{0} \bm{0}^H = \bm{0}$, which is positive semidefinite of rank $0$ rather than rank $1$. Requiring strict equality $\mathrm{rank}(\bm{W}_q) = 1$ would exclude $\bm{W}_q = \bm{0}$ and force unadmitted users to transmit nonzero power. Elsewhere in the paper (Proposition 1 at line 417 and Proposition 2 at line 525), the rank-one cone condition is stated as $\mathrm{rank}(\bm{W}_q^\star) \le 1$.
- **Compiling witness & formalization treatment**:
  - `Papers.arxiv_1211_4665.rankOneOuter_zero_rank_ne_one` (`Papers/arxiv_1211_4665/Centralized.lean`) verifies on `Matrix (Fin 2) (Fin 2) ℂ` that `(rankOneOuter 0).PosSemidef` holds while `(rankOneOuter 0).rank = 0`.
  - `Papers.arxiv_1211_4665.isRankOneCone_iff_exists_outer` (`Papers/arxiv_1211_4665/Centralized.lean`) establishes the exact equivalence `W.PosSemidef ∧ W.rank ≤ 1 ↔ ∃ w, W = rankOneOuter w`, and `IsJacobL0Feasible` (`Papers/arxiv_1211_4665/Defs.lean`) uses the sharp condition `(W q).rank ≤ 1`.

## Source & Attribution

- **Title**: *A Decentralized Method for Joint Admission Control and Beamforming in Coordinated Multicell Downlink*
- **Author(s)**: Hoi-To Wai, Wing-Kin Ma
- **Copyright**: Copyright © 2012 Hoi-To Wai, Wing-Kin Ma (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1211.4665 (`arXiv:1211.4665v1`); arXiv cs.IT (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical definitions, optimization formulations, and theoretical results of Hoi-To Wai and Wing-Kin Ma, *A Decentralized Method for Joint Admission Control and Beamforming in Coordinated Multicell Downlink* (`arXiv:1211.4665v1`, compiled TeX source `asilomar_revised_v2.tex`).

All formalized statements and proofs in Sections 2–4 are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Section 5 of the paper reports Monte Carlo simulation experiments (Figures 1–2 and Table 1) rather than mathematical theorems and lies outside the scope of formal proof.

## Module Structure

### Paper Formalization (`namespace Papers.arxiv_1211_4665`)

- **`Papers/arxiv_1211_4665.lean`**: Umbrella module re-exporting all submodules below.
- **`Papers/arxiv_1211_4665/Defs.lean`**:
  - Multicell MISO downlink system model (`Section 2`): per-cell user partition `cellUsers`, equal-cell-size partition predicate `IsEqualCellPartition`, received signal-to-interference-and-noise ratio `sinr` (`\eqref{eq:sinr}`), and coordinated beamforming feasibility `IsCoBFFeasible` (`\eqref{eq:mcbf}`).
  - JACoB formulations (`Section 3.1`): combinatorial user admission `IsAdmittedSubset` and optimality `IsJacobCombinatorialOptimal`, rank-one outer product `rankOneOuter`, rank-one PSD cone `IsRankOneCone`, noise-normalized channel matrix `channelMat`, linearized SINR residual `sinrResidual` (`\eqref{eq:equiv}`), $\ell_0$ formulation `IsJacobL0Feasible` / `jacobL0Obj` (`\eqref{eq:mcadm}`), $\ell_1$-SDR formulation `IsJacobL1Feasible` / `jacobL1Obj` (`\eqref{eq:mcadm_l1}`), and eliminated-`t` objective `jacobElimL1Obj` (`\eqref{eq:mcadm_bcd}`).
  - Smooth Huber approximation and decentralized BCD (`Section 3.2`): one-sided Huber function `oneSidedHuber`, Huber-smoothed objective `jacobHuberObj` (`\eqref{eq:mcadm_huber}`), per-BS feasible set `bsFeasibleSet`, backhaul broadcast scalars `backhaulScalar`, local residual `bcdBlockResidual`, and per-BS BCD subproblem `IsBcdSubproblemFeasible` / `bcdSubproblemObj` (`\eqref{eq:mcadm_bcd_1}`).
  - Closed-form prescreening matrix `prescreenMat` (`Section 4`, `\eqref{eq:prescreen}`).
- **`Papers/arxiv_1211_4665/Centralized.lean`**:
  - Linearized SINR equivalence `sinr_ge_iff_sinrResidual_nonpos` (`\eqref{eq:equiv}`) and rank-one PSD cone characterization `isRankOneCone_iff_exists_outer`.
  - Combinatorial JACoB equivalence `isAdmittedSubset_iff_exists_jacobL0Feasible` and exact $\ell_0$ penalty equivalence `jacobL0_exact_penalty` for $0 < \epsilon < 1 / \sum_{i=1}^M P_{\max,i}$.
  - Epigraph elimination equivalence `isMinOn_jacobL1_iff_jacobElimL1` between `\eqref{eq:mcadm_l1}` and `\eqref{eq:mcadm_bcd}`.
  - Constructive PSD rank-one reduction `rankOneReduction_psd`, **Proposition 1** (`jacobL1_optimal_rank_le_one`: every global minimizer of `\eqref{eq:mcadm_l1}` for $\epsilon > 0$ satisfies $\mathrm{rank}(\bm{W}_q^\star) \le 1$ for all $q$), and unicast beamformer recovery `jacobL1_beamformer_recovery`.
- **`Papers/arxiv_1211_4665/Decentralized.lean`**:
  - Differentiability, convexity, and epigraph reformulation of `oneSidedHuber` (`oneSidedHuber_hasDerivAt`, `oneSidedHuber_convexOn`, `oneSidedHuber_epigraph_eq`).
  - Per-BS backhaul scalar decomposition (`sinrResidual_eq_sum_backhaulScalar`, `sinrResidual_updateBlock_eq_bcdBlockResidual`) and epigraph equivalence `bcdSubproblem_equiv_block_huber` for `\eqref{eq:mcadm_bcd_1}`.
  - Convexity and Fréchet differentiability of `jacobHuberObj` (`jacobHuberObj_convexOn`, `jacobHuberObj_differentiable`) and nonemptiness, convexity, and compactness of `bsFeasibleSet` (`bsFeasibleSet_nonempty`, `bsFeasibleSet_convex`, `bsFeasibleSet_isCompact`).
  - **Fact 1** (`bcd_exists_clusterPt`, `bcd_clusterPt_isMinOn`): existence and global SDR optimality of cluster points of cyclic BCD iterates for `\eqref{eq:mcadm_huber}`, deduced from Grippo and Sciandrone (2000), Proposition 6.
  - **Proposition 2** (`bcd_update_optimal_rank_le_one`, `bcd_epigraph_subproblem_optimal_rank_le_one`): every optimal solution of the $i$-th BS BCD update subproblem for $\epsilon > 0$ satisfies $\mathrm{rank}(\bm{W}_m^\star) \le 1$ for all $m \in \mathcal{K}_i$.
- **`Papers/arxiv_1211_4665/Deflation.lean`**:
  - Trace duality identity `sum_sinrResidual_add_eps_trace_eq` and one-sided Huber tangent lower bound `oneSidedHuber_ge_sub_half`.
  - **Fact 2** (`prescreen_implies_zero_optimal_l1`, `prescreen_implies_zero_optimal_huber`, `prescreen_posDef_implies_zero_unique_huber`): prescreening condition $\bm{\Phi}_q \succeq \bm{0}$ guaranteeing global optimality of the trivial zero solution $\bm{W}_q = \bm{0}$ for `\eqref{eq:mcadm_l1}` and `\eqref{eq:mcadm_huber}`, and unique optimality when $\bm{\Phi}_q \succ \bm{0}$.
  - Prescreening and deflation step operators (`minEigenvaluePrescreen`, `prescreenStep`, `deflationStep`), termination soundness (`deflation_termination_sound`), and concrete $M = 2, N = 2, K = 2$ non-vacuity witnesses (`nonvacuity_jacob_admitted_example`, `nonvacuity_prescreen_example`).

### Reusable Library Theory

- **`PaperLib/Optimization/FirstOrder/BlockCoordinateDescent.lean`** (`namespace Optimization`):
  - General convergence theory for cyclic block coordinate descent (`Optimization.IsCyclicBlockCoordinateSequence`) of a convex, Fréchet-differentiable objective over a finite Cartesian product of compact convex sets in real normed spaces (`Optimization.BlockCoordinateDescent.isMinOn_of_mapClusterPt`, `Optimization.BlockCoordinateDescent.exists_globalMinimizer_of_cyclicBCD`), following Grippo and Sciandrone (*Operations Research Letters* 26 (2000), 127–136, Proposition 6).

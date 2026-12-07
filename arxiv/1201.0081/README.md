# Resource Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hao Zhang, Yuan Liu, and Meixia Tao, *"Resource Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks"* (`arXiv:1201.0081v1`).

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing the compiled source `tao_WCL2011-0170.tex` (`arXiv:1201.0081v1`: Hao Zhang, Yuan Liu, and Meixia Tao, *"Resource Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks"*), together with compiling Lean counterexamples on physical TDD-reciprocal networks and the amended statements formalized in Lean 4.

---

### 1. Omitted Subcarrier-Assignment Indicators $\rho_{u,k,i,j}$ in the Lagrangian (Section III, Eq. (7))

- **Source location (`arXiv:1201.0081v1`)**: `tao_WCL2011-0170.tex:254-259` (Section III, Eq. (7)).
- **Note**: Comparing the primal objective in Eq. (5) (`tao_WCL2011-0170.tex:217-228`) with the Lagrangian in Eq. (7) (`tao_WCL2011-0170.tex:254-259`), Eq. (7) omits the binary subcarrier-assignment indicators $\rho_{u,k,i,j}$ inside the weighted sum-rate term:
  $$L_{\text{lit}}(\boldsymbol{p}, \boldsymbol{\rho}, \boldsymbol{\lambda}) = \sum_{u=1}^M w_u \sum_{k=1}^K \sum_{i=1}^N \sum_{j=1}^N R_{u,k,i,j}(p_{k,u,j}) + \sum_{k=1}^K \lambda_k \left(P_k - \sum_{u=1}^M \sum_{j=1}^N p_{k,u,j}\right).$$
  Because $p_{k,u,j}$ is indexed by $(k, u, j)$ rather than the incoming MAC subcarrier $i$, omitting $\rho_{u,k,i,j}$ sums $R_{u,k,i,j}(p_{k,u,j})$ across all $i \in \{1, \dots, N\}$ whenever $p_{k,u,j} > 0$, even though at most one MAC subcarrier $i$ is paired with $(u, k, j)$ under Eqs. (2)–(3) (`tao_WCL2011-0170.tex:194-199`). Consequently, $L_{\text{lit}}(\boldsymbol{p}, \boldsymbol{\rho}, \boldsymbol{\lambda})$ does not decompose into Eqs. (8)–(9) (`tao_WCL2011-0170.tex:278-288`) and the unnumbered dual-function display (`tao_WCL2011-0170.tex:332-336`, where $\rho_{u,k,i,j}$ is restored), and can strictly exceed the dual function $g(\boldsymbol{\lambda})$ at primal feasible points $(\boldsymbol{p}, \boldsymbol{\rho})$.
- **Compiling Lean counterexample**: `errata_paperLagrangian_counterexample` in [`QuarticKKT.lean`](Papers/arxiv_1201_0081/QuarticKKT.lean) on the physical TDD-reciprocal network `lagrangianCounterexampleNet` ($M = 1, K = 1, N = 2$, unit channel coefficients, unit BS/MS powers, $P_0 = 1$, $w_0 = 2$) at $\lambda_0 = 1$: the true dual value satisfies $g(1) \le 1$, whereas for the primal feasible choice $\rho_{0,0,0,0} = 1$ (all other $\rho_{u,k,i,j} = 0$) and $p_{0,0,0} = 1, p_{0,0,1} = 0$, the literal Eq. (7) expression (`paperLagrangian`) evaluates to $4 \log_2(5/4) > 1 \ge g(1)$.
- **Formalized statement**: `lagrangian` restores the multiplier $\rho_{u,k,i,j}$ in every term of the quadruple sum (matching Eq. (5)), restoring the additive decomposition `lagrangian_eq_sum_pairLagrangian` (Eqs. (8)–(9) and the unnumbered dual-function display at `tao_WCL2011-0170.tex:332-336`) and weak duality `weightedSumRate_le_dualFunction`.

---

### 2. Missing $(1 + p_{u,k,i}|f_{u,k,i}|^2)$ and $(1 + p_{b,k,i}|h_{b,k,i}|^2)$ Factors and Boundary Branch in the KKT Quartic Coefficients (Section III-A, Eq. (10))

- **Source location (`arXiv:1201.0081v1`)**: `tao_WCL2011-0170.tex:294-318` (Section III-A, Eq. (10) at `tao_WCL2011-0170.tex:297-299` and the unnumbered coefficient display on p. 2 at `tao_WCL2011-0170.tex:306-322`).
- **Note**: In Eq. (1) (`tao_WCL2011-0170.tex:172-180`), writing $\alpha = p_{u,k,i}|f_{u,k,i}|^2$, $\beta = |h_{k,b,j}|^2$, $\gamma = p_{b,k,i}|h_{b,k,i}|^2$, $\delta = |f_{k,u,j}|^2$, and $m = m_{u,k,i} = 1 + \gamma + \alpha$, the two rational arguments inside $\frac{1}{2}\log_2(\cdot)$ satisfy
  $$1 + \frac{\alpha \beta p}{\beta p + m} = \frac{(1 + \alpha)\beta p + m}{\beta p + m}, \qquad 1 + \frac{\gamma \delta p}{\delta p + m} = \frac{(1 + \gamma)\delta p + m}{\delta p + m}.$$
  Differentiating with respect to $p \ge 0$ therefore produces
  $$\frac{\partial R_{u,k,i,j}}{\partial p} = \frac{1}{2 \ln 2} \left( \frac{\alpha \beta m}{((1 + \alpha)\beta p + m)(\beta p + m)} + \frac{\gamma \delta m}{((1 + \gamma)\delta p + m)(\delta p + m)} \right).$$
  The unnumbered coefficient formulas on p. 2 (`tao_WCL2011-0170.tex:311-316`) omit the factors $(1 + \alpha) = 1 + p_{u,k,i}|f_{u,k,i}|^2$ and $(1 + \gamma) = 1 + p_{b,k,i}|h_{b,k,i}|^2$ multiplying $|h_{k,b,j}|^2 p$ and $|f_{k,u,j}|^2 p$ in the expanded denominator (giving $a, b, c, d$ coefficients without the $(1 + \alpha)$ and $(1 + \gamma)$ terms, while $e$ at $p = 0$ is unaffected). In addition, Eq. (10) states that $p^*_{k,u,j}(\lambda_k)$ is a nonnegative real root of the quartic without noting the boundary case $w_u \frac{\partial R_{u,k,i,j}}{\partial p}(0) \le \lambda_k$ (equivalently $e \ge 0$), where the unique maximizer over $p \ge 0$ is $p^*_{k,u,j}(\lambda_k) = 0$ and the quartic has no nonnegative root whenever $e > 0$.
- **Compiling Lean counterexample**: `errata_paperQuartic_counterexample` in [`QuarticKKT.lean`](Papers/arxiv_1201_0081/QuarticKKT.lean) on the physical TDD-reciprocal network `quarticCounterexampleNet` ($M = K = N = 1$, unit channels, unit BS/MS powers, $P_0 = 1$, $w_0 = 1$) at $\lambda_0 = \frac{3}{20 \ln 2} > 0$: the unique maximizer of the per-tuple Lagrangian over $p \ge 0$ is $p^* = 1$ (a root of the repaired quartic `quarticPoly`), whereas the literal polynomial `paperQuarticPoly` from `tao_WCL2011-0170.tex:311-316` evaluates to $-\frac{32}{5} \ne 0$ at $p = 1$, and every nonnegative root $p_{\text{paper}} \ge 0$ of `paperQuarticPoly` satisfies $p_{\text{paper}} \ne 1$ and achieves strictly smaller per-tuple Lagrangian value than $p^* = 1$.
- **Formalized statement**: `quarticPoly` (`quarticA`, `quarticB`, `quarticC`, `quarticD`, `quarticE`) restores the exact $(1 + \alpha)$ and $(1 + \gamma)$ denominator factors, and `isMaxOn_pairLagrangian_iff_quartic` / `optPairPower` establish the complete KKT equivalence over $p \ge 0$: either $(p = 0 \text{ and } e \ge 0)$ or $(p > 0 \text{ and } a p^4 + b p^3 + c p^2 + d p + e = 0)$.

---

### 3. Notation Overloading in the Dual Subgradient and Update Direction/Projection (Section III-B, Eq. (16) and Line 420)

- **Source location (`arXiv:1201.0081v1`)**: `tao_WCL2011-0170.tex:413-420` (Section III-B, Eq. (16) and inline dual update at `tao_WCL2011-0170.tex:420`).
- **Note**: Eq. (16) writes the dual subgradient component for relay $k$ as
  $$\Delta \lambda_k = P_k - \sum_{u=1}^M \sum_{j=1}^N p^*_{k,u,j}(\lambda_k).$$
  Section III (`tao_WCL2011-0170.tex:236-239`) already specifies $p_{k,u,j} = 0$ on inactive pairs in $\mathcal{P}(\boldsymbol{\rho})$, under which Eq. (16) yields a valid subgradient; however, the symbol $p^*_{k,u,j}(\lambda_k)$ is overloaded with the unmasked per-tuple maximizer from Eq. (10) (evaluated before selecting the active user-relay pair $(u^*, k^*)_{i,j}$ and subcarrier matching $\boldsymbol{\rho}^*$ in Eqs. (12)–(14), `tao_WCL2011-0170.tex:358-373`), so summing the unmasked Eq. (10) powers without masking by $\rho^*_{u,k,i,j}$ violates the subgradient inequality. Furthermore, `tao_WCL2011-0170.tex:420` writes the dual update for minimizing the convex dual function $g(\boldsymbol{\lambda})$ over $\boldsymbol{\lambda} \succeq 0$ (Eq. (15), `tao_WCL2011-0170.tex:404-407`) as
  $$\boldsymbol{\lambda}^{(l+1)} = \boldsymbol{\lambda}^{(l)} + \omega^{(l)} \Delta \boldsymbol{\lambda}^{(l)}$$
  without nonnegativity projection onto $\boldsymbol{\lambda} \succeq 0$, which steps in the ascent direction $+\Delta \boldsymbol{\lambda}$ rather than projected subgradient descent $\lambda_k^{(l+1)} = \max\bigl(0,\, \lambda_k^{(l)} - \omega^{(l)} d_k^{(l)}\bigr)$ (since $g(\boldsymbol{\lambda}') \ge g(\boldsymbol{\lambda}) + \sum_k (\lambda'_k - \lambda_k) d_k$ with $d_k = P_k - \sum_{u,i,j} \rho^*_{u,k,i,j} p^*_{k,u,j}$).
- **Compiling Lean counterexample**: `errata_paperSubgradient_counterexample` in [`DualDecomposition.lean`](Papers/arxiv_1201_0081/DualDecomposition.lean) on the physical TDD-reciprocal network `subgradientCounterexampleNet` ($M = 12, K = 1, N = 1$, unit channels, unit BS/MS powers, $P_0 = \frac{1}{2}$, $w_u = 1$) at $\lambda_0 = \frac{3}{20 \ln 2} > 0$ (whose unique global dual minimizer over $\lambda \ge 0$ is $\lambda^*_0 = \frac{3}{14 \ln 2}$):
  1. The true dual subgradient is $d_0 = P_0 - 1 = -\frac{1}{2}$, which satisfies $g(\lambda) + (\lambda'_0 - \lambda_0) d_0 \le g(\lambda')$ for all $\lambda' \ge 0$.
  2. Evaluating Eq. (16) with the unmasked Eq. (10) powers (omitting $\rho^*_{u,0,0,0}$) sums $p^*_{0,u,0} = 1$ across all $M = 12$ users to yield $\frac{1}{2} - 12 = -\frac{23}{2}$, strictly violating the subgradient inequality at $\lambda'_0 = 0$: $g(\lambda) + (0 - \lambda_0)\bigl(-\frac{23}{2}\bigr) > 1 \ge g(0)$.
  3. Applying $\lambda_0 + \omega d_0$ with $\omega = 1$ steps into the infeasible region $\lambda_0^{(1)} < 0$, and with $\omega = \frac{1}{10}$ moves strictly further away from $\lambda^*_0$ ($|\lambda_0^{(1)} - \lambda^*_0| > |\lambda_0 - \lambda^*_0|$), whereas `dualSubgradDescentStep` remains positive and moves strictly closer to $\lambda^*_0$.
- **Formalized statement**: `dualSubgradient` (`P_k - ∑_{u,j} p*_{k,u,j}` for the active masked power allocation `activeOptPairPower`) satisfies the exact global subgradient inequality `isSubgradient_dualFunction`, and `dualSubgradDescentStep` (`max 0 (λ_k - ω d_k)`) satisfies the one-step Fejér inequality `dualSubgradDescentStep_fejer`, the finite-horizon telescoping and best-iterate bounds (`dualSubgradAlg_telescoping`, `dualSubgradAlg_best_iterate_le`), and asymptotic dual convergence (`dualSubgradAlg_tendsto_best_iterate`).

## Source & Attribution

- **Title**: *Resource Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks*
- **Author(s)**: Hao Zhang, Yuan Liu, Meixia Tao
- **Copyright**: Copyright © 2011 Hao Zhang, Yuan Liu, Meixia Tao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.0081 (`arXiv:1201.0081v1`); arXiv cs.IT (2011, submitted 2011-12-30)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections II–IV and Algorithm 1 of `arXiv:1201.0081v1` (`tao_WCL2011-0170.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section II (`tao_WCL2011-0170.tex:133-229`, System Model and MINLP Formulation)**: Multi-user, multi-relay OFDMA two-way amplify-and-forward (AF) relay networks (`TwoWayRelayNetwork`), physical power/weight nonnegativity (`IsPhysicalNetwork`), TDD channel reciprocity (`IsReciprocalNetwork`), end-to-end AF sum-rate `R_{u,k,i,j}(p)` (`pairSumRate`, Eq. (1) at `tao_WCL2011-0170.tex:172-180`), closed-form derivative, asymptotic capacity bound, concavity and strict concavity in relay power (`concaveOn_pairSumRate`, `strictConcaveOn_pairSumRate`), exclusive subcarrier-pairing constraints (`IsSubcarrierAssignment`, Eqs. (2)–(3) at `tao_WCL2011-0170.tex:194-199`), relay power budgets (`SatisfiesRelayPowerBudget`, Eq. (4) at `tao_WCL2011-0170.tex:206-208`), and global MINLP attainment (`exists_isPrimalOptimal`, Eq. (5) at `tao_WCL2011-0170.tex:217-228`).
- **Section III and Section III-A (`tao_WCL2011-0170.tex:231-325`, Lagrangian Relaxation and Quartic Water-Filling)**: Dual function (`dualFunction`, Eq. (6) at `tao_WCL2011-0170.tex:245-250`), corrected Lagrangian (`lagrangian`, Eq. (7) at `tao_WCL2011-0170.tex:254-259`), additive decomposition across active pairs (`lagrangian_eq_sum_pairLagrangian`, Eqs. (8)–(9) at `tao_WCL2011-0170.tex:278-288`), weak duality (`primalOptimalValue_le_dualFunction`), scalar KKT characterization on `[0, ∞)` (`isMaxOn_pairLagrangian_iff_kkt`), corrected quartic water-filling polynomial (`quarticPoly`, Eq. (10) at `tao_WCL2011-0170.tex:297-299` and unnumbered coefficient display at `tao_WCL2011-0170.tex:306-322`) and equivalence (`isMaxOn_pairLagrangian_iff_quartic`, `optPairPower`), plus compiling counterexamples for the statement discrepancies in Eq. (7) and Eq. (10).
- **Section III-A/B (`tao_WCL2011-0170.tex:327-421`, Sub-Profit Decomposition, 2D Assignment, and Subgradient Method)**: Unnumbered dual-function display (`tao_WCL2011-0170.tex:332-336`), per-tuple sub-profit `X_{u,k,i,j}` (`pairSubProfit`, Eq. (11) at `tao_WCL2011-0170.tex:340-342`), user-relay selection (`bestSubProfit`, `bestUserRelay`, Eqs. (12)–(13) at `tao_WCL2011-0170.tex:358-365`), partial-to-permutation assignment reduction (`sum_assignment_le_perm`), 2D bipartite assignment reduction (`dualFunction_eq_neg_minAssignmentCost`, `exists_dualOpt_with_potentials`, Eq. (14) at `tao_WCL2011-0170.tex:369-373`), dual convexity (`convexOn_dualFunction`, Eq. (15) at `tao_WCL2011-0170.tex:404-407`), exact subgradients (`isSubgradient_dualFunction`, Eq. (16) at `tao_WCL2011-0170.tex:413-415`), projected dual subgradient descent (`dualSubgradDescentStep_eq_projSubgradStep`, `tao_WCL2011-0170.tex:420`), one-step Fejér inequality (`dualSubgradDescentStep_fejer`), and a compiling counterexample for the dual subgradient/update discrepancy in Eq. (16) and `tao_WCL2011-0170.tex:420`.
- **Section III-C, Algorithm 1, and Section III-D (`tao_WCL2011-0170.tex:424-493`, Power Refinement and Fairness)**: Active subcarrier pair sets (`activePairSet`), convex power refinement program Eqs. (17)–(18) (`tao_WCL2011-0170.tex:440-446`, `refinementObjective`, `exists_isMaxOn_refinement`), smooth `NonlinearProgram` global Mangasarian–Fromovitz Constraint Qualification (`hasMFCQ_refinementProgram`), KKT necessity and global sufficiency (`exists_kkt_refinement`, `isMaxOn_refinement_of_kkt`), Algorithm 1 (`tao_WCL2011-0170.tex:458-477`) finite-horizon telescoping and best-iterate dual suboptimality bounds (`dualSubgradAlg_telescoping`, `dualSubgradAlg_best_iterate_le`), asymptotic best-iterate dual convergence under diminishing nonsummable step sizes (`dualSubgradAlg_tendsto_best_iterate`), unconditional primal feasibility of refined iterates (`isPrimalFeasible_dualSubgradAlgRefine`), zero-duality-gap optimality certificate (`isPrimalOptimal_of_zero_dual_slack`), and proportional-fairness weight updates (`proportionalFairWeight`, `tao_WCL2011-0170.tex:488-493`).
- **Section IV (`tao_WCL2011-0170.tex:497-545`, Benchmarks and Zero-Duality-Gap Verification)**: Equal Power Assignment (`epaRelayPower`, `epaOptAssignment`, `tao_WCL2011-0170.tex:513-518`), Random Resource Allocation (`rraAssignment`, `tao_WCL2011-0170.tex:518-519`), general benchmark ordering `R_{RRA} ≤ R_{EPA} ≤ R*_{primal}` (`weightedSumRate_rra_le_epaOpt`), and an explicit 2×2×2 TDD-reciprocal network (`benchmarkNet`, corresponding to Fig. 2 at `tao_WCL2011-0170.tex:525-532`) proving strict hierarchy `R_{RRA} = log_2(171/77) < R_{EPA} = log_2(276/77) < R_{Joint} = log_2(287/54)`, exact quartic KKT optimality, zero duality gap, and joint non-vacuity of all main theorem hypotheses.

In Section III-C, the large-$N$ asymptotic zero-duality-gap remark cites Yu and Lui rather than stating or proving a theorem of this paper; all finite-$N$ statements, algorithms, discrepancy counterexamples, and benchmark theorems of the paper are proved in full.

## Module Map

| Source Section / Equations | Source Span | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II, Fig. 1, Eqs. (1)–(5) | `tao_WCL2011-0170.tex:124-228` | [`SystemModel.lean`](Papers/arxiv_1201_0081/SystemModel.lean) | `TwoWayRelayNetwork`, `IsPhysicalNetwork`, `IsReciprocalNetwork`, `macNoisePlusSignal`, `pairSumRate`, `concaveOn_pairSumRate`, `strictConcaveOn_pairSumRate`, `IsSubcarrierAssignment`, `SatisfiesRelayPowerBudget`, `IsPrimalFeasible`, `IsPrimalOptimal`, `exists_isPrimalOptimal` |
| Section III & III-A, Eqs. (6)–(10), coefficient display | `tao_WCL2011-0170.tex:231-325` | [`QuarticKKT.lean`](Papers/arxiv_1201_0081/QuarticKKT.lean) | `lagrangian`, `paperLagrangian`, `lagrangian_eq_sum_pairLagrangian`, `dualFunction`, `primalOptimalValue_le_dualFunction`, `isMaxOn_pairLagrangian_iff_kkt`, `quarticPoly`, `paperQuarticPoly`, `isMaxOn_pairLagrangian_iff_quartic`, `optPairPower`, `errata_paperLagrangian_counterexample`, `errata_paperQuartic_counterexample` |
| Section III-A/B, Eqs. (11)–(16), dual update | `tao_WCL2011-0170.tex:327-421` | [`DualDecomposition.lean`](Papers/arxiv_1201_0081/DualDecomposition.lean) | `pairSubProfit`, `bestSubProfit`, `bestUserRelay`, `dualFunction_eq_neg_minAssignmentCost`, `exists_dualOpt_with_potentials`, `convexOn_dualFunction`, `dualSubgradient`, `isSubgradient_dualFunction`, `dualSubgradDescentStep_fejer`, `errata_paperSubgradient_counterexample` |
| Section III-C/D, Eqs. (17)–(18), Algorithm 1, Section IV | `tao_WCL2011-0170.tex:424-522` | [`PowerRefinement.lean`](Papers/arxiv_1201_0081/PowerRefinement.lean) | `activePairSet`, `refinementObjective`, `exists_isMaxOn_refinement`, `refinementProgram`, `hasMFCQ_refinementProgram`, `exists_kkt_refinement`, `isMaxOn_refinement_of_kkt`, `dualSubgradAlgLam`, `dualSubgradAlg_telescoping`, `dualSubgradAlg_best_iterate_le`, `dualSubgradAlg_tendsto_best_iterate`, `dualSubgradAlgRefine`, `isPrimalFeasible_dualSubgradAlgRefine`, `isPrimalOptimal_of_zero_dual_slack`, `proportionalFairWeight`, `epaRelayPower`, `rraAssignment`, `weightedSumRate_rra_le_epaOpt` |
| Section IV, Fig. 2 Benchmarks | `tao_WCL2011-0170.tex:497-545` | [`Benchmarks.lean`](Papers/arxiv_1201_0081/Benchmarks.lean) | `benchmarkNet`, `weightedSumRate_benchmarkRra`, `weightedSumRate_epaOpt_benchmarkNet`, `weightedSumRate_benchmarkJoint`, `benchmark_strict_dominance`, `benchmark_global_optimality_and_zero_gap`, `benchmark_main_theorems_nonvacuous` |
| Discrepancy documentation | `tao_WCL2011-0170.tex:254-420` | `## Formalization Notes` | Formal documentation and counterexample references for Eqs. (7), (10), and (16) |

## Source Correspondence

| Source Item | Source Span | Lean Declaration(s) |
|:--- |:--- |:--- |
| Fig. 1 (System model) | `tao_WCL2011-0170.tex:124-131` | `TwoWayRelayNetwork`, `IsPhysicalNetwork`, `IsReciprocalNetwork` |
| Eq. (1) ($R_{u,k,i,j}$, $m_{u,k,i}$, concavity) | `tao_WCL2011-0170.tex:172-185` | `macNoisePlusSignal`, `pairSumRate`, `concaveOn_pairSumRate`, `strictConcaveOn_pairSumRate` |
| Eqs. (2)–(3) ($\rho_{u,k,i,j}$ assignment constraints) | `tao_WCL2011-0170.tex:194-199` | `IsSubcarrierAssignment` |
| Eq. (4) (RS peak power budget) | `tao_WCL2011-0170.tex:206-208` | `SatisfiesRelayPowerBudget` |
| Eq. (5) (Joint MINLP objective) | `tao_WCL2011-0170.tex:217-228` | `weightedSumRate`, `primalOptimalValue`, `IsPrimalOptimal`, `exists_isPrimalOptimal` |
| Eq. (6) (Dual function $g(\boldsymbol{\lambda})$) | `tao_WCL2011-0170.tex:245-250` | `dualObjectiveSet`, `dualFunction` |
| Eq. (7) (Lagrangian) | `tao_WCL2011-0170.tex:254-259` | `lagrangian`, `paperLagrangian`, `errata_paperLagrangian_counterexample` |
| Eqs. (8)–(9) (Per-pair decomposition) | `tao_WCL2011-0170.tex:278-288` | `pairLagrangian`, `lagrangian_eq_sum_pairLagrangian` |
| Eq. (10) & p. 2 coefficient display | `tao_WCL2011-0170.tex:297-322` | `quarticPoly`, `paperQuarticPoly`, `isMaxOn_pairLagrangian_iff_quartic`, `optPairPower`, `errata_paperQuartic_counterexample` |
| Eq. (11) (Sub-profit $X_{u,k,i,j}$) | `tao_WCL2011-0170.tex:340-342` | `pairSubProfit`, `pairSubProfit_nonneg` |
| Eqs. (12)–(13) ($\mathcal{X}_{i,j}$ and $(u^*, k^*)_{i,j}$) | `tao_WCL2011-0170.tex:358-365` | `bestSubProfit`, `bestUserRelay`, `exists_eq_bestSubProfit` |
| Eq. (14) (2D assignment reduction) | `tao_WCL2011-0170.tex:369-373` | `dualFunction_eq_neg_minAssignmentCost`, `exists_dualOpt_with_potentials` |
| Eq. (15) (Dual problem) | `tao_WCL2011-0170.tex:404-407` | `convexOn_dualFunction` |
| Eq. (16) & dual update | `tao_WCL2011-0170.tex:413-421` | `dualSubgradient`, `isSubgradient_dualFunction`, `dualSubgradDescentStep`, `dualSubgradDescentStep_fejer`, `errata_paperSubgradient_counterexample` |
| Eqs. (17)–(18) (Power refinement) | `tao_WCL2011-0170.tex:440-446` | `activePairSet`, `refinementObjective`, `IsRefinementFeasible`, `exists_isMaxOn_refinement`, `hasMFCQ_refinementProgram`, `exists_kkt_refinement`, `isMaxOn_refinement_of_kkt` |
| Algorithm 1 | `tao_WCL2011-0170.tex:458-477` | `dualSubgradAlgLam`, `dualSubgradAlg_telescoping`, `dualSubgradAlg_best_iterate_le`, `dualSubgradAlg_tendsto_best_iterate`, `dualSubgradAlgRefine`, `isPrimalFeasible_dualSubgradAlgRefine`, `isPrimalOptimal_of_zero_dual_slack` |
| Section III-D (Proportional fairness) | `tao_WCL2011-0170.tex:488-493` | `proportionalFairWeight`, `pureThroughputWeight`, `withUserWeights` |
| Section IV & Fig. 2 (EPA/RRA benchmarks) | `tao_WCL2011-0170.tex:513-544` | `epaRelayPower`, `epaOptAssignment`, `rraAssignment`, `weightedSumRate_rra_le_epaOpt`, `benchmarkNet`, `benchmark_strict_dominance` |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1201_0081
lake exe runLinter --no-build \
  Papers.arxiv_1201_0081.SystemModel Papers.arxiv_1201_0081.QuarticKKT \
  Papers.arxiv_1201_0081.DualDecomposition Papers.arxiv_1201_0081.PowerRefinement \
  Papers.arxiv_1201_0081.Benchmarks
lake exe module-system \
  Papers.arxiv_1201_0081.SystemModel Papers.arxiv_1201_0081.QuarticKKT \
  Papers.arxiv_1201_0081.DualDecomposition Papers.arxiv_1201_0081.PowerRefinement \
  Papers.arxiv_1201_0081.Benchmarks
lake exe axioms --module Papers.arxiv_1201_0081.Benchmarks
```

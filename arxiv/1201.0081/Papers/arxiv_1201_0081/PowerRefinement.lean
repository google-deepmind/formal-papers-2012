
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, Yuan Liu, Meixia Tao, "Resource
   Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks", arXiv:1201.0081v1,
   https://arxiv.org/abs/1201.0081. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1201_0081.DualDecomposition

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal Power Refinement, Algorithm 1, Proportional Fairness, and Benchmark Schemes

Formalizes Sections III-C, III-D, Algorithm 1, and Section IV of Hao Zhang, Yuan Liu, and Meixia
Tao, *"Resource Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks"*
(`arXiv:1201.0081v1`):

1. **Active subcarrier sets and power refinement convex program (Section III-C, Eqs. (17)–(18))**:
   defines `activePairSet` (`\mathcal{A}_{u,k}`), `refinementObjective`, `relayActivePowerSum`,
   `IsRefinementFeasible`, power masking `maskPowerFor` yielding `IsPrimalFeasible`, concavity
   `concaveOn_refinementObjective`, and global attainment `exists_isMaxOn_refinement`.
2. **MFCQ and KKT water-filling quartic characterization**: casts Eqs. (17)–(18) as a smooth
   `Optimization.NonlinearProgram` (`refinementProgram`), proves global `HasMFCQ` at every feasible
   point whenever `0 < P_k` (`hasMFCQ_refinementProgram`), derives KKT necessity and quartic
   water-filling structure (`exists_kkt_refinement`), and proves global KKT sufficiency
   (`isMaxOn_refinement_of_kkt`).
3. **Algorithm 1 (`dualSubgradAlgLam`, `dualSubgradAlgRefine`)**: formalizes the two-stage dual
   subgradient loop + primal power refinement procedure, proves dual iterate nonnegativity,
   finite-horizon telescoping Fejér dual suboptimality bounds (`dualSubgradAlg_telescoping`), and
   unconditional primal feasibility of the refined output (`isPrimalFeasible_dualSubgradAlgRefine`).
4. **Proportional fairness and Section IV benchmarks (EPA and RRA)**: defines dynamic weight
   updates `proportionalFairWeight`, Equal Power Assignment `epaRelayPower`, and Random Resource
   Allocation `rraAssignment`, proving feasibility (`isPrimalFeasible_epaRelayPower`) and dominance
   of optimal EPA over RRA (`weightedSumRate_rra_le_epaOpt`).

## Main declarations

- `Papers.arxiv_1201_0081.activePairSet`, `Papers.arxiv_1201_0081.refinementObjective`,
  `Papers.arxiv_1201_0081.IsRefinementFeasible`,
  `Papers.arxiv_1201_0081.isPrimalFeasible_maskPowerFor`,
  `Papers.arxiv_1201_0081.concaveOn_refinementObjective`,
  `Papers.arxiv_1201_0081.exists_isMaxOn_refinement`.
- `Papers.arxiv_1201_0081.refinementProgram`,
  `Papers.arxiv_1201_0081.hasMFCQ_refinementProgram`,
  `Papers.arxiv_1201_0081.exists_kkt_refinement`,
  `Papers.arxiv_1201_0081.isMaxOn_refinement_of_kkt`.
- `Papers.arxiv_1201_0081.dualSubgradAlgLam`, `Papers.arxiv_1201_0081.dualSubgradAlg_fejer`,
  `Papers.arxiv_1201_0081.dualSubgradAlg_telescoping`,
  `Papers.arxiv_1201_0081.dualSubgradAlg_best_iterate_le`,
  `Papers.arxiv_1201_0081.dualSubgradAlg_tendsto_best_iterate`,
  `Papers.arxiv_1201_0081.dualSubgradAlgRefine`,
  `Papers.arxiv_1201_0081.isPrimalFeasible_dualSubgradAlgRefine`.
- `Papers.arxiv_1201_0081.proportionalFairWeight`, `Papers.arxiv_1201_0081.epaRelayPower`,
  `Papers.arxiv_1201_0081.isPrimalFeasible_epaRelayPower`,
  `Papers.arxiv_1201_0081.rraAssignment`,
  `Papers.arxiv_1201_0081.weightedSumRate_rra_le_epaOpt`.

## Source correspondence

Corresponds to Sections III-C (`tao_WCL2011-0170.tex:424-478`), III-D
(`tao_WCL2011-0170.tex:480-493`), Algorithm 1 (`tao_WCL2011-0170.tex:458-477`), and Section IV
(`tao_WCL2011-0170.tex:497-522`) of `tao_WCL2011-0170.tex` (`arXiv:1201.0081v1`):
- Eqs. (17)–(18) (`tao_WCL2011-0170.tex:440-446`): `activePairSet`, `refinementObjective`,
  `IsRefinementFeasible`, `exists_isMaxOn_refinement`, `hasMFCQ_refinementProgram`,
  `exists_kkt_refinement`, `isMaxOn_refinement_of_kkt`.
- Algorithm 1 (`tao_WCL2011-0170.tex:458-477`): `dualSubgradAlgLam`,
  `dualSubgradAlg_telescoping`, `dualSubgradAlg_best_iterate_le`,
  `dualSubgradAlg_tendsto_best_iterate`, `dualSubgradAlgRefine`,
  `isPrimalFeasible_dualSubgradAlgRefine`.
- Section III-D (`tao_WCL2011-0170.tex:488-493`): `proportionalFairWeight`,
  `pureThroughputWeight`.
- Section IV (`tao_WCL2011-0170.tex:513-522`): `epaRelayPower`,
  `isPrimalFeasible_epaRelayPower`, `rraAssignment`, `weightedSumRate_rra_le_epaOpt`.

## Formalization notes

None beyond Notes 1–3 documented in `QuarticKKT` and `DualDecomposition`.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_1201_0081

/-! ### 1. Active Subcarrier Sets and Power Refinement Problem (Section III-C, Eqs. (17)–(18)) -/

section PowerRefinementSetup

variable {M K N : ℕ}

/-- Active subcarrier pair set `\mathcal{A}_{u,k} = {(i, j) | ρ_{u,k,i,j} = 1}` assigned to
user `u` and relay `k` (Section III-C). -/
noncomputable def activePairSet (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (u : Fin M) (k : Fin K) : Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun ij : Fin N × Fin N ↦ ρ u k ij.1 ij.2 = 1

lemma mem_activePairSet {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    {u : Fin M} {k : Fin K} {i j : Fin N} :
    (i, j) ∈ activePairSet ρ u k ↔ ρ u k i j = 1 := by
  classical
  simp [activePairSet]

/-- Power refinement objective `∑_u w_u ∑_k ∑_{(i,j) ∈ \mathcal{A}_{u,k}} R_{u,k,i,j}(p_{k,u,j})`
(Eq. (17)). -/
noncomputable def refinementObjective (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (p : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ u : Fin M, net.userWeight u *
    ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k, pairSumRate net u k ij.1 ij.2 (p k u ij.2)

lemma refinementObjective_def (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (p : Fin K → Fin M → Fin N → ℝ) :
    refinementObjective net ρ p =
      ∑ u : Fin M, net.userWeight u *
        ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k, pairSumRate net u k ij.1 ij.2 (p k u ij.2) :=
  by rfl

@[simp, grind =]
lemma refinementObjective_apply (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (p : Fin K → Fin M → Fin N → ℝ) :
    refinementObjective net ρ p =
      ∑ u : Fin M, net.userWeight u *
        ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k, pairSumRate net u k ij.1 ij.2 (p k u ij.2) :=
  by rfl

/-- Equivalence between `refinementObjective net ρ p` and `weightedSumRate net p ρ` for any
binary subcarrier assignment `ρ ∈ T`. -/
theorem refinementObjective_eq_weightedSumRate (net : TwoWayRelayNetwork M K N)
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (p : Fin K → Fin M → Fin N → ℝ) :
    refinementObjective net ρ p = weightedSumRate net p ρ := by
  classical
  rw [refinementObjective_apply, weightedSumRate_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (∑ i : Fin N, ∑ j : Fin N, ρ u k i j * pairSumRate net u k i j (p k u j)) =
      ∑ ij : Fin N × Fin N, ρ u k ij.1 ij.2 * pairSumRate net u k ij.1 ij.2 (p k u ij.2) :=
    (Fintype.sum_prod_type fun ij : Fin N × Fin N ↦
      ρ u k ij.1 ij.2 * pairSumRate net u k ij.1 ij.2 (p k u ij.2)).symm
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ij : Fin N × Fin N ↦ ρ u k ij.1 ij.2 = 1)]
  have hzero : ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N ↦ ¬ ρ u k ij.1 ij.2 = 1),
      ρ u k ij.1 ij.2 * pairSumRate net u k ij.1 ij.2 (p k u ij.2) = 0 :=
    Finset.sum_eq_zero fun ij hij ↦ by
      have h0 : ρ u k ij.1 ij.2 = 0 :=
        (hρ.1 u k ij.1 ij.2).resolve_right (Finset.mem_filter.mp hij).2
      rw [h0, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [(Finset.mem_filter.mp hij).2, one_mul]

/-- Per-relay active power sum `∑_u ∑_{(i,j) ∈ \mathcal{A}_{u,k}} p_{k,u,j}` in Eq. (18). -/
noncomputable def relayActivePowerSum (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (p : Fin K → Fin M → Fin N → ℝ) (k : Fin K) : ℝ :=
  ∑ u : Fin M, ∑ ij ∈ activePairSet ρ u k, p k u ij.2

/-- Masking a power array `p` to active subcarriers (`0` on inactive subcarriers so `p ∈ P(ρ)`). -/
noncomputable def maskPowerFor (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (p : Fin K → Fin M → Fin N → ℝ) (k : Fin K) (u : Fin M) (j : Fin N) : ℝ := by
  classical
  exact if ∃ i : Fin N, ρ u k i j = 1 then p k u j else 0

lemma isPowerAllocationFor_maskPowerFor {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    {p : Fin K → Fin M → Fin N → ℝ} (hp : ∀ k u j, 0 ≤ p k u j) :
    IsPowerAllocationFor ρ (maskPowerFor ρ p) := by
  classical
  refine ⟨fun k u j ↦ ?_, fun k u j hzero ↦ ?_⟩
  · unfold maskPowerFor
    split_ifs
    · exact hp k u j
    · exact le_rfl
  · unfold maskPowerFor
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hi.symm.trans (hzero i)) one_ne_zero
    · rfl

lemma relayActivePowerSum_maskPowerFor (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (p : Fin K → Fin M → Fin N → ℝ) (k : Fin K) :
    relayActivePowerSum ρ (maskPowerFor ρ p) k = relayActivePowerSum ρ p k := by
  classical
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ij hij ↦ ?_
  have h1 : ρ u k ij.1 ij.2 = 1 := mem_activePairSet.mp hij
  unfold maskPowerFor
  split_ifs with h
  · rfl
  · exact absurd ⟨ij.1, h1⟩ h

lemma sum_maskPowerFor_eq_relayActivePowerSum {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) (p : Fin K → Fin M → Fin N → ℝ) (k : Fin K) :
    (∑ u : Fin M, ∑ j : Fin N, maskPowerFor ρ p k u j) = relayActivePowerSum ρ p k := by
  classical
  rw [← relayActivePowerSum_maskPowerFor]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ∃ i : Fin N, ρ u k i j = 1
  let f : Fin N → Fin N × Fin N := fun j ↦
    (@Classical.epsilon (Fin N) ⟨j⟩ fun i : Fin N ↦ ρ u k i j = 1, j)
  have hf_spec : ∀ {j : Fin N}, (∃ i : Fin N, ρ u k i j = 1) → ρ u k (f j).1 j = 1 :=
    fun hj ↦ Classical.epsilon_spec hj
  have hS_eq : S.image f = activePairSet ρ u k := by
    ext ⟨i, j⟩
    simp only [S, mem_activePairSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j', hj', heq⟩
      have hj_eq : j' = j := congrArg Prod.snd heq
      subst hj_eq
      have hi_eq : (f j').1 = i := congrArg Prod.fst heq
      rw [← hi_eq]
      exact hf_spec hj'
    · intro hij
      have hex : ∃ i' : Fin N, ρ u k i' j = 1 := ⟨i, hij⟩
      exact ⟨j, hex, Prod.ext (hρ.unique_mac_of_bc (hf_spec hex) hij) rfl⟩
  rw [← hS_eq, Finset.sum_image (fun _ _ _ _ heq ↦ congrArg Prod.snd heq)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin N ↦ ∃ i : Fin N, ρ u k i j = 1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ ∃ i : Fin N, ρ u k i j = 1),
      maskPowerFor ρ p k u j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hnex := (Finset.mem_filter.mp hj).2
      simp [maskPowerFor, hnex]
  rw [hzero, add_zero]

lemma refinementObjective_maskPowerFor (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (p : Fin K → Fin M → Fin N → ℝ) :
    refinementObjective net ρ (maskPowerFor ρ p) = refinementObjective net ρ p := by
  classical
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ij hij ↦ ?_
  have h1 : ρ u k ij.1 ij.2 = 1 := mem_activePairSet.mp hij
  unfold maskPowerFor
  split_ifs with h
  · rfl
  · exact absurd ⟨ij.1, h1⟩ h

/-- Feasibility predicate for the convex power refinement subproblem (Eqs. (17)–(18)):
nonnegative relay powers satisfying `∑_u ∑_{(i,j) ∈ \mathcal{A}_{u,k}} p_{k,u,j} ≤ P_k`. -/
def IsRefinementFeasible (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (p : Fin K → Fin M → Fin N → ℝ) : Prop :=
  (∀ k u j, 0 ≤ p k u j) ∧ (∀ k : Fin K, relayActivePowerSum ρ p k ≤ net.relayPowerBudget k)

lemma isRefinementFeasible_def (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (p : Fin K → Fin M → Fin N → ℝ) :
    IsRefinementFeasible net ρ p =
      ((∀ k u j, 0 ≤ p k u j) ∧
       (∀ k : Fin K, relayActivePowerSum ρ p k ≤ net.relayPowerBudget k)) :=
  by rfl

lemma isRefinementFeasible_iff (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (p : Fin K → Fin M → Fin N → ℝ) :
    IsRefinementFeasible net ρ p ↔
      (∀ k u j, 0 ≤ p k u j) ∧
      (∀ k : Fin K, relayActivePowerSum ρ p k ≤ net.relayPowerBudget k) :=
  by rfl

/-- Masking any refinement-feasible power vector produces a genuine primal-feasible power allocation
`IsPrimalFeasible net (maskPowerFor ρ p) ρ` with identical objective value. -/
theorem isPrimalFeasible_maskPowerFor (net : TwoWayRelayNetwork M K N)
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    {p : Fin K → Fin M → Fin N → ℝ} (hp : IsRefinementFeasible net ρ p) :
    IsPrimalFeasible net (maskPowerFor ρ p) ρ ∧
      weightedSumRate net (maskPowerFor ρ p) ρ = refinementObjective net ρ p := by
  refine ⟨⟨hρ, isPowerAllocationFor_maskPowerFor hp.1, fun k ↦ ?_⟩, ?_⟩
  · rw [sum_maskPowerFor_eq_relayActivePowerSum hρ p k]
    exact hp.2 k
  · rw [← refinementObjective_eq_weightedSumRate net hρ, refinementObjective_maskPowerFor]

end PowerRefinementSetup

/-! ### 2. Concavity and Global Attainment for Power Refinement (Eqs. (17)–(18)) -/

section RefinementAttainment

variable {M K N : ℕ}

/-- **Concavity of Eq. (17)**: for any fixed assignment `ρ`, `refinementObjective net ρ` is concave
on `{p | ∀ k u j, 0 ≤ p k u j}` on every physical network. -/
theorem concaveOn_refinementObjective {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    ConcaveOn ℝ {p : Fin K → Fin M → Fin N → ℝ | ∀ k u j, 0 ≤ p k u j}
      (refinementObjective net ρ) := by
  have hconv : Convex ℝ {p : Fin K → Fin M → Fin N → ℝ | ∀ k u j, 0 ≤ p k u j} := by
    intro p₁ h₁ p₂ h₂ a b ha hb _ k u j
    exact add_nonneg (mul_nonneg ha (h₁ k u j)) (mul_nonneg hb (h₂ k u j))
  refine ⟨hconv, fun p₁ h₁ p₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [refinementObjective_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_ab : ∀ u : Fin M,
      a * (net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (p₁ k u ij.2)) +
        b * (net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (p₂ k u ij.2)) ≤
      net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
        pairSumRate net u k ij.1 ij.2 (a * p₁ k u ij.2 + b * p₂ k u ij.2) := by
    intro u
    have hmul : a * (net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (p₁ k u ij.2)) +
        b * (net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (p₂ k u ij.2)) =
        net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          (a * pairSumRate net u k ij.1 ij.2 (p₁ k u ij.2) +
           b * pairSumRate net u k ij.1 ij.2 (p₂ k u ij.2)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ij _ ↦ ?_
      ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ (hphys.userWeight_nonneg u)
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ij _ ↦ ?_
    exact (concaveOn_pairSumRate hphys u k ij.1 ij.2).2 (h₁ k u ij.2) (h₂ k u ij.2) ha hb hab
  calc a * ∑ u : Fin M, net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (p₁ k u ij.2) +
        b * ∑ u : Fin M, net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (p₂ k u ij.2)
      = ∑ u : Fin M, (a * (net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
            pairSumRate net u k ij.1 ij.2 (p₁ k u ij.2)) +
          b * (net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
            pairSumRate net u k ij.1 ij.2 (p₂ k u ij.2))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ u : Fin M, net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (a * p₁ k u ij.2 + b * p₂ k u ij.2) :=
        Finset.sum_le_sum fun u _ ↦ hsum_ab u

private lemma le_relayPowerBudget_of_isRefinementFeasible {net : TwoWayRelayNetwork M K N}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    {p : Fin K → Fin M → Fin N → ℝ} (hp : IsRefinementFeasible net ρ p)
    (k : Fin K) (u : Fin M) (j : Fin N) :
    maskPowerFor ρ p k u j ≤ net.relayPowerBudget k := by
  classical
  have hmask := isPowerAllocationFor_maskPowerFor (ρ := ρ) hp.1
  have hp_le : maskPowerFor ρ p k u j ≤ ∑ u' : Fin M, ∑ j' : Fin N, maskPowerFor ρ p k u' j' :=
    (Finset.single_le_sum (fun j' _ ↦ hmask.1 k u j') (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun u' _ ↦ Finset.sum_nonneg fun j' _ ↦ hmask.1 k u' j')
        (Finset.mem_univ u))
  rw [sum_maskPowerFor_eq_relayActivePowerSum hρ p k] at hp_le
  exact hp_le.trans (hp.2 k)

lemma maskPowerFor_eq_of_primal {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    {q : Fin K → Fin M → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (hq : IsPowerAllocationFor ρ q) (k : Fin K) (u : Fin M) (j : Fin N) :
    maskPowerFor ρ q k u j = q k u j := by
  classical
  unfold maskPowerFor
  split_ifs with hex
  · rfl
  · refine (hq.2 k u j fun i ↦ ?_).symm
    exact (hρ.1 u k i j).resolve_right fun h1 ↦ hex ⟨i, h1⟩

/-- **Global attainment for the convex power refinement subproblem (Eqs. (17)–(18))**:
on any physical network and any `ρ ∈ T`, there exists a primal-feasible power allocation
`p* ∈ P(ρ)` maximizing `refinementObjective net ρ` over all `IsRefinementFeasible net ρ p`. -/
theorem exists_isMaxOn_refinement {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) :
    ∃ p : Fin K → Fin M → Fin N → ℝ,
      IsPrimalFeasible net p ρ ∧
      (∀ q : Fin K → Fin M → Fin N → ℝ,
        IsRefinementFeasible net ρ q → refinementObjective net ρ q ≤ refinementObjective net ρ p) ∧
      (∀ q : Fin K → Fin M → Fin N → ℝ,
        IsPrimalFeasible net q ρ → weightedSumRate net q ρ ≤ weightedSumRate net p ρ) := by
  let S : Set (Fin K → Fin M → Fin N → ℝ) :=
    {p | (∀ k u j, 0 ≤ p k u j) ∧
         (∀ k u j, p k u j ≤ net.relayPowerBudget k) ∧
         (∀ k, relayActivePowerSum ρ p k ≤ net.relayPowerBudget k)}
  have hS_ne : S.Nonempty := ⟨0, ⟨fun _ _ _ ↦ le_rfl,
    fun k _ _ ↦ hphys.relayPowerBudget_nonneg k,
    fun k ↦ by simpa [relayActivePowerSum] using hphys.relayPowerBudget_nonneg k⟩⟩
  let boxSet : Set (Fin K → Fin M → Fin N → ℝ) :=
    Set.pi Set.univ fun k ↦ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦
      Set.Icc 0 (net.relayPowerBudget k)
  have hcomp_box : IsCompact boxSet :=
    isCompact_univ_pi fun k ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_sub : S ⊆ boxSet := fun p hp k _ u _ j _ ↦ ⟨hp.1 k u j, hp.2.1 k u j⟩
  have hcoord : ∀ (k : Fin K) (u : Fin M) (j : Fin N),
      Continuous (fun p : Fin K → Fin M → Fin N → ℝ ↦ p k u j) := fun k u j ↦
    (continuous_apply j).comp ((continuous_apply u).comp (continuous_apply k))
  have hS_closed : IsClosed S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun k ↦ isClosed_iInter fun u ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (hcoord k u j)).inter
      ((isClosed_iInter fun k ↦ isClosed_iInter fun u ↦ isClosed_iInter fun j ↦
        isClosed_le (hcoord k u j) continuous_const).inter
      (isClosed_iInter fun k ↦ isClosed_le
        (continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun ij _ ↦ hcoord k u ij.2)
        continuous_const))
  have hS_compact : IsCompact S := hcomp_box.of_isClosed_subset hS_closed hS_sub
  have hcont : ContinuousOn (refinementObjective net ρ) S := by
    refine continuousOn_finsetSum _ fun u _ ↦ continuousOn_const.mul
      (continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun ij _ ↦ ?_)
    have hproj : ContinuousOn (fun p : Fin K → Fin M → Fin N → ℝ ↦ p k u ij.2) S :=
      (hcoord k u ij.2).continuousOn
    exact (continuousOn_pairSumRate hphys u k ij.1 ij.2).comp hproj fun p hp ↦ hp.1 k u ij.2
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont
  obtain ⟨hp_prim, hws_eq⟩ := isPrimalFeasible_maskPowerFor net hρ ⟨hp₀_mem.1, hp₀_mem.2.2⟩
  refine ⟨maskPowerFor ρ p₀, hp_prim, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hmaskS : maskPowerFor ρ q ∈ S :=
      ⟨(isPowerAllocationFor_maskPowerFor (ρ := ρ) hq.1).1,
        le_relayPowerBudget_of_isRefinementFeasible hρ hq,
        fun k ↦ by rw [relayActivePowerSum_maskPowerFor]; exact hq.2 k⟩
    have hle : refinementObjective net ρ (maskPowerFor ρ q) ≤ refinementObjective net ρ p₀ :=
      hp₀_max hmaskS
    rw [refinementObjective_maskPowerFor] at hle
    rw [refinementObjective_maskPowerFor]
    exact hle
  · rw [← refinementObjective_eq_weightedSumRate net hρ q, hws_eq]
    have hmaskS : maskPowerFor ρ q ∈ S :=
      ⟨(isPowerAllocationFor_maskPowerFor (ρ := ρ) hq.2.1.1).1,
        fun k u j ↦ by
          rw [maskPowerFor_eq_of_primal hρ hq.2.1 k u j]
          exact (Finset.single_le_sum (fun j' _ ↦ hq.2.1.1 k u j') (Finset.mem_univ j)).trans
            ((Finset.single_le_sum (fun u' _ ↦ Finset.sum_nonneg fun j' _ ↦ hq.2.1.1 k u' j')
              (Finset.mem_univ u)).trans (hq.2.2 k)),
        fun k ↦ by
          rw [relayActivePowerSum_maskPowerFor]
          have hsum_q : relayActivePowerSum ρ q k = ∑ u : Fin M, ∑ j : Fin N, q k u j := by
            rw [← sum_maskPowerFor_eq_relayActivePowerSum hρ q k]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦
              maskPowerFor_eq_of_primal hρ hq.2.1 k u j
          rw [hsum_q]
          exact hq.2.2 k⟩
    have hle : refinementObjective net ρ (maskPowerFor ρ q) ≤ refinementObjective net ρ p₀ :=
      hp₀_max hmaskS
    rw [refinementObjective_maskPowerFor] at hle
    exact hle

end RefinementAttainment

/-! ### 3. MFCQ and KKT Water-Filling Quartic Characterization (Section III-C) -/

section RefinementMFCQAndKKT

variable {M K N : ℕ}

/-- Smooth `Optimization.NonlinearProgram` formulation of the power refinement problem
(Eqs. (17)–(18)) over `EuclideanSpace ℝ (Fin K × Fin M × Fin N)`:
minimize `-refinementObjective net ρ p` subject to `P_k - relayActivePowerSum ρ p k ≥ 0`
(`Sum.inl k`) and `p_{k,u,j} ≥ 0` (`Sum.inr (k, u, j)`). -/
noncomputable def refinementProgram (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin K × Fin M × Fin N))
      Empty (Fin K ⊕ (Fin K × Fin M × Fin N)) where
  obj z := -refinementObjective net ρ (fun k u j ↦ z (k, u, j))
  eqCon := Empty.elim
  ineqCon := fun j z ↦ match j with
    | Sum.inl k =>
        net.relayPowerBudget k - relayActivePowerSum ρ (fun k' u' j' ↦ z (k', u', j')) k
    | Sum.inr c => z c

private lemma hasFDerivAt_ineqCon_inl (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (k : Fin K)
    (z : EuclideanSpace ℝ (Fin K × Fin M × Fin N)) :
    HasFDerivAt ((refinementProgram net ρ).ineqCon (Sum.inl k))
      (-(∑ u : Fin M, ∑ ij ∈ activePairSet ρ u k,
        EuclideanSpace.proj (𝕜 := ℝ) (k, u, ij.2))) z := by
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin K × Fin M × Fin N) ↦
        ∑ u : Fin M, ∑ ij ∈ activePairSet ρ u k, x (k, u, ij.2))
      (∑ u : Fin M, ∑ ij ∈ activePairSet ρ u k, EuclideanSpace.proj (𝕜 := ℝ) (k, u, ij.2)) z :=
    HasFDerivAt.fun_sum fun u _ ↦ HasFDerivAt.fun_sum fun ij _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (k, u, ij.2)).hasFDerivAt
  have hsub := (hasFDerivAt_const (net.relayPowerBudget k) z).fun_sub hsum
  rw [zero_sub] at hsub
  exact hsub

private lemma hasFDerivAt_ineqCon_inr (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (c : Fin K × Fin M × Fin N)
    (z : EuclideanSpace ℝ (Fin K × Fin M × Fin N)) :
    HasFDerivAt ((refinementProgram net ρ).ineqCon (Sum.inr c))
      (EuclideanSpace.proj (𝕜 := ℝ) c) z := by
  simpa [refinementProgram] using (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt

private lemma hasFDerivAt_refinementObj {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    {z : EuclideanSpace ℝ (Fin K × Fin M × Fin N)} (hz : ∀ c, 0 ≤ z c) :
    HasFDerivAt (refinementProgram net ρ).obj
      (-(∑ u : Fin M, net.userWeight u • ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
        pairSumRateDeriv net u k ij.1 ij.2 (z (k, u, ij.2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (k, u, ij.2))) z := by
  have h1 : ∀ u : Fin M, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin K × Fin M × Fin N) ↦
        net.userWeight u * ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
          pairSumRate net u k ij.1 ij.2 (x (k, u, ij.2)))
      (net.userWeight u • ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
        pairSumRateDeriv net u k ij.1 ij.2 (z (k, u, ij.2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (k, u, ij.2)) z := by
    intro u
    refine (HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun ij _ ↦ ?_).const_mul
      (net.userWeight u)
    exact (hasDerivAt_pairSumRate hphys u k ij.1 ij.2 (hz (k, u, ij.2))).comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (k, u, ij.2)).hasFDerivAt
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun u _ ↦ h1 u).fun_neg

private lemma card_activePairSet_sum_le {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) (k : Fin K) :
    (∑ u : Fin M, (activePairSet ρ u k).card) ≤ M * N := by
  classical
  have hle_u : ∀ u : Fin M, (activePairSet ρ u k).card ≤ N := by
    intro u
    have hinj : ∀ ij₁ ∈ activePairSet ρ u k, ∀ ij₂ ∈ activePairSet ρ u k,
        ij₁.2 = ij₂.2 → ij₁ = ij₂ := by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ rfl
      exact Prod.ext (hρ.unique_mac_of_bc (mem_activePairSet.mp h₁) (mem_activePairSet.mp h₂)) rfl
    calc (activePairSet ρ u k).card
        = ((activePairSet ρ u k).image Prod.snd).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin N)).card :=
          Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  calc (∑ u : Fin M, (activePairSet ρ u k).card)
      ≤ ∑ _ : Fin M, N := Finset.sum_le_sum fun u _ ↦ hle_u u
    _ = M * N := by simp

/-- **Global MFCQ for power refinement (Eqs. (17)–(18))**: whenever every relay has strictly
positive power budget `0 < P_k`, `refinementProgram net ρ` satisfies `HasMFCQ` at every feasible
point. -/
theorem hasMFCQ_refinementProgram (net : TwoWayRelayNetwork M K N)
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (hP : ∀ k : Fin K, 0 < net.relayPowerBudget k)
    (z : EuclideanSpace ℝ (Fin K × Fin M × Fin N)) :
    (refinementProgram net ρ).HasMFCQ z := by
  refine ⟨linearIndependent_empty_type, ?_⟩
  let eps : Fin K → ℝ := fun k ↦ net.relayPowerBudget k / (2 * ((M * N : ℕ) + 1))
  have heps_pos : ∀ k, 0 < eps k := fun k ↦ div_pos (hP k) (by positivity)
  let d : EuclideanSpace ℝ (Fin K × Fin M × Fin N) :=
    (WithLp.equiv 2 (Fin K × Fin M × Fin N → ℝ)).symm fun c ↦ eps c.1 - z c
  refine ⟨d, fun i ↦ Empty.elim i, fun j hj ↦ ?_⟩
  rcases j with k | c
  · rw [(hasFDerivAt_ineqCon_inl net ρ k z).fderiv]
    simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply]
    change 0 < -∑ u : Fin M, ∑ ij ∈ activePairSet ρ u k, (eps k - z (k, u, ij.2))
    simp_rw [Finset.sum_sub_distrib]
    rw [neg_sub]
    have hact : ∑ u : Fin M, ∑ ij ∈ activePairSet ρ u k, z (k, u, ij.2) =
        net.relayPowerBudget k := by
      have h0 : (refinementProgram net ρ).ineqCon (Sum.inl k) z = 0 := hj
      dsimp [refinementProgram, relayActivePowerSum] at h0
      linarith
    have hsum_eps : (∑ u : Fin M, ∑ _ ∈ activePairSet ρ u k, eps k) ≤
        (1 / 2 : ℝ) * net.relayPowerBudget k := by
      have hcard : (∑ u : Fin M, ((activePairSet ρ u k).card : ℝ)) ≤ (M * N : ℕ) := by
        exact_mod_cast card_activePairSet_sum_le hρ k
      calc (∑ u : Fin M, ∑ _ ∈ activePairSet ρ u k, eps k)
          = (∑ u : Fin M, ((activePairSet ρ u k).card : ℝ)) * eps k := by
            simp [Finset.sum_mul]
        _ ≤ ((M * N : ℕ) : ℝ) * eps k :=
            mul_le_mul_of_nonneg_right hcard (heps_pos k).le
        _ ≤ (1 / 2 : ℝ) * net.relayPowerBudget k := by
            dsimp [eps]
            rw [div_eq_mul_inv]
            have hle1 : ((M * N : ℕ) : ℝ) * (2 * (((M * N : ℕ) : ℝ) + 1))⁻¹ ≤ 1 / 2 := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
              linarith
            nlinarith [hP k]
    linarith [hP k]
  · rw [(hasFDerivAt_ineqCon_inr net ρ c z).fderiv]
    have hc0 : z c = 0 := hj
    change 0 < d c
    simp only [d, WithLp.equiv_symm_apply_ofLp, hc0, sub_zero]
    exact heps_pos c.1

private lemma refinement_kkt_coordinate {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) {p : Fin K → Fin M → Fin N → ℝ}
    (hp : ∀ k u j, 0 ≤ p k u j) {mult : Fin K ⊕ (Fin K × Fin M × Fin N) → ℝ}
    (hkkt : (refinementProgram net ρ).IsKKTPoint
      ((WithLp.equiv 2 (Fin K × Fin M × Fin N → ℝ)).symm fun c ↦ p c.1 c.2.1 c.2.2)
      Empty.elim mult)
    {u : Fin M} {k : Fin K} {i j : Fin N} (hρ1 : ρ u k i j = 1) :
    pairLagrangianDeriv net u k i j (mult (Sum.inl k)) (p k u j) =
      -mult (Sum.inr (k, u, j)) := by
  let P := refinementProgram net ρ
  let z : EuclideanSpace ℝ (Fin K × Fin M × Fin N) :=
    (WithLp.equiv 2 (Fin K × Fin M × Fin N → ℝ)).symm fun c ↦ p c.1 c.2.1 c.2.2
  have hstat := congr_arg
    (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin K × Fin M × Fin N)) ↦
      L (EuclideanSpace.single (k, u, j) (1 : ℝ)))
    hkkt.2.2.2
  rw [(hasFDerivAt_refinementObj hphys ρ fun c ↦ hp c.1 c.2.1 c.2.2).fderiv] at hstat
  have hinl : (∑ k' : Fin K, mult (Sum.inl k') *
      fderiv ℝ (P.ineqCon (Sum.inl k')) z (EuclideanSpace.single (k, u, j) (1 : ℝ))) =
      -mult (Sum.inl k) := by
    rw [Finset.sum_eq_single k]
    · rw [(hasFDerivAt_ineqCon_inl net ρ k z).fderiv]
      simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply]
      change mult (Sum.inl k) * -∑ u' : Fin M, ∑ ij ∈ activePairSet ρ u' k,
        (EuclideanSpace.single (k, u, j) (1 : ℝ)) (k, u', ij.2) = -mult (Sum.inl k)
      simp only [PiLp.single_apply]
      have hu_sum : (∑ u' : Fin M, ∑ ij ∈ activePairSet ρ u' k,
          if ((k, u', ij.2) : Fin K × Fin M × Fin N) = (k, u, j) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (i, j)]
          · simp
          · rintro ⟨i', j'⟩ hij' hne
            have hj_ne : j' ≠ j := by
              rintro rfl
              exact hne (Prod.ext (hρ.unique_mac_of_bc (mem_activePairSet.mp hij') hρ1) rfl)
            simp [hj_ne]
          · intro hmem
            exact absurd (mem_activePairSet.mpr hρ1) hmem
        · intro u' _ hu'
          refine Finset.sum_eq_zero fun ij _ ↦ ?_
          have hne : ((k, u', ij.2) : Fin K × Fin M × Fin N) ≠ (k, u, j) :=
            fun h ↦ hu' (congrArg (fun t : Fin K × Fin M × Fin N ↦ t.2.1) h)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hu_sum]
      ring
    · intro k' _ hk'
      rw [(hasFDerivAt_ineqCon_inl net ρ k' z).fderiv]
      simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply]
      change mult (Sum.inl k') * -∑ u' : Fin M, ∑ ij ∈ activePairSet ρ u' k',
        (EuclideanSpace.single (k, u, j) (1 : ℝ)) (k', u', ij.2) = 0
      simp only [PiLp.single_apply]
      have h0 : (∑ u' : Fin M, ∑ ij ∈ activePairSet ρ u' k',
          if ((k', u', ij.2) : Fin K × Fin M × Fin N) = (k, u, j) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun ij _ ↦ by
          have hne : ((k', u', ij.2) : Fin K × Fin M × Fin N) ≠ (k, u, j) :=
            fun h ↦ hk' (congrArg Prod.fst h)
          simp [hne]
      rw [h0, neg_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hinr : (∑ c' : Fin K × Fin M × Fin N, mult (Sum.inr c') *
      fderiv ℝ (P.ineqCon (Sum.inr c')) z (EuclideanSpace.single (k, u, j) (1 : ℝ))) =
      mult (Sum.inr (k, u, j)) := by
    rw [Finset.sum_eq_single (k, u, j)]
    · rw [(hasFDerivAt_ineqCon_inr net ρ (k, u, j) z).fderiv]
      simp
    · intro c' _ hc'
      rw [(hasFDerivAt_ineqCon_inr net ρ c' z).fderiv]
      simp [hc']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hobj_eval :
      (-(∑ u' : Fin M, net.userWeight u' • ∑ k' : Fin K, ∑ ij ∈ activePairSet ρ u' k',
          pairSumRateDeriv net u' k' ij.1 ij.2 (z (k', u', ij.2)) •
            EuclideanSpace.proj (𝕜 := ℝ) (k', u', ij.2)))
        (EuclideanSpace.single (k, u, j) (1 : ℝ)) =
      -net.userWeight u * pairSumRateDeriv net u k i j (p k u j) := by
    simp only [neg_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change -(∑ u' : Fin M, net.userWeight u' * ∑ k' : Fin K, ∑ ij ∈ activePairSet ρ u' k',
      pairSumRateDeriv net u' k' ij.1 ij.2 (z (k', u', ij.2)) *
        (EuclideanSpace.single (k, u, j) (1 : ℝ)) (k', u', ij.2)) =
      -net.userWeight u * pairSumRateDeriv net u k i j (p k u j)
    simp only [PiLp.single_apply]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single (i, j)]
        · simp [z]
        · rintro ⟨i', j'⟩ hij' hne
          have hj_ne : j' ≠ j := by
            rintro rfl
            exact hne (Prod.ext (hρ.unique_mac_of_bc (mem_activePairSet.mp hij') hρ1) rfl)
          simp [hj_ne]
        · intro hmem
          exact absurd (mem_activePairSet.mpr hρ1) hmem
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun ij _ ↦ ?_
        have hne : ((k', u, ij.2) : Fin K × Fin M × Fin N) ≠ (k, u, j) :=
          fun h ↦ hk' (congrArg Prod.fst h)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro u' _ hu'
      have hzero : (∑ k' : Fin K, ∑ ij ∈ activePairSet ρ u' k',
          pairSumRateDeriv net u' k' ij.1 ij.2 (z (k', u', ij.2)) *
            if ((k', u', ij.2) : Fin K × Fin M × Fin N) = (k, u, j)
            then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun ij _ ↦ by
          have hne : ((k', u', ij.2) : Fin K × Fin M × Fin N) ≠ (k, u, j) :=
            fun h ↦ hu' (congrArg (fun t : Fin K × Fin M × Fin N ↦ t.2.1) h)
          simp [hne]
      rw [hzero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp only [sub_apply, Fintype.sum_empty, sub_zero, zero_apply, Fintype.sum_sum_type,
    add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    at hstat
  rw [hobj_eval, hinl, hinr] at hstat
  rw [pairLagrangianDeriv_apply]
  linarith

/-- **KKT necessity and water-filling quartic characterization (Section III-C)**:
when `∀ k, 0 < P_k`, any optimal refinement allocation `p*` admits KKT relay multipliers `λ_k ≥ 0`
such that `λ_k (P_k - ∑_{u, (i,j) ∈ A_{u,k}} p*_{k,u,j}) = 0`, every active tuple `(u, k, i, j)`
maximizes `pairLagrangian net u k i j (λ_k)` over `p ≥ 0`, and whenever `0 < λ_k`, `p*_{k,u,j}`
equals the exact quartic water-filling root `optPairPower net u k i j (λ_k)`. -/
theorem exists_kkt_refinement {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) (hP : ∀ k : Fin K, 0 < net.relayPowerBudget k)
    {p : Fin K → Fin M → Fin N → ℝ} (hp : IsRefinementFeasible net ρ p)
    (hmax : ∀ q : Fin K → Fin M → Fin N → ℝ,
      IsRefinementFeasible net ρ q → refinementObjective net ρ q ≤ refinementObjective net ρ p) :
    ∃ lam : Fin K → ℝ,
      (∀ k, 0 ≤ lam k) ∧
      (∀ k, lam k * (net.relayPowerBudget k - relayActivePowerSum ρ p k) = 0) ∧
      (∀ u k i j, ρ u k i j = 1 →
        IsMaxOn (pairLagrangian net u k i j (lam k)) (Set.Ici 0) (p k u j)) ∧
      (∀ u k i j, ρ u k i j = 1 → 0 < lam k →
        p k u j = optPairPower net u k i j (lam k)) := by
  let P := refinementProgram net ρ
  let z : EuclideanSpace ℝ (Fin K × Fin M × Fin N) :=
    (WithLp.equiv 2 (Fin K × Fin M × Fin N → ℝ)).symm fun c ↦ p c.1 c.2.1 c.2.2
  have hz_feas : P.IsFeasible z := by
    refine ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩
    rcases j with k | ⟨k, u, j⟩
    · exact sub_nonneg.mpr (hp.2 k)
    · exact hp.1 k u j
  have hmin : IsLocalMinOn P.obj P.feasibleSet z :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun y hy ↦ by
      have hy_ref : IsRefinementFeasible net ρ (fun k u j ↦ y (k, u, j)) :=
        ⟨fun k u j ↦ hy.2 (Sum.inr (k, u, j)), fun k ↦ sub_nonneg.mp (hy.2 (Sum.inl k))⟩
      exact neg_le_neg (hmax _ hy_ref))
  have hobj_diff : DifferentiableAt ℝ P.obj z :=
    (hasFDerivAt_refinementObj hphys ρ fun c ↦ hp.1 c.1 c.2.1 c.2.2).differentiableAt
  have heq_strict : ∀ i : Empty, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) z) z :=
    fun i ↦ Empty.elim i
  have hineq_diff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) z := by
    rintro (k | c)
    · exact (hasFDerivAt_ineqCon_inl net ρ k z).differentiableAt
    · exact (hasFDerivAt_ineqCon_inr net ρ c z).differentiableAt
  have hmfcq := hasMFCQ_refinementProgram net hρ hP z
  obtain ⟨_, mult, hkkt⟩ :=
    P.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hz_feas hmin hobj_diff heq_strict hineq_diff hmfcq
  have hpair : ∀ u k i j, ρ u k i j = 1 →
      IsMaxOn (pairLagrangian net u k i j (mult (Sum.inl k))) (Set.Ici 0) (p k u j) := by
    intro u k i j hρ1
    have hcoord := refinement_kkt_coordinate hphys hρ hp.1 hkkt hρ1
    have hν_nonneg : 0 ≤ mult (Sum.inr (k, u, j)) := hkkt.2.1 (Sum.inr (k, u, j))
    have hcomp : mult (Sum.inr (k, u, j)) * p k u j = 0 := by
      simpa [P, refinementProgram, z] using hkkt.2.2.1 (Sum.inr (k, u, j))
    exact (isMaxOn_pairLagrangian_iff_kkt hphys u k i j (mult (Sum.inl k)) (hp.1 k u j)).mpr
      ⟨by linarith, by rw [hcoord]; linarith⟩
  refine ⟨fun k ↦ mult (Sum.inl k), fun k ↦ hkkt.2.1 (Sum.inl k), fun k ↦ ?_, hpair,
    fun u k i j hρ1 hlam_pos ↦
      eq_optPairPower_of_isMaxOn hphys u k i j hlam_pos (hp.1 k u j) (hpair u k i j hρ1)⟩
  simpa [P, refinementProgram, z] using hkkt.2.2.1 (Sum.inl k)

private lemma refinementObjective_sub_sum_mul_activePower (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (lam : Fin K → ℝ)
    (p : Fin K → Fin M → Fin N → ℝ) :
    refinementObjective net ρ p - ∑ k : Fin K, lam k * relayActivePowerSum ρ p k =
      ∑ u : Fin M, ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
        pairLagrangian net u k ij.1 ij.2 (lam k) (p k u ij.2) := by
  have h1 : refinementObjective net ρ p =
      ∑ u : Fin M, ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k,
        net.userWeight u * pairSumRate net u k ij.1 ij.2 (p k u ij.2) := by
    rw [refinementObjective_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  have h2 : (∑ k : Fin K, lam k * relayActivePowerSum ρ p k) =
      ∑ u : Fin M, ∑ k : Fin K, ∑ ij ∈ activePairSet ρ u k, lam k * p k u ij.2 := by
    simp only [relayActivePowerSum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1, h2]
  simp only [pairLagrangian_apply, ← Finset.sum_sub_distrib]

/-- **Global KKT sufficiency for power refinement (Eqs. (17)–(18))**: any refinement-feasible power
allocation `p` satisfying nonnegativity, complementary slackness, and per-pair Lagrangian
optimality for multipliers `lam ≥ 0` globally maximizes `refinementObjective net ρ`. -/
theorem isMaxOn_refinement_of_kkt (net : TwoWayRelayNetwork M K N)
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} {p : Fin K → Fin M → Fin N → ℝ}
    (lam : Fin K → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (hcomp : ∀ k, lam k * (net.relayPowerBudget k - relayActivePowerSum ρ p k) = 0)
    (hpair : ∀ u k i j, ρ u k i j = 1 →
      IsMaxOn (pairLagrangian net u k i j (lam k)) (Set.Ici 0) (p k u j))
    {q : Fin K → Fin M → Fin N → ℝ} (hq : IsRefinementFeasible net ρ q) :
    refinementObjective net ρ q ≤ refinementObjective net ρ p := by
  have hlag_le :
      refinementObjective net ρ q - ∑ k : Fin K, lam k * relayActivePowerSum ρ q k ≤
        refinementObjective net ρ p - ∑ k : Fin K, lam k * relayActivePowerSum ρ p k := by
    rw [refinementObjective_sub_sum_mul_activePower, refinementObjective_sub_sum_mul_activePower]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum fun ij hij ↦ ?_
    exact hpair u k ij.1 ij.2 (mem_activePairSet.mp hij) (hq.1 k u ij.2)
  have hpow_le :
      ∑ k : Fin K, lam k * relayActivePowerSum ρ q k ≤
        ∑ k : Fin K, lam k * relayActivePowerSum ρ p k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hq_k : lam k * relayActivePowerSum ρ q k ≤ lam k * net.relayPowerBudget k :=
      mul_le_mul_of_nonneg_left (hq.2 k) (hlam k)
    have hp_k : lam k * net.relayPowerBudget k = lam k * relayActivePowerSum ρ p k :=
      sub_eq_zero.mp (by linear_combination hcomp k)
    exact hq_k.trans_eq hp_k
  linarith

end RefinementMFCQAndKKT

/-! ### 4. Algorithm 1, Proportional Fairness, and Benchmark Schemes (Sections III-C–IV) -/

section Algorithm1AndBenchmarks

variable {M K N : ℕ}

/-- Single dual-subgradient oracle step returning an optimal primal pair `(ρ^(l), p^(l))` for
given dual vector `lam`, using `permAssignment` and `activeOptPairPower` on the Hungarian
matching of `-bestSubProfit net lam`. -/
noncomputable def dualSubgradPair (net : TwoWayRelayNetwork M K N) (hM : 0 < M) (hK : 0 < K)
    (lam : Fin K → ℝ) :
    (Fin M → Fin K → Fin N → Fin N → ℝ) × (Fin K → Fin M → Fin N → ℝ) := by
  classical
  exact if h : IsPhysicalNetwork net ∧ ∀ k, 0 < lam k then
    let σ := Classical.choose
      (ProbabilityTheory.exists_matchingCost_eq_minAssignmentCost
        (fun i j : Fin N ↦ -bestSubProfit net lam i j))
    let ρ := permAssignment (bestUserRelay net hM hK lam) σ
    (ρ, activeOptPairPower net lam ρ)
  else (0, 0)

lemma isSubcarrierAssignment_dualSubgradPair (net : TwoWayRelayNetwork M K N)
    (hM : 0 < M) (hK : 0 < K) (lam : Fin K → ℝ) :
    IsSubcarrierAssignment M K N (dualSubgradPair net hM hK lam).1 := by
  classical
  unfold dualSubgradPair
  split_ifs
  · exact isSubcarrierAssignment_permAssignment _ _
  · exact ⟨fun _ _ _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

lemma isPowerAllocationFor_dualSubgradPair (net : TwoWayRelayNetwork M K N)
    (hM : 0 < M) (hK : 0 < K) (lam : Fin K → ℝ) :
    IsPowerAllocationFor (dualSubgradPair net hM hK lam).1 (dualSubgradPair net hM hK lam).2 := by
  classical
  unfold dualSubgradPair
  split_ifs
  · exact isPowerAllocationFor_activeOptPairPower net lam _
  · exact ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩

/-- Exact dual attainment `g(λ) = L(p^(l), ρ^(l), λ)` at `dualSubgradPair` whenever `λ ≻ 0`. -/
theorem dualFunction_eq_lagrangian_dualSubgradPair {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (hM : 0 < M) (hK : 0 < K)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) :
    dualFunction net lam =
      lagrangian net (dualSubgradPair net hM hK lam).2
        (dualSubgradPair net hM hK lam).1 lam := by
  classical
  by_cases h : IsPhysicalNetwork net ∧ ∀ k, 0 < lam k
  · unfold dualSubgradPair
    split_ifs
    set cost : Fin N → Fin N → ℝ := fun i j ↦ -bestSubProfit net lam i j
    set σ := Classical.choose
      (ProbabilityTheory.exists_matchingCost_eq_minAssignmentCost cost)
    have hσ : ProbabilityTheory.matchingCost cost σ =
        ProbabilityTheory.minAssignmentCost cost :=
      Classical.choose_spec
        (ProbabilityTheory.exists_matchingCost_eq_minAssignmentCost cost)
    have hlag := lagrangian_permAssignment hphys hM hK hlam σ
    have hsum_neg : (∑ i : Fin N, bestSubProfit net lam i (σ i)) =
        -ProbabilityTheory.matchingCost cost σ := by
      simp [ProbabilityTheory.matchingCost_apply, cost, Finset.sum_neg_distrib]
    rw [dualFunction_eq_neg_minAssignmentCost hphys hM hK hlam, hlag, hsum_neg, hσ]
  · exact absurd ⟨hphys, hlam⟩ h

/-- Dual subgradient `d^(l) = dualSubgradient net (dualSubgradPair net hM hK lam).2` in
Algorithm 1 (Line 5). -/
noncomputable def dualSubgradAlgSubgrad (net : TwoWayRelayNetwork M K N) (hM : 0 < M) (hK : 0 < K)
    (lam : Fin K → ℝ) : Fin K → ℝ :=
  dualSubgradient net (dualSubgradPair net hM hK lam).2

/-- Dual iterate sequence `λ^{(l)}` generated by Algorithm 1 starting from `max 0 λ^{(0)}`
with step sizes `ω l ≥ 0`. -/
noncomputable def dualSubgradAlgLam (net : TwoWayRelayNetwork M K N) (hM : 0 < M) (hK : 0 < K)
    (lam₀ : Fin K → ℝ) (ω : ℕ → ℝ) : ℕ → Fin K → ℝ
  | 0 => fun k ↦ max 0 (lam₀ k)
  | l + 1 =>
      let lam := dualSubgradAlgLam net hM hK lam₀ ω l
      dualSubgradDescentStep lam (dualSubgradAlgSubgrad net hM hK lam) (ω l)

lemma dualSubgradAlgLam_nonneg (net : TwoWayRelayNetwork M K N) (hM : 0 < M) (hK : 0 < K)
    (lam₀ : Fin K → ℝ) (ω : ℕ → ℝ) (l : ℕ) (k : Fin K) :
    0 ≤ dualSubgradAlgLam net hM hK lam₀ ω l k := by
  cases l with
  | zero => exact le_max_left 0 (lam₀ k)
  | succ m =>
    exact dualSubgradDescentStep_nonneg (dualSubgradAlgLam net hM hK lam₀ ω m)
      (dualSubgradAlgSubgrad net hM hK (dualSubgradAlgLam net hM hK lam₀ ω m)) (ω m) k

/-- **One-step Lyapunov / Fejér inequality for Algorithm 1**: at any iteration `l` where
`λ^{(l)} ≻ 0` and `ω l ≥ 0`, `‖λ^{(l+1)} - λ*‖₂² ≤ ‖λ^{(l)} - λ*‖₂² - 2 ω_l (g(λ^{(l)}) - g(λ*))
+ ω_l² ‖d^{(l)}‖₂²` for every `λ* ≥ 0`. -/
theorem dualSubgradAlg_fejer {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (hM : 0 < M) (hK : 0 < K) (lam₀ : Fin K → ℝ) (ω : ℕ → ℝ) (l : ℕ)
    (hpos : ∀ k, 0 < dualSubgradAlgLam net hM hK lam₀ ω l k) (hω : 0 ≤ ω l)
    {lamStar : Fin K → ℝ} (hlamStar : ∀ k, 0 ≤ lamStar k) :
    ∑ k : Fin K, (dualSubgradAlgLam net hM hK lam₀ ω (l + 1) k - lamStar k) ^ 2 ≤
      ∑ k : Fin K, (dualSubgradAlgLam net hM hK lam₀ ω l k - lamStar k) ^ 2 -
        2 * ω l * (dualFunction net (dualSubgradAlgLam net hM hK lam₀ ω l) -
          dualFunction net lamStar) +
        ω l ^ 2 * ∑ k : Fin K,
          (dualSubgradAlgSubgrad net hM hK (dualSubgradAlgLam net hM hK lam₀ ω l) k) ^ 2 := by
  let lam := dualSubgradAlgLam net hM hK lam₀ ω l
  exact dualSubgradDescentStep_fejer hphys
    (isSubcarrierAssignment_dualSubgradPair net hM hK lam)
    (isPowerAllocationFor_dualSubgradPair net hM hK lam)
    (dualFunction_eq_lagrangian_dualSubgradPair hphys hM hK hpos)
    hlamStar hω

/-- **Telescoping dual suboptimality inequality for Algorithm 1**: over `T` iterations with
`0 < λ^{(l)}`, `0 ≤ ω l`, and `‖d^{(l)}‖₂ ≤ B`,
`2 ∑_{l < T} ω_l (g(λ^{(l)}) - g(λ*)) ≤ ‖λ^{(0)} - λ*‖₂² + B² ∑_{l < T} ω_l²`. -/
theorem dualSubgradAlg_telescoping {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (hM : 0 < M) (hK : 0 < K) (lam₀ : Fin K → ℝ) (ω : ℕ → ℝ) (T : ℕ)
    (hpos : ∀ l < T, ∀ k, 0 < dualSubgradAlgLam net hM hK lam₀ ω l k)
    (hω : ∀ l < T, 0 ≤ ω l) {B : ℝ}
    (hB : ∀ l < T, ∑ k : Fin K,
      (dualSubgradAlgSubgrad net hM hK (dualSubgradAlgLam net hM hK lam₀ ω l) k) ^ 2 ≤ B ^ 2)
    {lamStar : Fin K → ℝ} (hlamStar : ∀ k, 0 ≤ lamStar k) :
    2 * ∑ l ∈ Finset.range T, ω l *
        (dualFunction net (dualSubgradAlgLam net hM hK lam₀ ω l) - dualFunction net lamStar) ≤
      (∑ k : Fin K, (dualSubgradAlgLam net hM hK lam₀ ω 0 k - lamStar k) ^ 2) +
        B ^ 2 * ∑ l ∈ Finset.range T, ω l ^ 2 := by
  let lam := dualSubgradAlgLam net hM hK lam₀ ω
  let d : ℕ → Fin K → ℝ := fun l ↦ dualSubgradAlgSubgrad net hM hK (lam l)
  have htel : ∀ t ≤ T,
      (∑ k : Fin K, (lam t k - lamStar k) ^ 2) +
        2 * ∑ l ∈ Finset.range t, ω l * (dualFunction net (lam l) - dualFunction net lamStar) ≤
      (∑ k : Fin K, (lam 0 k - lamStar k) ^ 2) +
        B ^ 2 * ∑ l ∈ Finset.range t, ω l ^ 2 := by
    intro t ht
    induction t with
    | zero => simp
    | succ m ih =>
      have hmT : m < T := ht
      have hih := ih (by omega)
      have hstep := dualSubgradAlg_fejer hphys hM hK lam₀ ω m (hpos m hmT) (hω m hmT) hlamStar
      have hbd : ω m ^ 2 * ∑ k : Fin K, (d m k) ^ 2 ≤ B ^ 2 * ω m ^ 2 := by
        rw [mul_comm (B ^ 2) (ω m ^ 2)]
        exact mul_le_mul_of_nonneg_left (hB m hmT) (sq_nonneg _)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hT := htel T le_rfl
  have hnonneg : 0 ≤ ∑ k : Fin K, (lam T k - lamStar k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **Best-iterate dual suboptimality bound for Algorithm 1**: for `T > 0` iterations with
`0 < λ^{(l)}`, `0 ≤ ω l`, `0 < ∑_{l < T} ω_l`, and `‖d^{(l)}‖₂ ≤ B`, the best iterate over
`l < T` satisfies
`min_{l < T} g(λ^{(l)}) - g(λ*) ≤ (‖λ^{(0)} - λ*‖₂² + B² ∑_{l < T} ω_l²) / (2 ∑_{l < T} ω_l)`.
-/
theorem dualSubgradAlg_best_iterate_le {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (hM : 0 < M) (hK : 0 < K) (lam₀ : Fin K → ℝ)
    (ω : ℕ → ℝ) (T : ℕ) (hT : 0 < T)
    (hpos : ∀ l < T, ∀ k, 0 < dualSubgradAlgLam net hM hK lam₀ ω l k)
    (hω : ∀ l < T, 0 ≤ ω l) (hωsum : 0 < ∑ l ∈ Finset.range T, ω l) {B : ℝ}
    (hB : ∀ l < T, ∑ k : Fin K,
      (dualSubgradAlgSubgrad net hM hK (dualSubgradAlgLam net hM hK lam₀ ω l) k) ^ 2 ≤ B ^ 2)
    {lamStar : Fin K → ℝ} (hlamStar : ∀ k, 0 ≤ lamStar k) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun l ↦ dualFunction net (dualSubgradAlgLam net hM hK lam₀ ω l)) -
      dualFunction net lamStar ≤
      ((∑ k : Fin K, (dualSubgradAlgLam net hM hK lam₀ ω 0 k - lamStar k) ^ 2) +
        B ^ 2 * ∑ l ∈ Finset.range T, ω l ^ 2) / (2 * ∑ l ∈ Finset.range T, ω l) := by
  let lam := dualSubgradAlgLam net hM hK lam₀ ω
  let m : ℝ := (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
    (fun l ↦ dualFunction net (lam l))
  have htel := dualSubgradAlg_telescoping hphys hM hK lam₀ ω T hpos hω hB hlamStar
  have hle_sum : (∑ l ∈ Finset.range T, ω l) * (m - dualFunction net lamStar) ≤
      ∑ l ∈ Finset.range T, ω l * (dualFunction net (lam l) - dualFunction net lamStar) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hm_le : m ≤ dualFunction net (lam l) := Finset.inf'_le _ hl
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hm_le _) (hω l (Finset.mem_range.mp hl))
  have hmul : 2 * (∑ l ∈ Finset.range T, ω l) * (m - dualFunction net lamStar) ≤
      (∑ k : Fin K, (lam 0 k - lamStar k) ^ 2) + B ^ 2 * ∑ l ∈ Finset.range T, ω l ^ 2 := by
    calc 2 * (∑ l ∈ Finset.range T, ω l) * (m - dualFunction net lamStar)
        = 2 * ((∑ l ∈ Finset.range T, ω l) * (m - dualFunction net lamStar)) := by ring
      _ ≤ 2 * ∑ l ∈ Finset.range T, ω l *
            (dualFunction net (lam l) - dualFunction net lamStar) := by linarith
      _ ≤ (∑ k : Fin K, (lam 0 k - lamStar k) ^ 2) + B ^ 2 * ∑ l ∈ Finset.range T, ω l ^ 2 :=
          htel
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- **Asymptotic dual convergence of Algorithm 1 (Section III-B, Eq. (15) and line 420)**:
if `λ*` minimizes `g(λ)` over `λ ≥ 0`, all iterates remain positive with bounded subgradients
`‖d^{(l)}‖₂ ≤ B`, and the nonnegative step sizes satisfy `∑_{l=0}^∞ ω_l = +∞` and
`(∑_{l < T} ω_l²) / (∑_{l < T} ω_l) → 0` (diminishing nonsummable rule), then the running best
dual value converges to `g(λ*)` as `T → ∞`. -/
theorem dualSubgradAlg_tendsto_best_iterate {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (hM : 0 < M) (hK : 0 < K) (lam₀ : Fin K → ℝ)
    (ω : ℕ → ℝ)
    (hpos : ∀ l k, 0 < dualSubgradAlgLam net hM hK lam₀ ω l k)
    (hω : ∀ l, 0 ≤ ω l) {B : ℝ}
    (hB : ∀ l, ∑ k : Fin K,
      (dualSubgradAlgSubgrad net hM hK (dualSubgradAlgLam net hM hK lam₀ ω l) k) ^ 2 ≤ B ^ 2)
    (hsum_inf : Tendsto (fun T ↦ ∑ l ∈ Finset.range T, ω l) atTop atTop)
    (hratio : Tendsto (fun T ↦ (∑ l ∈ Finset.range T, ω l ^ 2) /
      (∑ l ∈ Finset.range T, ω l)) atTop (nhds 0))
    {lamStar : Fin K → ℝ} (hlamStar : ∀ k, 0 ≤ lamStar k)
    (hmin : IsMinOn (dualFunction net) {z : Fin K → ℝ | ∀ k, 0 ≤ z k} lamStar) :
    Tendsto (fun T ↦ (Finset.range (T + 1)).inf'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun l ↦ dualFunction net (dualSubgradAlgLam net hM hK lam₀ ω l)))
      atTop (nhds (dualFunction net lamStar)) := by
  let lam := dualSubgradAlgLam net hM hK lam₀ ω
  let R0 : ℝ := ∑ k : Fin K, (lam 0 k - lamStar k) ^ 2
  let bound : ℕ → ℝ := fun T ↦
    dualFunction net lamStar +
      (R0 / (2 * ∑ l ∈ Finset.range (T + 1), ω l) +
        (B ^ 2 / 2) * ((∑ l ∈ Finset.range (T + 1), ω l ^ 2) /
          (∑ l ∈ Finset.range (T + 1), ω l)))
  have hsum_tend : Tendsto (fun T ↦ ∑ l ∈ Finset.range (T + 1), ω l) atTop atTop :=
    hsum_inf.comp (tendsto_add_atTop_nat 1)
  have hratio_tend : Tendsto (fun T ↦ (∑ l ∈ Finset.range (T + 1), ω l ^ 2) /
      (∑ l ∈ Finset.range (T + 1), ω l)) atTop (nhds 0) :=
    hratio.comp (tendsto_add_atTop_nat 1)
  have hbound_tend : Tendsto bound atTop (nhds (dualFunction net lamStar)) := by
    have hterm1 : Tendsto (fun T ↦ R0 / (2 * ∑ l ∈ Finset.range (T + 1), ω l)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop zero_lt_two hsum_tend)
    have hterm2 : Tendsto (fun T ↦ (B ^ 2 / 2) * ((∑ l ∈ Finset.range (T + 1), ω l ^ 2) /
        (∑ l ∈ Finset.range (T + 1), ω l))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := B ^ 2 / 2)).mul hratio_tend
    simpa [bound] using (tendsto_const_nhds (x := dualFunction net lamStar)).add (hterm1.add hterm2)
  have hlower : ∀ T : ℕ, dualFunction net lamStar ≤
      (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun l ↦ dualFunction net (lam l)) := by
    intro T
    refine Finset.le_inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) _ fun l _ ↦ ?_
    exact hmin (dualSubgradAlgLam_nonneg net hM hK lam₀ ω l)
  have hupper : ∀ᶠ T : ℕ in atTop,
      (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun l ↦ dualFunction net (lam l)) ≤ bound T := by
    filter_upwards [hsum_tend.eventually_gt_atTop 0] with T hT_pos
    have hbest := dualSubgradAlg_best_iterate_le hphys hM hK lam₀ ω (T + 1) (Nat.succ_pos T)
      (fun l _ k ↦ hpos l k) (fun l _ ↦ hω l) hT_pos (fun l _ ↦ hB l) hlamStar
    have hdiv_eq : (R0 + B ^ 2 * ∑ l ∈ Finset.range (T + 1), ω l ^ 2) /
          (2 * ∑ l ∈ Finset.range (T + 1), ω l) =
        R0 / (2 * ∑ l ∈ Finset.range (T + 1), ω l) +
          (B ^ 2 / 2) * ((∑ l ∈ Finset.range (T + 1), ω l ^ 2) /
            (∑ l ∈ Finset.range (T + 1), ω l)) := by
      field_simp [hT_pos.ne']
    rw [hdiv_eq] at hbest
    dsimp [bound]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Eventually.of_forall hlower) hupper

/-- Refined primal output `(p*, ρ*)` of Algorithm 1 (Lines 6–7): takes the dual assignment
`ρ* = (dualSubgradPair net hM hK lam).1` and refines the relay power allocation via Eqs. (17)–(18)
(`exists_isMaxOn_refinement`). -/
noncomputable def dualSubgradAlgRefine (net : TwoWayRelayNetwork M K N) (hM : 0 < M) (hK : 0 < K)
    (lam : Fin K → ℝ) :
    (Fin K → Fin M → Fin N → ℝ) × (Fin M → Fin K → Fin N → Fin N → ℝ) := by
  classical
  let ρ := (dualSubgradPair net hM hK lam).1
  exact if h : IsPhysicalNetwork net then
    let p := Classical.choose
      (exists_isMaxOn_refinement h (isSubcarrierAssignment_dualSubgradPair net hM hK lam))
    (p, ρ)
  else (0, ρ)

/-- **Unconditional primal feasibility and refinement optimality of Algorithm 1's output**:
on any physical network with `0 < M`, `0 < K`, and any `λ`, `dualSubgradAlgRefine` returns a
primal feasible pair `(p*, ρ*)` maximizing `refinementObjective net ρ*` over all
refinement-feasible power allocations. -/
theorem isPrimalFeasible_dualSubgradAlgRefine {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (hM : 0 < M) (hK : 0 < K) (lam : Fin K → ℝ) :
    let res := dualSubgradAlgRefine net hM hK lam
    IsPrimalFeasible net res.1 res.2 ∧
      weightedSumRate net res.1 res.2 ≤ primalOptimalValue net ∧
      (∀ q : Fin K → Fin M → Fin N → ℝ,
        IsRefinementFeasible net res.2 q →
          refinementObjective net res.2 q ≤ refinementObjective net res.2 res.1) := by
  classical
  by_cases h : IsPhysicalNetwork net
  · unfold dualSubgradAlgRefine
    split_ifs
    have hspec := Classical.choose_spec
      (exists_isMaxOn_refinement h (isSubcarrierAssignment_dualSubgradPair net hM hK lam))
    exact ⟨hspec.1, weightedSumRate_le_primalOptimalValue hphys hspec.1, hspec.2.1⟩
  · exact absurd hphys h

/-- **Zero-duality-gap certificate (Section III-C)**: if `(pDual, ρDual)` attains `g(λ)` with
`λ ≥ 0`, satisfies the per-relay power budgets `SatisfiesRelayPowerBudget net pDual`, and has
complementary slackness `λ_k (P_k - ∑_{u,j} pDual_{k,u,j}) = 0` for all `k`, then `(pDual, ρDual)`
is globally primal optimal and the duality gap vanishes. -/
theorem isPrimalOptimal_of_zero_dual_slack {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {p : Fin K → Fin M → Fin N → ℝ}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (hp : IsPowerAllocationFor ρ p) (hbud : SatisfiesRelayPowerBudget net p)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hlag : dualFunction net lam = lagrangian net p ρ lam)
    (hslack : ∀ k : Fin K,
      lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j) = 0) :
    IsPrimalOptimal net p ρ ∧ primalOptimalValue net = dualFunction net lam := by
  have hfeas : IsPrimalFeasible net p ρ := ⟨hρ, hp, hbud⟩
  have hsum_zero : (∑ k : Fin K,
      lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hslack k
  have hws_eq : weightedSumRate net p ρ = dualFunction net lam := by
    rw [hlag, lagrangian_apply, hsum_zero, add_zero]
  have hopt : IsPrimalOptimal net p ρ := by
    refine ⟨hfeas, fun p' ρ' hp' ↦ ?_⟩
    rw [hws_eq]
    exact weightedSumRate_le_dualFunction hphys hp' hlam
  have hval : primalOptimalValue net = dualFunction net lam := by
    rw [← (isPrimalOptimal_iff_weightedSumRate_eq_primalOptimalValue hphys).mp hopt |>.2, hws_eq]
  exact ⟨hopt, hval⟩

/-- Dynamic proportional-fair user priority weight `w_u^{(t)} = 1 / T_u^{(t)}` (Section III-D). -/
noncomputable def proportionalFairWeight (accumRate : Fin M → ℝ) (u : Fin M) : ℝ :=
  1 / accumRate u

/-- Uniform unit user weights `w_u = 1` for pure throughput maximization (Section III-D). -/
def pureThroughputWeight (M : ℕ) : Fin M → ℝ :=
  fun _ ↦ 1

/-- Network copy with updated user priority weights `w : Fin M → ℝ` (Section III-D). -/
def withUserWeights (net : TwoWayRelayNetwork M K N) (w : Fin M → ℝ) :
    TwoWayRelayNetwork M K N where
  hMac := net.hMac
  fMac := net.fMac
  hBc := net.hBc
  fBc := net.fBc
  pBs := net.pBs
  pMs := net.pMs
  relayPowerBudget := net.relayPowerBudget
  userWeight := w

lemma proportionalFairWeight_pos {accumRate : Fin M → ℝ} {u : Fin M} (hT : 0 < accumRate u) :
    0 < proportionalFairWeight accumRate u :=
  one_div_pos.mpr hT

lemma proportionalFairWeight_nonneg {accumRate : Fin M → ℝ} {u : Fin M} (hT : 0 < accumRate u) :
    0 ≤ proportionalFairWeight accumRate u :=
  (proportionalFairWeight_pos hT).le

lemma proportionalFairWeight_antitone {T₁ T₂ : Fin M → ℝ} {u : Fin M}
    (hT₁ : 0 < T₁ u) (hle : T₁ u ≤ T₂ u) :
    proportionalFairWeight T₂ u ≤ proportionalFairWeight T₁ u :=
  one_div_le_one_div_of_le hT₁ hle

lemma isPhysicalNetwork_withUserWeights {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {w : Fin M → ℝ} (hw : ∀ u, 0 ≤ w u) :
    IsPhysicalNetwork (withUserWeights net w) :=
  ⟨hphys.1, hphys.2.1, hphys.2.2.1, hw⟩

lemma isReciprocalNetwork_withUserWeights {net : TwoWayRelayNetwork M K N}
    (hrec : IsReciprocalNetwork net) (w : Fin M → ℝ) :
    IsReciprocalNetwork (withUserWeights net w) :=
  hrec

/-- **Equal Power Assignment (EPA) relay power allocation (Section IV)**: distributes relay `k`'s
budget uniformly (`P_k / N`) across active BC subcarriers `j` assigned to `(u, k)`. -/
noncomputable def epaRelayPower (net : TwoWayRelayNetwork M K N)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (k : Fin K) (u : Fin M) (j : Fin N) : ℝ := by
  classical
  exact if ∃ i : Fin N, ρ u k i j = 1 then net.relayPowerBudget k / (N : ℝ) else 0

lemma epaRelayPower_eq_of_exists (net : TwoWayRelayNetwork M K N)
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} {k : Fin K} {u : Fin M} {j : Fin N}
    (h : ∃ i : Fin N, ρ u k i j = 1) :
    epaRelayPower net ρ k u j = net.relayPowerBudget k / (N : ℝ) := by
  classical
  change (if ∃ i : Fin N, ρ u k i j = 1 then net.relayPowerBudget k / (N : ℝ) else 0) =
    net.relayPowerBudget k / (N : ℝ)
  split_ifs
  rfl

lemma isPowerAllocationFor_epaRelayPower {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsPowerAllocationFor ρ (epaRelayPower net ρ) := by
  classical
  refine ⟨fun k u j ↦ ?_, fun k u j hzero ↦ ?_⟩
  · unfold epaRelayPower
    split_ifs
    · exact div_nonneg (hphys.relayPowerBudget_nonneg k) (Nat.cast_nonneg N)
    · exact le_rfl
  · unfold epaRelayPower
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hi.symm.trans (hzero i)) one_ne_zero
    · rfl

/-- **Unconditional primal feasibility of Equal Power Assignment (EPA)**: for every physical
network and every binary subcarrier assignment `ρ ∈ T`, `(epaRelayPower net ρ, ρ)` is
primal feasible (`IsPrimalFeasible net (epaRelayPower net ρ) ρ`). -/
theorem isPrimalFeasible_epaRelayPower {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) :
    IsPrimalFeasible net (epaRelayPower net ρ) ρ := by
  classical
  refine ⟨hρ, isPowerAllocationFor_epaRelayPower hphys ρ, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hphys.relayPowerBudget_nonneg k]
  · have hcol : ∀ j : Fin N,
        (∑ u : Fin M, epaRelayPower net ρ k u j) ≤ net.relayPowerBudget k / (N : ℝ) := by
      intro j
      by_cases hex : ∃ u : Fin M, ∃ i : Fin N, ρ u k i j = 1
      · obtain ⟨u₀, i₀, hρ1⟩ := hex
        have hu_uniq : ∀ u : Fin M, u ≠ u₀ → ¬ ∃ i : Fin N, ρ u k i j = 1 := by
          rintro u hu ⟨i, hi⟩
          have hpair : ρ u₀ k i₀ j + ρ u k i j ≤
              ∑ u' : Fin M, ∑ k' : Fin K, ∑ i' : Fin N, ρ u' k' i' j := by
            have hin : ρ u₀ k i₀ j + ρ u k i j ≤
                (∑ i' : Fin N, ρ u₀ k i' j) + ∑ i' : Fin N, ρ u k i' j :=
              add_le_add
                (Finset.single_le_sum (fun i' _ ↦ hρ.nonneg u₀ k i' j) (Finset.mem_univ i₀))
                (Finset.single_le_sum (fun i' _ ↦ hρ.nonneg u k i' j) (Finset.mem_univ i))
            have hk1 : (∑ i' : Fin N, ρ u₀ k i' j) ≤ ∑ k' : Fin K, ∑ i' : Fin N, ρ u₀ k' i' j :=
              Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ hρ.nonneg u₀ k' i' j)
                (Finset.mem_univ k)
            have hk2 : (∑ i' : Fin N, ρ u k i' j) ≤ ∑ k' : Fin K, ∑ i' : Fin N, ρ u k' i' j :=
              Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ hρ.nonneg u k' i' j)
                (Finset.mem_univ k)
            have hu2 : (∑ k' : Fin K, ∑ i' : Fin N, ρ u₀ k' i' j) +
                  (∑ k' : Fin K, ∑ i' : Fin N, ρ u k' i' j) ≤
                ∑ u' : Fin M, ∑ k' : Fin K, ∑ i' : Fin N, ρ u' k' i' j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩),
                ← add_assoc]
              exact le_add_of_nonneg_right <| Finset.sum_nonneg fun u' _ ↦
                Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ hρ.nonneg u' k' i' j
            linarith
          linarith [hρ.2.2 j]
        rw [Finset.sum_eq_single u₀]
        · unfold epaRelayPower
          split_ifs with h
          · exact le_rfl
          · exact absurd ⟨i₀, hρ1⟩ h
        · intro u _ hu
          unfold epaRelayPower
          split_ifs with h
          · exact absurd h (hu_uniq u hu)
          · rfl
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · push Not at hex
        have hsum0 : (∑ u : Fin M, epaRelayPower net ρ k u j) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            unfold epaRelayPower
            split_ifs with h
            · obtain ⟨i, hi⟩ := h
              exact absurd hi (hex u i)
            · rfl
        rw [hsum0]
        exact div_nonneg (hphys.relayPowerBudget_nonneg k) (Nat.cast_nonneg N)
    rw [Finset.sum_comm]
    calc (∑ j : Fin N, ∑ u : Fin M, epaRelayPower net ρ k u j)
        ≤ ∑ _j : Fin N, net.relayPowerBudget k / (N : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (N : ℝ) * (net.relayPowerBudget k / (N : ℝ)) := by simp
      _ = net.relayPowerBudget k := by
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hN0]

/-- Per-tuple weighted rate reward `w_u R_{u,k,i,j}(P_k / N)` under Equal Power Assignment. -/
noncomputable def epaPairReward (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) : ℝ :=
  net.userWeight u * pairSumRate net u k i j (net.relayPowerBudget k / (N : ℝ))

@[simp, grind =]
lemma epaPairReward_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) :
    epaPairReward net u k i j =
      net.userWeight u * pairSumRate net u k i j (net.relayPowerBudget k / (N : ℝ)) :=
  by rfl

lemma weightedSumRate_epaRelayPower (net : TwoWayRelayNetwork M K N)
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ) :
    weightedSumRate net (epaRelayPower net ρ) ρ =
      ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
        ρ u k i j * epaPairReward net u k i j := by
  classical
  rw [weightedSumRate_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hρ.1 u k i j with h0 | h1
  · simp [h0]
  · unfold epaRelayPower
    split_ifs with hex
    · simp only [epaPairReward]
      ring
    · exact absurd ⟨i, h1⟩ hex

/-- Real-valued assignment indicator induced by a Boolean subcarrier-pairing table. -/
def epaBoolToRho (b : Fin M → Fin K → Fin N → Fin N → Bool)
    (u : Fin M) (k : Fin K) (i j : Fin N) : ℝ :=
  if b u k i j then 1 else 0

/-- Finite set of Boolean tables encoding valid subcarrier assignments in `T`. -/
noncomputable def epaBoolSet (M K N : ℕ) :
    Finset (Fin M → Fin K → Fin N → Fin N → Bool) := by
  classical
  exact Finset.univ.filter fun b ↦ IsSubcarrierAssignment M K N (epaBoolToRho b)

lemma epaBoolSet_nonempty (M K N : ℕ) : (epaBoolSet M K N).Nonempty := by
  classical
  refine ⟨fun _ _ _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hzero : epaBoolToRho (M := M) (K := K) (N := N) (fun _ _ _ _ ↦ false) = 0 := by
    funext u k i j
    rfl
  rw [hzero]
  exact ⟨fun _ _ _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Optimal subcarrier assignment `ρ*_{EPA} ∈ T` under Equal Power Assignment (Section IV),
maximizing `weightedSumRate net (epaRelayPower net ρ) ρ` over all `ρ ∈ T`. -/
noncomputable def epaOptAssignment (net : TwoWayRelayNetwork M K N) :
    Fin M → Fin K → Fin N → Fin N → ℝ := by
  classical
  exact epaBoolToRho (Classical.choose (Finset.exists_max_image (epaBoolSet M K N)
    (fun b : Fin M → Fin K → Fin N → Fin N → Bool ↦
      weightedSumRate net (epaRelayPower net (epaBoolToRho b)) (epaBoolToRho b))
    (epaBoolSet_nonempty M K N)))

lemma isSubcarrierAssignment_epaOptAssignment (net : TwoWayRelayNetwork M K N) :
    IsSubcarrierAssignment M K N (epaOptAssignment net) := by
  classical
  unfold epaOptAssignment
  have hspec := Classical.choose_spec (Finset.exists_max_image (epaBoolSet M K N)
    (fun b : Fin M → Fin K → Fin N → Fin N → Bool ↦
      weightedSumRate net (epaRelayPower net (epaBoolToRho b)) (epaBoolToRho b))
    (epaBoolSet_nonempty M K N))
  exact (Finset.mem_filter.mp hspec.1).2

/-- Optimal EPA achieves at least the weighted sum-rate of any subcarrier assignment `ρ ∈ T`
paired with uniform power `epaRelayPower net ρ`. -/
theorem weightedSumRate_epaRelayPower_le_epaOpt (net : TwoWayRelayNetwork M K N)
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ) :
    weightedSumRate net (epaRelayPower net ρ) ρ ≤
      weightedSumRate net (epaRelayPower net (epaOptAssignment net)) (epaOptAssignment net) := by
  classical
  unfold epaOptAssignment
  have hspec := Classical.choose_spec (Finset.exists_max_image (epaBoolSet M K N)
    (fun b : Fin M → Fin K → Fin N → Fin N → Bool ↦
      weightedSumRate net (epaRelayPower net (epaBoolToRho b)) (epaBoolToRho b))
    (epaBoolSet_nonempty M K N))
  let b : Fin M → Fin K → Fin N → Fin N → Bool := fun u k i j ↦ decide (ρ u k i j = 1)
  have hb_eq : epaBoolToRho b = ρ := by
    funext u k i j
    rcases hρ.1 u k i j with h0 | h1
    · simp [epaBoolToRho, b, h0]
    · simp [epaBoolToRho, b, h1]
  have hb_mem : b ∈ epaBoolSet M K N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_eq ▸ hρ⟩
  have hle := hspec.2 b hb_mem
  rwa [hb_eq] at hle

/-- **Random Resource Allocation (RRA) assignment (Section IV)**: induced by any chosen
permutation `σ : Equiv.Perm (Fin N)` and user-relay pair map `sel : Fin N → Fin N → Fin M × Fin K`
with uniform relay power `epaRelayPower`. -/
def rraAssignment (sel : Fin N → Fin N → Fin M × Fin K) (σ : Equiv.Perm (Fin N)) :
    Fin M → Fin K → Fin N → Fin N → ℝ :=
  permAssignment sel σ

@[simp, grind =]
lemma rraAssignment_apply (sel : Fin N → Fin N → Fin M × Fin K) (σ : Equiv.Perm (Fin N))
    (u : Fin M) (k : Fin K) (i j : Fin N) :
    rraAssignment sel σ u k i j = permAssignment sel σ u k i j :=
  by rfl

lemma isSubcarrierAssignment_rraAssignment (sel : Fin N → Fin N → Fin M × Fin K)
    (σ : Equiv.Perm (Fin N)) :
    IsSubcarrierAssignment M K N (rraAssignment sel σ) :=
  isSubcarrierAssignment_permAssignment sel σ

/-- **Benchmark dominance chain (Section IV, Fig. 2)**: on every physical network, for any RRA
choice `(sel, σ)`, `(epaRelayPower net (rraAssignment sel σ), rraAssignment sel σ)` and
`(epaRelayPower net (epaOptAssignment net), epaOptAssignment net)` are both primal feasible, and
`R_{RRA} ≤ R_{EPA} ≤ R*_{primal}`. -/
theorem weightedSumRate_rra_le_epaOpt {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (sel : Fin N → Fin N → Fin M × Fin K)
    (σ : Equiv.Perm (Fin N)) :
    let ρRRA := rraAssignment sel σ
    let ρEPA := epaOptAssignment net
    IsPrimalFeasible net (epaRelayPower net ρRRA) ρRRA ∧
      IsPrimalFeasible net (epaRelayPower net ρEPA) ρEPA ∧
      weightedSumRate net (epaRelayPower net ρRRA) ρRRA ≤
        weightedSumRate net (epaRelayPower net ρEPA) ρEPA ∧
      weightedSumRate net (epaRelayPower net ρEPA) ρEPA ≤ primalOptimalValue net := by
  intro ρRRA ρEPA
  have hfeasRRA : IsPrimalFeasible net (epaRelayPower net ρRRA) ρRRA :=
    isPrimalFeasible_epaRelayPower hphys (isSubcarrierAssignment_rraAssignment sel σ)
  have hfeasEPA : IsPrimalFeasible net (epaRelayPower net ρEPA) ρEPA :=
    isPrimalFeasible_epaRelayPower hphys (isSubcarrierAssignment_epaOptAssignment net)
  have h1 : weightedSumRate net (epaRelayPower net ρRRA) ρRRA ≤
      weightedSumRate net (epaRelayPower net ρEPA) ρEPA :=
    weightedSumRate_epaRelayPower_le_epaOpt net (isSubcarrierAssignment_rraAssignment sel σ)
  have h2 : weightedSumRate net (epaRelayPower net ρEPA) ρEPA ≤ primalOptimalValue net :=
    weightedSumRate_le_primalOptimalValue hphys hfeasEPA
  exact ⟨hfeasRRA, hfeasEPA, h1, h2⟩

end Algorithm1AndBenchmarks

end Papers.arxiv_1201_0081


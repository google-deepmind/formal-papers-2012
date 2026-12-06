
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

public import Papers.arxiv_1201_0081.PowerRefinement

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Dominance, Zero Duality Gap, and Joint Non-Vacuity on a 2x2x2 Relay Network

Constructs an explicit, non-degenerate 2-user, 2-relay, 2-subcarrier OFDMA two-way relay
network `benchmarkNet : TwoWayRelayNetwork 2 2 2` satisfying both physical nonnegativity
(`IsPhysicalNetwork`) and TDD channel reciprocity (`IsReciprocalNetwork`), and establishes:

1. **Exact throughput evaluations and strict benchmark hierarchy (Section IV, Fig. 2)**:
   - Diagonal Random Resource Allocation (`benchmarkRraAssignment`) achieves exact weighted
     sum-rate `R_{RRA} = log_2(171 / 77)`.
   - Optimal Equal Power Assignment (`epaOptAssignment benchmarkNet`, attained by cross-subcarrier
     pairing `benchmarkCrossAssignment`) achieves exact weighted sum-rate
     `R_{EPA} = log_2(276 / 77)`.
   - Joint subcarrier pairing and relay power allocation (`benchmarkJointPower`,
     `benchmarkCrossAssignment`) concentrates each relay's peak power budget `P_k = 2` onto its
     matched strong subcarrier pair, achieving `R_{Joint} = log_2(287 / 54)`.
   - Strict ordering `R_{RRA} < R_{EPA} < R_{Joint}` (`benchmark_strict_dominance`).
2. **Global MINLP optimality, exact quartic roots, and zero duality gap**:
   at dual multiplier `λ*_0 = λ*_1 = 2855 / (20664 ln 2)`, `(benchmarkJointPower,
   benchmarkCrossAssignment)` satisfies exact per-pair quartic KKT optimality (`p* = 2`), attains
   `dualFunction benchmarkNet λ* = log_2(287 / 54)`, minimizes `dualFunction` over `λ ≥ 0`, and
   achieves global MINLP optimality (`IsPrimalOptimal`) with zero duality gap
   (`benchmark_global_optimality_and_zero_gap`).
3. **Joint non-vacuity (`benchmark_main_theorems_nonvacuous`)**: witnesses that all main theorem
   hypotheses across Sections II–IV (`exists_isPrimalOptimal`,
   `existsUnique_isMaxOn_pairLagrangian`, `exists_dualOpt_with_potentials`,
   `hasMFCQ_refinementProgram`, `exists_kkt_refinement`, `isPrimalFeasible_dualSubgradAlgRefine`,
   `weightedSumRate_rra_le_epaOpt`) are simultaneously inhabited on `benchmarkNet`.

## Main declarations

- `Papers.arxiv_1201_0081.benchmarkNet`,
  `Papers.arxiv_1201_0081.isPhysicalNetwork_benchmarkNet`,
  `Papers.arxiv_1201_0081.isReciprocalNetwork_benchmarkNet`.
- `Papers.arxiv_1201_0081.benchmarkRraAssignment`,
  `Papers.arxiv_1201_0081.benchmarkCrossAssignment`,
  `Papers.arxiv_1201_0081.benchmarkJointPower`.
- `Papers.arxiv_1201_0081.weightedSumRate_benchmarkRra`,
  `Papers.arxiv_1201_0081.weightedSumRate_epaOpt_benchmarkNet`,
  `Papers.arxiv_1201_0081.weightedSumRate_benchmarkJoint`,
  `Papers.arxiv_1201_0081.benchmark_strict_dominance`.
- `Papers.arxiv_1201_0081.benchmarkLamStar`,
  `Papers.arxiv_1201_0081.benchmark_global_optimality_and_zero_gap`,
  `Papers.arxiv_1201_0081.benchmark_main_theorems_nonvacuous`.

## Source correspondence

Corresponds to Section IV (`tao_WCL2011-0170.tex:497-545`, EPA/RRA benchmark comparison and
Fig. 2 at `tao_WCL2011-0170.tex:525-532`) and Section III (`tao_WCL2011-0170.tex:231-494`,
quartic KKT water-filling, dual minimization, and primal refinement) of `tao_WCL2011-0170.tex`
(`arXiv:1201.0081v1`).

## Formalization notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_1201_0081

/-! ### 1. Non-Degenerate 2x2x2 TDD-Reciprocal Relay Network -/

section BenchmarkNetwork

/-- Concrete 2-user, 2-relay, 2-subcarrier OFDMA two-way relay network with asymmetric frequency-
selective channels (`h_{k,i} = 2` if `k = i` else `1`; `f_{u,k,i} = 2` if `u = k ≠ i` else `1`),
fixed powers `p_{b,k,i} = 2`, `p_{u,k,i} = 1`, relay budgets `P_k = 2`, and unit weights `w_u = 1`.
-/
def benchmarkNet : TwoWayRelayNetwork 2 2 2 where
  hMac := fun k i ↦ if k = i then 2 else 1
  fMac := fun u k i ↦ if u = k ∧ k ≠ i then 2 else 1
  hBc := fun k j ↦ if k = j then 2 else 1
  fBc := fun k u j ↦ if u = k ∧ k ≠ j then 2 else 1
  pBs := fun _ _ ↦ 2
  pMs := fun _ _ _ ↦ 1
  relayPowerBudget := fun _ ↦ 2
  userWeight := fun _ ↦ 1

lemma isPhysicalNetwork_benchmarkNet : IsPhysicalNetwork benchmarkNet := by
  refine ⟨fun _ _ ↦ by norm_num [benchmarkNet], fun _ _ _ ↦ zero_le_one,
    fun _ ↦ by norm_num [benchmarkNet], fun _ ↦ zero_le_one⟩

lemma isReciprocalNetwork_benchmarkNet : IsReciprocalNetwork benchmarkNet :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

lemma benchmarkNet_relayPowerBudget_pos (k : Fin 2) : 0 < benchmarkNet.relayPowerBudget k := by
  simp [benchmarkNet]

lemma benchmarkNet_userWeight_pos (u : Fin 2) : 0 < benchmarkNet.userWeight u := by
  simp [benchmarkNet]

lemma benchmarkNet_endToEndGain_pos (u k i j : Fin 2) :
    0 < benchmarkNet.pMs u k i * Complex.normSq (benchmarkNet.fMac u k i) *
        Complex.normSq (benchmarkNet.hBc k j) +
      benchmarkNet.pBs k i * Complex.normSq (benchmarkNet.hMac k i) *
        Complex.normSq (benchmarkNet.fBc k u j) := by
  fin_cases u <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [benchmarkNet] <;> norm_num

end BenchmarkNetwork

/-! ### 2. Exact Rate Algebra and Benchmark Assignments (RRA, EPA, Joint) -/

section BenchmarkSchemes

/-- Rational product inside `(1 / 2) * log_2(·)` for `pairSumRate net u k i j p`. -/
noncomputable def pairRateProduct {M K N : ℕ} (net : TwoWayRelayNetwork M K N)
    (u : Fin M) (k : Fin K) (i j : Fin N) (p : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  let m := macNoisePlusSignal net u k i
  (((1 + α) * β * p + m) / (β * p + m)) * (((1 + γ) * δ * p + m) / (δ * p + m))

private lemma pairSumRate_eq_half_log_prod {M K N : ℕ} {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {p : ℝ} (hp : 0 ≤ p) :
    pairSumRate net u k i j p =
      (1 / (2 * Real.log 2)) * Real.log (pairRateProduct net u k i j p) := by
  have hm := macNoisePlusSignal_pos hphys u k i
  have hα : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) :=
    mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _)
  have hβ : 0 ≤ Complex.normSq (net.hBc k j) := Complex.normSq_nonneg _
  have hγ : 0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) :=
    mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _)
  have hδ : 0 ≤ Complex.normSq (net.fBc k u j) := Complex.normSq_nonneg _
  have ht1_pos : 0 < ((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
      Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) /
      (Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) := by positivity
  have ht2_pos : 0 < ((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
      Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) /
      (Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) := by positivity
  have hd1 : p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i ≠ 0 := by positivity
  have hd2 : p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i ≠ 0 := by positivity
  have hd1' : Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i ≠ 0 := by
    positivity
  have hd2' : Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i ≠ 0 := by
    positivity
  have heq1 : 1 + (net.pMs u k i * Complex.normSq (net.fMac u k i) *
      (p * Complex.normSq (net.hBc k j))) /
      (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i) =
      ((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
        Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) /
      (Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) := by
    field_simp [hd1, hd1']
    ring
  have heq2 : 1 + (net.pBs k i * Complex.normSq (net.hMac k i) *
      (p * Complex.normSq (net.fBc k u j))) /
      (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i) =
      ((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
        Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) /
      (Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) := by
    field_simp [hd2, hd2']
    ring
  rw [pairSumRate_apply, heq1, heq2, Real.logb, Real.logb, pairRateProduct,
    Real.log_mul ht1_pos.ne' ht2_pos.ne']
  ring

private lemma pairSumRate_eq_half_logb_of_prod {M K N : ℕ} {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {p r : ℝ} (hp : 0 ≤ p) (hr : pairRateProduct net u k i j p = r) :
    pairSumRate net u k i j p = (1 / 2 : ℝ) * Real.logb 2 r := by
  rw [pairSumRate_eq_half_log_prod hphys u k i j hp, hr, Real.logb]
  ring

private lemma pairSumRate_le_of_le {M K N : ℕ} {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) :
    pairSumRate net u k i j p₁ ≤ pairSumRate net u k i j p₂ := by
  have hmono : MonotoneOn (pairSumRate net u k i j) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_pairSumRate hphys u k i j)
      (fun _ hx ↦ (hasDerivAt_pairSumRate hphys u k i j
        (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hasDerivAt_pairSumRate hphys u k i j (interior_subset hx)).deriv]
        exact pairSumRateDeriv_nonneg hphys u k i j (interior_subset hx))
  exact hmono hp₁ (hp₁.trans hp₁₂) hp₁₂

private lemma sum_subcarrierAssignment_le {M K N : ℕ}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ) :
    (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j) ≤ N := by
  have hswap : ∀ u : Fin M,
      (∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j) =
      ∑ i : Fin N, ∑ k : Fin K, ∑ j : Fin N, ρ u k i j := fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  calc (∑ i : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ j : Fin N, ρ u k i j)
      ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hρ.2.1 i
    _ = N := by simp

private lemma weightedSumRate_benchmarkNet_of_two_pairs
    {ρ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ} {p : Fin 2 → Fin 2 → Fin 2 → ℝ}
    (k₀ i₀ j₀ k₁ i₁ j₁ : Fin 2)
    (h0_one : ρ 0 k₀ i₀ j₀ = 1)
    (h0_zero : ∀ k i j : Fin 2, (k, i, j) ≠ (k₀, i₀, j₀) → ρ 0 k i j = 0)
    (h1_one : ρ 1 k₁ i₁ j₁ = 1)
    (h1_zero : ∀ k i j : Fin 2, (k, i, j) ≠ (k₁, i₁, j₁) → ρ 1 k i j = 0) :
    weightedSumRate benchmarkNet p ρ =
      pairSumRate benchmarkNet 0 k₀ i₀ j₀ (p k₀ 0 j₀) +
        pairSumRate benchmarkNet 1 k₁ i₁ j₁ (p k₁ 1 j₁) := by
  have hrow : ∀ (u k' i' j' : Fin 2),
      ρ u k' i' j' = 1 →
      (∀ k i j : Fin 2, (k, i, j) ≠ (k', i', j') → ρ u k i j = 0) →
      (∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        ρ u k i j * pairSumRate benchmarkNet u k i j (p k u j)) =
      pairSumRate benchmarkNet u k' i' j' (p k' u j') := by
    intro u k' i' j' hone hzero
    rw [Finset.sum_eq_single k' _ (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single i' _ (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single j' _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [hone, one_mul]
    · intro j _ hj
      rw [hzero k' i' j (by simp [hj]), zero_mul]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hzero k' i j (by simp [hi]), zero_mul]
    · intro k _ hk
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hzero k i j (by simp [hk]), zero_mul]
  rw [weightedSumRate_apply, Fin.sum_univ_two]
  have hw0 : benchmarkNet.userWeight 0 = 1 := rfl
  have hw1 : benchmarkNet.userWeight 1 = 1 := rfl
  rw [hw0, hw1, one_mul, one_mul, hrow 0 k₀ i₀ j₀ h0_one h0_zero,
    hrow 1 k₁ i₁ j₁ h1_one h1_zero]

/-- Cross-subcarrier transposition `0 ↔ 1` on `Fin 2`. -/
def swapPerm2 : Equiv.Perm (Fin 2) where
  toFun x := 1 - x
  invFun x := 1 - x
  left_inv := by decide
  right_inv := by decide

/-- Diagonal RRA subcarrier assignment (`i ↦ (u=i, k=i, j=i)`). -/
def benchmarkRraAssignment : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  rraAssignment (fun i _ ↦ (i, i)) (Equiv.refl (Fin 2))

/-- Cross-subcarrier pairing assignment (`0 ↦ (u=0, k=0, j=1)`, `1 ↦ (u=1, k=1, j=0)`). -/
def benchmarkCrossAssignment : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  rraAssignment (fun i _ ↦ (i, i)) swapPerm2

/-- Joint optimal relay power allocation concentrating each relay's `P_k = 2` budget onto the
paired BC subcarrier (`p_{0,0,1} = 2`, `p_{1,1,0} = 2`). -/
def benchmarkJointPower : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun k u j ↦ if k = u ∧ k ≠ j then 2 else 0

lemma isSubcarrierAssignment_benchmarkRra :
    IsSubcarrierAssignment 2 2 2 benchmarkRraAssignment :=
  isSubcarrierAssignment_rraAssignment _ _

lemma isSubcarrierAssignment_benchmarkCross :
    IsSubcarrierAssignment 2 2 2 benchmarkCrossAssignment :=
  isSubcarrierAssignment_rraAssignment _ _

lemma isPrimalFeasible_benchmarkRra :
    IsPrimalFeasible benchmarkNet (epaRelayPower benchmarkNet benchmarkRraAssignment)
      benchmarkRraAssignment :=
  isPrimalFeasible_epaRelayPower isPhysicalNetwork_benchmarkNet isSubcarrierAssignment_benchmarkRra

lemma isPrimalFeasible_benchmarkCrossEpa :
    IsPrimalFeasible benchmarkNet (epaRelayPower benchmarkNet benchmarkCrossAssignment)
      benchmarkCrossAssignment :=
  isPrimalFeasible_epaRelayPower
    isPhysicalNetwork_benchmarkNet isSubcarrierAssignment_benchmarkCross

private lemma rraAssignment_diag_one (σ : Equiv.Perm (Fin 2)) (u : Fin 2) :
    rraAssignment (fun i _ ↦ (i, i)) σ u u u (σ u) = 1 := by
  rw [rraAssignment_apply, permAssignment_apply]
  simp

private lemma rraAssignment_diag_zero (σ : Equiv.Perm (Fin 2)) (u k i j : Fin 2)
    (hne : (k, i, j) ≠ (u, u, σ u)) :
    rraAssignment (fun i _ ↦ (i, i)) σ u k i j = 0 := by
  rw [rraAssignment_apply, permAssignment_apply]
  split_ifs with h
  · exact absurd (Prod.ext (h.2.2.trans h.2.1.symm)
      (Prod.ext h.2.1.symm (h.1.trans (congrArg σ h.2.1.symm)))) hne
  · rfl

lemma isPrimalFeasible_benchmarkJoint :
    IsPrimalFeasible benchmarkNet benchmarkJointPower benchmarkCrossAssignment := by
  refine ⟨isSubcarrierAssignment_benchmarkCross, ⟨fun k u j ↦ ?_, fun k u j hzero ↦ ?_⟩, fun k ↦ ?_⟩
  · simp only [benchmarkJointPower]
    split_ifs <;> positivity
  · fin_cases k <;> fin_cases u <;> fin_cases j
    · simp [benchmarkJointPower]
    · have h1 : benchmarkCrossAssignment 0 0 0 1 = 1 := rraAssignment_diag_one swapPerm2 0
      have h0 : benchmarkCrossAssignment 0 0 0 1 = 0 := hzero 0
      linarith
    · simp [benchmarkJointPower]
    · simp [benchmarkJointPower]
    · simp [benchmarkJointPower]
    · simp [benchmarkJointPower]
    · have h1 : benchmarkCrossAssignment 1 1 1 0 = 1 := rraAssignment_diag_one swapPerm2 1
      have h0 : benchmarkCrossAssignment 1 1 1 0 = 0 := hzero 1
      linarith
    · simp [benchmarkJointPower]
  · fin_cases k <;> simp [benchmarkJointPower, benchmarkNet]

private lemma epaRelayPower_diag (σ : Equiv.Perm (Fin 2)) (u : Fin 2) :
    epaRelayPower benchmarkNet (rraAssignment (fun i _ ↦ (i, i)) σ) u u (σ u) = 1 := by
  rw [epaRelayPower_eq_of_exists benchmarkNet ⟨u, rraAssignment_diag_one σ u⟩]
  simp [benchmarkNet]

private lemma weightedSumRate_diag (σ : Equiv.Perm (Fin 2)) (p : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    weightedSumRate benchmarkNet p (rraAssignment (fun i _ ↦ (i, i)) σ) =
      pairSumRate benchmarkNet 0 0 0 (σ 0) (p 0 0 (σ 0)) +
        pairSumRate benchmarkNet 1 1 1 (σ 1) (p 1 1 (σ 1)) :=
  weightedSumRate_benchmarkNet_of_two_pairs 0 0 (σ 0) 1 1 (σ 1)
    (rraAssignment_diag_one σ 0) (rraAssignment_diag_zero σ 0)
    (rraAssignment_diag_one σ 1) (rraAssignment_diag_zero σ 1)

/-- Exact weighted sum-rate of diagonal RRA on `benchmarkNet`: `R_{RRA} = log_2(171 / 77)`. -/
theorem weightedSumRate_benchmarkRra :
    weightedSumRate benchmarkNet (epaRelayPower benchmarkNet benchmarkRraAssignment)
      benchmarkRraAssignment = Real.logb 2 (171 / 77 : ℝ) := by
  have hr0 : pairSumRate benchmarkNet 0 0 0 0 1 = (1 / 2 : ℝ) * Real.logb 2 (171 / 77 : ℝ) := by
    refine pairSumRate_eq_half_logb_of_prod isPhysicalNetwork_benchmarkNet 0 0 0 0 zero_le_one ?_
    simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  have hr1 : pairSumRate benchmarkNet 1 1 1 1 1 = (1 / 2 : ℝ) * Real.logb 2 (171 / 77 : ℝ) := by
    refine pairSumRate_eq_half_logb_of_prod isPhysicalNetwork_benchmarkNet 1 1 1 1 zero_le_one ?_
    simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  rw [benchmarkRraAssignment, weightedSumRate_diag, epaRelayPower_diag, epaRelayPower_diag]
  simp only [Equiv.refl_apply, hr0, hr1]
  ring

/-- Exact weighted sum-rate of cross-paired EPA on `benchmarkNet`: `log_2(276 / 77)`. -/
theorem weightedSumRate_benchmarkCrossEpa :
    weightedSumRate benchmarkNet (epaRelayPower benchmarkNet benchmarkCrossAssignment)
      benchmarkCrossAssignment = Real.logb 2 (276 / 77 : ℝ) := by
  have hr0 : pairSumRate benchmarkNet 0 0 0 1 1 = (1 / 2 : ℝ) * Real.logb 2 (276 / 77 : ℝ) := by
    refine pairSumRate_eq_half_logb_of_prod isPhysicalNetwork_benchmarkNet 0 0 0 1 zero_le_one ?_
    simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  have hr1 : pairSumRate benchmarkNet 1 1 1 0 1 = (1 / 2 : ℝ) * Real.logb 2 (276 / 77 : ℝ) := by
    refine pairSumRate_eq_half_logb_of_prod isPhysicalNetwork_benchmarkNet 1 1 1 0 zero_le_one ?_
    simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  rw [benchmarkCrossAssignment, weightedSumRate_diag, epaRelayPower_diag, epaRelayPower_diag]
  have hs0 : swapPerm2 0 = 1 := rfl
  have hs1 : swapPerm2 1 = 0 := rfl
  rw [hs0, hs1, hr0, hr1]
  ring

private lemma epaPairReward_benchmarkNet_le (u k i j : Fin 2) :
    epaPairReward benchmarkNet u k i j ≤ (1 / 2 : ℝ) * Real.logb 2 (276 / 77 : ℝ) := by
  have hdiv : benchmarkNet.relayPowerBudget k / ((2 : ℕ) : ℝ) = 1 := by
    simp [benchmarkNet]
  have hwu : benchmarkNet.userWeight u = 1 := rfl
  rw [epaPairReward_apply, hwu, one_mul, hdiv,
    pairSumRate_eq_half_log_prod isPhysicalNetwork_benchmarkNet u k i j zero_le_one, Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprod_le : pairRateProduct benchmarkNet u k i j 1 ≤ 276 / 77 := by
    fin_cases u <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet] <;> norm_num
  have hprod_pos : 0 < pairRateProduct benchmarkNet u k i j 1 := by
    fin_cases u <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet] <;> norm_num
  have hlog_le : Real.log (pairRateProduct benchmarkNet u k i j 1) ≤ Real.log (276 / 77 : ℝ) :=
    Real.log_le_log hprod_pos hprod_le
  have hfac : 0 ≤ 1 / (2 * Real.log 2) := by positivity
  calc (1 / (2 * Real.log 2)) * Real.log (pairRateProduct benchmarkNet u k i j 1)
      ≤ (1 / (2 * Real.log 2)) * Real.log (276 / 77 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le hfac
    _ = (1 / 2 : ℝ) * (Real.log (276 / 77 : ℝ) / Real.log 2) := by ring

/-- Optimal EPA on `benchmarkNet` achieves the exact weighted sum-rate `log_2(276 / 77)`. -/
theorem weightedSumRate_epaOpt_benchmarkNet :
    weightedSumRate benchmarkNet (epaRelayPower benchmarkNet (epaOptAssignment benchmarkNet))
      (epaOptAssignment benchmarkNet) = Real.logb 2 (276 / 77 : ℝ) := by
  have hlower : Real.logb 2 (276 / 77 : ℝ) ≤
      weightedSumRate benchmarkNet (epaRelayPower benchmarkNet (epaOptAssignment benchmarkNet))
        (epaOptAssignment benchmarkNet) := by
    rw [← weightedSumRate_benchmarkCrossEpa]
    exact weightedSumRate_epaRelayPower_le_epaOpt benchmarkNet isSubcarrierAssignment_benchmarkCross
  have hρ := isSubcarrierAssignment_epaOptAssignment benchmarkNet
  have hupper :
      weightedSumRate benchmarkNet (epaRelayPower benchmarkNet (epaOptAssignment benchmarkNet))
        (epaOptAssignment benchmarkNet) ≤ Real.logb 2 (276 / 77 : ℝ) := by
    rw [weightedSumRate_epaRelayPower benchmarkNet hρ]
    set B : ℝ := (1 / 2 : ℝ) * Real.logb 2 (276 / 77 : ℝ)
    have hB_nonneg : 0 ≤ B := by
      have hgt : (1 : ℝ) ≤ 276 / 77 := by norm_num
      exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two hgt)
    have h1 : (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        epaOptAssignment benchmarkNet u k i j * epaPairReward benchmarkNet u k i j) ≤
        ∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
          epaOptAssignment benchmarkNet u k i j * B :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun k _ ↦
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (epaPairReward_benchmarkNet_le u k i j) (hρ.nonneg u k i j)
    have hsum_le : (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        epaOptAssignment benchmarkNet u k i j) ≤ 2 := by
      simpa using sum_subcarrierAssignment_le hρ
    have h2 : (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        epaOptAssignment benchmarkNet u k i j * B) =
        (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
          epaOptAssignment benchmarkNet u k i j) * B := by
      simp only [Finset.sum_mul]
    calc (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
            epaOptAssignment benchmarkNet u k i j * epaPairReward benchmarkNet u k i j)
        ≤ (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
            epaOptAssignment benchmarkNet u k i j) * B := h1.trans_eq h2
      _ ≤ 2 * B := mul_le_mul_of_nonneg_right hsum_le hB_nonneg
      _ = Real.logb 2 (276 / 77 : ℝ) := by dsimp [B]; ring
  exact le_antisymm hupper hlower

/-- Exact weighted sum-rate of joint power and subcarrier-pairing allocation on `benchmarkNet`:
`R_{Joint} = log_2(287 / 54)`. -/
theorem weightedSumRate_benchmarkJoint :
    weightedSumRate benchmarkNet benchmarkJointPower benchmarkCrossAssignment =
      Real.logb 2 (287 / 54 : ℝ) := by
  have hr0 : pairSumRate benchmarkNet 0 0 0 1 2 = (1 / 2 : ℝ) * Real.logb 2 (287 / 54 : ℝ) := by
    refine pairSumRate_eq_half_logb_of_prod isPhysicalNetwork_benchmarkNet 0 0 0 1 (by norm_num) ?_
    simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  have hr1 : pairSumRate benchmarkNet 1 1 1 0 2 = (1 / 2 : ℝ) * Real.logb 2 (287 / 54 : ℝ) := by
    refine pairSumRate_eq_half_logb_of_prod isPhysicalNetwork_benchmarkNet 1 1 1 0 (by norm_num) ?_
    simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  rw [benchmarkCrossAssignment, weightedSumRate_diag]
  have hs0 : swapPerm2 0 = 1 := rfl
  have hs1 : swapPerm2 1 = 0 := rfl
  have hp0 : benchmarkJointPower 0 0 1 = 2 := by simp [benchmarkJointPower]
  have hp1 : benchmarkJointPower 1 1 0 = 2 := by simp [benchmarkJointPower]
  rw [hs0, hs1, hp0, hp1, hr0, hr1]
  ring

/-- **Strict benchmark throughput hierarchy (Section IV, Fig. 2)**: on `benchmarkNet`,
`R_{RRA} = log_2(171 / 77) < R_{EPA} = log_2(276 / 77) < R_{Joint} = log_2(287 / 54)`. -/
theorem benchmark_strict_dominance :
    let rra := weightedSumRate benchmarkNet
      (epaRelayPower benchmarkNet benchmarkRraAssignment) benchmarkRraAssignment
    let epa := weightedSumRate benchmarkNet
      (epaRelayPower benchmarkNet (epaOptAssignment benchmarkNet)) (epaOptAssignment benchmarkNet)
    let joint := weightedSumRate benchmarkNet benchmarkJointPower benchmarkCrossAssignment
    rra < epa ∧ epa < joint ∧
      rra = Real.logb 2 (171 / 77 : ℝ) ∧
      epa = Real.logb 2 (276 / 77 : ℝ) ∧
      joint = Real.logb 2 (287 / 54 : ℝ) := by
  intro rra epa joint
  have hrra : rra = Real.logb 2 (171 / 77 : ℝ) := weightedSumRate_benchmarkRra
  have hepa : epa = Real.logb 2 (276 / 77 : ℝ) := weightedSumRate_epaOpt_benchmarkNet
  have hjoint : joint = Real.logb 2 (287 / 54 : ℝ) := weightedSumRate_benchmarkJoint
  have h1 : rra < epa := by
    rw [hrra, hepa]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  have h2 : epa < joint := by
    rw [hepa, hjoint]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  exact ⟨h1, h2, hrra, hepa, hjoint⟩

end BenchmarkSchemes

/-! ### 3. Global MINLP Optimality, Zero Duality Gap, and Joint Non-Vacuity -/

section GlobalOptimalityAndNonVacuity

/-- Optimal dual relay price vector `λ*_k = 2855 / (20664 ln 2)` for `benchmarkNet`. -/
noncomputable def benchmarkLamStar : Fin 2 → ℝ :=
  fun _ ↦ 2855 / (20664 * Real.log 2)

lemma benchmarkLamStar_pos (k : Fin 2) : 0 < benchmarkLamStar k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [benchmarkLamStar]
  positivity

private noncomputable def benchmarkPairDerivRaw (u k i j : Fin 2) (p : ℝ) : ℝ :=
  let α := benchmarkNet.pMs u k i * Complex.normSq (benchmarkNet.fMac u k i)
  let β := Complex.normSq (benchmarkNet.hBc k j)
  let γ := benchmarkNet.pBs k i * Complex.normSq (benchmarkNet.hMac k i)
  let δ := Complex.normSq (benchmarkNet.fBc k u j)
  let m := macNoisePlusSignal benchmarkNet u k i
  (α * β * m) / (((1 + α) * β * p + m) * (β * p + m)) +
    (γ * δ * m) / (((1 + γ) * δ * p + m) * (δ * p + m))

private lemma pairLagrangianDeriv_benchmarkNet_eq (u k i j : Fin 2) (p : ℝ) :
    pairLagrangianDeriv benchmarkNet u k i j (2855 / (20664 * Real.log 2)) p =
      (1 / (2 * Real.log 2)) * (benchmarkPairDerivRaw u k i j p - 2855 / 10332) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [pairLagrangianDeriv_apply, pairSumRateDeriv_apply, benchmarkPairDerivRaw,
    benchmarkNet]
  field_simp [hlog2]
  ring

private lemma pairLagrangian_benchmarkNet_le_of_bracket
    (u k i j : Fin 2) (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    (hderiv₁ : 2855 / 10332 ≤ benchmarkPairDerivRaw u k i j p₁)
    (hderiv₂ : benchmarkPairDerivRaw u k i j p₂ ≤ 2855 / 10332)
    (hprod_le : pairRateProduct benchmarkNet u k i j p₂ * (54 / 287) - 1 ≤
      (p₁ - 2) * (2855 / 10332))
    {q : ℝ} (hq : 0 ≤ q) :
    pairLagrangian benchmarkNet u k i j (2855 / (20664 * Real.log 2)) q ≤
      pairLagrangian benchmarkNet 0 0 0 1 (2855 / (20664 * Real.log 2)) 2 := by
  set lam : ℝ := 2855 / (20664 * Real.log 2)
  have hphys := isPhysicalNetwork_benchmarkNet
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlam_nn : 0 ≤ lam := by positivity
  have hp₂ : 0 ≤ p₂ := hp₁.trans hp₁₂
  have hwu : benchmarkNet.userWeight u = 1 := rfl
  have hd1 : 0 ≤ pairLagrangianDeriv benchmarkNet u k i j lam p₁ := by
    rw [pairLagrangianDeriv_benchmarkNet_eq]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hderiv₁)
  have hd2 : pairLagrangianDeriv benchmarkNet u k i j lam p₂ ≤ 0 := by
    rw [pairLagrangianDeriv_benchmarkNet_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hderiv₂)
  have hbracket : pairLagrangian benchmarkNet u k i j lam q ≤
      pairSumRate benchmarkNet u k i j p₂ - lam * p₁ := by
    rcases le_total q p₁ with hqp₁ | hp₁q
    · have htan := pairLagrangian_sub_le_deriv_mul hphys u k i j lam hp₁ hq
      have hmul : pairLagrangianDeriv benchmarkNet u k i j lam p₁ * (q - p₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd1 (sub_nonpos.mpr hqp₁)
      have hrate := pairSumRate_le_of_le hphys u k i j hp₁ hp₁₂
      simp_rw [pairLagrangian_apply, hwu, one_mul] at htan ⊢
      linarith
    · rcases le_total q p₂ with hqp₂ | hp₂q
      · have hrate := pairSumRate_le_of_le hphys u k i j hq hqp₂
        have hcost : lam * p₁ ≤ lam * q := mul_le_mul_of_nonneg_left hp₁q hlam_nn
        rw [pairLagrangian_apply, hwu, one_mul]
        linarith
      · have htan := pairLagrangian_sub_le_deriv_mul hphys u k i j lam hp₂ hq
        have hmul : pairLagrangianDeriv benchmarkNet u k i j lam p₂ * (q - p₂) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hd2 (sub_nonneg.mpr hp₂q)
        have hcost : lam * p₁ ≤ lam * p₂ := mul_le_mul_of_nonneg_left hp₁₂ hlam_nn
        simp_rw [pairLagrangian_apply, hwu, one_mul] at htan ⊢
        linarith
  have hr2 : pairSumRate benchmarkNet 0 0 0 1 2 = (1 / 2 : ℝ) * Real.logb 2 (287 / 54 : ℝ) := by
    refine pairSumRate_eq_half_logb_of_prod hphys 0 0 0 1 (by norm_num) ?_
    simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  have hprod_pos : 0 < pairRateProduct benchmarkNet u k i j p₂ := by
    have hm := macNoisePlusSignal_pos hphys u k i
    have hα : 0 ≤ benchmarkNet.pMs u k i * Complex.normSq (benchmarkNet.fMac u k i) :=
      mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _)
    have hβ : 0 ≤ Complex.normSq (benchmarkNet.hBc k j) := Complex.normSq_nonneg _
    have hγ : 0 ≤ benchmarkNet.pBs k i * Complex.normSq (benchmarkNet.hMac k i) :=
      mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _)
    have hδ : 0 ≤ Complex.normSq (benchmarkNet.fBc k u j) := Complex.normSq_nonneg _
    dsimp [pairRateProduct]
    positivity
  have harg_pos : 0 < pairRateProduct benchmarkNet u k i j p₂ * (54 / 287 : ℝ) := by positivity
  have hlog_sub : Real.log (pairRateProduct benchmarkNet u k i j p₂) - Real.log (287 / 54 : ℝ) ≤
      (p₁ - 2) * (2855 / 10332) := by
    have hdiv : pairRateProduct benchmarkNet u k i j p₂ / (287 / 54 : ℝ) =
        pairRateProduct benchmarkNet u k i j p₂ * (54 / 287 : ℝ) := by ring
    rw [← Real.log_div hprod_pos.ne' (by norm_num), hdiv]
    exact (Real.log_le_sub_one_of_pos harg_pos).trans hprod_le
  have hw0 : benchmarkNet.userWeight 0 = 1 := rfl
  have hrhs_eq : pairLagrangian benchmarkNet 0 0 0 1 lam 2 =
      (1 / (2 * Real.log 2)) * (Real.log (287 / 54 : ℝ) - 2 * (2855 / 10332)) := by
    rw [pairLagrangian_apply, hw0, one_mul, hr2, Real.logb]
    dsimp [lam]
    field_simp [hlog2_pos.ne']
    ring
  have hlhs_eq : pairSumRate benchmarkNet u k i j p₂ - lam * p₁ =
      (1 / (2 * Real.log 2)) *
        (Real.log (pairRateProduct benchmarkNet u k i j p₂) - p₁ * (2855 / 10332)) := by
    rw [pairSumRate_eq_half_log_prod hphys u k i j hp₂]
    dsimp [lam]
    field_simp [hlog2_pos.ne']
    ring
  have hdiff_le : Real.log (pairRateProduct benchmarkNet u k i j p₂) - p₁ * (2855 / 10332) ≤
      Real.log (287 / 54 : ℝ) - 2 * (2855 / 10332) := by
    linarith
  have hanchor : pairSumRate benchmarkNet u k i j p₂ - lam * p₁ ≤
      pairLagrangian benchmarkNet 0 0 0 1 lam 2 := by
    rw [hlhs_eq, hrhs_eq]
    exact mul_le_mul_of_nonneg_left hdiff_le (by positivity)
  exact hbracket.trans hanchor

private noncomputable def benchmarkAnchor (u k i j : Fin 2) : ℝ × ℝ :=
  if k = i ∧ k = j then (9 / 8, 5 / 2)
  else if k = i then if u = k then (2, 2) else (3 / 8, 9 / 4)
  else if k = j then if u = k then (13 / 8, 17 / 8) else (1 / 8, 3 / 2)
  else if u = k then (5 / 4, 9 / 4) else (0, 3 / 2)

private lemma pairLagrangian_benchmarkNet_le (u k i j : Fin 2) {q : ℝ} (hq : 0 ≤ q) :
    pairLagrangian benchmarkNet u k i j (2855 / (20664 * Real.log 2)) q ≤
      pairLagrangian benchmarkNet 0 0 0 1 (2855 / (20664 * Real.log 2)) 2 := by
  refine pairLagrangian_benchmarkNet_le_of_bracket u k i j
    (benchmarkAnchor u k i j).1 (benchmarkAnchor u k i j).2 ?_ ?_ ?_ ?_ ?_ hq
  all_goals fin_cases u <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [benchmarkAnchor, benchmarkPairDerivRaw, pairRateProduct, macNoisePlusSignal_apply,
      benchmarkNet] <;> norm_num

/-- Exact quartic KKT optimality at the active pairs `(0, 0, 0, 1)` and `(1, 1, 1, 0)` on
`benchmarkNet` under `benchmarkLamStar`. -/
theorem optPairPower_benchmarkNet :
    optPairPower benchmarkNet 0 0 0 1 (benchmarkLamStar 0) = 2 ∧
      optPairPower benchmarkNet 1 1 1 0 (benchmarkLamStar 1) = 2 ∧
      quarticPoly benchmarkNet 0 0 0 1 (benchmarkLamStar 0) 2 = 0 ∧
      quarticPoly benchmarkNet 1 1 1 0 (benchmarkLamStar 1) 2 = 0 := by
  have hphys := isPhysicalNetwork_benchmarkNet
  have hd0 : pairLagrangianDeriv benchmarkNet 0 0 0 1 (benchmarkLamStar 0) 2 = 0 := by
    rw [benchmarkLamStar, pairLagrangianDeriv_benchmarkNet_eq]
    simp [benchmarkPairDerivRaw, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  have hd1 : pairLagrangianDeriv benchmarkNet 1 1 1 0 (benchmarkLamStar 1) 2 = 0 := by
    rw [benchmarkLamStar, pairLagrangianDeriv_benchmarkNet_eq]
    simp [benchmarkPairDerivRaw, macNoisePlusSignal_apply, benchmarkNet]
    norm_num
  have hmax0 : IsMaxOn (pairLagrangian benchmarkNet 0 0 0 1 (benchmarkLamStar 0))
      (Set.Ici 0) 2 :=
    (isMaxOn_pairLagrangian_iff_kkt hphys 0 0 0 1 (benchmarkLamStar 0) (by norm_num)).mpr
      ⟨hd0.le, by rw [hd0, mul_zero]⟩
  have hmax1 : IsMaxOn (pairLagrangian benchmarkNet 1 1 1 0 (benchmarkLamStar 1))
      (Set.Ici 0) 2 :=
    (isMaxOn_pairLagrangian_iff_kkt hphys 1 1 1 0 (benchmarkLamStar 1) (by norm_num)).mpr
      ⟨hd1.le, by rw [hd1, mul_zero]⟩
  have hopt0 : optPairPower benchmarkNet 0 0 0 1 (benchmarkLamStar 0) = 2 :=
    (eq_optPairPower_of_isMaxOn hphys 0 0 0 1 (benchmarkLamStar_pos 0) (by norm_num) hmax0).symm
  have hopt1 : optPairPower benchmarkNet 1 1 1 0 (benchmarkLamStar 1) = 2 :=
    (eq_optPairPower_of_isMaxOn hphys 1 1 1 0 (benchmarkLamStar_pos 1) (by norm_num) hmax1).symm
  have hq0 : quarticPoly benchmarkNet 0 0 0 1 (benchmarkLamStar 0) 2 = 0 :=
    (pairLagrangianDeriv_eq_zero_iff_quarticPoly_eq_zero hphys 0 0 0 1
      (benchmarkLamStar 0) (by norm_num)).mp hd0
  have hq1 : quarticPoly benchmarkNet 1 1 1 0 (benchmarkLamStar 1) 2 = 0 :=
    (pairLagrangianDeriv_eq_zero_iff_quarticPoly_eq_zero hphys 1 1 1 0
      (benchmarkLamStar 1) (by norm_num)).mp hd1
  exact ⟨hopt0, hopt1, hq0, hq1⟩

/-- Exact dual evaluation `g(λ*) = L(p*, ρ*, λ*) = log_2(287 / 54)` and global dual minimization
`IsMinOn (dualFunction benchmarkNet) {λ | ∀ k, 0 ≤ λ k} λ*`. -/
theorem dualFunction_benchmarkNet :
    dualFunction benchmarkNet benchmarkLamStar = Real.logb 2 (287 / 54 : ℝ) ∧
      dualFunction benchmarkNet benchmarkLamStar =
        lagrangian benchmarkNet benchmarkJointPower benchmarkCrossAssignment benchmarkLamStar ∧
      IsMinOn (dualFunction benchmarkNet) {lam : Fin 2 → ℝ | ∀ k, 0 ≤ lam k} benchmarkLamStar := by
  have hphys := isPhysicalNetwork_benchmarkNet
  have hfeas := isPrimalFeasible_benchmarkJoint
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hslack : ∀ k : Fin 2,
      benchmarkLamStar k *
        (benchmarkNet.relayPowerBudget k - ∑ u : Fin 2, ∑ j : Fin 2, benchmarkJointPower k u j) =
        0 := by
    intro k
    fin_cases k <;> simp [benchmarkJointPower, benchmarkNet]
  have hlag_eq : lagrangian benchmarkNet benchmarkJointPower benchmarkCrossAssignment
      benchmarkLamStar = Real.logb 2 (287 / 54 : ℝ) := by
    rw [lagrangian_apply, weightedSumRate_benchmarkJoint]
    simp_rw [hslack]
    simp
  have hlower : Real.logb 2 (287 / 54 : ℝ) ≤ dualFunction benchmarkNet benchmarkLamStar := by
    rw [← hlag_eq]
    exact lagrangian_le_dualFunction hphys hfeas.1 hfeas.2.1
      (fun k ↦ (benchmarkLamStar_pos k).le)
  have hupper : dualFunction benchmarkNet benchmarkLamStar ≤ Real.logb 2 (287 / 54 : ℝ) := by
    rw [dualFunction_def]
    refine csSup_le (dualObjectiveSet_nonempty benchmarkNet benchmarkLamStar) ?_
    simp_rw [mem_dualObjectiveSet_iff]
    rintro _ ⟨p', ρ', hρ', hp', rfl⟩
    rw [lagrangian_eq_sum_pairLagrangian benchmarkNet hρ' hp' benchmarkLamStar]
    set M0 : ℝ := pairLagrangian benchmarkNet 0 0 0 1 (2855 / (20664 * Real.log 2)) 2
    have hr0 : pairSumRate benchmarkNet 0 0 0 1 2 = (1 / 2 : ℝ) * Real.logb 2 (287 / 54 : ℝ) := by
      refine pairSumRate_eq_half_logb_of_prod hphys 0 0 0 1 (by norm_num) ?_
      simp [pairRateProduct, macNoisePlusSignal_apply, benchmarkNet]
      norm_num
    have hw0 : benchmarkNet.userWeight 0 = 1 := rfl
    have hM0_eq : M0 =
        (1 / 2 : ℝ) * Real.logb 2 (287 / 54 : ℝ) - 2 * (2855 / (20664 * Real.log 2)) := by
      change pairLagrangian benchmarkNet 0 0 0 1 (2855 / (20664 * Real.log 2)) 2 = _
      rw [pairLagrangian_apply, hw0, one_mul, hr0]
      ring
    have hM0_nn : 0 ≤ M0 := by
      have hexp1 : Real.exp 1 < (287 / 54 : ℝ) :=
        Real.exp_one_lt_d9.trans (by norm_num)
      have hlog_gt : 1 < Real.log (287 / 54 : ℝ) := by
        simpa using Real.log_lt_log (Real.exp_pos 1) hexp1
      have hM0_fac : M0 = (1 / (2 * Real.log 2)) * (Real.log (287 / 54 : ℝ) - 2855 / 5166) := by
        rw [hM0_eq, Real.logb]
        field_simp [hlog2_pos.ne']
        ring
      rw [hM0_fac]
      exact mul_nonneg (by positivity) (by linarith)
    have hterm_le : (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        ρ' u k i j * pairLagrangian benchmarkNet u k i j (benchmarkLamStar k) (p' k u j)) ≤
        (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, ρ' u k i j) * M0 := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun k _ ↦
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (pairLagrangian_benchmarkNet_le u k i j (hp'.1 k u j)) (hρ'.nonneg u k i j)
    have hsum_rho : (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, ρ' u k i j) ≤ 2 := by
      simpa using sum_subcarrierAssignment_le hρ'
    have hquad_le : (∑ u : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        ρ' u k i j * pairLagrangian benchmarkNet u k i j (benchmarkLamStar k) (p' k u j)) ≤
        2 * M0 :=
      hterm_le.trans (mul_le_mul_of_nonneg_right hsum_rho hM0_nn)
    have hbud_sum : (∑ k : Fin 2, benchmarkLamStar k * benchmarkNet.relayPowerBudget k) =
        4 * (2855 / (20664 * Real.log 2)) := by
      simp [benchmarkLamStar, benchmarkNet]
      ring
    rw [hbud_sum]
    have htotal : 2 * M0 + 4 * (2855 / (20664 * Real.log 2)) = Real.logb 2 (287 / 54 : ℝ) := by
      rw [hM0_eq]
      ring
    linarith
  have hg_eq : dualFunction benchmarkNet benchmarkLamStar = Real.logb 2 (287 / 54 : ℝ) :=
    le_antisymm hupper hlower
  have hmin : IsMinOn (dualFunction benchmarkNet) {lam : Fin 2 → ℝ | ∀ k, 0 ≤ lam k}
      benchmarkLamStar := by
    intro lam' hlam'
    rw [hg_eq, ← weightedSumRate_benchmarkJoint]
    exact weightedSumRate_le_dualFunction hphys hfeas hlam'
  exact ⟨hg_eq, hg_eq.trans hlag_eq.symm, hmin⟩

/-- **Global MINLP optimality and zero duality gap on `benchmarkNet`**:
`(benchmarkJointPower, benchmarkCrossAssignment)` is globally primal optimal (`IsPrimalOptimal`)
with zero duality gap `primalOptimalValue benchmarkNet = dualFunction benchmarkNet λ*`.
-/
theorem benchmark_global_optimality_and_zero_gap :
    IsPrimalOptimal benchmarkNet benchmarkJointPower benchmarkCrossAssignment ∧
      primalOptimalValue benchmarkNet = dualFunction benchmarkNet benchmarkLamStar ∧
      primalOptimalValue benchmarkNet = Real.logb 2 (287 / 54 : ℝ) := by
  have hfeas := isPrimalFeasible_benchmarkJoint
  have hdual := dualFunction_benchmarkNet
  have hslack : ∀ k : Fin 2,
      benchmarkLamStar k *
        (benchmarkNet.relayPowerBudget k - ∑ u : Fin 2, ∑ j : Fin 2, benchmarkJointPower k u j) =
        0 := by
    intro k
    fin_cases k <;> simp [benchmarkJointPower, benchmarkNet]
  obtain ⟨hopt, hgap⟩ := isPrimalOptimal_of_zero_dual_slack isPhysicalNetwork_benchmarkNet
    hfeas.1 hfeas.2.1 hfeas.2.2 (fun k ↦ (benchmarkLamStar_pos k).le) hdual.2.1 hslack
  exact ⟨hopt, hgap, hgap.trans hdual.1⟩

/-- **Joint intended-domain non-vacuity of all main theorem hypotheses**: simultaneously witnesses
physical reciprocity, strict positivity of all parameters, global MINLP optimality, quartic KKT
stationarity, dual attainment and subgradients, MFCQ and KKT power refinement, Algorithm 1 dual
subgradient descent, and Section IV benchmark ordering on `benchmarkNet`. -/
theorem benchmark_main_theorems_nonvacuous :
    IsPhysicalNetwork benchmarkNet ∧
      IsReciprocalNetwork benchmarkNet ∧
      (∀ k, 0 < benchmarkNet.relayPowerBudget k) ∧
      (∀ u, 0 < benchmarkNet.userWeight u) ∧
      (∀ k, 0 < benchmarkLamStar k) ∧
      IsPrimalOptimal benchmarkNet benchmarkJointPower benchmarkCrossAssignment ∧
      primalOptimalValue benchmarkNet = dualFunction benchmarkNet benchmarkLamStar ∧
      (∀ z, (refinementProgram benchmarkNet benchmarkCrossAssignment).HasMFCQ z) ∧
      (∃ lam : Fin 2 → ℝ,
        (∀ k, 0 ≤ lam k) ∧
        (∀ k, lam k * (benchmarkNet.relayPowerBudget k -
          relayActivePowerSum benchmarkCrossAssignment benchmarkJointPower k) = 0) ∧
        (∀ u k i j, benchmarkCrossAssignment u k i j = 1 →
          IsMaxOn (pairLagrangian benchmarkNet u k i j (lam k)) (Set.Ici 0)
            (benchmarkJointPower k u j)) ∧
        (∀ u k i j, benchmarkCrossAssignment u k i j = 1 → 0 < lam k →
          benchmarkJointPower k u j = optPairPower benchmarkNet u k i j (lam k))) ∧
      IsPrimalFeasible benchmarkNet
        (dualSubgradAlgRefine benchmarkNet (by decide) (by decide) benchmarkLamStar).1
        (dualSubgradAlgRefine benchmarkNet (by decide) (by decide) benchmarkLamStar).2 := by
  have hphys := isPhysicalNetwork_benchmarkNet
  have hfeas := isPrimalFeasible_benchmarkJoint
  have hmfcq : ∀ z, (refinementProgram benchmarkNet benchmarkCrossAssignment).HasMFCQ z :=
    hasMFCQ_refinementProgram benchmarkNet hfeas.1 benchmarkNet_relayPowerBudget_pos
  have href_max : ∀ q : Fin 2 → Fin 2 → Fin 2 → ℝ,
      IsRefinementFeasible benchmarkNet benchmarkCrossAssignment q →
        refinementObjective benchmarkNet benchmarkCrossAssignment q ≤
          refinementObjective benchmarkNet benchmarkCrossAssignment benchmarkJointPower := by
    intro q hq
    obtain ⟨hp', hws_eq⟩ := isPrimalFeasible_maskPowerFor benchmarkNet hfeas.1 hq
    have hopt := benchmark_global_optimality_and_zero_gap.1.2
      (maskPowerFor benchmarkCrossAssignment q) benchmarkCrossAssignment hp'
    rw [refinementObjective_eq_weightedSumRate benchmarkNet hfeas.1 benchmarkJointPower]
    exact hws_eq.symm.le.trans hopt
  have href_feas :
      IsRefinementFeasible benchmarkNet benchmarkCrossAssignment benchmarkJointPower := by
    rw [isRefinementFeasible_iff]
    refine ⟨hfeas.2.1.1, fun k ↦ ?_⟩
    rw [← sum_maskPowerFor_eq_relayActivePowerSum hfeas.1 benchmarkJointPower k]
    simp_rw [maskPowerFor_eq_of_primal hfeas.1 hfeas.2.1]
    exact hfeas.2.2 k
  have hkkt := exists_kkt_refinement hphys hfeas.1 benchmarkNet_relayPowerBudget_pos
    href_feas href_max
  have halg := isPrimalFeasible_dualSubgradAlgRefine hphys (by decide) (by decide) benchmarkLamStar
  exact ⟨hphys, isReciprocalNetwork_benchmarkNet, benchmarkNet_relayPowerBudget_pos,
    benchmarkNet_userWeight_pos, benchmarkLamStar_pos,
    benchmark_global_optimality_and_zero_gap.1, benchmark_global_optimality_and_zero_gap.2.1,
    hmfcq, hkkt, halg.1⟩

end GlobalOptimalityAndNonVacuity

end Papers.arxiv_1201_0081

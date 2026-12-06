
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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1201_0081.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lagrangian Relaxation, KKT Optimality, and Quartic Relay Power Equation

Formalizes the Lagrangian relaxation and per-pair optimal power allocation in Section III and
Section III-A of Hao Zhang, Yuan Liu, and Meixia Tao, *"Resource Allocation with Subcarrier Pairing
in OFDMA Two-Way Relay Networks"* (`arXiv:1201.0081v1`):

1. **Lagrangian relaxation and weak duality**: the corrected Lagrangian `lagrangian` (restoring the
   assignment indicators `ρ_{u,k,i,j}` omitted in Eq. (7)), additive decomposition
   `lagrangian_eq_sum_pairLagrangian` over active subcarrier pairs, weak duality
   `weightedSumRate_le_dualFunction`, and `primalOptimalValue_le_dualFunction`.
2. **Per-tuple concavity and scalar KKT conditions**: concavity and strict concavity of
   `pairLagrangian`, first-order concavity inequality `pairLagrangian_sub_le_deriv_mul`, and the
   exact KKT equivalence `isMaxOn_pairLagrangian_iff_kkt` on `p ≥ 0`.
3. **Corrected quartic polynomial and KKT equivalence**: exact quartic coefficients `quarticA`–
   `quarticE`, polynomial identity `quarticPoly_eq_factorization`, equivalence with KKT stationarity
   `isMaxOn_pairLagrangian_iff_quartic`, unique global maximizer `optPairPower` for `λ_k > 0`, and
   non-existence of finite maximizers/roots at `λ_k = 0` when gains and weights are positive.
4. **Formalization note counterexamples**: explicit physical reciprocal networks witnessing the
   missing `(1 + p_{u,k,i}|f_{u,k,i}|^2)` and `(1 + p_{b,k,i}|h_{b,k,i}|^2)` factors and missing
   `p* = 0` boundary branch in Eq. (10) (`errata_paperQuartic_counterexample`), and the omitted
   `ρ_{u,k,i,j}` factor in Eq. (7) (`errata_paperLagrangian_counterexample`).

## Main declarations

- `Papers.arxiv_1201_0081.lagrangian`, `Papers.arxiv_1201_0081.paperLagrangian`,
  `Papers.arxiv_1201_0081.pairLagrangian`, `Papers.arxiv_1201_0081.pairLagrangianDeriv`,
  `Papers.arxiv_1201_0081.lagrangian_eq_sum_pairLagrangian`,
  `Papers.arxiv_1201_0081.dualObjectiveSet`, `Papers.arxiv_1201_0081.dualFunction`,
  `Papers.arxiv_1201_0081.primalOptimalValue_le_dualFunction`.
- `Papers.arxiv_1201_0081.concaveOn_pairLagrangian`,
  `Papers.arxiv_1201_0081.strictConcaveOn_pairLagrangian`,
  `Papers.arxiv_1201_0081.isMaxOn_pairLagrangian_iff_kkt`.
- `Papers.arxiv_1201_0081.quarticPoly`, `Papers.arxiv_1201_0081.paperQuarticPoly`,
  `Papers.arxiv_1201_0081.quarticPoly_eq_factorization`,
  `Papers.arxiv_1201_0081.isMaxOn_pairLagrangian_iff_quartic`,
  `Papers.arxiv_1201_0081.existsUnique_isMaxOn_pairLagrangian`,
  `Papers.arxiv_1201_0081.optPairPower`.
- `Papers.arxiv_1201_0081.errata_paperQuartic_counterexample`,
  `Papers.arxiv_1201_0081.errata_paperLagrangian_counterexample`.

## Source correspondence

Corresponds to Section III and Section III-A (first half) of
`tao_WCL2011-0170.tex` (`tao_WCL2011-0170.tex:231-325`, `arXiv:1201.0081v1`):
- Eq. (6) (`tao_WCL2011-0170.tex:245-250`): `dualObjectiveSet`, `dualFunction`.
- Eq. (7) (`tao_WCL2011-0170.tex:254-259`): `lagrangian`, `paperLagrangian`,
  `errata_paperLagrangian_counterexample`.
- Eqs. (8)–(9) (`tao_WCL2011-0170.tex:278-288`): `pairLagrangian`,
  `lagrangian_eq_sum_pairLagrangian`.
- Eq. (10) (`tao_WCL2011-0170.tex:297-299`) and unnumbered coefficient display on p. 2
  (`tao_WCL2011-0170.tex:306-322`): `quarticPoly`, `paperQuarticPoly`,
  `isMaxOn_pairLagrangian_iff_quartic`, `optPairPower`, `errata_paperQuartic_counterexample`.

## Formalization notes

1. In Section III, Eq. (7) (`tao_WCL2011-0170.tex:254-259`), the assignment indicators
   `ρ_{u,k,i,j}` were omitted from the sum over `(u, k, i, j)`.
2. In Section III-A, Eq. (10) (`tao_WCL2011-0170.tex:297-299`) and the unnumbered coefficient
   display on p. 2 (`tao_WCL2011-0170.tex:306-322`), differentiating Eq. (1) omitted the
   `(1 + p_{u,k,i}|f_{u,k,i}|^2)` and `(1 + p_{b,k,i}|h_{b,k,i}|^2)` factors in the denominators
   of `dR_{u,k,i,j}/dp`, and omitted the boundary solution `p* = 0` when
   `w_u dR_{u,k,i,j}/dp(0) ≤ λ_k` (equivalently `e ≥ 0`).
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_1201_0081

/-! ### 1. Lagrangian Relaxation, Decomposition, and Weak Duality -/

section Lagrangian

variable {M K N : ℕ}

/-- Corrected Lagrangian `L(p, ρ, λ)` of problem (5), including the assignment indicators
`ρ_{u,k,i,j}` in the weighted sum-rate term. -/
noncomputable def lagrangian (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (lam : Fin K → ℝ) : ℝ :=
  weightedSumRate net p ρ +
    ∑ k : Fin K, lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)

lemma lagrangian_def (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (lam : Fin K → ℝ) :
    lagrangian net p ρ lam = weightedSumRate net p ρ +
      ∑ k : Fin K, lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j) :=
  by rfl

@[simp, grind =]
lemma lagrangian_apply (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (lam : Fin K → ℝ) :
    lagrangian net p ρ lam = weightedSumRate net p ρ +
      ∑ k : Fin K, lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j) :=
  by rfl

/-- Uncorrected Eq. (7) Lagrangian expression from the source paper, omitting `ρ_{u,k,i,j}`. -/
noncomputable def paperLagrangian (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (lam : Fin K → ℝ) : ℝ :=
  (∑ u : Fin M, net.userWeight u *
    ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, pairSumRate net u k i j (p k u j)) +
    ∑ k : Fin K, lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)

lemma paperLagrangian_def (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (lam : Fin K → ℝ) :
    paperLagrangian net p lam =
      (∑ u : Fin M, net.userWeight u *
        ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, pairSumRate net u k i j (p k u j)) +
        ∑ k : Fin K, lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j) :=
  by rfl

@[simp, grind =]
lemma paperLagrangian_apply (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (lam : Fin K → ℝ) :
    paperLagrangian net p lam =
      (∑ u : Fin M, net.userWeight u *
        ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, pairSumRate net u k i j (p k u j)) +
        ∑ k : Fin K, lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j) :=
  by rfl

/-- Per-tuple Lagrangian `L_{u,k,i,j}(p) = w_u R_{u,k,i,j}(p) - λ_k p`. -/
noncomputable def pairLagrangian (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) : ℝ :=
  net.userWeight u * pairSumRate net u k i j p - lam * p

lemma pairLagrangian_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) :
    pairLagrangian net u k i j lam = fun p ↦
      net.userWeight u * pairSumRate net u k i j p - lam * p :=
  by rfl

@[simp, grind =]
lemma pairLagrangian_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) :
    pairLagrangian net u k i j lam p =
      net.userWeight u * pairSumRate net u k i j p - lam * p :=
  by rfl

lemma pairLagrangian_zero (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) :
    pairLagrangian net u k i j lam 0 = 0 := by
  rw [pairLagrangian_apply net]
  simp

/-- Derivative `dL_{u,k,i,j}/dp = w_u dR_{u,k,i,j}/dp - λ_k`. -/
noncomputable def pairLagrangianDeriv (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) : ℝ :=
  net.userWeight u * pairSumRateDeriv net u k i j p - lam

lemma pairLagrangianDeriv_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) :
    pairLagrangianDeriv net u k i j lam = fun p ↦
      net.userWeight u * pairSumRateDeriv net u k i j p - lam :=
  by rfl

@[simp, grind =]
lemma pairLagrangianDeriv_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) :
    pairLagrangianDeriv net u k i j lam p =
      net.userWeight u * pairSumRateDeriv net u k i j p - lam :=
  by rfl

private lemma sum_mac_assignment_mul_power {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    {p : Fin K → Fin M → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (hp : IsPowerAllocationFor ρ p) (k : Fin K) (u : Fin M) (j : Fin N) :
    (∑ i : Fin N, ρ u k i j) * p k u j = p k u j := by
  by_cases hzero : ∀ i : Fin N, ρ u k i j = 0
  · simp [hp.2 k u j hzero]
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    have hi₀_one : ρ u k i₀ j = 1 := (hρ.1 u k i₀ j).resolve_left hi₀
    have hsum : ∑ i : Fin N, ρ u k i j = 1 := by
      rw [Finset.sum_eq_single i₀]
      · exact hi₀_one
      · intro i _ hne
        rcases hρ.1 u k i j with h0 | h1
        · exact h0
        · exact absurd (hρ.unique_mac_of_bc h1 hi₀_one) hne
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    rw [hsum, one_mul]

/-- Exact additive decomposition of the Lagrangian over `(u, k, i, j)` for any `ρ ∈ T` and
compatible power allocation `p ∈ P(ρ)`. -/
theorem lagrangian_eq_sum_pairLagrangian (net : TwoWayRelayNetwork M K N)
    {p : Fin K → Fin M → Fin N → ℝ} {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) (hp : IsPowerAllocationFor ρ p)
    (lam : Fin K → ℝ) :
    lagrangian net p ρ lam =
      (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
        ρ u k i j * pairLagrangian net u k i j (lam k) (p k u j)) +
      ∑ k : Fin K, lam k * net.relayPowerBudget k := by
  have hrate : weightedSumRate net p ρ =
      ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
        ρ u k i j * (net.userWeight u * pairSumRate net u k i j (p k u j)) := by
    rw [weightedSumRate_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hpow : (∑ k : Fin K, lam k * ∑ u : Fin M, ∑ j : Fin N, p k u j) =
      ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
        ρ u k i j * (lam k * p k u j) := by
    calc (∑ k : Fin K, lam k * ∑ u : Fin M, ∑ j : Fin N, p k u j)
        = ∑ k : Fin K, ∑ u : Fin M, ∑ j : Fin N, lam k * p k u j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
      _ = ∑ k : Fin K, ∑ u : Fin M, ∑ j : Fin N,
            lam k * ((∑ i : Fin N, ρ u k i j) * p k u j) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_mac_assignment_mul_power hρ hp k u j]
      _ = ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
            ρ u k i j * (lam k * p k u j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hbud : (∑ k : Fin K, lam k *
      (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)) =
      (∑ k : Fin K, lam k * net.relayPowerBudget k) -
      ∑ k : Fin K, lam k * ∑ u : Fin M, ∑ j : Fin N, p k u j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [lagrangian_apply, hrate, hbud, hpow]
  simp only [pairLagrangian_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Weak Lagrangian inequality for any primal feasible `(p, ρ)` and nonnegative `λ`. -/
theorem weightedSumRate_le_lagrangian {net : TwoWayRelayNetwork M K N}
    {p : Fin K → Fin M → Fin N → ℝ} {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hfeas : IsPrimalFeasible net p ρ) {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    weightedSumRate net p ρ ≤ lagrangian net p ρ lam := by
  rw [lagrangian_apply]
  have hsum : 0 ≤ ∑ k : Fin K,
      lam k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (sub_nonneg.mpr (hfeas.2.2 k))
  linarith

/-- Achievable values of the Lagrangian over `ρ ∈ T` and `p ∈ P(ρ)`. -/
def dualObjectiveSet (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) : Set ℝ :=
  {v : ℝ | ∃ p ρ, IsSubcarrierAssignment M K N ρ ∧ IsPowerAllocationFor ρ p ∧
    lagrangian net p ρ lam = v}

lemma dualObjectiveSet_def (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) :
    dualObjectiveSet net lam =
      {v : ℝ | ∃ p ρ, IsSubcarrierAssignment M K N ρ ∧ IsPowerAllocationFor ρ p ∧
        lagrangian net p ρ lam = v} :=
  by rfl

lemma mem_dualObjectiveSet_iff (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) (v : ℝ) :
    v ∈ dualObjectiveSet net lam ↔
      ∃ p ρ, IsSubcarrierAssignment M K N ρ ∧ IsPowerAllocationFor ρ p ∧
        lagrangian net p ρ lam = v :=
  by rfl

/-- Lagrangian dual function `g(λ) = sup_{ρ ∈ T, p ∈ P(ρ)} L(p, ρ, λ)` (Eq. (6)). -/
noncomputable def dualFunction (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) : ℝ :=
  sSup (dualObjectiveSet net lam)

lemma dualFunction_def (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) :
    dualFunction net lam = sSup (dualObjectiveSet net lam) :=
  by rfl

/-- Nonemptiness of `dualObjectiveSet net lam` for any `lam`. -/
lemma dualObjectiveSet_nonempty (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) :
    (dualObjectiveSet net lam).Nonempty :=
  ⟨lagrangian net 0 0 lam, 0, 0,
    ⟨fun _ _ _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩, rfl⟩

/-- Upper boundedness of `dualObjectiveSet net lam` on any physical network for `λ ≥ 0`. -/
theorem bddAbove_dualObjectiveSet {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    BddAbove (dualObjectiveSet net lam) := by
  let B : ℝ := (∑ u : Fin M, net.userWeight u * ∑ k : Fin K, ∑ i : Fin N, ∑ _j : Fin N,
    ((1 / 2 : ℝ) * Real.logb 2 (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
     (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i)))) +
    ∑ k : Fin K, lam k * net.relayPowerBudget k
  refine ⟨B, ?_⟩
  rintro _ ⟨p, ρ, hρ, hp, rfl⟩
  rw [lagrangian_apply]
  have hrate : weightedSumRate net p ρ ≤
      ∑ u : Fin M, net.userWeight u * ∑ k : Fin K, ∑ i : Fin N, ∑ _j : Fin N,
        ((1 / 2 : ℝ) * Real.logb 2 (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
         (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i))) := by
    rw [weightedSumRate_apply]
    refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hphys.userWeight_nonneg u)
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ ?_
    have hr := pairSumRate_le_asymptotic hphys u k i j (hp.1 k u j)
    have hrnn : 0 ≤ (1 / 2 : ℝ) * Real.logb 2
        (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i)) :=
      (pairSumRate_nonneg hphys u k i j (hp.1 k u j)).trans hr
    exact (mul_le_mul_of_nonneg_left hr (hρ.nonneg u k i j)).trans
      ((mul_le_mul_of_nonneg_right (hρ.le_one u k i j) hrnn).trans (one_mul _).le)
  have hpen : (∑ k : Fin K, lam k *
      (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)) ≤
      ∑ k : Fin K, lam k * net.relayPowerBudget k := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam k)
    exact sub_le_self _ (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun j _ ↦ hp.1 k u j)
  exact add_le_add hrate hpen

/-- Every relaxed pair `(p, ρ)` (`ρ ∈ T, p ∈ P(ρ)`) has Lagrangian at most
`dualFunction net lam`. -/
theorem lagrangian_le_dualFunction {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {p : Fin K → Fin M → Fin N → ℝ}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (hp : IsPowerAllocationFor ρ p) {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    lagrangian net p ρ lam ≤ dualFunction net lam :=
  le_csSup (bddAbove_dualObjectiveSet hphys hlam) ⟨p, ρ, hρ, hp, rfl⟩

/-- **Weak duality**: for every primal feasible `(p, ρ)` and every dual vector `λ ≥ 0`,
`weightedSumRate net p ρ ≤ dualFunction net lam`. -/
theorem weightedSumRate_le_dualFunction {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {p : Fin K → Fin M → Fin N → ℝ}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hfeas : IsPrimalFeasible net p ρ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    weightedSumRate net p ρ ≤ dualFunction net lam :=
  (weightedSumRate_le_lagrangian hfeas hlam).trans
    (lagrangian_le_dualFunction hphys hfeas.1 hfeas.2.1 hlam)

/-- Weak duality at the primal optimum: `primalOptimalValue net ≤ dualFunction net lam` for
`λ ≥ 0`. -/
theorem primalOptimalValue_le_dualFunction {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    primalOptimalValue net ≤ dualFunction net lam := by
  rw [primalOptimalValue_def]
  exact csSup_le (primalObjectiveSet_nonempty hphys) fun _ ⟨_, _, hfeas, heq⟩ ↦
    heq ▸ weightedSumRate_le_dualFunction hphys hfeas hlam

end Lagrangian

/-! ### 2. Per-Tuple Concavity and Scalar KKT Conditions -/

section ScalarKKT

variable {M K N : ℕ}

/-- Exact derivative of `pairLagrangian net u k i j lam` at any `p ≥ 0` on a physical network. -/
theorem hasDerivAt_pairLagrangian {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (pairLagrangian net u k i j lam) (pairLagrangianDeriv net u k i j lam p) p := by
  have hd := ((hasDerivAt_pairSumRate hphys u k i j hp).const_mul (net.userWeight u)).sub
    ((hasDerivAt_id p).const_mul lam)
  have heq : ((fun y ↦ net.userWeight u * pairSumRate net u k i j y) - fun y ↦ lam * id y) =
      pairLagrangian net u k i j lam := rfl
  have hdeq : net.userWeight u * pairSumRateDeriv net u k i j p - lam * 1 =
      pairLagrangianDeriv net u k i j lam p := by
    simp [pairLagrangianDeriv_apply]
  rw [heq, hdeq] at hd
  exact hd

/-- Continuity of `pairLagrangian net u k i j lam` on `Set.Ici 0`. -/
lemma continuousOn_pairLagrangian {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ) :
    ContinuousOn (pairLagrangian net u k i j lam) (Set.Ici 0) :=
  (continuousOn_const.mul (continuousOn_pairSumRate hphys u k i j)).sub
    (continuousOn_const.mul continuousOn_id)

/-- Antitonicity of `pairLagrangianDeriv net u k i j lam` on `Set.Ici 0`. -/
theorem antitoneOn_pairLagrangianDeriv {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ) :
    AntitoneOn (pairLagrangianDeriv net u k i j lam) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  simp only [pairLagrangianDeriv_apply]
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_left (antitoneOn_pairSumRateDeriv hphys u k i j hp₁ hp₂ hp)
      (hphys.userWeight_nonneg u))
    lam

/-- Strict antitonicity of `pairLagrangianDeriv net u k i j lam` on `Set.Ici 0` when `w_u > 0`
and at least one end-to-end path gain is strictly positive. -/
theorem strictAntiOn_pairLagrangianDeriv {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    (hw : 0 < net.userWeight u)
    (hgain : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j)) :
    StrictAntiOn (pairLagrangianDeriv net u k i j lam) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  simp only [pairLagrangianDeriv_apply]
  exact sub_lt_sub_right
    (mul_lt_mul_of_pos_left (strictAntiOn_pairSumRateDeriv hphys u k i j hgain hp₁ hp₂ hp) hw)
    lam

/-- **Concavity of per-pair Lagrangian** (Section III-A): `p ↦ L_{u,k,i,j}(p)` is concave on
`p ≥ 0` for every physical network and multiplier `λ_k`. -/
theorem concaveOn_pairLagrangian {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (pairLagrangian net u k i j lam) := by
  have hlin : ConcaveOn ℝ (Set.Ici 0) (fun p : ℝ ↦ -(lam * p)) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  have hc := ((concaveOn_pairSumRate hphys u k i j).smul (hphys.userWeight_nonneg u)).add hlin
  have heq : ((fun x ↦ net.userWeight u • pairSumRate net u k i j x) + fun p ↦ -(lam * p)) =
      pairLagrangian net u k i j lam := by
    ext x
    simp [pairLagrangian_apply, smul_eq_mul, sub_eq_add_neg]
  rwa [heq] at hc

/-- Strict concavity of `pairLagrangian net u k i j lam` on `p ≥ 0` when `w_u > 0` and at least
one end-to-end path gain is strictly positive. -/
theorem strictConcaveOn_pairLagrangian {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    (hw : 0 < net.userWeight u)
    (hgain : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j)) :
    StrictConcaveOn ℝ (Set.Ici 0) (pairLagrangian net u k i j lam) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsc := (strictConcaveOn_pairSumRate hphys u k i j hgain).2 hx hy hxy ha hb hab
  simp only [pairLagrangian_apply, smul_eq_mul]
  calc a * (net.userWeight u * pairSumRate net u k i j x - lam * x) +
        b * (net.userWeight u * pairSumRate net u k i j y - lam * y)
      = net.userWeight u * (a * pairSumRate net u k i j x + b * pairSumRate net u k i j y) -
          (a * (lam * x) + b * (lam * y)) := by ring
    _ < net.userWeight u * pairSumRate net u k i j (a * x + b * y) -
          (a * (lam * x) + b * (lam * y)) :=
        sub_lt_sub_right (mul_lt_mul_of_pos_left hsc hw) _
    _ = net.userWeight u * pairSumRate net u k i j (a * x + b * y) - lam * (a * x + b * y) := by
        ring

/-- First-order concavity tangent bound for `pairLagrangian` on `p ≥ 0`. -/
theorem pairLagrangian_sub_le_deriv_mul {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    pairLagrangian net u k i j lam p₂ - pairLagrangian net u k i j lam p₁ ≤
      pairLagrangianDeriv net u k i j lam p₁ * (p₂ - p₁) := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (pairLagrangian net u k i j lam)
      (pairLagrangianDeriv net u k i j lam) hlt
      ((continuousOn_pairLagrangian hphys u k i j lam).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hp₁)))
      (fun x hx ↦ hasDerivAt_pairLagrangian hphys u k i j lam (hp₁.trans hx.1.le))
    have hanti := antitoneOn_pairLagrangianDeriv hphys u k i j lam hp₁ (hp₁.trans hc.1.le) hc.1.le
    have hsub : 0 < p₂ - p₁ := sub_pos.mpr hlt
    have heq : pairLagrangian net u k i j lam p₂ - pairLagrangian net u k i j lam p₁ =
        pairLagrangianDeriv net u k i j lam c * (p₂ - p₁) := by
      rw [eq_div_iff hsub.ne'] at hderiv
      exact hderiv.symm
    rw [heq]
    exact mul_le_mul_of_nonneg_right hanti hsub.le
  · simp
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (pairLagrangian net u k i j lam)
      (pairLagrangianDeriv net u k i j lam) hgt
      ((continuousOn_pairLagrangian hphys u k i j lam).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hp₂)))
      (fun x hx ↦ hasDerivAt_pairLagrangian hphys u k i j lam (hp₂.trans hx.1.le))
    have hanti := antitoneOn_pairLagrangianDeriv hphys u k i j lam (hp₂.trans hc.1.le) hp₁ hc.2.le
    have hsub : 0 < p₁ - p₂ := sub_pos.mpr hgt
    have heq : pairLagrangian net u k i j lam p₁ - pairLagrangian net u k i j lam p₂ =
        pairLagrangianDeriv net u k i j lam c * (p₁ - p₂) := by
      rw [eq_div_iff hsub.ne'] at hderiv
      exact hderiv.symm
    have hineq := mul_le_mul_of_nonneg_right hanti hsub.le
    linarith

/-- Strict first-order concavity tangent bound when `w_u > 0`, path gain is positive, and
`p₁ ≠ p₂`. -/
theorem pairLagrangian_sub_lt_deriv_mul {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    (hw : 0 < net.userWeight u)
    (hgain : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j))
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hne : p₁ ≠ p₂) :
    pairLagrangian net u k i j lam p₂ - pairLagrangian net u k i j lam p₁ <
      pairLagrangianDeriv net u k i j lam p₁ * (p₂ - p₁) := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (pairLagrangian net u k i j lam)
      (pairLagrangianDeriv net u k i j lam) hlt
      ((continuousOn_pairLagrangian hphys u k i j lam).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hp₁)))
      (fun x hx ↦ hasDerivAt_pairLagrangian hphys u k i j lam (hp₁.trans hx.1.le))
    have hanti :=
      strictAntiOn_pairLagrangianDeriv hphys u k i j lam hw hgain hp₁ (hp₁.trans hc.1.le) hc.1
    have hsub : 0 < p₂ - p₁ := sub_pos.mpr hlt
    have heq : pairLagrangian net u k i j lam p₂ - pairLagrangian net u k i j lam p₁ =
        pairLagrangianDeriv net u k i j lam c * (p₂ - p₁) := by
      rw [eq_div_iff hsub.ne'] at hderiv
      exact hderiv.symm
    rw [heq]
    exact mul_lt_mul_of_pos_right hanti hsub
  · exact absurd rfl hne
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (pairLagrangian net u k i j lam)
      (pairLagrangianDeriv net u k i j lam) hgt
      ((continuousOn_pairLagrangian hphys u k i j lam).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hp₂)))
      (fun x hx ↦ hasDerivAt_pairLagrangian hphys u k i j lam (hp₂.trans hx.1.le))
    have hanti :=
      strictAntiOn_pairLagrangianDeriv hphys u k i j lam hw hgain (hp₂.trans hc.1.le) hp₁ hc.2
    have hsub : 0 < p₁ - p₂ := sub_pos.mpr hgt
    have heq : pairLagrangian net u k i j lam p₁ - pairLagrangian net u k i j lam p₂ =
        pairLagrangianDeriv net u k i j lam c * (p₁ - p₂) := by
      rw [eq_div_iff hsub.ne'] at hderiv
      exact hderiv.symm
    have hineq := mul_lt_mul_of_pos_right hanti hsub
    linarith

/-- **Scalar KKT necessity and sufficiency on `p ≥ 0`**: `p* ≥ 0` maximizes `L_{u,k,i,j}(·; λ)`
over `p ≥ 0` if and only if `L'_{u,k,i,j}(p*) ≤ 0` and `p* · L'_{u,k,i,j}(p*) = 0`. -/
theorem isMaxOn_pairLagrangian_iff_kkt {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) p ↔
      pairLagrangianDeriv net u k i j lam p ≤ 0 ∧
        p * pairLagrangianDeriv net u k i j lam p = 0 := by
  constructor
  · intro hmax
    have hslope := (hasDerivAt_pairLagrangian hphys u k i j lam hp).tendsto_slope_zero
    have hle : pairLagrangianDeriv net u k i j lam p ≤ 0 := by
      refine le_of_tendsto (hslope.mono_left
        (nhdsWithin_mono _ (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ ht ↦ ht.ne'))) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpt : p + t ∈ Set.Ici 0 := by change 0 ≤ p + t; linarith
      have hdiff : pairLagrangian net u k i j lam (p + t) - pairLagrangian net u k i j lam p ≤ 0 :=
        sub_nonpos.mpr (hmax hpt)
      simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hdiff
    refine ⟨hle, ?_⟩
    rcases eq_or_lt_of_le hp with rfl | hppos
    · exact zero_mul _
    · have hge : 0 ≤ pairLagrangianDeriv net u k i j lam p := by
        refine ge_of_tendsto (hslope.mono_left
          (nhdsWithin_mono _ (show Set.Iio (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ ht ↦ ht.ne))) ?_
        have hIoo : Set.Ioo (-p) 0 ∈ 𝓝[<] (0 : ℝ) :=
          Ioo_mem_nhdsLT (neg_lt_zero.mpr hppos)
        filter_upwards [hIoo] with t ⟨ht1, ht2⟩
        have hpt : p + t ∈ Set.Ici 0 := by change 0 ≤ p + t; linarith
        have hdiff : pairLagrangian net u k i j lam (p + t) -
            pairLagrangian net u k i j lam p ≤ 0 := sub_nonpos.mpr (hmax hpt)
        simpa [smul_eq_mul] using mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht2.le) hdiff
      have hzero : pairLagrangianDeriv net u k i j lam p = 0 := le_antisymm hle hge
      rw [hzero, mul_zero]
  · rintro ⟨hle, hcomp⟩ q (hq : 0 ≤ q)
    have htan := pairLagrangian_sub_le_deriv_mul hphys u k i j lam hp hq
    have hmul : pairLagrangianDeriv net u k i j lam p * (q - p) =
        pairLagrangianDeriv net u k i j lam p * q -
          p * pairLagrangianDeriv net u k i j lam p := by ring
    rw [hmul, hcomp, sub_zero] at htan
    have hqp : pairLagrangianDeriv net u k i j lam p * q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hq
    change pairLagrangian net u k i j lam q ≤ pairLagrangian net u k i j lam p
    linarith

/-- Complementary disjunction form of the scalar KKT condition on `p ≥ 0`. -/
theorem isMaxOn_pairLagrangian_iff_zero_or_pos {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) p ↔
      (p = 0 ∧ pairLagrangianDeriv net u k i j lam 0 ≤ 0) ∨
        (0 < p ∧ pairLagrangianDeriv net u k i j lam p = 0) := by
  rw [isMaxOn_pairLagrangian_iff_kkt hphys u k i j lam hp]
  constructor
  · rintro ⟨hle, hcomp⟩
    rcases eq_or_lt_of_le hp with rfl | hppos
    · exact Or.inl ⟨rfl, hle⟩
    · exact Or.inr ⟨hppos, (mul_eq_zero.mp hcomp).resolve_left hppos.ne'⟩
  · rintro (⟨rfl, hle⟩ | ⟨_, hzero⟩)
    · exact ⟨hle, zero_mul _⟩
    · exact ⟨hzero.le, mul_eq_zero_of_right p hzero⟩

end ScalarKKT

/-! ### 3. Corrected Quartic Polynomial, KKT Equivalence, and Optimal Pair Power -/

section QuarticEquation

variable {M K N : ℕ}

/-- Corrected leading coefficient `a` of the KKT quartic polynomial. -/
noncomputable def quarticA (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  let m := macNoisePlusSignal net u k i
  2 * Real.log 2 * lam * (1 + α) * (1 + γ) * β ^ 2 * δ ^ 2 / m

/-- Corrected cubic coefficient `b` of the KKT quartic polynomial. -/
noncomputable def quarticB (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  2 * Real.log 2 * lam * β * δ * ((1 + α) * (2 + γ) * β + (2 + α) * (1 + γ) * δ)

/-- Corrected quadratic coefficient `c` of the KKT quartic polynomial. -/
noncomputable def quarticC (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  let m := macNoisePlusSignal net u k i
  2 * Real.log 2 * lam * m *
    ((1 + α) * β ^ 2 + (2 + α) * (2 + γ) * β * δ + (1 + γ) * δ ^ 2) -
    net.userWeight u * β * δ * (α * (1 + γ) * δ + γ * (1 + α) * β)

/-- Corrected linear coefficient `d` of the KKT quartic polynomial. -/
noncomputable def quarticD (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  let m := macNoisePlusSignal net u k i
  2 * Real.log 2 * lam * m ^ 2 * ((2 + α) * β + (2 + γ) * δ) -
    2 * net.userWeight u * m * β * δ * (α + γ + α * γ)

/-- Constant coefficient `e` of the KKT quartic polynomial. -/
noncomputable def quarticE (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  let m := macNoisePlusSignal net u k i
  2 * Real.log 2 * lam * m ^ 3 - net.userWeight u * m ^ 2 * (α * β + γ * δ)

/-- Corrected quartic polynomial `a p^4 + b p^3 + c p^2 + d p + e` for interior KKT stationarity
`dL_{u,k,i,j}/dp = 0`. -/
noncomputable def quarticPoly (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) : ℝ :=
  quarticA net u k i j lam * p ^ 4 + quarticB net u k i j lam * p ^ 3 +
    quarticC net u k i j lam * p ^ 2 + quarticD net u k i j lam * p + quarticE net u k i j lam

lemma quarticPoly_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) :
    quarticPoly net u k i j lam p =
      quarticA net u k i j lam * p ^ 4 + quarticB net u k i j lam * p ^ 3 +
        quarticC net u k i j lam * p ^ 2 + quarticD net u k i j lam * p +
        quarticE net u k i j lam :=
  by rfl

@[simp, grind =]
lemma quarticPoly_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) :
    quarticPoly net u k i j lam p =
      quarticA net u k i j lam * p ^ 4 + quarticB net u k i j lam * p ^ 3 +
        quarticC net u k i j lam * p ^ 2 + quarticD net u k i j lam * p +
        quarticE net u k i j lam :=
  by rfl

lemma quarticPoly_zero (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) :
    quarticPoly net u k i j lam 0 = quarticE net u k i j lam := by
  rw [quarticPoly_apply net]
  simp

/-- Uncorrected Eq. (10) quartic polynomial from the unnumbered coefficient display on p. 2,
which omits the `(1 + p_{u,k,i}|f_{u,k,i}|^2)` and `(1 + p_{b,k,i}|h_{b,k,i}|^2)` factors in the
derivative denominators. -/
noncomputable def paperQuarticPoly (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  let m := macNoisePlusSignal net u k i
  let a := 2 * Real.log 2 * lam * β ^ 2 * δ ^ 2 / m
  let b := 4 * Real.log 2 * lam * β * δ * (δ + β)
  let c := 2 * m * Real.log 2 * lam * (β ^ 2 + δ ^ 2 + 4 * β * δ) -
    net.userWeight u * β * δ * (α * δ + γ * β)
  let d := 4 * m ^ 2 * Real.log 2 * lam * (δ + β) -
    2 * net.userWeight u * m * β * δ * (α + γ)
  let e := 2 * m ^ 3 * Real.log 2 * lam - net.userWeight u * m ^ 2 * (α * β + γ * δ)
  a * p ^ 4 + b * p ^ 3 + c * p ^ 2 + d * p + e

lemma paperQuarticPoly_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam p : ℝ) :
    paperQuarticPoly net u k i j lam p =
      let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
      let β := Complex.normSq (net.hBc k j)
      let γ := net.pBs k i * Complex.normSq (net.hMac k i)
      let δ := Complex.normSq (net.fBc k u j)
      let m := macNoisePlusSignal net u k i
      let a := 2 * Real.log 2 * lam * β ^ 2 * δ ^ 2 / m
      let b := 4 * Real.log 2 * lam * β * δ * (δ + β)
      let c := 2 * m * Real.log 2 * lam * (β ^ 2 + δ ^ 2 + 4 * β * δ) -
        net.userWeight u * β * δ * (α * δ + γ * β)
      let d := 4 * m ^ 2 * Real.log 2 * lam * (δ + β) -
        2 * net.userWeight u * m * β * δ * (α + γ)
      let e := 2 * m ^ 3 * Real.log 2 * lam - net.userWeight u * m ^ 2 * (α * β + γ * δ)
      a * p ^ 4 + b * p ^ 3 + c * p ^ 2 + d * p + e :=
  by rfl

/-- Exact algebraic factorization of `quarticPoly` matching the cleared denominator of
`w_u dR_{u,k,i,j}/dp - λ_k`. -/
theorem quarticPoly_eq_factorization {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam p : ℝ) :
    let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
    let β := Complex.normSq (net.hBc k j)
    let γ := net.pBs k i * Complex.normSq (net.hMac k i)
    let δ := Complex.normSq (net.fBc k u j)
    quarticPoly net u k i j lam p =
      (2 * Real.log 2 * lam *
          (((1 + α) * β * p + macNoisePlusSignal net u k i) *
           (β * p + macNoisePlusSignal net u k i)) *
          (((1 + γ) * δ * p + macNoisePlusSignal net u k i) *
           (δ * p + macNoisePlusSignal net u k i)) -
       net.userWeight u * macNoisePlusSignal net u k i *
        (α * β *
            (((1 + γ) * δ * p + macNoisePlusSignal net u k i) *
             (δ * p + macNoisePlusSignal net u k i)) +
         γ * δ *
            (((1 + α) * β * p + macNoisePlusSignal net u k i) *
             (β * p + macNoisePlusSignal net u k i)))) /
        macNoisePlusSignal net u k i := by
  have hm : macNoisePlusSignal net u k i ≠ 0 := (macNoisePlusSignal_pos hphys u k i).ne'
  simp only [quarticPoly_apply, quarticA, quarticB, quarticC, quarticD, quarticE]
  field_simp [hm]
  ring

private lemma quartic_branch_denom_pos {a b m p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m) (hp : 0 ≤ p) :
    0 < ((1 + a) * b * p + m) * (b * p + m) :=
  mul_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (add_nonneg zero_le_one ha) hb) hp) hm)
    (add_pos_of_nonneg_of_pos (mul_nonneg hb hp) hm)

/-- Exact proportionality between `quarticPoly` and `-pairLagrangianDeriv` on any physical
network for `p ≥ 0`. -/
theorem quarticPoly_eq_neg_mul_pairLagrangianDeriv {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
    let β := Complex.normSq (net.hBc k j)
    let γ := net.pBs k i * Complex.normSq (net.hMac k i)
    let δ := Complex.normSq (net.fBc k u j)
    let m := macNoisePlusSignal net u k i
    quarticPoly net u k i j lam p =
      -((2 * Real.log 2 / m) * (((1 + α) * β * p + m) * (β * p + m)) *
        (((1 + γ) * δ * p + m) * (δ * p + m))) *
        pairLagrangianDeriv net u k i j lam p := by
  rw [quarticPoly_eq_factorization hphys u k i j lam p]
  simp only [pairLagrangianDeriv_apply, pairSumRateDeriv_apply]
  have hm := macNoisePlusSignal_pos hphys u k i
  have h2log2 : 2 * Real.log 2 ≠ 0 := (mul_pos two_pos (Real.log_pos one_lt_two)).ne'
  have hα : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) :=
    mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _)
  have hγ : 0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) :=
    mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _)
  have hD1 := (quartic_branch_denom_pos hα (Complex.normSq_nonneg (net.hBc k j)) hm hp).ne'
  have hD2 := (quartic_branch_denom_pos hγ (Complex.normSq_nonneg (net.fBc k u j)) hm hp).ne'
  generalize hE1 :
    (((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
      Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) *
     (Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i)) = D1 at hD1 ⊢
  generalize hE2 :
    (((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
      Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) *
     (Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i)) = D2 at hD2 ⊢
  field_simp [hm.ne', h2log2, hD1, hD2]
  rw [← hE1, ← hE2]
  ring

private lemma quartic_denom_factor_pos {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    0 < (2 * Real.log 2 / macNoisePlusSignal net u k i) *
      (((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
        Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) *
       (Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i)) *
      (((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
        Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) *
       (Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i)) := by
  have hm := macNoisePlusSignal_pos hphys u k i
  have hα : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) :=
    mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _)
  have hγ : 0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) :=
    mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _)
  exact mul_pos
    (mul_pos (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) hm)
      (quartic_branch_denom_pos hα (Complex.normSq_nonneg _) hm hp))
    (quartic_branch_denom_pos hγ (Complex.normSq_nonneg _) hm hp)

/-- For `p ≥ 0` on a physical network, `dL_{u,k,i,j}/dp = 0` iff `quarticPoly = 0`. -/
theorem pairLagrangianDeriv_eq_zero_iff_quarticPoly_eq_zero
    {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    pairLagrangianDeriv net u k i j lam p = 0 ↔ quarticPoly net u k i j lam p = 0 := by
  rw [quarticPoly_eq_neg_mul_pairLagrangianDeriv hphys u k i j lam hp]
  have hpos := quartic_denom_factor_pos hphys u k i j hp
  have hne : -((2 * Real.log 2 / macNoisePlusSignal net u k i) *
      (((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
        Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) *
       (Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i)) *
      (((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
        Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) *
       (Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i))) ≠ 0 :=
    (neg_lt_zero.mpr hpos).ne
  rw [mul_eq_zero, or_iff_right hne]

/-- At `p = 0`, `dL_{u,k,i,j}/dp(0) ≤ 0` iff `0 ≤ quarticE`. -/
theorem pairLagrangianDeriv_zero_le_iff_quarticE_nonneg
    {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ) :
    pairLagrangianDeriv net u k i j lam 0 ≤ 0 ↔ 0 ≤ quarticE net u k i j lam := by
  have hpos := quartic_denom_factor_pos hphys u k i j le_rfl
  have hrel := quarticPoly_eq_neg_mul_pairLagrangianDeriv hphys u k i j lam le_rfl
  rw [quarticPoly_zero] at hrel
  rw [hrel]
  constructor
  · intro h
    have hneg : -((2 * Real.log 2 / macNoisePlusSignal net u k i) *
        (((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
          Complex.normSq (net.hBc k j) * 0 + macNoisePlusSignal net u k i) *
         (Complex.normSq (net.hBc k j) * 0 + macNoisePlusSignal net u k i)) *
        (((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
          Complex.normSq (net.fBc k u j) * 0 + macNoisePlusSignal net u k i) *
         (Complex.normSq (net.fBc k u j) * 0 + macNoisePlusSignal net u k i))) ≤ 0 :=
      neg_nonpos.mpr hpos.le
    exact mul_nonneg_of_nonpos_of_nonpos hneg h
  · intro h
    by_contra! hlt
    have hneg : -((2 * Real.log 2 / macNoisePlusSignal net u k i) *
        (((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
          Complex.normSq (net.hBc k j) * 0 + macNoisePlusSignal net u k i) *
         (Complex.normSq (net.hBc k j) * 0 + macNoisePlusSignal net u k i)) *
        (((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
          Complex.normSq (net.fBc k u j) * 0 + macNoisePlusSignal net u k i) *
         (Complex.normSq (net.fBc k u j) * 0 + macNoisePlusSignal net u k i))) *
        pairLagrangianDeriv net u k i j lam 0 < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hlt
    linarith

/-- **Corrected KKT–quartic optimality characterization (Eq. (10))**: `p* ≥ 0` maximizes
`L_{u,k,i,j}(·; λ)` on `[0, ∞)` if and only if either `p* = 0` with `quarticE ≥ 0`, or `p* > 0`
and `p*` is a root of `quarticPoly`. -/
theorem isMaxOn_pairLagrangian_iff_quartic {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) p ↔
      (p = 0 ∧ 0 ≤ quarticE net u k i j lam) ∨
        (0 < p ∧ quarticPoly net u k i j lam p = 0) := by
  rw [isMaxOn_pairLagrangian_iff_zero_or_pos hphys u k i j lam hp]
  refine or_congr
    (and_congr_right fun _ ↦ pairLagrangianDeriv_zero_le_iff_quarticE_nonneg hphys u k i j lam)
    (and_congr_right fun hpos ↦
      pairLagrangianDeriv_eq_zero_iff_quarticPoly_eq_zero hphys u k i j lam hpos.le)

private lemma pairSumRate_eq_zero_of_gain_eq_zero {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    (hgain : net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j) = 0)
    (p : ℝ) :
    pairSumRate net u k i j p = 0 := by
  have h1nn : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) *
      Complex.normSq (net.hBc k j) :=
    mul_nonneg (mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have h2nn : 0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) *
      Complex.normSq (net.fBc k u j) :=
    mul_nonneg (mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have h1 : net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) = 0 := by
    linarith
  have h2 : net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j) = 0 := by
    linarith
  have heq1 : net.pMs u k i * Complex.normSq (net.fMac u k i) *
      (p * Complex.normSq (net.hBc k j)) = 0 := by
    calc net.pMs u k i * Complex.normSq (net.fMac u k i) * (p * Complex.normSq (net.hBc k j))
        = (net.pMs u k i * Complex.normSq (net.fMac u k i) *
            Complex.normSq (net.hBc k j)) * p := by ring
      _ = 0 := by rw [h1, zero_mul]
  have heq2 : net.pBs k i * Complex.normSq (net.hMac k i) *
      (p * Complex.normSq (net.fBc k u j)) = 0 := by
    calc net.pBs k i * Complex.normSq (net.hMac k i) * (p * Complex.normSq (net.fBc k u j))
        = (net.pBs k i * Complex.normSq (net.hMac k i) *
            Complex.normSq (net.fBc k u j)) * p := by ring
      _ = 0 := by rw [h2, zero_mul]
  rw [pairSumRate_apply, heq1, heq2]
  simp

private lemma continuousOn_pairLagrangianDeriv {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) (lam : ℝ) :
    ContinuousOn (pairLagrangianDeriv net u k i j lam) (Set.Ici 0) := by
  have hm := macNoisePlusSignal_pos hphys u k i
  have hα : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) :=
    mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _)
  have hγ : 0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) :=
    mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _)
  have hden : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ x ∈ Set.Ici (0 : ℝ),
      ((1 + a) * b * x + macNoisePlusSignal net u k i) *
        (b * x + macNoisePlusSignal net u k i) ≠ 0 := by
    intro a b ha hb x (hx : 0 ≤ x)
    have h1 : 0 < (1 + a) * b * x + macNoisePlusSignal net u k i :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by positivity) hb) hx) hm
    have h2 : 0 < b * x + macNoisePlusSignal net u k i :=
      add_pos_of_nonneg_of_pos (mul_nonneg hb hx) hm
    exact (mul_pos h1 h2).ne'
  rw [pairLagrangianDeriv_def]
  simp_rw [pairSumRateDeriv_def]
  refine ContinuousOn.sub (continuousOn_const.mul (continuousOn_const.mul ?_)) continuousOn_const
  refine ContinuousOn.add
    (ContinuousOn.div continuousOn_const ?_ (hden _ _ hα (Complex.normSq_nonneg _)))
    (ContinuousOn.div continuousOn_const ?_ (hden _ _ hγ (Complex.normSq_nonneg _))) <;>
  · refine ContinuousOn.mul ?_ ?_ <;>
    exact ContinuousOn.add (continuousOn_const.mul continuousOn_id) continuousOn_const

/-- **Existence and uniqueness of optimal pair relay power**: for every physical network and
strictly positive multiplier `λ_k > 0`, `L_{u,k,i,j}(·; λ_k)` attains a unique global maximum on
`p ≥ 0`. -/
theorem existsUnique_isMaxOn_pairLagrangian {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! p : ℝ, p ∈ Set.Ici (0 : ℝ) ∧ IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) p := by
  have hex : ∃ p : ℝ, 0 ≤ p ∧ IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) p := by
    by_cases h0 : pairLagrangianDeriv net u k i j lam 0 ≤ 0
    · exact ⟨0, le_rfl, (isMaxOn_pairLagrangian_iff_kkt hphys u k i j lam le_rfl).mpr
        ⟨h0, zero_mul _⟩⟩
    · push Not at h0
      have htend : Tendsto (pairLagrangianDeriv net u k i j lam) atTop (nhds (-lam)) := by
        have h0eq : net.userWeight u * (0 : ℝ) - lam = -lam := by ring
        rw [← h0eq]
        exact ((tendsto_pairSumRateDeriv_atTop hphys u k i j).const_mul
          (net.userWeight u)).sub tendsto_const_nhds
      have hev : ∀ᶠ p : ℝ in atTop, pairLagrangianDeriv net u k i j lam p < 0 :=
        htend.eventually_lt_const (neg_lt_zero.mpr hlam)
      obtain ⟨M₀, hM₀⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
      have hcont : ContinuousOn (pairLagrangianDeriv net u k i j lam) (Set.Icc 0 M₀) :=
        (continuousOn_pairLagrangianDeriv hphys u k i j lam).mono Set.Icc_subset_Ici_self
      obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ :=
        intermediate_value_Icc' hM₀.2 hcont ⟨hM₀.1.le, h0.le⟩
      exact ⟨pStar, hpStar_mem.1,
        (isMaxOn_pairLagrangian_iff_kkt hphys u k i j lam hpStar_mem.1).mpr
          ⟨hpStar_eq.le, mul_eq_zero_of_right pStar hpStar_eq⟩⟩
  obtain ⟨pStar, hpStar0, hpStar_max⟩ := hex
  refine ⟨pStar, ⟨hpStar0, hpStar_max⟩, fun q ⟨hq0, hq_max⟩ ↦ ?_⟩
  by_contra hne
  rcases eq_or_lt_of_le (hphys.userWeight_nonneg u) with hw0 | hwpos
  · have hzero : ∀ r : ℝ, 0 ≤ r →
        IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) r → r = 0 := by
      intro r hr hrmax
      have hle : pairLagrangian net u k i j lam 0 ≤ pairLagrangian net u k i j lam r :=
        hrmax (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      rw [pairLagrangian_zero, pairLagrangian_apply, ← hw0, zero_mul, zero_sub] at hle
      nlinarith
    exact hne ((hzero q hq0 hq_max).trans (hzero pStar hpStar0 hpStar_max).symm)
  · have hgain_nn : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) *
        Complex.normSq (net.hBc k j) +
        net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j) :=
      add_nonneg
        (mul_nonneg (mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _))
          (Complex.normSq_nonneg _))
        (mul_nonneg (mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _))
          (Complex.normSq_nonneg _))
    rcases eq_or_lt_of_le hgain_nn with hgain0 | hgainpos
    · have hzero : ∀ r : ℝ, 0 ≤ r →
          IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) r → r = 0 := by
        intro r hr hrmax
        have hle : pairLagrangian net u k i j lam 0 ≤ pairLagrangian net u k i j lam r :=
          hrmax (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
        rw [pairLagrangian_zero, pairLagrangian_apply,
          pairSumRate_eq_zero_of_gain_eq_zero hphys u k i j hgain0.symm, mul_zero, zero_sub] at hle
        nlinarith
      exact hne ((hzero q hq0 hq_max).trans (hzero pStar hpStar0 hpStar_max).symm)
    · have hkkt := (isMaxOn_pairLagrangian_iff_kkt hphys u k i j lam hpStar0).mp hpStar_max
      have hlt := pairLagrangian_sub_lt_deriv_mul hphys u k i j lam hwpos hgainpos
        hpStar0 hq0 (Ne.symm hne)
      have hmul : pairLagrangianDeriv net u k i j lam pStar * (q - pStar) =
          pairLagrangianDeriv net u k i j lam pStar * q -
            pStar * pairLagrangianDeriv net u k i j lam pStar := by ring
      rw [hmul, hkkt.2, sub_zero] at hlt
      have hnonpos : pairLagrangianDeriv net u k i j lam pStar * q ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hkkt.1 hq0
      have hle_val : pairLagrangian net u k i j lam pStar ≤
          pairLagrangian net u k i j lam q := hq_max hpStar0
      linarith

/-- Optimal single-pair relay transmit power `p*_{k,u,j}(λ_k)` maximizing `L_{u,k,i,j}(·; λ_k)`
on `[0, ∞)` when `λ_k > 0` (and `0` otherwise). -/
noncomputable def optPairPower (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) : ℝ := by
  classical
  exact if h : IsPhysicalNetwork net ∧ 0 < lam then
    Classical.choose (existsUnique_isMaxOn_pairLagrangian h.1 u k i j h.2).exists
  else 0

lemma optPairPower_nonneg (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) :
    0 ≤ optPairPower net u k i j lam := by
  classical
  change 0 ≤ if h : IsPhysicalNetwork net ∧ 0 < lam then
    Classical.choose (existsUnique_isMaxOn_pairLagrangian h.1 u k i j h.2).exists
  else 0
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_isMaxOn_pairLagrangian h.1 u k i j h.2).exists).1
  · exact le_rfl

/-- Global optimality of `optPairPower net u k i j lam` on `p ≥ 0` for `λ_k > 0`. -/
theorem isMaxOn_pairLagrangian_optPairPower {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {lam : ℝ} (hlam : 0 < lam) :
    IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0)
      (optPairPower net u k i j lam) := by
  classical
  by_cases h : IsPhysicalNetwork net ∧ 0 < lam
  · unfold optPairPower
    split_ifs
    exact (Classical.choose_spec (existsUnique_isMaxOn_pairLagrangian h.1 u k i j h.2).exists).2
  · exact absurd ⟨hphys, hlam⟩ h

/-- Any maximizer of `pairLagrangian` on `p ≥ 0` equals `optPairPower` for `λ_k > 0`. -/
theorem eq_optPairPower_of_isMaxOn {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p)
    (hmax : IsMaxOn (pairLagrangian net u k i j lam) (Set.Ici 0) p) :
    p = optPairPower net u k i j lam :=
  (existsUnique_isMaxOn_pairLagrangian hphys u k i j hlam).unique
    ⟨hp, hmax⟩ ⟨optPairPower_nonneg net u k i j lam,
      isMaxOn_pairLagrangian_optPairPower hphys u k i j hlam⟩

/-- Boundary criterion: `optPairPower net u k i j lam = 0` iff `0 ≤ quarticE net u k i j lam`. -/
theorem optPairPower_eq_zero_iff {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {lam : ℝ} (hlam : 0 < lam) :
    optPairPower net u k i j lam = 0 ↔ 0 ≤ quarticE net u k i j lam := by
  constructor
  · intro hzero
    have hmax := isMaxOn_pairLagrangian_optPairPower hphys u k i j hlam
    rw [hzero] at hmax
    exact (pairLagrangianDeriv_zero_le_iff_quarticE_nonneg hphys u k i j lam).mp
      ((isMaxOn_pairLagrangian_iff_kkt hphys u k i j lam le_rfl).mp hmax).1
  · intro hE
    symm
    refine eq_optPairPower_of_isMaxOn hphys u k i j hlam le_rfl ?_
    exact (isMaxOn_pairLagrangian_iff_quartic hphys u k i j lam le_rfl).mpr
      (Or.inl ⟨rfl, hE⟩)

/-- Interior root property: whenever `quarticE net u k i j lam < 0` and `λ_k > 0`,
`optPairPower` is strictly positive and solves `quarticPoly = 0`. -/
theorem quarticPoly_optPairPower_eq_zero_of_neg {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {lam : ℝ} (hlam : 0 < lam) (hE : quarticE net u k i j lam < 0) :
    0 < optPairPower net u k i j lam ∧
      quarticPoly net u k i j lam (optPairPower net u k i j lam) = 0 := by
  have hmax := isMaxOn_pairLagrangian_optPairPower hphys u k i j hlam
  have hp := optPairPower_nonneg net u k i j lam
  rcases (isMaxOn_pairLagrangian_iff_quartic hphys u k i j lam hp).mp hmax with
    ⟨_, hEnn⟩ | hpos
  · exact absurd hEnn (not_le.mpr hE)
  · exact hpos

/-- At `λ = 0` with positive user weight and positive end-to-end gain, `quarticPoly` has no
nonnegative real root and `pairLagrangian` is strictly increasing on `[0, ∞)`. -/
theorem quarticPoly_neg_at_zero_multiplier {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    (hw : 0 < net.userWeight u)
    (hgain : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j))
    {p : ℝ} (hp : 0 ≤ p) :
    quarticPoly net u k i j 0 p < 0 := by
  rw [quarticPoly_eq_neg_mul_pairLagrangianDeriv hphys u k i j 0 hp]
  have hpos := quartic_denom_factor_pos hphys u k i j hp
  have hd : 0 < pairLagrangianDeriv net u k i j 0 p := by
    simp only [pairLagrangianDeriv_apply, sub_zero]
    exact mul_pos hw (pairSumRateDeriv_pos hphys u k i j hp hgain)
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hd

end QuarticEquation

/-! ### 4. Compiling Formalization Note Counterexamples (Section III and Section III-A) -/

section ErrataCounterexamples

/-- Concrete 1-user, 1-relay, 1-subcarrier physical reciprocal network witnessing the quartic
KKT discrepancy in Eq. (10) and the unnumbered coefficient display on p. 2. -/
def quarticCounterexampleNet : TwoWayRelayNetwork 1 1 1 where
  hMac := fun _ _ ↦ 1
  fMac := fun _ _ _ ↦ 1
  hBc := fun _ _ ↦ 1
  fBc := fun _ _ _ ↦ 1
  pBs := fun _ _ ↦ 1
  pMs := fun _ _ _ ↦ 1
  relayPowerBudget := fun _ ↦ 1
  userWeight := fun _ ↦ 1

lemma isPhysicalNetwork_quarticCounterexampleNet :
    IsPhysicalNetwork quarticCounterexampleNet := by
  refine ⟨fun _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_le_one, fun _ ↦ zero_le_one,
    fun _ ↦ zero_le_one⟩

lemma isReciprocalNetwork_quarticCounterexampleNet :
    IsReciprocalNetwork quarticCounterexampleNet :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **Formalization Note 2 (`arXiv:1201.0081v1`, Section III-A, Eq. (10) and unnumbered
coefficient display on p. 2)**: on `quarticCounterexampleNet` (which is physical and
TDD-reciprocal) with `λ_0 = 3 / (20 ln 2) > 0`, the true unique KKT maximizer is `p* = 1` where
`quarticPoly = 0`, whereas the paper's quartic polynomial evaluates to `-32 / 5 ≠ 0` at `p* = 1`,
and every nonnegative root `p_paper ≥ 0` of the paper's quartic achieves strictly suboptimal
per-tuple Lagrangian `L_{0,0,0,0}(p_paper) < L_{0,0,0,0}(1)`. -/
theorem errata_paperQuartic_counterexample :
    let net := quarticCounterexampleNet
    let lam : ℝ := 3 / (20 * Real.log 2)
    IsPhysicalNetwork net ∧ IsReciprocalNetwork net ∧ 0 < lam ∧
      optPairPower net 0 0 0 0 lam = 1 ∧
      quarticPoly net 0 0 0 0 lam 1 = 0 ∧
      paperQuarticPoly net 0 0 0 0 lam 1 = -32 / 5 ∧
      (∀ pPaper : ℝ, 0 ≤ pPaper → paperQuarticPoly net 0 0 0 0 lam pPaper = 0 →
        pPaper ≠ 1 ∧
        pairLagrangian net 0 0 0 0 lam pPaper < pairLagrangian net 0 0 0 0 lam 1) := by
  intro net lam
  have hphys := isPhysicalNetwork_quarticCounterexampleNet
  have hrec := isReciprocalNetwork_quarticCounterexampleNet
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlam : 0 < lam := by positivity
  have hm : macNoisePlusSignal net 0 0 0 = 3 := by
    simp [net, quarticCounterexampleNet, macNoisePlusSignal_apply]
    norm_num
  have hq : quarticPoly net 0 0 0 0 lam 1 = 0 := by
    simp only [quarticPoly_apply, quarticA, quarticB, quarticC, quarticD, quarticE]
    rw [hm]
    simp only [net, quarticCounterexampleNet, Complex.normSq_one, lam]
    field_simp [hlog2.ne']
    ring
  have hpap : paperQuarticPoly net 0 0 0 0 lam 1 = -32 / 5 := by
    simp only [paperQuarticPoly]
    rw [hm]
    simp only [net, quarticCounterexampleNet, Complex.normSq_one, lam]
    field_simp [hlog2.ne']
    ring
  have hopt : optPairPower net 0 0 0 0 lam = 1 := by
    symm
    refine eq_optPairPower_of_isMaxOn hphys 0 0 0 0 hlam zero_le_one ?_
    exact (isMaxOn_pairLagrangian_iff_quartic hphys 0 0 0 0 lam zero_le_one).mpr
      (Or.inr ⟨zero_lt_one, hq⟩)
  refine ⟨hphys, hrec, hlam, hopt, hq, hpap, fun pPaper hpPaper0 hpPaper_root ↦ ?_⟩
  have hne : pPaper ≠ 1 := by
    rintro rfl
    linarith [hpap, hpPaper_root]
  refine ⟨hne, ?_⟩
  have hmax : IsMaxOn (pairLagrangian net 0 0 0 0 lam) (Set.Ici 0) 1 := by
    rw [← hopt]
    exact isMaxOn_pairLagrangian_optPairPower hphys 0 0 0 0 hlam
  have hkkt := (isMaxOn_pairLagrangian_iff_kkt hphys 0 0 0 0 lam zero_le_one).mp hmax
  have hw : 0 < net.userWeight 0 := by simp [net, quarticCounterexampleNet]
  have hgain : 0 < net.pMs 0 0 0 * Complex.normSq (net.fMac 0 0 0) *
      Complex.normSq (net.hBc 0 0) +
      net.pBs 0 0 * Complex.normSq (net.hMac 0 0) * Complex.normSq (net.fBc 0 0 0) := by
    simp [net, quarticCounterexampleNet]
  have hlt := pairLagrangian_sub_lt_deriv_mul hphys 0 0 0 0 lam hw hgain
    zero_le_one hpPaper0 hne.symm
  have hderiv0 : pairLagrangianDeriv net 0 0 0 0 lam 1 = 0 := by simpa using hkkt.2
  rw [hderiv0, zero_mul] at hlt
  linarith

/-- Concrete 1-user, 1-relay, 2-subcarrier physical reciprocal network witnessing the omitted
`ρ_{u,k,i,j}` factor in Section III, Eq. (7). -/
def lagrangianCounterexampleNet : TwoWayRelayNetwork 1 1 2 where
  hMac := fun _ _ ↦ 1
  fMac := fun _ _ _ ↦ 1
  hBc := fun _ _ ↦ 1
  fBc := fun _ _ _ ↦ 1
  pBs := fun _ _ ↦ 1
  pMs := fun _ _ _ ↦ 1
  relayPowerBudget := fun _ ↦ 1
  userWeight := fun _ ↦ 2

lemma isPhysicalNetwork_lagrangianCounterexampleNet :
    IsPhysicalNetwork lagrangianCounterexampleNet := by
  refine ⟨fun _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_le_one, fun _ ↦ zero_le_one,
    fun _ ↦ by simp only [lagrangianCounterexampleNet]; norm_num⟩

lemma isReciprocalNetwork_lagrangianCounterexampleNet :
    IsReciprocalNetwork lagrangianCounterexampleNet :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **Formalization Note 1 (`arXiv:1201.0081v1`, Section III, Eq. (7))**:
omitting `ρ_{u,k,i,j}` in Eq. (7) produces an expression `paperLagrangian` that violates both
the decomposed Lagrangian identity (Eqs. (8)–(9) and the unnumbered dual-function display at
lines 332–336) and the dual upper bound `L(p, ρ, λ) ≤ g(λ)` on primal feasible `(p, ρ)`: on
`lagrangianCounterexampleNet` with `λ_0 = 1`, the true dual value satisfies `g(1) ≤ 1`, whereas
at the primal feasible pair `(p, ρ)` activating `(0, 0, 0, 0)` with power `1`,
`paperLagrangian net p λ = 4 log_2(5/4) > 1 ≥ g(1)`. -/
theorem errata_paperLagrangian_counterexample :
    let net := lagrangianCounterexampleNet
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let ρ : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ i j ↦
      if i = 0 ∧ j = 0 then 1 else 0
    let p : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ j ↦ if j = 0 then 1 else 0
    IsPhysicalNetwork net ∧ IsReciprocalNetwork net ∧
      IsPrimalFeasible net p ρ ∧
      dualFunction net lam ≤ 1 ∧
      1 < paperLagrangian net p lam ∧
      dualFunction net lam < paperLagrangian net p lam := by
  intro net lam ρ p
  have hphys := isPhysicalNetwork_lagrangianCounterexampleNet
  have hrec := isReciprocalNetwork_lagrangianCounterexampleNet
  have hfeas : IsPrimalFeasible net p ρ := by
    refine ⟨⟨fun _ _ i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
      ⟨fun _ _ j ↦ ?_, fun _ _ j hzero ↦ ?_⟩, fun k ↦ ?_⟩
    · simp only [ρ]
      split_ifs <;> simp
    · fin_cases i <;> simp [ρ]
    · fin_cases j <;> simp [ρ]
    · simp only [p]
      split_ifs <;> positivity
    · fin_cases j
      · exact absurd (hzero 0) (by simp [ρ])
      · simp [p]
    · fin_cases k
      simp [p, net, lagrangianCounterexampleNet]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3log2 : 2 < 3 * Real.log 2 := by
    have hexp : Real.exp 2 < (2 : ℝ) ^ 3 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) hexp
    rw [Real.log_exp] at hlog
    have hpow : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by simp [Real.log_pow]
    linarith
  have hpair_le : ∀ (u : Fin 1) (k : Fin 1) (i j : Fin 2) {q : ℝ}, 0 ≤ q →
      pairLagrangian net u k i j 1 q ≤ 0 := by
    intro u k i j q hq
    fin_cases u; fin_cases k
    have hm : macNoisePlusSignal net 0 0 i = 3 := by
      simp [net, lagrangianCounterexampleNet, macNoisePlusSignal_apply]
      norm_num
    have hderiv_le : ∀ x : ℝ, 0 ≤ x → pairLagrangianDeriv net 0 0 i j 1 x ≤ 0 := by
      intro x hx
      simp only [pairLagrangianDeriv_apply, pairSumRateDeriv_apply]
      rw [hm]
      simp only [net, lagrangianCounterexampleNet, Complex.normSq_one]
      have hden1 : 9 ≤ (2 * 1 * x + 3) * (1 * x + 3) := by nlinarith
      have hsub1 : (1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hmul : 2 * ((1 / (2 * Real.log 2)) *
          ((1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3)) +
           (1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3)))) ≤ 2 / (3 * Real.log 2) := by
        have hsum : (1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3)) +
            (1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3)) ≤ 2 / 3 := by linarith
        calc 2 * (1 / (2 * Real.log 2) *
              ((1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3)) +
               (1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3))))
            = (Real.log 2)⁻¹ *
                ((1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3)) +
                 (1 * 1 * 3) / ((2 * 1 * x + 3) * (1 * x + 3))) := by
              field_simp [hlog2_pos.ne']
          _ ≤ (Real.log 2)⁻¹ * (2 / 3) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hlog2_pos.le)
          _ = 2 / (3 * Real.log 2) := by ring
      have hdiv_le : 2 / (3 * Real.log 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have htan := pairLagrangian_sub_le_deriv_mul hphys 0 0 i j 1 le_rfl hq
    rw [pairLagrangian_zero, sub_zero, sub_zero] at htan
    exact htan.trans (mul_nonpos_of_nonpos_of_nonneg (hderiv_le 0 le_rfl) hq)
  have hdual_le : dualFunction net lam ≤ 1 := by
    refine csSup_le (dualObjectiveSet_nonempty net lam) ?_
    rintro _ ⟨p', ρ', hρ', hp', rfl⟩
    rw [lagrangian_eq_sum_pairLagrangian net hρ' hp' lam]
    have hsum1 : (∑ u : Fin 1, ∑ k : Fin 1, ∑ i : Fin 2, ∑ j : Fin 2,
        ρ' u k i j * pairLagrangian net u k i j (lam k) (p' k u j)) ≤ 0 :=
      Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun k _ ↦
        Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hρ'.nonneg u k i j)
            (hpair_le u k i j (hp'.1 k u j))
    have hsum2 : (∑ k : Fin 1, lam k * net.relayPowerBudget k) = 1 := by
      simp [lam, net, lagrangianCounterexampleNet]
    linarith
  have hpap_gt : 1 < paperLagrangian net p lam := by
    have hm : ∀ i : Fin 2, macNoisePlusSignal net 0 0 i = 3 := by
      intro i
      simp [net, lagrangianCounterexampleNet, macNoisePlusSignal_apply]
      norm_num
    have hr : ∀ i : Fin 2, pairSumRate net 0 0 i 0 1 = Real.logb 2 (5 / 4 : ℝ) := by
      intro i
      rw [pairSumRate_apply, hm i]
      simp only [net, lagrangianCounterexampleNet, Complex.normSq_one]
      have heq : (1 : ℝ) + 1 * 1 * (1 * 1) / (1 * 1 + 3) = 5 / 4 := by norm_num
      rw [heq]
      ring
    have hpap_eq : paperLagrangian net p lam = 4 * Real.logb 2 (5 / 4 : ℝ) := by
      simp only [paperLagrangian_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, p, lam]
      simp only [↓reduceIte, one_ne_zero]
      rw [pairSumRate_zero, pairSumRate_zero, hr 0, hr 1]
      simp only [net, lagrangianCounterexampleNet]
      ring
    rw [hpap_eq]
    have hgt : 1 < 4 * Real.logb 2 (5 / 4 : ℝ) := by
      have hpow : (2 : ℝ) < (5 / 4 : ℝ) ^ 4 := by norm_num
      have hlog : Real.log 2 < Real.log ((5 / 4 : ℝ) ^ 4) := Real.log_lt_log two_pos hpow
      rw [Real.log_pow] at hlog
      rw [Real.logb]
      have hmul : Real.log 2 < 4 * Real.log (5 / 4 : ℝ) := by simpa using hlog
      calc (1 : ℝ) = Real.log 2 / Real.log 2 := (div_self hlog2_pos.ne').symm
        _ < (4 * Real.log (5 / 4 : ℝ)) / Real.log 2 := div_lt_div_of_pos_right hmul hlog2_pos
        _ = 4 * (Real.log (5 / 4 : ℝ) / Real.log 2) := by ring
    exact hgt
  exact ⟨hphys, hrec, hfeas, hdual_le, hpap_gt, hdual_le.trans_lt hpap_gt⟩

end ErrataCounterexamples

end Papers.arxiv_1201_0081

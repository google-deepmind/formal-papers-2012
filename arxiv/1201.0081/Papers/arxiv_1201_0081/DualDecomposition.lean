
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

public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1201_0081.QuarticKKT

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Sub-Profit Decomposition, 2D Assignment Reduction, and Dual Subgradient Method

Formalizes the second half of Section III-A and all of Section III-B of Hao Zhang, Yuan Liu, and
Meixia Tao, *"Resource Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks"*
(`arXiv:1201.0081v1`):

1. **Per-tuple sub-profit `X_{u,k,i,j}` and user-relay pair selection `(u*, k*)_{i,j}`**:
   defines `pairSubProfit`, proves `0 ≤ pairSubProfit` on physical networks for `λ_k > 0`,
   defines `bestSubProfit` (`\mathcal{X}_{i,j}`) and optimal user-relay selector `bestUserRelay`.
2. **Partial assignments, permutations, and 2D assignment reduction**: shows any nonnegative
   weight matrix over `IsSubcarrierAssignment M K N` attains its maximum over
   `Equiv.Perm (Fin N)` (`sum_assignment_le_perm`), reducing `dualFunction` to
   `ProbabilityTheory.minAssignmentCost` (`dualFunction_eq_neg_minAssignmentCost`) and yielding
   optimal assignments, active powers, and Hungarian dual potentials
   (`exists_dualOpt_with_potentials`) via `BipartiteAssignment`.
3. **Dual convexity, subgradients, and projected subgradient descent**: proves convexity of
   `dualFunction` on `λ ≥ 0` (`convexOn_dualFunction`), exact subgradient property of
   `dualSubgradient` (`isSubgradient_dualFunction`), Hilbert subdifferential / supergradient
   bridges (`Optimization.IsSupergradient`, `Optimization.subdiffOn`,
   `TauCeti.subdifferential`), projected subgradient descent
   (`dualSubgradDescentStep_eq_projSubgradStep`), and the one-step Lyapunov / Fejér inequality
   (`dualSubgradDescentStep_fejer`).
4. **Formalization note counterexample (Section III-B, Eq. (16) and line 420)**: witnesses that
   evaluating Eq. (16) with unmasked Eq. (10) powers (`paperDualSubgradient`, omitting
   `ρ*_{u,k,i,j}`) violates the subgradient inequality on `λ ≥ 0`, and that adding
   `+ ω^(l) Δλ^(l)` (`paperDualUpdate`) steps uphill and outside `λ ≥ 0`
   (`errata_paperSubgradient_counterexample`).

## Main declarations

- `Papers.arxiv_1201_0081.pairSubProfit`, `Papers.arxiv_1201_0081.bestSubProfit`,
  `Papers.arxiv_1201_0081.bestUserRelay`.
- `Papers.arxiv_1201_0081.permAssignment`, `Papers.arxiv_1201_0081.activeOptPairPower`,
  `Papers.arxiv_1201_0081.dualFunction_eq_neg_minAssignmentCost`,
  `Papers.arxiv_1201_0081.exists_dualOpt_with_potentials`.
- `Papers.arxiv_1201_0081.convexOn_dualFunction`, `Papers.arxiv_1201_0081.dualSubgradient`,
  `Papers.arxiv_1201_0081.isSubgradient_dualFunction`,
  `Papers.arxiv_1201_0081.dualSubgradDescentStep`,
  `Papers.arxiv_1201_0081.dualSubgradDescentStep_eq_projSubgradStep`,
  `Papers.arxiv_1201_0081.dualSubgradDescentStep_fejer`.
- `Papers.arxiv_1201_0081.paperDualSubgradient`, `Papers.arxiv_1201_0081.paperDualUpdate`,
  `Papers.arxiv_1201_0081.errata_paperSubgradient_counterexample`.

## Source correspondence

Corresponds to Section III-A (second half, `tao_WCL2011-0170.tex:327-396`) and Section III-B
(`tao_WCL2011-0170.tex:399-421`) of `tao_WCL2011-0170.tex` (`arXiv:1201.0081v1`):
- Unnumbered dual-function display (`tao_WCL2011-0170.tex:332-336`) and Eq. (11)
  (`tao_WCL2011-0170.tex:340-342`): `pairSubProfit`, `pairSubProfit_nonneg`.
- Eqs. (12)–(14) (`tao_WCL2011-0170.tex:358-373`): `bestSubProfit`, `bestUserRelay`,
  `dualFunction_eq_neg_minAssignmentCost`, `exists_dualOpt_with_potentials`.
- Eq. (15) (dual problem, `tao_WCL2011-0170.tex:404-407`): `convexOn_dualFunction`.
- Eq. (16) (`tao_WCL2011-0170.tex:413-415`) and dual update (`tao_WCL2011-0170.tex:417-421`):
  `dualSubgradient`, `isSubgradient_dualFunction`, `dualSubgradDescentStep`,
  `errata_paperSubgradient_counterexample`.

## Formalization notes

3. In Section III-B, Eq. (16) (`tao_WCL2011-0170.tex:413-415`) overloads `p*_{k,u,j}(λ_k)` with
   the unmasked per-tuple root from Eq. (10) (whereas `tao_WCL2011-0170.tex:236-239` requires
   `p_{k,u,j} = 0` on inactive pairs), and the subsequent update (`tao_WCL2011-0170.tex:420`)
   writes `+ ω^(l) Δλ^(l)` (subgradient ascent without nonnegativity projection) instead of
   projected subgradient descent `max 0 (λ_k^(l) - ω^(l) d_k^(l))` for minimizing the convex dual
   function `g(λ)` over `λ ≥ 0`.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_1201_0081

/-! ### 1. Sub-Profit and Best User-Relay Pair Selection -/

section SubProfit

variable {M K N : ℕ}

/-- Sub-profit `X_{u,k,i,j}(λ_k) = w_u R_{u,k,i,j}(p*_{k,u,j}(λ_k)) - λ_k p*_{k,u,j}(λ_k)`
for tuple `(u, k, i, j)` at dual variable `λ_k` (Eq. (11)). -/
noncomputable def pairSubProfit (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) : ℝ :=
  pairLagrangian net u k i j lam (optPairPower net u k i j lam)

lemma pairSubProfit_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) :
    pairSubProfit net u k i j lam =
      pairLagrangian net u k i j lam (optPairPower net u k i j lam) :=
  by rfl

@[simp, grind =]
lemma pairSubProfit_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (lam : ℝ) :
    pairSubProfit net u k i j lam =
      pairLagrangian net u k i j lam (optPairPower net u k i j lam) :=
  by rfl

/-- On any physical network with `λ_k > 0`, `X_{u,k,i,j}(λ_k) ≥ 0` since `p = 0` achieves
`L_{u,k,i,j}(0; λ_k) = 0`. -/
theorem pairSubProfit_nonneg {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ pairSubProfit net u k i j lam := by
  have h0 : pairLagrangian net u k i j lam 0 ≤
      pairLagrangian net u k i j lam (optPairPower net u k i j lam) :=
    isMaxOn_pairLagrangian_optPairPower hphys u k i j hlam
      (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
  rw [pairLagrangian_zero] at h0
  exact h0

/-- For `p ≥ 0` and `λ_k > 0` on a physical network,
`L_{u,k,i,j}(p; λ_k) ≤ X_{u,k,i,j}(λ_k)`. -/
theorem pairLagrangian_le_pairSubProfit {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p) :
    pairLagrangian net u k i j lam p ≤ pairSubProfit net u k i j lam :=
  isMaxOn_pairLagrangian_optPairPower hphys u k i j hlam hp

private lemma le_finset_fold_max_left {α : Type*} (s : Finset α) (x₀ : ℝ) (f : α → ℝ) :
    x₀ ≤ s.fold max x₀ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      rw [Finset.fold_insert hb]
      exact le_max_of_le_right ih

private lemma le_finset_fold_max {α : Type*} (s : Finset α) (x₀ : ℝ) (f : α → ℝ)
    {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max x₀ f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty _)
  | insert b s hb ih =>
      rw [Finset.fold_insert hb]
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact le_max_left _ _
      · exact (ih has).trans (le_max_right _ _)

private lemma finset_fold_max_le {α : Type*} (s : Finset α) (x₀ : ℝ) (f : α → ℝ)
    {c : ℝ} (hc₀ : x₀ ≤ c) (hc : ∀ a ∈ s, f a ≤ c) :
    s.fold max x₀ f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hc₀
  | insert b s hb ih =>
      rw [Finset.fold_insert hb]
      exact max_le (hc b (Finset.mem_insert_self _ _))
        (ih fun a ha ↦ hc a (Finset.mem_insert_of_mem ha))

private lemma exists_eq_finset_fold_max_of_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∃ a ∈ s, s.fold max (0 : ℝ) f = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert b s hb ih =>
      rw [Finset.fold_insert hb]
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simp only [Finset.fold_empty]
        exact ⟨b, Finset.mem_insert_self _ _, max_eq_left (hf b (Finset.mem_insert_self _ _))⟩
      · obtain ⟨a, ha, heq⟩ := ih hs' fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
        rw [heq]
        rcases le_total (f b) (f a) with hba | hab
        · exact ⟨a, Finset.mem_insert_of_mem ha, max_eq_right hba⟩
        · exact ⟨b, Finset.mem_insert_self _ _, max_eq_left hab⟩

/-- Maximum sub-profit `\mathcal{X}_{i,j}(λ) = max_{u, k} X_{u,k,i,j}(λ_k)` for subcarrier pair
`(i, j)` (Eq. (12)). -/
noncomputable def bestSubProfit (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ)
    (i j : Fin N) : ℝ :=
  Finset.univ.fold max (0 : ℝ) fun uk : Fin M × Fin K ↦
    pairSubProfit net uk.1 uk.2 i j (lam uk.2)

lemma bestSubProfit_def (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) (i j : Fin N) :
    bestSubProfit net lam i j =
      Finset.univ.fold max (0 : ℝ) fun uk : Fin M × Fin K ↦
        pairSubProfit net uk.1 uk.2 i j (lam uk.2) :=
  by rfl

/-- Nonnegativity of `bestSubProfit net lam i j`. -/
lemma bestSubProfit_nonneg (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ) (i j : Fin N) :
    0 ≤ bestSubProfit net lam i j :=
  le_finset_fold_max_left Finset.univ 0
    fun uk : Fin M × Fin K ↦ pairSubProfit net uk.1 uk.2 i j (lam uk.2)

/-- Every user-relay pair `(u, k)` has sub-profit at most `bestSubProfit net lam i j`. -/
theorem pairSubProfit_le_bestSubProfit (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ)
    (u : Fin M) (k : Fin K) (i j : Fin N) :
    pairSubProfit net u k i j (lam k) ≤ bestSubProfit net lam i j :=
  le_finset_fold_max Finset.univ 0
    (fun uk : Fin M × Fin K ↦ pairSubProfit net uk.1 uk.2 i j (lam uk.2))
    (Finset.mem_univ (u, k))

/-- Attainment of `bestSubProfit net lam i j` by some `(u*, k*)` whenever `0 < M`, `0 < K`,
and `λ ≻ 0` on a physical network (Eq. (13)). -/
theorem exists_eq_bestSubProfit {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (hM : 0 < M) (hK : 0 < K) {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) (i j : Fin N) :
    ∃ (u : Fin M) (k : Fin K), bestSubProfit net lam i j = pairSubProfit net u k i j (lam k) := by
  have hne : (Finset.univ : Finset (Fin M × Fin K)).Nonempty :=
    ⟨(⟨0, hM⟩, ⟨0, hK⟩), Finset.mem_univ _⟩
  obtain ⟨⟨u, k⟩, _, heq⟩ := exists_eq_finset_fold_max_of_nonneg Finset.univ hne
    (fun uk : Fin M × Fin K ↦ pairSubProfit net uk.1 uk.2 i j (lam uk.2))
    fun uk _ ↦ pairSubProfit_nonneg hphys uk.1 uk.2 i j (hlam uk.2)
  exact ⟨u, k, heq⟩

/-- Best user-relay pair `(u*, k*)_{i,j}` achieving `bestSubProfit net lam i j` (Eq. (13)). -/
noncomputable def bestUserRelay (net : TwoWayRelayNetwork M K N) (hM : 0 < M) (hK : 0 < K)
    (lam : Fin K → ℝ) (i j : Fin N) : Fin M × Fin K := by
  classical
  exact if h : IsPhysicalNetwork net ∧ ∀ k, 0 < lam k then
    let u := Classical.choose (exists_eq_bestSubProfit h.1 hM hK h.2 i j)
    let k := Classical.choose (Classical.choose_spec (exists_eq_bestSubProfit h.1 hM hK h.2 i j))
    (u, k)
  else (⟨0, hM⟩, ⟨0, hK⟩)

/-- Optimality property of `bestUserRelay net hM hK lam i j`. -/
theorem pairSubProfit_bestUserRelay {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (hM : 0 < M) (hK : 0 < K)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) (i j : Fin N) :
    bestSubProfit net lam i j =
      pairSubProfit net (bestUserRelay net hM hK lam i j).1
        (bestUserRelay net hM hK lam i j).2 i j
        (lam (bestUserRelay net hM hK lam i j).2) := by
  classical
  by_cases h : IsPhysicalNetwork net ∧ ∀ k, 0 < lam k
  · unfold bestUserRelay
    split_ifs
    exact Classical.choose_spec
      (Classical.choose_spec (exists_eq_bestSubProfit h.1 hM hK h.2 i j))
  · exact absurd ⟨hphys, hlam⟩ h

end SubProfit

/-! ### 2. Partial-Matching-to-Permutation Equivalence and 2D Assignment Reduction -/

section AssignmentReduction

variable {M K N : ℕ}

/-- Subcarrier assignment `ρ ∈ T` induced by a bijection `σ : Equiv.Perm (Fin N)` and a
per-pair user-relay selector `sel : Fin N → Fin N → Fin M × Fin K`. -/
def permAssignment (sel : Fin N → Fin N → Fin M × Fin K) (σ : Equiv.Perm (Fin N)) :
    Fin M → Fin K → Fin N → Fin N → ℝ :=
  fun u k i j ↦ if j = σ i ∧ u = (sel i j).1 ∧ k = (sel i j).2 then 1 else 0

lemma permAssignment_def (sel : Fin N → Fin N → Fin M × Fin K) (σ : Equiv.Perm (Fin N))
    (u : Fin M) (k : Fin K) (i j : Fin N) :
    permAssignment sel σ u k i j =
      if j = σ i ∧ u = (sel i j).1 ∧ k = (sel i j).2 then 1 else 0 :=
  by rfl

@[simp, grind =]
lemma permAssignment_apply (sel : Fin N → Fin N → Fin M × Fin K) (σ : Equiv.Perm (Fin N))
    (u : Fin M) (k : Fin K) (i j : Fin N) :
    permAssignment sel σ u k i j =
      if j = σ i ∧ u = (sel i j).1 ∧ k = (sel i j).2 then 1 else 0 :=
  by rfl

/-- Every permutation-induced assignment satisfies `IsSubcarrierAssignment M K N`. -/
theorem isSubcarrierAssignment_permAssignment (sel : Fin N → Fin N → Fin M × Fin K)
    (σ : Equiv.Perm (Fin N)) :
    IsSubcarrierAssignment M K N (permAssignment sel σ) := by
  refine ⟨fun u k i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [permAssignment_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hsum : (∑ u : Fin M, ∑ k : Fin K, ∑ j : Fin N, permAssignment sel σ u k i j) = 1 := by
      rw [Finset.sum_eq_single (sel i (σ i)).1]
      · rw [Finset.sum_eq_single (sel i (σ i)).2]
        · rw [Finset.sum_eq_single (σ i)]
          · simp [permAssignment_apply]
          · intro j _ hj
            simp [permAssignment_apply, hj]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · intro k _ hk
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [permAssignment_apply]
          split_ifs with h
          · rcases h with ⟨rfl, _, rfl⟩
            exact absurd rfl hk
          · rfl
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · intro u _ hu
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [permAssignment_apply]
        split_ifs with h
        · rcases h with ⟨rfl, rfl, _⟩
          exact absurd rfl hu
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact hsum.le
  · have hsum : (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, permAssignment sel σ u k i j) = 1 := by
      rw [Finset.sum_eq_single (sel (σ.symm j) j).1]
      · rw [Finset.sum_eq_single (sel (σ.symm j) j).2]
        · rw [Finset.sum_eq_single (σ.symm j)]
          · simp [permAssignment_apply]
          · intro i _ hi
            simp only [permAssignment_apply]
            split_ifs with h
            · exact absurd (σ.eq_symm_apply.mpr h.1.symm) hi
            · rfl
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · intro k _ hk
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp only [permAssignment_apply]
          split_ifs with h
          · obtain ⟨hj, _, rfl⟩ := h
            have hi : i = σ.symm j := σ.eq_symm_apply.mpr hj.symm
            subst hi
            exact absurd rfl hk
          · rfl
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · intro u _ hu
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [permAssignment_apply]
        split_ifs with h
        · obtain ⟨hj, rfl, _⟩ := h
          have hi : i = σ.symm j := σ.eq_symm_apply.mpr hj.symm
          subst hi
          exact absurd rfl hu
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact hsum.le

/-- Compatible optimal relay power allocation `p ∈ P(ρ)` assigning
`optPairPower net u k i j (lam k)` whenever `(u, k, i, j)` is active (`ρ u k i j = 1`), and `0`
otherwise. -/
noncomputable def activeOptPairPower (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ)
    (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) (k : Fin K) (u : Fin M) (j : Fin N) : ℝ := by
  classical
  exact if h : ∃ i : Fin N, ρ u k i j = 1 then
    optPairPower net u k (Classical.choose h) j (lam k)
  else 0

/-- `activeOptPairPower net lam ρ` belongs to `P(ρ)` for every subcarrier assignment `ρ ∈ T`. -/
theorem isPowerAllocationFor_activeOptPairPower (net : TwoWayRelayNetwork M K N)
    (lam : Fin K → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsPowerAllocationFor ρ (activeOptPairPower net lam ρ) := by
  classical
  refine ⟨fun k u j ↦ ?_, fun k u j hzero ↦ ?_⟩
  · unfold activeOptPairPower
    split_ifs with h
    · exact optPairPower_nonneg net u k (Classical.choose h) j (lam k)
    · exact le_rfl
  · unfold activeOptPairPower
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hi.symm.trans (hzero i)) one_ne_zero
    · rfl

/-- On a permutation-induced assignment `permAssignment sel σ`, `activeOptPairPower` evaluates
directly on the unique matched `(u*, k*, σ⁻¹ j)` tuple without existential choice. -/
theorem activeOptPairPower_permAssignment (net : TwoWayRelayNetwork M K N) (lam : Fin K → ℝ)
    (sel : Fin N → Fin N → Fin M × Fin K) (σ : Equiv.Perm (Fin N))
    (k : Fin K) (u : Fin M) (j : Fin N) :
    activeOptPairPower net lam (permAssignment sel σ) k u j =
      if u = (sel (σ.symm j) j).1 ∧ k = (sel (σ.symm j) j).2 then
        optPairPower net u k (σ.symm j) j (lam k)
      else 0 := by
  classical
  unfold activeOptPairPower
  split_ifs with h1 h2
  · have hi : Classical.choose h1 = σ.symm j := by
      have hspec := Classical.choose_spec h1
      rw [permAssignment_apply] at hspec
      split_ifs at hspec with hc
      · exact (σ.symm_apply_eq.mpr hc.1).symm
      · exact absurd hspec.symm one_ne_zero
    rw [hi]
  · obtain ⟨i, hi⟩ := h1
    rw [permAssignment_apply] at hi
    split_ifs at hi with hc
    · have his : i = σ.symm j := (σ.symm_apply_eq.mpr hc.1).symm
      subst his
      exact absurd hc.2 h2
    · exact absurd hi.symm one_ne_zero
  · exact absurd ⟨σ.symm j, by simp [permAssignment_apply, ‹u = _ ∧ k = _›]⟩ h1
  · rfl

/-- Exact Lagrangian value attained by `permAssignment (bestUserRelay ...) σ` together with
`activeOptPairPower`. -/
theorem lagrangian_permAssignment {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (hM : 0 < M) (hK : 0 < K) {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k)
    (σ : Equiv.Perm (Fin N)) :
    let sel := bestUserRelay net hM hK lam
    let ρ := permAssignment sel σ
    let p := activeOptPairPower net lam ρ
    lagrangian net p ρ lam =
      (∑ i : Fin N, bestSubProfit net lam i (σ i)) +
        ∑ k : Fin K, lam k * net.relayPowerBudget k := by
  classical
  intro sel ρ p
  have hρ : IsSubcarrierAssignment M K N ρ := isSubcarrierAssignment_permAssignment sel σ
  have hp : IsPowerAllocationFor ρ p := isPowerAllocationFor_activeOptPairPower net lam ρ
  rw [lagrangian_eq_sum_pairLagrangian net hρ hp lam]
  congr 1
  calc (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
          ρ u k i j * pairLagrangian net u k i j (lam k) (p k u j))
      = ∑ u : Fin M, ∑ i : Fin N, ∑ k : Fin K, ∑ j : Fin N,
          ρ u k i j * pairLagrangian net u k i j (lam k) (p k u j) :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ i : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ j : Fin N,
          ρ u k i j * pairLagrangian net u k i j (lam k) (p k u j) :=
        Finset.sum_comm
    _ = ∑ i : Fin N, bestSubProfit net lam i (σ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let uStar := (sel i (σ i)).1
        let kStar := (sel i (σ i)).2
        have hp_eq : p kStar uStar (σ i) = optPairPower net uStar kStar i (σ i) (lam kStar) := by
          dsimp only [p, ρ]
          rw [activeOptPairPower_permAssignment]
          simp [uStar, kStar]
        rw [Finset.sum_eq_single uStar]
        · rw [Finset.sum_eq_single kStar]
          · rw [Finset.sum_eq_single (σ i)]
            · have hρ1 : ρ uStar kStar i (σ i) = 1 := by
                simp [ρ, permAssignment_apply, uStar, kStar]
              rw [hρ1, one_mul, hp_eq]
              exact (pairSubProfit_bestUserRelay hphys hM hK hlam i (σ i)).symm
            · intro j _ hj
              simp [ρ, permAssignment_apply, hj]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · intro k _ hk
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [ρ, permAssignment_apply]
            split_ifs with h
            · rcases h with ⟨rfl, _, rfl⟩
              exact absurd rfl hk
            · exact zero_mul _
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · intro u _ hu
          refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [ρ, permAssignment_apply]
          split_ifs with h
          · rcases h with ⟨rfl, rfl, _⟩
            exact absurd rfl hu
          · exact zero_mul _
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem

/-- Every partial assignment `ρ ∈ T` evaluated against a nonnegative cost matrix `w ≥ 0` is
dominated by a full permutation `σ : Equiv.Perm (Fin N)`. -/
theorem sum_assignment_le_perm {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) {w : Fin N → Fin N → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    ∃ σ : Equiv.Perm (Fin N),
      (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j * w i j) ≤
        ∑ i : Fin N, w i (σ i) := by
  classical
  let activeMac : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ ∃ u : Fin M, ∃ k : Fin K, ∃ j : Fin N, ρ u k i j = 1
  have hact_ex : ∀ i : activeMac, ∃ j : Fin N, ∃ u : Fin M, ∃ k : Fin K, ρ u k i.1 j = 1 := by
    rintro ⟨i, hi⟩
    obtain ⟨u, k, j, hij⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨j, u, k, hij⟩
  let f : activeMac → Fin N := fun i ↦ Classical.choose (hact_ex i)
  have hf_spec : ∀ i : activeMac, ∃ u : Fin M, ∃ k : Fin K, ρ u k i.1 (f i) = 1 :=
    fun i ↦ Classical.choose_spec (hact_ex i)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    obtain ⟨u₁, k₁, h₁⟩ := hf_spec i₁
    obtain ⟨u₂, k₂, h₂⟩ := hf_spec i₂
    rw [heq] at h₁
    have hne' : (u₁, k₁, i₁.1) ≠ (u₂, k₂, i₂.1) := by
      rintro h
      exact hne (Subtype.ext (congrArg (fun x : Fin M × Fin K × Fin N ↦ x.2.2) h))
    have hsum_flat : (∑ t : Fin M × Fin K × Fin N, ρ t.1 t.2.1 t.2.2 (f i₂)) =
        ∑ u' : Fin M, ∑ k' : Fin K, ∑ i' : Fin N, ρ u' k' i' (f i₂) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun (u' : Fin M) _ ↦ Fintype.sum_prod_type _
    have hle2 : ρ u₁ k₁ i₁.1 (f i₂) + ρ u₂ k₂ i₂.1 (f i₂) ≤
        ∑ u' : Fin M, ∑ k' : Fin K, ∑ i' : Fin N, ρ u' k' i' (f i₂) := by
      rw [← hsum_flat,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (u₁, k₁, i₁.1)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ (u₂, k₂, i₂.1)⟩),
        ← add_assoc]
      exact le_add_of_nonneg_right <|
        Finset.sum_nonneg fun t _ ↦ hρ.nonneg t.1 t.2.1 t.2.2 (f i₂)
    linarith [hρ.2.2 (f i₂)]
  let e : activeMac ≃ Set.range f := Equiv.ofInjective f hf_inj
  have hcard_compl :
      Fintype.card {i : Fin N // i ∉ activeMac} =
        Fintype.card {j : Fin N // j ∉ Set.range f} := by
    simp only [Fintype.card_subtype_compl]
    rw [Fintype.card_congr e]
  let eComp : {i : Fin N // i ∉ activeMac} ≃ {j : Fin N // j ∉ Set.range f} :=
    Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (fun i : Fin N ↦ i ∈ activeMac)).symm.trans
      ((e.sumCongr eComp).trans
        (Equiv.sumCompl (fun j : Fin N ↦ j ∈ Set.range f)))
  have hσ_act : ∀ (i : Fin N) (hi : i ∈ activeMac), σ i = f ⟨i, hi⟩ := by
    intro i hi
    have hinl : (Equiv.sumCompl (fun x : Fin N ↦ x ∈ activeMac)).symm i = Sum.inl ⟨i, hi⟩ := by
      have hfwd : Equiv.sumCompl (fun x : Fin N ↦ x ∈ activeMac) (Sum.inl ⟨i, hi⟩) = i := rfl
      conv_lhs => rw [← hfwd, Equiv.symm_apply_apply]
    simp only [σ, Equiv.trans_apply, hinl, Equiv.sumCongr_apply, Sum.map_inl]
    rfl
  refine ⟨σ, ?_⟩
  have hswap : (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j * w i j) =
      ∑ i : Fin N, ∑ j : Fin N, (∑ u : Fin M, ∑ k : Fin K, ρ u k i j) * w i j := by
    calc (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j * w i j)
        = ∑ u : Fin M, ∑ i : Fin N, ∑ k : Fin K, ∑ j : Fin N, ρ u k i j * w i j := by
            congr 1; ext u; exact Finset.sum_comm
      _ = ∑ i : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ j : Fin N, ρ u k i j * w i j :=
            Finset.sum_comm
      _ = ∑ i : Fin N, ∑ u : Fin M, ∑ j : Fin N, ∑ k : Fin K, ρ u k i j * w i j := by
            congr 1; ext i; congr 1; ext u; exact Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ u : Fin M, ∑ k : Fin K, ρ u k i j * w i j := by
            congr 1; ext i; exact Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, (∑ u : Fin M, ∑ k : Fin K, ρ u k i j) * w i j := by
            simp only [Finset.sum_mul]
  rw [hswap]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ activeMac
  · obtain ⟨u₀, k₀, hρ1⟩ := hf_spec ⟨i, hi⟩
    have hj_unique : ∀ u k j, ρ u k i j = 1 → u = u₀ ∧ k = k₀ ∧ j = σ i := by
      intro u k j hij
      by_contra hne
      have hne' : (u₀, k₀, f ⟨i, hi⟩) ≠ (u, k, j) := by
        rintro h
        have h1 : u = u₀ := (congrArg Prod.fst h).symm
        have h2 : k = k₀ := (congrArg (fun x : Fin M × Fin K × Fin N ↦ x.2.1) h).symm
        have h3 : j = f ⟨i, hi⟩ := (congrArg (fun x : Fin M × Fin K × Fin N ↦ x.2.2) h).symm
        exact hne ⟨h1, h2, h3.trans (hσ_act i hi).symm⟩
      have hsum_flat : (∑ t : Fin M × Fin K × Fin N, ρ t.1 t.2.1 i t.2.2) =
          ∑ u' : Fin M, ∑ k' : Fin K, ∑ j' : Fin N, ρ u' k' i j' := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun (u' : Fin M) _ ↦ Fintype.sum_prod_type _
      have hle2 : ρ u₀ k₀ i (f ⟨i, hi⟩) + ρ u k i j ≤
          ∑ u' : Fin M, ∑ k' : Fin K, ∑ j' : Fin N, ρ u' k' i j' := by
        rw [← hsum_flat,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (u₀, k₀, f ⟨i, hi⟩)),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ (u, k, j)⟩),
          ← add_assoc]
        exact le_add_of_nonneg_right <|
          Finset.sum_nonneg fun t _ ↦ hρ.nonneg t.1 t.2.1 i t.2.2
      linarith [hρ.2.1 i]
    have hrow_eq : (∑ j : Fin N, (∑ u : Fin M, ∑ k : Fin K, ρ u k i j) * w i j) = w i (σ i) := by
      rw [Finset.sum_eq_single (σ i)]
      · have hsum_uk : (∑ u : Fin M, ∑ k : Fin K, ρ u k i (σ i)) = 1 := by
          rw [Finset.sum_eq_single u₀]
          · rw [Finset.sum_eq_single k₀]
            · rw [hσ_act i hi, hρ1]
            · intro k _ hk
              rcases hρ.1 u₀ k i (σ i) with h0 | h1
              · exact h0
              · exact absurd (hj_unique u₀ k (σ i) h1).2.1 hk
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · intro u _ hu
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rcases hρ.1 u k i (σ i) with h0 | h1
            · exact h0
            · exact absurd (hj_unique u k (σ i) h1).1 hu
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hsum_uk, one_mul]
      · intro j _ hj
        have hsum0 : (∑ u : Fin M, ∑ k : Fin K, ρ u k i j) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun k _ ↦ by
            rcases hρ.1 u k i j with h0 | h1
            · exact h0
            · exact absurd (hj_unique u k j h1).2.2 hj
        rw [hsum0, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact hrow_eq.le
  · have hzero : ∀ u k j, ρ u k i j = 0 := by
      intro u k j
      rcases hρ.1 u k i j with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, k, j, h1⟩) hi
    simp only [hzero, Finset.sum_const_zero, zero_mul]
    exact hw i (σ i)

/-- Upper bound `L(p, ρ, λ) ≤ max_{σ} ∑_i \mathcal{X}_{i, σ(i)} + ∑_k λ_k P_k` for every
`ρ ∈ T` and `p ∈ P(ρ)` on a physical network with `λ ≻ 0`. -/
theorem lagrangian_le_best_perm {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    {p : Fin K → Fin M → Fin N → ℝ} {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) (hp : IsPowerAllocationFor ρ p)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) :
    ∃ σ : Equiv.Perm (Fin N),
      lagrangian net p ρ lam ≤
        (∑ i : Fin N, bestSubProfit net lam i (σ i)) +
          ∑ k : Fin K, lam k * net.relayPowerBudget k := by
  obtain ⟨σ, hσ⟩ := sum_assignment_le_perm hρ (bestSubProfit_nonneg net lam)
  refine ⟨σ, ?_⟩
  rw [lagrangian_eq_sum_pairLagrangian net hρ hp lam]
  have h1 : (∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
        ρ u k i j * pairLagrangian net u k i j (lam k) (p k u j)) ≤
      ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N,
        ρ u k i j * bestSubProfit net lam i j := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hρ.nonneg u k i j)
    exact (pairLagrangian_le_pairSubProfit hphys u k i j (hlam k) (hp.1 k u j)).trans
      (pairSubProfit_le_bestSubProfit net lam u k i j)
  linarith

/-- **2D Assignment Reduction Theorem (Eq. (14))**: for any physical network with `0 < M`,
`0 < K`, and `λ ≻ 0`, the dual function `g(λ)` equals
`-minAssignmentCost (fun i j ↦ -bestSubProfit net lam i j) + ∑ k, lam k * P_k`. -/
theorem dualFunction_eq_neg_minAssignmentCost {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (hM : 0 < M) (hK : 0 < K)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) :
    dualFunction net lam =
      -ProbabilityTheory.minAssignmentCost (fun i j : Fin N ↦ -bestSubProfit net lam i j) +
        ∑ k : Fin K, lam k * net.relayPowerBudget k := by
  let cost : Fin N → Fin N → ℝ := fun i j ↦ -bestSubProfit net lam i j
  have hsum_neg : ∀ σ : Equiv.Perm (Fin N),
      (∑ i : Fin N, bestSubProfit net lam i (σ i)) = -ProbabilityTheory.matchingCost cost σ := by
    intro σ
    simp [ProbabilityTheory.matchingCost_apply, cost, Finset.sum_neg_distrib]
  refine le_antisymm ?_ ?_
  · rw [dualFunction_def]
    refine csSup_le (dualObjectiveSet_nonempty net lam) ?_
    simp_rw [mem_dualObjectiveSet_iff]
    rintro _ ⟨p, ρ, hρ, hp, rfl⟩
    obtain ⟨σ, hσ⟩ := lagrangian_le_best_perm hphys hρ hp hlam
    have hmin : ProbabilityTheory.minAssignmentCost cost ≤ ProbabilityTheory.matchingCost cost σ :=
      ProbabilityTheory.minAssignmentCost_le_matchingCost cost σ
    rw [hsum_neg σ] at hσ
    linarith
  · obtain ⟨σ, hσ⟩ := ProbabilityTheory.exists_matchingCost_eq_minAssignmentCost cost
    have hlag := lagrangian_permAssignment hphys hM hK hlam σ
    have hle := lagrangian_le_dualFunction hphys
      (isSubcarrierAssignment_permAssignment (bestUserRelay net hM hK lam) σ)
      (isPowerAllocationFor_activeOptPairPower net lam
        (permAssignment (bestUserRelay net hM hK lam) σ))
      fun k ↦ (hlam k).le
    rw [hlag, hsum_neg σ, hσ] at hle
    exact hle

/-- **Dual attainment and Hungarian dual node potentials**: for any physical network with `0 < M`,
`0 < K`, and `λ ≻ 0`, there exist an optimal permutation `σ*`, induced assignment `ρ* ∈ T`,
compatible power allocation `p* ∈ P(ρ*)`, and dual vertex potentials `αPot, βPot : Fin N → ℝ`
achieving `g(λ) = L(p*, ρ*, λ)` and Hungarian LP optimality. -/
theorem exists_dualOpt_with_potentials {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (hM : 0 < M) (hK : 0 < K)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) :
    ∃ (σ : Equiv.Perm (Fin N)) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
      (p : Fin K → Fin M → Fin N → ℝ) (αPot βPot : Fin N → ℝ),
      ρ = permAssignment (bestUserRelay net hM hK lam) σ ∧
      p = activeOptPairPower net lam ρ ∧
      IsSubcarrierAssignment M K N ρ ∧
      IsPowerAllocationFor ρ p ∧
      BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True)
        (fun i j : Fin N ↦ -bestSubProfit net lam i j) σ ∧
      dualFunction net lam = lagrangian net p ρ lam ∧
      (∀ i j : Fin N, bestSubProfit net lam i j ≤ αPot i + βPot j) ∧
      (∀ i : Fin N, bestSubProfit net lam i (σ i) = αPot i + βPot (σ i)) ∧
      ∑ i : Fin N, αPot i + ∑ j : Fin N, βPot j = ∑ i : Fin N, bestSubProfit net lam i (σ i) := by
  let cost : Fin N → Fin N → ℝ := fun i j ↦ -bestSubProfit net lam i j
  have hex : ∃ m : Fin N ≃ Fin N, BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
    ⟨Equiv.refl (Fin N), fun _ ↦ trivial⟩
  obtain ⟨σ, π, ν, hmin, hdual, hslack, hsum⟩ :=
    BipartiteAssignment.exists_minWeight_matching_potentials cost hex
  let sel := bestUserRelay net hM hK lam
  let ρ := permAssignment sel σ
  let p := activeOptPairPower net lam ρ
  have hρ : IsSubcarrierAssignment M K N ρ := isSubcarrierAssignment_permAssignment sel σ
  have hp : IsPowerAllocationFor ρ p := isPowerAllocationFor_activeOptPairPower net lam ρ
  have hlag := lagrangian_permAssignment hphys hM hK hlam σ
  have hdual_eq : dualFunction net lam = lagrangian net p ρ lam := by
    have hcost_min : ProbabilityTheory.minAssignmentCost cost =
        ProbabilityTheory.matchingCost cost σ := by
      refine le_antisymm (ProbabilityTheory.minAssignmentCost_le_matchingCost cost σ) ?_
      rw [ProbabilityTheory.le_minAssignmentCost_iff]
      intro σ'
      exact hmin.2 σ' fun _ ↦ trivial
    rw [dualFunction_eq_neg_minAssignmentCost hphys hM hK hlam, hcost_min, hlag]
    simp [ProbabilityTheory.matchingCost_apply, cost, Finset.sum_neg_distrib]
  refine ⟨σ, ρ, p, (fun i ↦ -π i), (fun j ↦ -ν j), rfl, rfl, hρ, hp, hmin, hdual_eq,
    ?_, ?_, ?_⟩
  · intro i j
    have hij := hdual i j trivial
    dsimp only [cost] at hij
    linarith
  · intro i
    have hi := hslack i
    dsimp only [cost] at hi
    linarith
  · simp only [Finset.sum_neg_distrib]
    rw [BipartiteAssignment.matchingWeight_def] at hsum
    dsimp only [cost] at hsum
    simp only [Finset.sum_neg_distrib] at hsum
    linarith

end AssignmentReduction

/-! ### 3. Dual Convexity, Subgradients, and Projected Subgradient Descent -/

section DualSubgradient

variable {M K N : ℕ}

/-- **Convexity of the Lagrangian dual function** (Section III-B): `g(λ)` is convex on the
nonnegative orthant `{λ : Fin K → ℝ | ∀ k, 0 ≤ λ k}`. -/
theorem convexOn_dualFunction {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net) :
    ConvexOn ℝ {lam : Fin K → ℝ | ∀ k, 0 ≤ lam k} (dualFunction net) := by
  have hconv : Convex ℝ {lam : Fin K → ℝ | ∀ k, 0 ≤ lam k} := by
    intro lam₁ h₁ lam₂ h₂ a b ha hb _ k
    exact add_nonneg (mul_nonneg ha (h₁ k)) (mul_nonneg hb (h₂ k))
  refine ⟨hconv, fun lam₁ h₁ lam₂ h₂ a b ha hb hab ↦ ?_⟩
  have hcomb : ∀ k, 0 ≤ (a • lam₁ + b • lam₂) k := hconv h₁ h₂ ha hb hab
  rw [dualFunction_def]
  refine csSup_le (dualObjectiveSet_nonempty net _) ?_
  simp_rw [mem_dualObjectiveSet_iff]
  rintro _ ⟨p, ρ, hρ, hp, rfl⟩
  have h1 : lagrangian net p ρ lam₁ ≤ dualFunction net lam₁ :=
    lagrangian_le_dualFunction hphys hρ hp h₁
  have h2 : lagrangian net p ρ lam₂ ≤ dualFunction net lam₂ :=
    lagrangian_le_dualFunction hphys hρ hp h₂
  have hlin : lagrangian net p ρ (a • lam₁ + b • lam₂) =
      a * lagrangian net p ρ lam₁ + b * lagrangian net p ρ lam₂ := by
    simp only [lagrangian_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc weightedSumRate net p ρ + ∑ k : Fin K,
            (a * lam₁ k + b * lam₂ k) *
              (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)
        = (a * weightedSumRate net p ρ + b * weightedSumRate net p ρ) +
            ((∑ k : Fin K, a * (lam₁ k *
                (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j))) +
             (∑ k : Fin K, b * (lam₂ k *
                (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)))) := by
          rw [← Finset.sum_add_distrib]
          congr 1
          · rw [← add_mul, hab, one_mul]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = a * (weightedSumRate net p ρ + ∑ k : Fin K,
            lam₁ k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)) +
          b * (weightedSumRate net p ρ + ∑ k : Fin K,
            lam₂ k * (net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j)) := by
          simp only [mul_add, Finset.mul_sum]
          ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Exact dual subgradient `d_k = P_k - ∑_{u, j} p*_{k,u,j}` at `(p*, ρ*)` achieving `g(λ)`
(Eq. (16) with active masked powers). -/
def dualSubgradient (net : TwoWayRelayNetwork M K N) (p : Fin K → Fin M → Fin N → ℝ)
    (k : Fin K) : ℝ :=
  net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j

lemma dualSubgradient_def (net : TwoWayRelayNetwork M K N) (p : Fin K → Fin M → Fin N → ℝ)
    (k : Fin K) :
    dualSubgradient net p k = net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j :=
  by rfl

@[simp, grind =]
lemma dualSubgradient_apply (net : TwoWayRelayNetwork M K N) (p : Fin K → Fin M → Fin N → ℝ)
    (k : Fin K) :
    dualSubgradient net p k = net.relayPowerBudget k - ∑ u : Fin M, ∑ j : Fin N, p k u j :=
  by rfl

/-- Exact affine expansion of `lagrangian net p ρ lam'` around `lam`. -/
lemma lagrangian_eq_add_sum_dualSubgradient (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (lam lam' : Fin K → ℝ) :
    lagrangian net p ρ lam' =
      lagrangian net p ρ lam + ∑ k : Fin K, (lam' k - lam k) * dualSubgradient net p k := by
  simp only [lagrangian_apply net, dualSubgradient_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Dual subgradient theorem (Eq. (16) with active masked powers)**: whenever `(p*, ρ*)` attains
`g(λ)`, `dualSubgradient net p*` satisfies `g(λ) + ∑_k (λ'_k - λ_k) d_k ≤ g(λ')` for all
`λ' ≥ 0`. -/
theorem isSubgradient_dualFunction {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    {p : Fin K → Fin M → Fin N → ℝ} {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hρ : IsSubcarrierAssignment M K N ρ) (hp : IsPowerAllocationFor ρ p)
    {lam : Fin K → ℝ} (hlag : dualFunction net lam = lagrangian net p ρ lam)
    {lam' : Fin K → ℝ} (hlam' : ∀ k, 0 ≤ lam' k) :
    dualFunction net lam + ∑ k : Fin K, (lam' k - lam k) * dualSubgradient net p k ≤
      dualFunction net lam' := by
  rw [hlag, ← lagrangian_eq_add_sum_dualSubgradient]
  exact lagrangian_le_dualFunction hphys hρ hp hlam'

/-- Nonnegative dual orthant in `EuclideanSpace ℝ (Fin K)`. -/
def nonnegDualOrthant (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {z | ∀ k : Fin K, 0 ≤ z k}

lemma nonnegDualOrthant_nonempty (K : ℕ) : (nonnegDualOrthant K).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

lemma isClosed_nonnegDualOrthant (K : ℕ) : IsClosed (nonnegDualOrthant K) := by
  have heq : nonnegDualOrthant K = ⋂ k : Fin K, (fun z : EuclideanSpace ℝ (Fin K) ↦ z k) ⁻¹'
      Set.Ici 0 := by
    ext z
    simp [nonnegDualOrthant]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

lemma convex_nonnegDualOrthant (K : ℕ) : Convex ℝ (nonnegDualOrthant K) := by
  intro x hx y hy a b ha hb _ k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

/-- Bridge to `Optimization.subdiffOn`, `Optimization.IsSupergradient`, and
`TauCeti.subdifferential`: on `nonnegDualOrthant K`, `dualSubgradient net p` belongs to the
constrained Hilbert subdifferential of `dualFunction` at any dual maximizer `(p, ρ)`. -/
theorem dualSubgradient_mem_subdiffOn {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {p : Fin K → Fin M → Fin N → ℝ}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (hp : IsPowerAllocationFor ρ p) {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hlag : dualFunction net lam = lagrangian net p ρ lam) :
    let toLp : (Fin K → ℝ) ≃ EuclideanSpace ℝ (Fin K) := (WithLp.equiv 2 (Fin K → ℝ)).symm
    let gLp : EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦ dualFunction net (WithLp.equiv 2 _ z)
    toLp (dualSubgradient net p) ∈ Optimization.subdiffOn (nonnegDualOrthant K) gLp (toLp lam) := by
  intro toLp gLp
  have hmem : toLp lam ∈ nonnegDualOrthant K := hlam
  rw [Optimization.mem_subdiffOn_iff hmem]
  intro y hy
  have hsub := isSubgradient_dualFunction hphys hρ hp hlag hy
  have hinner : inner ℝ (toLp (dualSubgradient net p)) (y - toLp lam) =
      ∑ k : Fin K, (y k - lam k) * dualSubgradient net p k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.sub_apply, toLp, WithLp.equiv_symm_apply_ofLp, RCLike.inner_apply, conj_trivial]
  change gLp (toLp lam) + inner ℝ (toLp (dualSubgradient net p)) (y - toLp lam) ≤ gLp y
  rw [hinner]
  exact hsub

/-- Projected subgradient descent update `λ_k^{(l+1)} = max 0 (λ_k^{(l)} - ω^{(l)} d_k^{(l)})`
for minimizing the convex dual function `g(λ)` over `λ ≥ 0`. -/
def dualSubgradDescentStep (lam d : Fin K → ℝ) (ω : ℝ) : Fin K → ℝ :=
  fun k ↦ max 0 (lam k - ω * d k)

lemma dualSubgradDescentStep_nonneg (lam d : Fin K → ℝ) (ω : ℝ) (k : Fin K) :
    0 ≤ dualSubgradDescentStep lam d ω k :=
  le_max_left _ _

/-- Equivalence between `dualSubgradDescentStep` and `Optimization.projSubgradStep` on
`EuclideanSpace ℝ (Fin K)`. -/
theorem dualSubgradDescentStep_eq_projSubgradStep (lam d : Fin K → ℝ) (ω : ℝ) :
    let toLp : (Fin K → ℝ) ≃ EuclideanSpace ℝ (Fin K) := (WithLp.equiv 2 (Fin K → ℝ)).symm
    toLp (dualSubgradDescentStep lam d ω) =
      Optimization.projSubgradStep (nonnegDualOrthant K) ω (toLp d) (toLp lam) := by
  intro toLp
  rw [Optimization.projSubgradStep_def]
  refine Optimization.eq_metricProj_iff (nonnegDualOrthant_nonempty K)
    (isClosed_nonnegDualOrthant K) (convex_nonnegDualOrthant K) |>.mpr
    ⟨dualSubgradDescentStep_nonneg lam d ω, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toLp, WithLp.equiv_symm_apply_ofLp,
    RCLike.inner_apply, conj_trivial, dualSubgradDescentStep]
  rcases le_total (lam k - ω * d k) 0 with hle | hge
  · rw [max_eq_left hle]
    nlinarith [hy k]
  · rw [max_eq_right hge]
    ring_nf
    exact le_rfl

/-- **One-step Lyapunov / Fejér inequality for projected dual subgradient descent**: for every
reference dual vector `λ* ≥ 0` and step size `ω ≥ 0`,
`∑_k (λ_k^{\text{next}} - λ*_k)^2 ≤ ∑_k (λ_k - λ*_k)^2 - 2ω (g(λ) - g(λ*)) + ω^2 ∑_k d_k^2`. -/
theorem dualSubgradDescentStep_fejer {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {p : Fin K → Fin M → Fin N → ℝ}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hρ : IsSubcarrierAssignment M K N ρ)
    (hp : IsPowerAllocationFor ρ p) {lam lamStar : Fin K → ℝ}
    (hlag : dualFunction net lam = lagrangian net p ρ lam)
    (hlamStar : ∀ k, 0 ≤ lamStar k) {ω : ℝ} (hω : 0 ≤ ω) :
    ∑ k : Fin K, (dualSubgradDescentStep lam (dualSubgradient net p) ω k - lamStar k) ^ 2 ≤
      ∑ k : Fin K, (lam k - lamStar k) ^ 2 -
        2 * ω * (dualFunction net lam - dualFunction net lamStar) +
        ω ^ 2 * ∑ k : Fin K, (dualSubgradient net p k) ^ 2 := by
  have hproj : ∀ k : Fin K,
      (dualSubgradDescentStep lam (dualSubgradient net p) ω k - lamStar k) ^ 2 ≤
        ((lam k - ω * dualSubgradient net p k) - lamStar k) ^ 2 := by
    intro k
    dsimp only [dualSubgradDescentStep]
    rcases le_total (lam k - ω * dualSubgradient net p k) 0 with hle | hge
    · rw [max_eq_left hle]
      nlinarith [hlamStar k]
    · rw [max_eq_right hge]
  have hsub := isSubgradient_dualFunction hphys hρ hp hlag hlamStar
  have hexp : (∑ k : Fin K, ((lam k - ω * dualSubgradient net p k) - lamStar k) ^ 2) =
      ∑ k : Fin K, (lam k - lamStar k) ^ 2 +
        2 * ω * ∑ k : Fin K, (lamStar k - lam k) * dualSubgradient net p k +
        ω ^ 2 * ∑ k : Fin K, (dualSubgradient net p k) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hproj k
  have h2ω : 2 * ω * ∑ k : Fin K, (lamStar k - lam k) * dualSubgradient net p k ≤
      -2 * ω * (dualFunction net lam - dualFunction net lamStar) := by
    have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * ω)
    linarith
  linarith

end DualSubgradient

/-! ### 4. Compiling Formalization Note Counterexample (Section III-B, Eq. (16) and Line 420) -/

section ErrataSubgradient

/-- Unmasked Eq. (16) expression from the source paper, summing single-pair optimal powers from
Eq. (10) over all `(u, j)` without the active subcarrier assignment indicators. -/
noncomputable def paperDualSubgradient {M K N : ℕ} (net : TwoWayRelayNetwork M K N)
    (iAssign : Fin K → Fin M → Fin N → Fin N) (lam : Fin K → ℝ) (k : Fin K) : ℝ :=
  net.relayPowerBudget k -
    ∑ u : Fin M, ∑ j : Fin N, optPairPower net u k (iAssign k u j) j (lam k)

/-- Uncorrected dual update `λ^{(l+1)} = λ^{(l)} + ω^{(l)} Δλ^{(l)}` from Section III-B (line 420),
using ascent (`+`) without nonnegativity projection. -/
def paperDualUpdate {K : ℕ} (lam d : Fin K → ℝ) (ω : ℝ) : Fin K → ℝ :=
  fun k ↦ lam k + ω * d k

/-- Concrete 12-user, 1-relay, 1-subcarrier physical reciprocal network witnessing the unmasked
Eq. (16) ambiguity and the sign/projection discrepancy at line 420 in Section III-B. -/
noncomputable def subgradientCounterexampleNet : TwoWayRelayNetwork 12 1 1 where
  hMac := fun _ _ ↦ 1
  fMac := fun _ _ _ ↦ 1
  hBc := fun _ _ ↦ 1
  fBc := fun _ _ _ ↦ 1
  pBs := fun _ _ ↦ 1
  pMs := fun _ _ _ ↦ 1
  relayPowerBudget := fun _ ↦ 1 / 2
  userWeight := fun _ ↦ 1

lemma isPhysicalNetwork_subgradientCounterexampleNet :
    IsPhysicalNetwork subgradientCounterexampleNet := by
  refine ⟨fun _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_le_one, fun _ ↦ ?_, fun _ ↦ zero_le_one⟩
  simp only [subgradientCounterexampleNet]
  norm_num

lemma isReciprocalNetwork_subgradientCounterexampleNet :
    IsReciprocalNetwork subgradientCounterexampleNet :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **Formalization Note 3 (`arXiv:1201.0081v1`, Section III-B, Eq. (16) and line 420)**:
on `subgradientCounterexampleNet` (`M = 12, K = 1, N = 1, P_0 = 1/2`) at
`λ_0 = 3 / (20 ln 2) > 0` and global dual minimizer `λ*_0 = 3 / (14 ln 2) > 0`:
1. The true dual subgradient `d_0 = P_0 - 1 = -1/2 < 0` satisfies the subgradient inequality
   `g(λ) + (λ'_0 - λ_0) d_0 ≤ g(λ')` for every `λ' ≥ 0`.
2. Evaluating Eq. (16) with unmasked Eq. (10) powers (omitting `ρ*_{u,k,i,j}`) yields
   `paperDualSubgradient = 1/2 - 12 = -23/2`, which strictly violates the subgradient inequality at
   `λ' = 0`: `g(λ) + (0 - λ_0) d_paper > 1 ≥ g(0)`.
3. Applying the paper's ascent update `λ + ω d` (line 420) with `ω = 1` steps outside `λ ≥ 0`
   (`paperDualUpdate λ d 1 0 < 0`), and with step size `ω = 1/10` moves strictly further from
   `λ*` while `dualSubgradDescentStep λ d (1/10) 0 > 0` moves strictly closer to `λ*`. -/
theorem errata_paperSubgradient_counterexample :
    let net := subgradientCounterexampleNet
    let lam : Fin 1 → ℝ := fun _ ↦ 3 / (20 * Real.log 2)
    let lamStar : Fin 1 → ℝ := fun _ ↦ 3 / (14 * Real.log 2)
    let iAssign : Fin 1 → Fin 12 → Fin 1 → Fin 1 := fun _ _ _ ↦ 0
    IsPhysicalNetwork net ∧ IsReciprocalNetwork net ∧ (∀ k, 0 < lam k) ∧
      IsMinOn (dualFunction net) {z : Fin 1 → ℝ | ∀ k, 0 ≤ z k} lamStar ∧
      (∃ (p : Fin 1 → Fin 12 → Fin 1 → ℝ) (ρ : Fin 12 → Fin 1 → Fin 1 → Fin 1 → ℝ),
        IsSubcarrierAssignment 12 1 1 ρ ∧ IsPowerAllocationFor ρ p ∧
        dualFunction net lam = lagrangian net p ρ lam ∧
        dualSubgradient net p 0 = -(1 / 2 : ℝ) ∧
        (∀ lam' : Fin 1 → ℝ, (∀ k, 0 ≤ lam' k) →
          dualFunction net lam +
            ∑ k : Fin 1, (lam' k - lam k) * dualSubgradient net p k ≤ dualFunction net lam') ∧
        paperDualSubgradient net iAssign lam 0 = -(23 / 2 : ℝ) ∧
        dualFunction net (fun _ ↦ 0) <
          dualFunction net lam + (0 - lam 0) * paperDualSubgradient net iAssign lam 0 ∧
        paperDualUpdate lam (dualSubgradient net p) 1 0 < 0 ∧
        0 < dualSubgradDescentStep lam (dualSubgradient net p) (1 / 10) 0 ∧
        |dualSubgradDescentStep lam (dualSubgradient net p) (1 / 10) 0 - lamStar 0| <
          |lam 0 - lamStar 0| ∧
        |lam 0 - lamStar 0| <
          |paperDualUpdate lam (dualSubgradient net p) (1 / 10) 0 - lamStar 0|) := by
  intro net lam lamStar iAssign
  have hphys := isPhysicalNetwork_subgradientCounterexampleNet
  have hrec := isReciprocalNetwork_subgradientCounterexampleNet
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa using Real.log_lt_log two_pos h2e
  have hlam : ∀ k : Fin 1, 0 < lam k := fun _ ↦ by positivity
  have hm : ∀ (u : Fin 12), macNoisePlusSignal net u 0 0 = 3 := by
    intro u
    simp [net, subgradientCounterexampleNet, macNoisePlusSignal_apply]
    norm_num
  have hrate_le_one : ∀ (u : Fin 12) (q : ℝ), 0 ≤ q → pairSumRate net u 0 0 0 q ≤ 1 := by
    intro u q hq
    rw [pairSumRate_apply, hm u]
    simp only [net, subgradientCounterexampleNet, Complex.normSq_one, one_mul, mul_one]
    have hlog_le : Real.logb 2 (1 + q / (q + 3)) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
      norm_num
      have hdiv : q / (q + 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    linarith
  let pMin : Fin 1 → Fin 12 → Fin 1 → ℝ := fun _ u _ ↦ if u = 0 then (1 / 2 : ℝ) else 0
  let ρMin : Fin 12 → Fin 1 → Fin 1 → Fin 1 → ℝ :=
    fun u _ _ _ ↦ if u = 0 then (1 : ℝ) else 0
  have hρMin : IsSubcarrierAssignment 12 1 1 ρMin := by
    refine ⟨fun u k i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [ρMin]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · have hsum : (∑ u : Fin 12, ∑ k : Fin 1, ∑ j : Fin 1, ρMin u k i j) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [ρMin]
        · intro u _ hu
          simp [ρMin, hu]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      exact hsum.le
    · have hsum : (∑ u : Fin 12, ∑ k : Fin 1, ∑ i : Fin 1, ρMin u k i j) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [ρMin]
        · intro u _ hu
          simp [ρMin, hu]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      exact hsum.le
  have hpMin : IsPowerAllocationFor ρMin pMin := by
    refine ⟨fun k u j ↦ ?_, fun k u j hzero ↦ ?_⟩
    · simp only [pMin]
      split_ifs <;> positivity
    · have h0 := hzero 0
      simp only [ρMin] at h0
      simp only [pMin]
      split_ifs with hu
      · subst hu
        simp at h0
      · rfl
  have hminStar : IsMinOn (dualFunction net) {z : Fin 1 → ℝ | ∀ k, 0 ≤ z k} lamStar := by
    intro lam' hlam'
    have hderiv0 : ∀ u : Fin 12,
        pairLagrangianDeriv net u 0 0 0 (lamStar 0) (1 / 2) = 0 := by
      intro u
      simp only [pairLagrangianDeriv_apply, pairSumRateDeriv_apply]
      rw [hm u]
      simp only [net, subgradientCounterexampleNet, Complex.normSq_one, lamStar]
      field_simp [hlog2_pos.ne']
      ring
    have hmaxStar : ∀ u : Fin 12,
        IsMaxOn (pairLagrangian net u 0 0 0 (lamStar 0)) (Set.Ici 0) (1 / 2) := by
      intro u
      exact (isMaxOn_pairLagrangian_iff_kkt hphys u 0 0 0 (lamStar 0)
        (by norm_num)).mpr ⟨(hderiv0 u).le, by rw [hderiv0 u, mul_zero]⟩
    have hws_eq : weightedSumRate net pMin ρMin =
        dualFunction net lamStar := by
      have hlagStar : lagrangian net pMin ρMin lamStar = weightedSumRate net pMin ρMin := by
        rw [lagrangian_apply]
        have hsum0 : (∑ k : Fin 1,
            lamStar k * (net.relayPowerBudget k - ∑ u : Fin 12, ∑ j : Fin 1, pMin k u j)) = 0 := by
          simp [net, subgradientCounterexampleNet, pMin]
        rw [hsum0, add_zero]
      rw [← hlagStar]
      refine le_antisymm
        (lagrangian_le_dualFunction hphys hρMin hpMin fun _ ↦ by dsimp [lamStar]; positivity) ?_
      rw [dualFunction_def]
      refine csSup_le (dualObjectiveSet_nonempty net lamStar) ?_
      simp_rw [mem_dualObjectiveSet_iff]
      rintro _ ⟨p', ρ', hρ', hp', rfl⟩
      rw [lagrangian_eq_sum_pairLagrangian net hρ' hp' lamStar, hlagStar]
      have hle_sum : (∑ u : Fin 12, ∑ k : Fin 1, ∑ i : Fin 1, ∑ j : Fin 1,
            ρ' u k i j * pairLagrangian net u k i j (lamStar k) (p' k u j)) ≤
          ∑ u : Fin 12, ∑ k : Fin 1, ∑ i : Fin 1, ∑ j : Fin 1,
            ρ' u k i j * pairLagrangian net u 0 0 0 (lamStar 0) (1 / 2) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hk0 : k = 0 := Subsingleton.elim _ _
        have hi0 : i = 0 := Subsingleton.elim _ _
        have hj0 : j = 0 := Subsingleton.elim _ _
        subst hk0 hi0 hj0
        exact mul_le_mul_of_nonneg_left (hmaxStar u (hp'.1 0 u 0)) (hρ'.nonneg u 0 0 0)
      have hconst : (∑ u : Fin 12, ∑ k : Fin 1, ∑ i : Fin 1, ∑ j : Fin 1,
            ρ' u k i j * pairLagrangian net u 0 0 0 (lamStar 0) (1 / 2)) ≤
          pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) := by
        have hpl_eq : ∀ u : Fin 12,
            pairLagrangian net u 0 0 0 (lamStar 0) (1 / 2) =
              pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) := by
          intro u
          have hm0 : macNoisePlusSignal net 0 0 0 = 3 := hm 0
          simp only [pairLagrangian_apply, pairSumRate_apply, hm u, hm0]
          rfl
        have hpl_nonneg : 0 ≤ pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) := by
          have h0 : pairLagrangian net 0 0 0 0 (lamStar 0) 0 ≤
              pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) :=
            hmaxStar 0 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
          rw [pairLagrangian_zero] at h0
          exact h0
        calc (∑ u : Fin 12, ∑ k : Fin 1, ∑ i : Fin 1, ∑ j : Fin 1,
                ρ' u k i j * pairLagrangian net u 0 0 0 (lamStar 0) (1 / 2))
            = (∑ u : Fin 12, ∑ k : Fin 1, ∑ j : Fin 1, ρ' u k 0 j) *
                pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) := by
              simp only [hpl_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
                Finset.sum_mul]
          _ ≤ 1 * pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) :=
              mul_le_mul_of_nonneg_right (hρ'.2.1 0) hpl_nonneg
          _ = pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) := one_mul _
      have hws_eq' : pairLagrangian net 0 0 0 0 (lamStar 0) (1 / 2) +
          ∑ k : Fin 1, lamStar k * net.relayPowerBudget k = weightedSumRate net pMin ρMin := by
        rw [← hlagStar, lagrangian_eq_sum_pairLagrangian net hρMin hpMin lamStar]
        congr 1
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        symm
        rw [Finset.sum_eq_single 0]
        · simp only [ρMin, pMin, ↓reduceIte, one_mul]
        · intro u _ hu
          simp [ρMin, hu]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      linarith
    rw [← hws_eq]
    calc weightedSumRate net pMin ρMin
        = lagrangian net pMin ρMin lam' := by
          rw [lagrangian_apply]
          have hsum0 : (∑ k : Fin 1,
              lam' k * (net.relayPowerBudget k - ∑ u : Fin 12, ∑ j : Fin 1, pMin k u j)) = 0 := by
            simp [net, subgradientCounterexampleNet, pMin]
          rw [hsum0, add_zero]
      _ ≤ dualFunction net lam' := lagrangian_le_dualFunction hphys hρMin hpMin hlam'
  have hq : ∀ (u : Fin 12), quarticPoly net u 0 0 0 (lam 0) 1 = 0 := by
    intro u
    rw [← pairLagrangianDeriv_eq_zero_iff_quarticPoly_eq_zero hphys u 0 0 0 (lam 0) zero_le_one]
    simp only [pairLagrangianDeriv_apply, pairSumRateDeriv_apply]
    rw [hm u]
    simp only [subgradientCounterexampleNet, Complex.normSq_one, lam]
    field_simp [hlog2_pos.ne']
    ring
  have hopt1 : ∀ (u : Fin 12), optPairPower net u 0 0 0 (lam 0) = 1 := by
    intro u
    symm
    refine eq_optPairPower_of_isMaxOn hphys u 0 0 0 (hlam 0) zero_le_one ?_
    exact (isMaxOn_pairLagrangian_iff_quartic hphys u 0 0 0 (lam 0) zero_le_one).mpr
      (Or.inr ⟨zero_lt_one, hq u⟩)
  obtain ⟨σ, ρ, p, _, _, hρ_eq, hp_eq, hρ, hp, _, hlag, _⟩ :=
    exists_dualOpt_with_potentials hphys (by decide) (by decide) hlam
  let sel := bestUserRelay net (by decide) (by decide) lam
  have hσ0 : σ 0 = 0 := Subsingleton.elim _ _
  have hsel0 : (sel 0 0).2 = 0 := Subsingleton.elim _ _
  have hp_val : ∀ u : Fin 12, p 0 u 0 = if u = (sel 0 0).1 then 1 else 0 := by
    intro u
    rw [hp_eq, hρ_eq, activeOptPairPower_permAssignment]
    have hsym0 : σ.symm 0 = 0 := Subsingleton.elim _ _
    rw [hsym0]
    change (if u = (sel 0 0).1 ∧ (0 : Fin 1) = (sel 0 0).2 then
      optPairPower net u 0 0 0 (lam 0) else 0) = if u = (sel 0 0).1 then 1 else 0
    rw [hsel0]
    by_cases hu : u = (sel 0 0).1
    · simp [hu, hopt1]
    · simp [hu]
  have hsubg_eq : dualSubgradient net p 0 = -(1 / 2 : ℝ) := by
    rw [dualSubgradient_apply]
    have hsum_p : (∑ u : Fin 12, ∑ j : Fin 1, p 0 u j) = 1 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [Finset.sum_eq_single (sel 0 0).1]
      · simp [hp_val]
      · intro u _ hu
        simp [hp_val, hu]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum_p]
    simp only [net, subgradientCounterexampleNet]
    norm_num
  have hpaper_subg : paperDualSubgradient net iAssign lam 0 = -(23 / 2 : ℝ) := by
    simp only [paperDualSubgradient, iAssign, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hsum12 : (∑ u : Fin 12, optPairPower net u 0 0 0 (lam 0)) = 12 := by
      simp [hopt1]
    change net.relayPowerBudget 0 - ∑ u : Fin 12, optPairPower net u 0 0 0 (lam 0) = -(23 / 2 : ℝ)
    rw [hsum12]
    simp only [net, subgradientCounterexampleNet]
    norm_num
  have hg0_le : dualFunction net (fun _ ↦ 0) ≤ 1 := by
    rw [dualFunction_def]
    refine csSup_le (dualObjectiveSet_nonempty net _) ?_
    simp_rw [mem_dualObjectiveSet_iff]
    rintro _ ⟨p', ρ', hρ', hp', rfl⟩
    rw [lagrangian_apply, weightedSumRate_apply]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    calc (∑ u : Fin 12, net.userWeight u *
            ∑ k : Fin 1, ∑ i : Fin 1, ∑ j : Fin 1, ρ' u k i j * pairSumRate net u k i j (p' k u j))
        ≤ ∑ u : Fin 12, ∑ k : Fin 1, ∑ i : Fin 1, ∑ j : Fin 1, ρ' u k i j * 1 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          simp only [net, subgradientCounterexampleNet, one_mul]
          refine Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hk0 : k = 0 := Subsingleton.elim _ _
          have hi0 : i = 0 := Subsingleton.elim _ _
          have hj0 : j = 0 := Subsingleton.elim _ _
          subst hk0 hi0 hj0
          exact mul_le_mul_of_nonneg_left (hrate_le_one u (p' 0 u 0) (hp'.1 0 u 0))
            (hρ'.nonneg u 0 0 0)
      _ = ∑ u : Fin 12, ∑ k : Fin 1, ∑ j : Fin 1, ρ' u k 0 j := by simp
      _ ≤ 1 := hρ'.2.1 0
  have hviol : dualFunction net (fun _ ↦ 0) <
      dualFunction net lam + (0 - lam 0) * paperDualSubgradient net iAssign lam 0 := by
    have hglam : dualFunction net lam =
        bestSubProfit net lam 0 0 + lam 0 * (1 / 2 : ℝ) := by
      have hlag_perm := lagrangian_permAssignment hphys (by decide) (by decide) hlam σ
      change lagrangian net (activeOptPairPower net lam (permAssignment sel σ))
        (permAssignment sel σ) lam = _ at hlag_perm
      rw [← hρ_eq, ← hp_eq, ← hlag] at hlag_perm
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hlag_perm
      rw [hlag_perm, hσ0]
      simp [net, subgradientCounterexampleNet]
    have hbest_nn : 0 ≤ bestSubProfit net lam 0 0 := bestSubProfit_nonneg net lam 0 0
    have h95 : (1 : ℝ) < 12 * lam 0 := by
      have h12 : 12 * lam 0 = 9 / (5 * Real.log 2) := by
        simp only [lam]
        field_simp [hlog2_pos.ne']
        ring
      rw [h12, one_lt_div (by positivity)]
      linarith
    rw [hglam, hpaper_subg]
    linarith
  have hlog2_gt : (3 / 5 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hpaper_neg : paperDualUpdate lam (dualSubgradient net p) 1 0 < 0 := by
    simp only [paperDualUpdate, hsubg_eq]
    have hlam_lt : lam 0 < (1 / 4 : ℝ) := by
      simp only [lam]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hdesc_pos : 0 < dualSubgradDescentStep lam (dualSubgradient net p) (1 / 10) 0 := by
    simp only [dualSubgradDescentStep, hsubg_eq]
    have hpos : 0 < lam 0 - (1 / 10 : ℝ) * -(1 / 2 : ℝ) := by
      have h0 := hlam 0
      linarith
    exact lt_max_of_lt_right hpos
  have hdist :
      |dualSubgradDescentStep lam (dualSubgradient net p) (1 / 10) 0 - lamStar 0| <
        |lam 0 - lamStar 0| ∧
      |lam 0 - lamStar 0| <
        |paperDualUpdate lam (dualSubgradient net p) (1 / 10) 0 - lamStar 0| := by
    have hdiff_gt : (1 / 20 : ℝ) < lamStar 0 - lam 0 := by
      have hdiff_eq : lamStar 0 - lam 0 = 9 / (140 * Real.log 2) := by
        simp only [lamStar, lam]
        field_simp [hlog2_pos.ne']
        ring
      rw [hdiff_eq, lt_div_iff₀ (by positivity)]
      linarith
    have hdesc_eq :
        dualSubgradDescentStep lam (dualSubgradient net p) (1 / 10) 0 = lam 0 + 1 / 20 := by
      simp only [dualSubgradDescentStep, hsubg_eq]
      have hpos : 0 ≤ lam 0 - (1 / 10 : ℝ) * -(1 / 2 : ℝ) := by
        have h0 := hlam 0
        linarith
      rw [max_eq_right hpos]
      ring
    have hpap_eq :
        paperDualUpdate lam (dualSubgradient net p) (1 / 10) 0 = lam 0 - 1 / 20 := by
      simp only [paperDualUpdate, hsubg_eq]
      ring
    rw [hdesc_eq, hpap_eq]
    have h1 : lam 0 - lamStar 0 < 0 := by linarith
    have h2 : lam 0 + 1 / 20 - lamStar 0 < 0 := by linarith
    have h3 : lam 0 - 1 / 20 - lamStar 0 < 0 := by linarith
    rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h3]
    constructor <;> linarith
  exact ⟨hphys, hrec, hlam, hminStar, p, ρ, hρ, hp, hlag, hsubg_eq,
    fun lam' hlam' ↦ isSubgradient_dualFunction hphys hρ hp hlag hlam',
    hpaper_subg, hviol, hpaper_neg, hdesc_pos, hdist.1, hdist.2⟩

end ErrataSubgradient

end Papers.arxiv_1201_0081

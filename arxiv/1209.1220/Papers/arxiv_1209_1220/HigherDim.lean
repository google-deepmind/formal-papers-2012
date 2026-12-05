module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Averaging operators over
   nondegenerate quadratic surfaces in finite fields", arXiv:1209.1220v2,
   https://arxiv.org/abs/1209.1220v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_1220.KeyLemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# Endpoint Averaging Estimate in Even Dimensions `d ≥ 6`

This module develops the dyadic level-set reduction for nonnegative functions on `Fin d → F` and
proves the sharp endpoint averaging inequality in even dimension
`d ≥ 6`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1209_1220.dyadicSlice`,
  `Papers.arxiv_1209_1220.exists_finite_dyadicSlice_dom`: finite dyadic level-set domination
  `f ≤ 2 * ∑ k < N, 2 ^ (-k) • 1_{E_k}` with disjoint slices `E_k` on finite spaces `Fin d → F`.
* `Papers.arxiv_1209_1220.lpNorm_averagingOp_endpoint_dim_ge_six_le`: the endpoint averaging
  estimate `‖A_S f‖_{L^{d-1}(dx)} ≤ C_d ‖f‖_{L^{d(d-1)/(d^2-2d+2)}(dx)}` for even `d ≥ 6`
  (Theorem 3.1 `\label{res1}`).

## Source correspondence

* Section 3 (lines 298–375, Theorem 3.1 `\label{res1}`, equations `\label{simp}`): all
  declarations in
  this module.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1209_1220

/-! ### 1. Dyadic Level-Set Decomposition on `Fin d → F` -/

/-- The `k`-th dyadic level set `{x | 2 ^ (-(k + 1) : ℤ) < f x ∧ f x ≤ 2 ^ (-k : ℤ)}` of a
real-valued function `f : (Fin d → F) → ℝ`. -/
def dyadicSlice {F : Type*} {d : ℕ} (f : (Fin d → F) → ℝ) (k : ℕ) : Set (Fin d → F) :=
  {x | (2 : ℝ) ^ (-(k + 1 : ℤ)) < f x ∧ f x ≤ (2 : ℝ) ^ (-(k : ℤ))}

/-- Unfolds `dyadicSlice`. -/
theorem dyadicSlice_def {F : Type*} {d : ℕ} (f : (Fin d → F) → ℝ) (k : ℕ) :
    dyadicSlice f k =
      {x | (2 : ℝ) ^ (-(k + 1 : ℤ)) < f x ∧ f x ≤ (2 : ℝ) ^ (-(k : ℤ))} := by rfl

@[simp, grind =]
theorem mem_dyadicSlice {F : Type*} {d : ℕ} {f : (Fin d → F) → ℝ} {k : ℕ} {x : Fin d → F} :
    x ∈ dyadicSlice f k ↔ (2 : ℝ) ^ (-(k + 1 : ℤ)) < f x ∧ f x ≤ (2 : ℝ) ^ (-(k : ℤ)) := by rfl

theorem dyadicSlice_pairwiseDisjoint {F : Type*} {d : ℕ} (f : (Fin d → F) → ℝ) :
    Pairwise (Function.onFun Disjoint (dyadicSlice f)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle_exp : (-(j : ℤ) : ℤ) ≤ -(i + 1 : ℤ) := by omega
    have hle_pow : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(i + 1 : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two hle_exp
    linarith [hxi.1, hxj.2]
  · exact hij rfl
  · have hle_exp : (-(i : ℤ) : ℤ) ≤ -(j + 1 : ℤ) := by omega
    have hle_pow : (2 : ℝ) ^ (-(i : ℤ)) ≤ (2 : ℝ) ^ (-(j + 1 : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two hle_exp
    linarith [hxj.1, hxi.2]

theorem dyadicSlice_ncard_le {F : Type*} [Fintype F] {d : ℕ}
    {f : (Fin d → F) → ℝ} {p : ℝ} (hp : 0 < p) (hnorm : ∑ x : Fin d → F, |f x| ^ p = 1)
    (k : ℕ) :
    ((dyadicSlice f k).ncard : ℝ) ≤ (2 : ℝ) ^ (p * (k + 1)) := by
  classical
  have hf_term_le : ∀ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k),
      (2 : ℝ) ^ (-(p * (k + 1))) ≤ |f x| ^ p := by
    intro x hx
    have hx' : x ∈ dyadicSlice f k := (Finset.mem_filter.1 hx).2
    have hpos : (2 : ℝ) ^ (-(k + 1 : ℤ)) < f x := hx'.1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
    have hfx_nonneg : 0 ≤ f x := hpow_pos.le.trans hpos.le
    rw [abs_of_nonneg hfx_nonneg]
    calc (2 : ℝ) ^ (-(p * (k + 1)))
        = ((2 : ℝ) ^ (-(k + 1 : ℝ))) ^ p := by
          rw [← Real.rpow_mul zero_le_two]
          congr 1; ring
      _ = ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ p := by
          congr 1
          rw [← Real.rpow_intCast (2 : ℝ) (-(k + 1 : ℤ))]
          congr 1
          push_cast; ring
      _ ≤ (f x) ^ p := Real.rpow_le_rpow hpow_pos.le hpos.le hp.le
  have hsum_sub :
      ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), (2 : ℝ) ^ (-(p * (k + 1))) ≤
        ∑ x : Fin d → F, |f x| ^ p := by
    calc ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), (2 : ℝ) ^ (-(p * (k + 1)))
        ≤ ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), |f x| ^ p :=
          Finset.sum_le_sum hf_term_le
      _ ≤ ∑ x : Fin d → F, |f x| ^ p :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ by positivity
  rw [Finset.sum_const, nsmul_eq_mul, hnorm] at hsum_sub
  have hcard_eq : ((Finset.univ.filter (· ∈ dyadicSlice f k)).card : ℝ) =
      ((dyadicSlice f k).ncard : ℝ) := by
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [hcard_eq] at hsum_sub
  calc ((dyadicSlice f k).ncard : ℝ)
      = ((dyadicSlice f k).ncard : ℝ) * (2 : ℝ) ^ (-(p * (k + 1))) * (2 : ℝ) ^ (p * (k + 1)) := by
        rw [mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ 1 * (2 : ℝ) ^ (p * (k + 1)) :=
        mul_le_mul_of_nonneg_right hsum_sub (by positivity)
    _ = (2 : ℝ) ^ (p * (k + 1)) := one_mul _

theorem sum_two_neg_pow_mul_dyadicSlice_le {F : Type*} [Fintype F] {d : ℕ}
    {f : (Fin d → F) → ℝ} {p : ℝ} (hp : 0 < p) (hnorm : ∑ x : Fin d → F, |f x| ^ p = 1)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-p * (k : ℝ)) * ((dyadicSlice f k).ncard : ℝ) ≤
      (2 : ℝ) ^ p := by
  classical
  let S : Finset (Fin d → F) :=
    (Finset.range N).biUnion fun k ↦ Finset.univ.filter (· ∈ dyadicSlice f k)
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
      (fun k ↦ Finset.univ.filter (· ∈ dyadicSlice f k)) := by
    intro i _ j _ hij
    change Disjoint (Finset.univ.filter (· ∈ dyadicSlice f i))
      (Finset.univ.filter (· ∈ dyadicSlice f j))
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.1 (dyadicSlice_pairwiseDisjoint f hij)
      (Finset.mem_filter.1 hxi).2 (Finset.mem_filter.1 hxj).2
  have hterm : ∀ k ∈ Finset.range N,
      (2 : ℝ) ^ (-p * (k : ℝ)) * ((dyadicSlice f k).ncard : ℝ) ≤
        (2 : ℝ) ^ p * ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), |f x| ^ p := by
    intro k _
    have hpt : ∀ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k),
        (2 : ℝ) ^ (-p * (k : ℝ)) ≤ (2 : ℝ) ^ p * |f x| ^ p := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      have hpos : (2 : ℝ) ^ (-(k + 1 : ℤ)) < f x := hx'.1
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
      rw [abs_of_nonneg (hpow_pos.le.trans hpos.le)]
      calc (2 : ℝ) ^ (-p * (k : ℝ))
          = (2 : ℝ) ^ p * (2 : ℝ) ^ (-(p * (k + 1))) := by
            rw [← Real.rpow_add zero_lt_two]
            congr 1; ring
        _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ p := by
            congr 1
            rw [← Real.rpow_intCast (2 : ℝ) (-(k + 1 : ℤ)), ← Real.rpow_mul zero_le_two]
            congr 1
            push_cast; ring
        _ ≤ (2 : ℝ) ^ p * (f x) ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpow_pos.le hpos.le hp.le) (by positivity)
    have hcard_eq : ((dyadicSlice f k).ncard : ℝ) =
        ((Finset.univ.filter (· ∈ dyadicSlice f k)).card : ℝ) := by
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp
    calc (2 : ℝ) ^ (-p * (k : ℝ)) * ((dyadicSlice f k).ncard : ℝ)
        = ∑ _ ∈ Finset.univ.filter (· ∈ dyadicSlice f k), (2 : ℝ) ^ (-p * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hcard_eq]
      _ ≤ ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), (2 : ℝ) ^ p * |f x| ^ p :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ p * ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), |f x| ^ p := by
          rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-p * (k : ℝ)) * ((dyadicSlice f k).ncard : ℝ)
      ≤ ∑ k ∈ Finset.range N,
          (2 : ℝ) ^ p * ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), |f x| ^ p :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ p * ∑ k ∈ Finset.range N,
          ∑ x ∈ Finset.univ.filter (· ∈ dyadicSlice f k), |f x| ^ p := by
        rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ p * ∑ x ∈ S, |f x| ^ p := by
        congr 1
        rw [Finset.sum_biUnion hdisj]
    _ ≤ (2 : ℝ) ^ p * ∑ x : Fin d → F, |f x| ^ p := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun (_ : Fin d → F) ↦ by positivity) (by positivity)
    _ = (2 : ℝ) ^ p := by rw [hnorm, mul_one]

/-- Every nonnegative function `f : (Fin d → F) → ℝ` with `f ≤ 1` is bounded above by `2` times a
finite dyadic combination `∑ k < N, 2 ^ (-k) • 1_{E_k}` supported on `dyadicSlice f k` (up to
assigning each point at its exact dyadic threshold). -/
theorem exists_finite_dyadicSlice_dom {F : Type*} [Finite F] {d : ℕ}
    {f : (Fin d → F) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∃ N : ℕ, ∀ x : Fin d → F,
      f x ≤ 2 * ∑ k ∈ Finset.range N,
        (2 : ℝ) ^ (-(k : ℝ)) * (dyadicSlice f k).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hpoint : ∀ x : Fin d → F, ∃ N : ℕ,
      f x ≤ 2 * ∑ k ∈ Finset.range N,
        (2 : ℝ) ^ (-(k : ℝ)) * (dyadicSlice f k).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    rcases eq_or_lt_of_le (hf0 x) with hx0 | hx_pos
    · refine ⟨0, ?_⟩
      simp [← hx0]
    · have hlim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))) Filter.atTop (nhds 0) := by
        have h1 : (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))) =
            fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
          ext k
          rw [zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one, mul_inv, mul_comm,
            inv_eq_one_div, inv_eq_one_div, one_div_pow]
        rw [h1]
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1))
      obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hx_pos)).exists
      let P : ℕ → Prop := fun k ↦ f x ≤ (2 : ℝ) ^ (-(k : ℤ))
      have hP0 : P 0 := by simpa [P] using hf1 x
      have hnot : ∃ n, ¬ P n := ⟨M + 1, by
        dsimp [P]
        have hlt : (2 : ℝ) ^ (-(M + 1 : ℤ)) < f x := hM
        exact not_le.2 hlt⟩
      let m := Nat.find hnot
      have hm_not : ¬ P m := Nat.find_spec hnot
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · exact absurd (h0 ▸ hP0) hm_not
        · exact hpos
      have hkx : x ∈ dyadicSlice f (m - 1) := by
        refine ⟨?_, ?_⟩
        · have hlt : (2 : ℝ) ^ (-(m : ℤ)) < f x := not_le.1 hm_not
          have hexp : -(((m - 1 : ℕ) : ℤ) + 1) = -(m : ℤ) := by omega
          rw [hexp]
          exact hlt
        · exact not_not.1 (Nat.find_min hnot (Nat.sub_lt hm_pos zero_lt_one))
      refine ⟨m, ?_⟩
      have hterm : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ Finset.range m,
            (2 : ℝ) ^ (-(k : ℝ)) * (dyadicSlice f k).indicator (fun _ ↦ (1 : ℝ)) x := by
        have hle := Finset.single_le_sum (f := fun (k : ℕ) ↦
            (2 : ℝ) ^ (-(k : ℝ)) * (dyadicSlice f k).indicator (fun _ ↦ (1 : ℝ)) x)
          (fun (k : ℕ) _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))
          (Finset.mem_range.2 (Nat.sub_lt hm_pos zero_lt_one))
        simpa [hkx] using hle
      have hpow_eq : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_intCast]
        congr 1
        simp
      calc f x ≤ (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) := hkx.2
        _ = (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) := hpow_eq
        _ ≤ 2 * (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) := by
            linarith [Real.rpow_nonneg zero_le_two (-((m - 1 : ℕ) : ℝ))]
        _ ≤ 2 * ∑ k ∈ Finset.range m,
              (2 : ℝ) ^ (-(k : ℝ)) * (dyadicSlice f k).indicator (fun _ ↦ (1 : ℝ)) x := by
            gcongr
  choose Nx hNx using hpoint
  refine ⟨Finset.univ.sup Nx, fun x ↦ ?_⟩
  have hsub : Finset.range (Nx x) ⊆ Finset.range (Finset.univ.sup Nx) :=
    Finset.range_mono (Finset.le_sup (Finset.mem_univ x))
  have hsum_le : ∑ k ∈ Finset.range (Nx x),
        (2 : ℝ) ^ (-(k : ℝ)) * (dyadicSlice f k).indicator (fun _ ↦ (1 : ℝ)) x ≤
      ∑ k ∈ Finset.range (Finset.univ.sup Nx),
        (2 : ℝ) ^ (-(k : ℝ)) * (dyadicSlice f k).indicator (fun _ ↦ (1 : ℝ)) x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  exact (hNx x).trans (mul_le_mul_of_nonneg_left hsum_le zero_le_two)

/-! ### 2. Main Endpoint Averaging Estimate for Even `d ≥ 6` -/

private theorem sum_geom_tail_two_rpow {α : ℝ} (hα : α < 0) (k m : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ℝ) ^ (α * ((k + j : ℕ) : ℝ)) ≤
      (1 - (2 : ℝ) ^ α)⁻¹ * (2 : ℝ) ^ (α * (k : ℝ)) := by
  have h2α : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα
  have h2α_nonneg : 0 ≤ (2 : ℝ) ^ α := by positivity
  have hsplit : (∑ j ∈ Finset.range m, (2 : ℝ) ^ (α * ((k + j : ℕ) : ℝ))) =
      (2 : ℝ) ^ (α * (k : ℝ)) * ∑ j ∈ Finset.range m, ((2 : ℝ) ^ α) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [mul_add, Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ α) j,
      ← Real.rpow_mul zero_le_two]
  rw [hsplit]
  have hgeom : ∑ j ∈ Finset.range m, ((2 : ℝ) ^ α) ^ j ≤ (1 - (2 : ℝ) ^ α)⁻¹ := by
    have hsumm : Summable fun j : ℕ ↦ ((2 : ℝ) ^ α) ^ j :=
      summable_geometric_of_lt_one h2α_nonneg h2α
    calc ∑ j ∈ Finset.range m, ((2 : ℝ) ^ α) ^ j
        ≤ ∑' j : ℕ, ((2 : ℝ) ^ α) ^ j :=
          hsumm.sum_le_tsum (Finset.range m) fun j _ ↦ by positivity
      _ = (1 - (2 : ℝ) ^ α)⁻¹ := tsum_geometric_of_lt_one h2α_nonneg h2α
  calc (2 : ℝ) ^ (α * (k : ℝ)) * ∑ j ∈ Finset.range m, ((2 : ℝ) ^ α) ^ j
      ≤ (2 : ℝ) ^ (α * (k : ℝ)) * (1 - (2 : ℝ) ^ α)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (1 - (2 : ℝ) ^ α)⁻¹ * (2 : ℝ) ^ (α * (k : ℝ)) := by ring

private theorem sum_symm_double_le {N : ℕ} {a : ℕ → ℕ → ℝ} (ha : ∀ k j, 0 ≤ a k j)
    (hsym : ∀ k j, a k j = a j k) :
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, a k j ≤
      2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by
  have hsplit : ∀ k ∈ Finset.range N,
      ∑ j ∈ Finset.range N, a k j =
        (∑ j ∈ (Finset.range N).filter (· < k), a k j) +
          ∑ j ∈ (Finset.range N).filter (k ≤ ·), a k j := by
    intro k _
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· < k)]
    congr 1
    refine Finset.sum_congr (by ext j; simp [not_lt]) fun j _ ↦ rfl
  have hupper : ∀ k ∈ Finset.range N,
      ∑ j ∈ (Finset.range N).filter (k ≤ ·), a k j =
        ∑ m ∈ Finset.range (N - k), a k (k + m) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.1 hk
    refine Finset.sum_bij (fun j hj ↦ j - k) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.1 hj
      have hjN : j < N := Finset.mem_range.1 hj'.1
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := (Finset.mem_filter.1 hj₁).2
      have h2 := (Finset.mem_filter.1 hj₂).2
      omega
    · intro m hm
      have hm' := Finset.mem_range.1 hm
      refine ⟨k + m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.le_add_right _ _⟩,
        by omega⟩
    · intro j hj
      have hj' := (Finset.mem_filter.1 hj).2
      rw [Nat.add_sub_cancel' hj']
  have hlower :
      ∑ k ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (· < k), a k j ≤
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by
    have hswap :
        ∑ k ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (· < k), a k j =
          ∑ j ∈ Finset.range N, ∑ k ∈ (Finset.range N).filter (j < ·), a j k := by
      have h1 : ∀ k ∈ Finset.range N,
          ∑ j ∈ (Finset.range N).filter (· < k), a k j =
            ∑ j ∈ Finset.range N, if j < k then a k j else 0 := fun k _ ↦ by
        rw [Finset.sum_filter]
      have h2 : ∀ j ∈ Finset.range N,
          ∑ k ∈ (Finset.range N).filter (j < ·), a j k =
            ∑ k ∈ Finset.range N, if j < k then a j k else 0 := fun j _ ↦ by
        rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1]
      symm
      rw [Finset.sum_congr rfl h2]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk
      · exact hsym k j
      · rfl
    rw [hswap]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← hupper j hj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ by
        have hk' := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨hk'.1, hk'.2.le⟩)
      (fun k _ _ ↦ ha j k)
  calc ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, a k j
      = ∑ k ∈ Finset.range N,
          ((∑ j ∈ (Finset.range N).filter (· < k), a k j) +
            ∑ j ∈ (Finset.range N).filter (k ≤ ·), a k j) :=
        Finset.sum_congr rfl hsplit
    _ = (∑ k ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (· < k), a k j) +
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl hupper
    _ ≤ (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m)) +
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by
        gcongr
    _ = 2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by ring

private lemma higherDim_prod_cancel {d : ℕ} (hd6 : 6 ≤ d) :
    (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) * (((d : ℝ) - 3) / ((d : ℝ) - 1)) =
      ((d : ℝ) * ((d : ℝ) - 3)) / ((d : ℝ) ^ 2 - 2 * d + 2) := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hfact : (d : ℝ) ^ 2 - d = (d : ℝ) * ((d : ℝ) - 1) := by ring
  rw [hfact, div_mul_div_comm, mul_assoc (d : ℝ) ((d : ℝ) - 1) ((d : ℝ) - 3),
    mul_comm ((d : ℝ) - 1) ((d : ℝ) - 3), ← mul_assoc (d : ℝ) ((d : ℝ) - 3) ((d : ℝ) - 1)]
  exact mul_div_mul_right _ _ hd1

private lemma higherDim_exp_mono_one {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    -2 + pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) ≤ -pR := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  have hden_pos : 0 < (d : ℝ) ^ 2 - 2 * d + 2 := by nlinarith
  dsimp
  rw [higherDim_prod_cancel hd6]
  have hval : -2 + ((d : ℝ) * ((d : ℝ) - 3)) / ((d : ℝ) ^ 2 - 2 * d + 2) +
      (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) =
      (-4 : ℝ) / ((d : ℝ) ^ 2 - 2 * d + 2) := by
    rw [add_assoc, ← add_div, eq_div_iff hden]
    calc (-2 + ((d : ℝ) * (d - 3) + ((d : ℝ) ^ 2 - d)) / ((d : ℝ) ^ 2 - 2 * d + 2)) *
          ((d : ℝ) ^ 2 - 2 * d + 2)
        = -2 * ((d : ℝ) ^ 2 - 2 * d + 2) +
            ((d : ℝ) * (d - 3) + ((d : ℝ) ^ 2 - d)) / ((d : ℝ) ^ 2 - 2 * d + 2) *
              ((d : ℝ) ^ 2 - 2 * d + 2) := by ring
      _ = -2 * ((d : ℝ) ^ 2 - 2 * d + 2) + ((d : ℝ) * (d - 3) + ((d : ℝ) ^ 2 - d)) := by
          rw [div_mul_cancel₀ _ hden]
      _ = -4 := by ring
  have hneg : (-4 : ℝ) / ((d : ℝ) ^ 2 - 2 * d + 2) ≤ 0 :=
    (div_neg_of_neg_of_pos (by norm_num) hden_pos).le
  linarith

private lemma higherDim_alpha1_eq {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    -1 + pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) = -((d : ℝ) + 2) / ((d : ℝ) ^ 2 - 2 * d + 2) := by
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd6
    nlinarith
  dsimp
  rw [higherDim_prod_cancel hd6, eq_div_iff hden]
  calc (-1 + ((d : ℝ) * (d - 3)) / ((d : ℝ) ^ 2 - 2 * d + 2)) * ((d : ℝ) ^ 2 - 2 * d + 2)
      = -((d : ℝ) ^ 2 - 2 * d + 2) +
          ((d : ℝ) * (d - 3)) / ((d : ℝ) ^ 2 - 2 * d + 2) * ((d : ℝ) ^ 2 - 2 * d + 2) := by ring
    _ = -((d : ℝ) ^ 2 - 2 * d + 2) + (d : ℝ) * (d - 3) := by rw [div_mul_cancel₀ _ hden]
    _ = -((d : ℝ) + 2) := by ring

private lemma higherDim_alpha2_eq {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let ε : ℝ := (2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d);
    -1 + pR * (1 - ε) = -((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 2 * d + 2) := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hnum : (d : ℝ) ^ 2 - d ≠ 0 := by nlinarith
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  dsimp
  rw [one_sub_div hnum, div_mul_div_comm,
    mul_comm ((d : ℝ) ^ 2 - d) ((d : ℝ) ^ 2 - d - (2 * d - 4)),
    mul_div_mul_right _ _ hnum, eq_div_iff hden]
  calc (-1 + ((d : ℝ) ^ 2 - d - (2 * d - 4)) / ((d : ℝ) ^ 2 - 2 * d + 2)) *
        ((d : ℝ) ^ 2 - 2 * d + 2)
      = -((d : ℝ) ^ 2 - 2 * d + 2) +
          ((d : ℝ) ^ 2 - d - (2 * d - 4)) / ((d : ℝ) ^ 2 - 2 * d + 2) *
            ((d : ℝ) ^ 2 - 2 * d + 2) := by ring
    _ = -((d : ℝ) ^ 2 - 2 * d + 2) + ((d : ℝ) ^ 2 - d - (2 * d - 4)) := by
        rw [div_mul_cancel₀ _ hden]
    _ = -((d : ℝ) - 2) := by ring

private lemma higherDim_alpha3_eq {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let δ : ℝ := 4 / ((d : ℝ) ^ 2 - d);
    -1 + pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) = -((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 2 * d + 2) := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hnum : (d : ℝ) ^ 2 - d ≠ 0 := by nlinarith
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  dsimp
  have hinner : (4 : ℝ) / ((d : ℝ) ^ 2 - d) + ((d : ℝ) - 3) / ((d : ℝ) - 1) =
      ((d : ℝ) ^ 2 - 3 * d + 4) / ((d : ℝ) ^ 2 - d) := by
    rw [div_add_div _ _ hnum hd1, div_eq_div_iff (mul_ne_zero hnum hd1) hnum]
    ring
  rw [hinner, div_mul_div_comm, mul_comm ((d : ℝ) ^ 2 - d) ((d : ℝ) ^ 2 - 3 * d + 4),
    mul_div_mul_right _ _ hnum, eq_div_iff hden]
  calc (-1 + ((d : ℝ) ^ 2 - 3 * d + 4) / ((d : ℝ) ^ 2 - 2 * d + 2)) * ((d : ℝ) ^ 2 - 2 * d + 2)
      = -((d : ℝ) ^ 2 - 2 * d + 2) +
          ((d : ℝ) ^ 2 - 3 * d + 4) / ((d : ℝ) ^ 2 - 2 * d + 2) *
            ((d : ℝ) ^ 2 - 2 * d + 2) := by ring
    _ = -((d : ℝ) ^ 2 - 2 * d + 2) + ((d : ℝ) ^ 2 - 3 * d + 4) := by rw [div_mul_cancel₀ _ hden]
    _ = -((d : ℝ) - 2) := by ring

private lemma higherDim_exp_eq_two {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let ε : ℝ := (2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d);
    -2 + pR * (1 - ε) = -pR := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  dsimp
  have hα := higherDim_alpha2_eq hd6
  dsimp at hα
  rw [show -2 + ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2) *
      (1 - (2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d)) =
      -1 + (-1 + (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) *
        (1 - (2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d))) by ring, hα, ← neg_div, eq_div_iff hden]
  calc (-1 + -((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 2 * d + 2)) * ((d : ℝ) ^ 2 - 2 * d + 2)
      = -((d : ℝ) ^ 2 - 2 * d + 2) +
          (-((d : ℝ) - 2)) / ((d : ℝ) ^ 2 - 2 * d + 2) * ((d : ℝ) ^ 2 - 2 * d + 2) := by ring
    _ = -((d : ℝ) ^ 2 - 2 * d + 2) + -((d : ℝ) - 2) := by rw [div_mul_cancel₀ _ hden]
    _ = -((d : ℝ) ^ 2 - d) := by ring

private lemma higherDim_exp_eq_three {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let δ : ℝ := 4 / ((d : ℝ) ^ 2 - d);
    -2 + pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) = -pR := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  dsimp
  have hα := higherDim_alpha3_eq hd6
  dsimp at hα
  rw [show -2 + ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2) *
      (4 / ((d : ℝ) ^ 2 - d) + ((d : ℝ) - 3) / ((d : ℝ) - 1)) =
      -1 + (-1 + (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) *
        (4 / ((d : ℝ) ^ 2 - d) + ((d : ℝ) - 3) / ((d : ℝ) - 1))) by ring, hα, ← neg_div,
    eq_div_iff hden]
  calc (-1 + -((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 2 * d + 2)) * ((d : ℝ) ^ 2 - 2 * d + 2)
      = -((d : ℝ) ^ 2 - 2 * d + 2) +
          (-((d : ℝ) - 2)) / ((d : ℝ) ^ 2 - 2 * d + 2) * ((d : ℝ) ^ 2 - 2 * d + 2) := by ring
    _ = -((d : ℝ) ^ 2 - 2 * d + 2) + -((d : ℝ) - 2) := by rw [div_mul_cancel₀ _ hden]
    _ = -((d : ℝ) ^ 2 - d) := by ring

private lemma higherDim_q_exp1 {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    -(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1) = -(2 * (d : ℝ) / pR) := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hnum : (d : ℝ) ^ 2 - d ≠ 0 := by nlinarith
  dsimp
  rw [div_div_eq_mul_div, ← neg_div, eq_div_iff hnum]
  have hfact : (d : ℝ) ^ 2 - d = (d - 1) * d := by ring
  calc (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1)) * ((d : ℝ) ^ 2 - d)
      = -(d - 1 : ℝ) * ((d : ℝ) ^ 2 - d) +
          ((-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1) * (d - 1)) * d := by rw [hfact]; ring
    _ = -(d - 1 : ℝ) * ((d : ℝ) ^ 2 - d) + (-(d : ℝ) ^ 2 + 2 * d - 3) * d := by
        rw [div_mul_cancel₀ _ hd1]
    _ = -(2 * (d : ℝ) * ((d : ℝ) ^ 2 - 2 * d + 2)) := by ring

private lemma higherDim_q_exp2 {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let ε : ℝ := (2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d);
    -(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1) + (d : ℝ) * ε / 2 = -(2 * (d : ℝ) / pR) := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hnum : (d : ℝ) ^ 2 - d ≠ 0 := by nlinarith
  dsimp
  rw [div_div_eq_mul_div, ← neg_div, eq_div_iff hnum]
  have hfact : (d : ℝ) ^ 2 - d = (d - 1) * d := by ring
  calc (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1) +
          (d : ℝ) * ((2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d)) / 2) * ((d : ℝ) ^ 2 - d)
      = -(d - 1 : ℝ) * ((d : ℝ) ^ 2 - d) +
          ((-(d : ℝ) ^ 2 + d - 1) / (d - 1) * (d - 1)) * d +
          (d : ℝ) * (((2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d)) * ((d : ℝ) ^ 2 - d)) / 2 := by
        nth_rw 2 [hfact]; ring
    _ = -(d - 1 : ℝ) * ((d : ℝ) ^ 2 - d) + (-(d : ℝ) ^ 2 + d - 1) * d +
          (d : ℝ) * (2 * (d : ℝ) - 4) / 2 := by
        rw [div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hnum]
    _ = -(2 * (d : ℝ) * ((d : ℝ) ^ 2 - 2 * d + 2)) := by ring

private lemma higherDim_q_exp3 {d : ℕ} (hd6 : 6 ≤ d) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let δ : ℝ := 4 / ((d : ℝ) ^ 2 - d);
    -(d - 1 : ℝ) + -((d : ℝ) - 1) - (d : ℝ) * δ / 2 = -(2 * (d : ℝ) / pR) := by
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hnum : (d : ℝ) ^ 2 - d ≠ 0 := by nlinarith
  dsimp
  rw [div_div_eq_mul_div, ← neg_div, eq_div_iff hnum]
  calc (-(d - 1 : ℝ) + -((d : ℝ) - 1) - (d : ℝ) * (4 / ((d : ℝ) ^ 2 - d)) / 2) *
        ((d : ℝ) ^ 2 - d)
      = (-(d - 1 : ℝ) + -((d : ℝ) - 1)) * ((d : ℝ) ^ 2 - d) -
          (d : ℝ) * ((4 / ((d : ℝ) ^ 2 - d)) * ((d : ℝ) ^ 2 - d)) / 2 := by ring
    _ = (-(d - 1 : ℝ) + -((d : ℝ) - 1)) * ((d : ℝ) ^ 2 - d) - (d : ℝ) * 4 / 2 := by
        rw [div_mul_cancel₀ _ hnum]
    _ = -(2 * (d : ℝ) * ((d : ℝ) ^ 2 - 2 * d + 2)) := by ring

private lemma sum_weighted_tail_le {α₀ : Type*} {N : ℕ} {q C0 α pR : ℝ} (c : ℝ) (hq0 : 0 ≤ q)
    (hC0 : 0 ≤ C0) (hα : α < 0) (hexp : -2 + α + 1 ≤ -pR)
    {E : ℕ → Set α₀} (A : ℕ → ℕ → ℝ)
    (hA_le : ∀ k m : ℕ, A k (k + m) ≤
      C0 * q ^ c * (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
        (2 : ℝ) ^ (α * ((k + m : ℕ) : ℝ)))
    (hsum_k : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-pR * (k : ℝ)) * ((E k).ncard : ℝ) ≤ (2 : ℝ) ^ pR) :
    ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A k (k + m) ≤
      C0 * (1 - (2 : ℝ) ^ α)⁻¹ * (2 : ℝ) ^ pR * q ^ c := by
  let S : ℝ := (1 - (2 : ℝ) ^ α)⁻¹
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα).le)
  calc ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A k (k + m)
      ≤ ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
          (C0 * q ^ c * (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
            (2 : ℝ) ^ (α * ((k + m : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ hA_le k m
    _ = C0 * q ^ c * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
          ∑ m ∈ Finset.range (N - k), (2 : ℝ) ^ (α * ((k + m : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum (f := fun m : ℕ ↦ (2 : ℝ) ^ (α * ((k + m : ℕ) : ℝ))),
          Finset.mul_sum (f := fun m : ℕ ↦ ((2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ)) *
            (2 : ℝ) ^ (α * ((k + m : ℕ) : ℝ)))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ ≤ C0 * q ^ c * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
          (S * (2 : ℝ) ^ (α * (k : ℝ))) := by
        gcongr with k
        exact sum_geom_tail_two_rpow hα k (N - k)
    _ = C0 * S * q ^ c * ∑ k ∈ Finset.range N,
          (2 : ℝ) ^ ((-1 + α) * (k : ℝ)) * ((E k).ncard : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h2k : (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (α * (k : ℝ)) =
            (2 : ℝ) ^ ((-1 + α) * (k : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]
          congr 1; ring
        calc C0 * q ^ c * ((2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
              (S * (2 : ℝ) ^ (α * (k : ℝ))))
            = C0 * S * q ^ c *
                (((2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (α * (k : ℝ))) * ((E k).ncard : ℝ)) := by
              ring
          _ = _ := by rw [h2k]
    _ ≤ C0 * S * q ^ c * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-pR * (k : ℝ)) * ((E k).ncard : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    _ ≤ C0 * S * q ^ c * (2 : ℝ) ^ pR := by gcongr
    _ = C0 * S * (2 : ℝ) ^ pR * q ^ c := by ring

private lemma sum_A1_bound {α₀ : Type*} {d N : ℕ} (hd6 : 6 ≤ d) {q : ℝ}
    (hq_pos : 0 < q) {E : ℕ → Set α₀}
    (hEk_le : ∀ j : ℕ, ((E j).ncard : ℝ) ≤
      (2 : ℝ) ^ ((((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) * ((j : ℝ) + 1)))
    (hsum_k : ∑ k ∈ Finset.range N,
      (2 : ℝ) ^ (-(((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) * (k : ℝ)) *
        ((E k).ncard : ℝ) ≤
      (2 : ℝ) ^ (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2))) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let α1 : ℝ := -1 + pR * (((d : ℝ) - 3) / ((d : ℝ) - 1));
    let S1 : ℝ := (1 - (2 : ℝ) ^ α1)⁻¹;
    let A1 : ℕ → ℕ → ℝ := fun k j ↦
      if ((E j).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2) then
        48 * q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1)) *
          (2 : ℝ) ^ (-((k : ℝ) + (j : ℝ))) * ((E k).ncard : ℝ) *
          ((E j).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) else 0;
    ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A1 k (k + m) ≤
      48 * 2 ^ pR * (2 ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))) * S1) *
        q ^ (-(2 * (d : ℝ) / pR)) := by
  intro pR α1 S1 A1
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hden_pos : 0 < (d : ℝ) ^ 2 - 2 * d + 2 := by nlinarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  have hα1_eq : α1 = -((d : ℝ) + 2) / ((d : ℝ) ^ 2 - 2 * d + 2) := higherDim_alpha1_eq hd6
  have hα1_neg : α1 < 0 := by
    rw [hα1_eq]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hq_exp1 : -(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1) =
      -(2 * (d : ℝ) / pR) := higherDim_q_exp1 hd6
  have hexp_mon : -2 + α1 + 1 ≤ -pR := by
    have hle : -2 + pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) ≤ -pR := higherDim_exp_mono_one hd6
    dsimp [α1, pR]
    linarith [hle]
  have hterm1 : ∀ k m : ℕ, A1 k (k + m) ≤
      (48 * (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)))) * q ^ (-(2 * (d : ℝ) / pR)) *
        (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) * (2 : ℝ) ^ (α1 * ((k + m : ℕ) : ℝ)) := by
    intro k m
    by_cases h1c : ((E (k + m)).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2)
    · simp only [A1, h1c, ↓reduceIte, hq_exp1]
      have hexp_nn : 0 ≤ ((d : ℝ) - 3) / ((d : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
      have hE_rpow : ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) ≤
          (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))) *
            (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ)) := by
        calc ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1))
            ≤ ((2 : ℝ) ^ (pR * (((k + m : ℕ) : ℝ) + 1))) ^
                (((d : ℝ) - 3) / ((d : ℝ) - 1)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by simpa [pR] using hEk_le (k + m)) hexp_nn
          _ = (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) +
                pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul zero_le_two]
              congr 1; ring
          _ = _ := by rw [Real.rpow_add zero_lt_two]
      have hsplit_2 : (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
          (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (α1 * ((k + m : ℕ) : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1
        dsimp [α1]
        ring
      calc 48 * q ^ (-(2 * (d : ℝ) / pR)) * (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
            ((E k).ncard : ℝ) *
            ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1))
          ≤ 48 * q ^ (-(2 * (d : ℝ) / pR)) *
              (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
              ((2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))) *
                (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hE_rpow (by positivity)
        _ = 48 * (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))) *
              q ^ (-(2 * (d : ℝ) / pR)) * ((E k).ncard : ℝ) *
              ((2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                (2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hsplit_2]; ring
    · simp only [A1, h1c, ↓reduceIte]
      positivity
  have hsum := sum_weighted_tail_le (-(2 * (d : ℝ) / pR)) hq_pos.le
    (by positivity) hα1_neg hexp_mon A1 hterm1 hsum_k
  refine hsum.trans_eq ?_
  dsimp [S1]
  ring

private lemma sum_A2_bound {α₀ : Type*} {d N : ℕ} (hd6 : 6 ≤ d) {q : ℝ}
    (hq_pos : 0 < q) {E : ℕ → Set α₀}
    (hEk_le : ∀ j : ℕ, ((E j).ncard : ℝ) ≤
      (2 : ℝ) ^ ((((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) * ((j : ℝ) + 1)))
    (hsum_k : ∑ k ∈ Finset.range N,
      (2 : ℝ) ^ (-(((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) * (k : ℝ)) *
        ((E k).ncard : ℝ) ≤
      (2 : ℝ) ^ (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2))) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let ε : ℝ := (2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d);
    let α2 : ℝ := -1 + pR * (1 - ε);
    let S2 : ℝ := (1 - (2 : ℝ) ^ α2)⁻¹;
    let A2 : ℕ → ℕ → ℝ := fun k j ↦
      if ¬((E j).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2) ∧
          ((E j).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2) then
        48 * q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1)) *
          (2 : ℝ) ^ (-((k : ℝ) + (j : ℝ))) * ((E k).ncard : ℝ) * ((E j).ncard : ℝ) else 0;
    ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A2 k (k + m) ≤
      48 * 2 ^ pR * (2 ^ (pR * (1 - ε)) * S2) * q ^ (-(2 * (d : ℝ) / pR)) := by
  intro pR ε α2 S2 A2
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hden_pos : 0 < (d : ℝ) ^ 2 - 2 * d + 2 := by nlinarith
  have hnum : (d : ℝ) ^ 2 - d ≠ 0 := by nlinarith
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  have hε_pos : 0 < ε := by dsimp [ε]; exact div_pos (by linarith) (by nlinarith)
  have hε_lt_one : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by nlinarith)]
    nlinarith
  have hα2_eq : α2 = -((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 2 * d + 2) := higherDim_alpha2_eq hd6
  have hα2_neg : α2 < 0 := by
    rw [hα2_eq]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hq_exp2 : -(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1) +
      (d : ℝ) * ε / 2 = -(2 * (d : ℝ) / pR) := higherDim_q_exp2 hd6
  have hexp_mon : -2 + α2 + 1 ≤ -pR := by
    have hle : -2 + pR * (1 - ε) = -pR := higherDim_exp_eq_two hd6
    dsimp [α2, ε, pR]
    linarith [hle]
  have hterm2 : ∀ k m : ℕ, A2 k (k + m) ≤
      (48 * (2 : ℝ) ^ (pR * (1 - ε))) * q ^ (-(2 * (d : ℝ) / pR)) *
        (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) * (2 : ℝ) ^ (α2 * ((k + m : ℕ) : ℝ)) := by
    intro k m
    by_cases h2c : ¬((E (k + m)).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2) ∧
        ((E (k + m)).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2)
    · simp only [A2, h2c, ↓reduceIte, not_false_eq_true, and_self]
      have hE_split : ((E (k + m)).ncard : ℝ) =
          ((E (k + m)).ncard : ℝ) ^ (1 - ε) * ((E (k + m)).ncard : ℝ) ^ ε := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg (E (k + m)).ncard : (0 : ℝ) ≤ _) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
        · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      have hE_1e : ((E (k + m)).ncard : ℝ) ^ (1 - ε) ≤
          (2 : ℝ) ^ (pR * (1 - ε)) * (2 : ℝ) ^ (pR * (1 - ε) * ((k + m : ℕ) : ℝ)) := by
        calc ((E (k + m)).ncard : ℝ) ^ (1 - ε)
            ≤ ((2 : ℝ) ^ (pR * (((k + m : ℕ) : ℝ) + 1))) ^ (1 - ε) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by simpa [pR] using hEk_le (k + m))
                (by linarith)
          _ = (2 : ℝ) ^ (pR * (1 - ε) + pR * (1 - ε) * ((k + m : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul zero_le_two]
              congr 1; ring
          _ = _ := by rw [Real.rpow_add zero_lt_two]
      have hE_eps : ((E (k + m)).ncard : ℝ) ^ ε ≤ q ^ ((d : ℝ) * ε / 2) := by
        calc ((E (k + m)).ncard : ℝ) ^ ε
            ≤ (q ^ ((d : ℝ) / 2)) ^ ε :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) h2c.2 hε_pos.le
          _ = q ^ ((d : ℝ) * ε / 2) := by
              rw [← Real.rpow_mul hq_pos.le]
              congr 1; ring
      have hq_comb : q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1)) *
          q ^ ((d : ℝ) * ε / 2) = q ^ (-(2 * (d : ℝ) / pR)) := by
        rw [← Real.rpow_add hq_pos, hq_exp2]
      have hsplit_2 : (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
          (2 : ℝ) ^ (pR * (1 - ε) * ((k + m : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (α2 * ((k + m : ℕ) : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1
        dsimp [α2]
        ring
      have hprod_bound : ((E (k + m)).ncard : ℝ) ≤
          ((2 : ℝ) ^ (pR * (1 - ε)) * (2 : ℝ) ^ (pR * (1 - ε) * ((k + m : ℕ) : ℝ))) *
            q ^ ((d : ℝ) * ε / 2) := by
        rw [hE_split]
        exact mul_le_mul hE_1e hE_eps (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg zero_le_two _))
      calc 48 * q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1)) *
            (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
            ((E (k + m)).ncard : ℝ)
          ≤ 48 * q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1)) *
              (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
              (((2 : ℝ) ^ (pR * (1 - ε)) * (2 : ℝ) ^ (pR * (1 - ε) * ((k + m : ℕ) : ℝ))) *
                q ^ ((d : ℝ) * ε / 2)) := mul_le_mul_of_nonneg_left hprod_bound (by positivity)
        _ = 48 * (2 : ℝ) ^ (pR * (1 - ε)) *
              (q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1)) *
                q ^ ((d : ℝ) * ε / 2)) *
              ((E k).ncard : ℝ) *
              ((2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                (2 : ℝ) ^ (pR * (1 - ε) * ((k + m : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hq_comb, hsplit_2]; ring
    · simp only [A2, h2c, ↓reduceIte]
      positivity
  have hsum := sum_weighted_tail_le (-(2 * (d : ℝ) / pR)) hq_pos.le
    (by positivity) hα2_neg hexp_mon A2 hterm2 hsum_k
  refine hsum.trans_eq ?_
  dsimp [S2]
  ring

private lemma sum_A3_bound {α₀ : Type*} {d N : ℕ} (hd6 : 6 ≤ d) {q : ℝ}
    (hq_pos : 0 < q) {E : ℕ → Set α₀}
    (hEk_le : ∀ j : ℕ, ((E j).ncard : ℝ) ≤
      (2 : ℝ) ^ ((((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) * ((j : ℝ) + 1)))
    (hsum_k : ∑ k ∈ Finset.range N,
      (2 : ℝ) ^ (-(((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) * (k : ℝ)) *
        ((E k).ncard : ℝ) ≤
      (2 : ℝ) ^ (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2))) :
    let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2);
    let δ : ℝ := 4 / ((d : ℝ) ^ 2 - d);
    let α3 : ℝ := -1 + pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1));
    let S3 : ℝ := (1 - (2 : ℝ) ^ α3)⁻¹;
    let A3 : ℕ → ℕ → ℝ := fun k j ↦
      if ¬((E j).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2) then
        32 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
          (2 : ℝ) ^ (-((k : ℝ) + (j : ℝ))) * ((E k).ncard : ℝ) *
          ((E j).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) else 0;
    ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A3 k (k + m) ≤
      48 * 2 ^ pR * (2 ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))) * S3) *
        q ^ (-(2 * (d : ℝ) / pR)) := by
  intro pR δ α3 S3 A3
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hden_pos : 0 < (d : ℝ) ^ 2 - 2 * d + 2 := by nlinarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hnum : (d : ℝ) ^ 2 - d ≠ 0 := by nlinarith
  have hden : (d : ℝ) ^ 2 - 2 * d + 2 ≠ 0 := by nlinarith
  have hδ_pos : 0 < δ := by dsimp [δ]; exact div_pos (by norm_num) (by nlinarith)
  have hα3_eq : α3 = -((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 2 * d + 2) := higherDim_alpha3_eq hd6
  have hα3_neg : α3 < 0 := by
    rw [hα3_eq]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hq_exp3 : -(d - 1 : ℝ) + -((d : ℝ) - 1) - (d : ℝ) * δ / 2 =
      -(2 * (d : ℝ) / pR) := higherDim_q_exp3 hd6
  have hexp_mon : -2 + α3 + 1 ≤ -pR := by
    have hle : -2 + pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) = -pR := higherDim_exp_eq_three hd6
    dsimp [α3, δ, pR]
    linarith [hle]
  have hterm3 : ∀ k m : ℕ, A3 k (k + m) ≤
      (48 * (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)))) *
        q ^ (-(2 * (d : ℝ) / pR)) * (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
        (2 : ℝ) ^ (α3 * ((k + m : ℕ) : ℝ)) := by
    intro k m
    by_cases h3c : ¬((E (k + m)).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2)
    · have hA3_eq : A3 k (k + m) =
          32 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
            (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
            ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by
        dsimp [A3]
        exact ite_eq_left_iff.2 fun h ↦ absurd h3c h
      rw [hA3_eq]
      have hE_pos : 0 < ((E (k + m)).ncard : ℝ) :=
        lt_of_le_of_lt (by positivity) (lt_of_not_ge h3c)
      have hE_split : ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) =
          ((E (k + m)).ncard : ℝ) ^ (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) *
            ((E (k + m)).ncard : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add hE_pos]
        congr 1; ring
      have hexp_nn : 0 ≤ δ + ((d : ℝ) - 3) / ((d : ℝ) - 1) :=
        add_nonneg hδ_pos.le (div_nonneg (by linarith) (by linarith))
      have hE_main :
          ((E (k + m)).ncard : ℝ) ^ (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) ≤
            (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))) *
              (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ)) := by
        calc ((E (k + m)).ncard : ℝ) ^ (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))
            ≤ ((2 : ℝ) ^ (pR * (((k + m : ℕ) : ℝ) + 1))) ^
                (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) :=
              Real.rpow_le_rpow hE_pos.le (by simpa [pR] using hEk_le (k + m)) hexp_nn
          _ = (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) +
                pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul zero_le_two]
              congr 1; ring
          _ = _ := by rw [Real.rpow_add zero_lt_two]
      have hE_neg : ((E (k + m)).ncard : ℝ) ^ (-δ) ≤ q ^ (-((d : ℝ) * δ / 2)) := by
        have hgt : q ^ ((d : ℝ) / 2) ≤ ((E (k + m)).ncard : ℝ) := (lt_of_not_ge h3c).le
        calc ((E (k + m)).ncard : ℝ) ^ (-δ)
            ≤ (q ^ ((d : ℝ) / 2)) ^ (-δ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hgt (by linarith)
          _ = q ^ (-((d : ℝ) * δ / 2)) := by
              rw [← Real.rpow_mul hq_pos.le]
              congr 1; ring
      have hq_comb : q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
          q ^ (-((d : ℝ) * δ / 2)) = q ^ (-(2 * (d : ℝ) / pR)) := by
        rw [← Real.rpow_add hq_pos]
        rw [← sub_eq_add_neg, hq_exp3]
      have hsplit_2 : (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
          (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (α3 * ((k + m : ℕ) : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1
        dsimp [α3]
        ring
      have h32_48 : 32 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
            (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
            ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) ≤
          48 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
            (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
            ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := by
        have hnonneg : 0 ≤ q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
            (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
            ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := by
          positivity
        linarith
      calc 32 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
            (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
            ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1))
          ≤ 48 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
              (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
              ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := h32_48
        _ = 48 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
              (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
              (((E (k + m)).ncard : ℝ) ^ (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) *
                ((E (k + m)).ncard : ℝ) ^ (-δ)) := by
            rw [hE_split]
        _ ≤ 48 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
              (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
              (((2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))) *
                (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ))) *
                q ^ (-((d : ℝ) * δ / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hE_main hE_neg (Real.rpow_nonneg hE_pos.le _)
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg zero_le_two _))
        _ = 48 * (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))) *
              (q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) * q ^ (-((d : ℝ) * δ / 2))) *
              ((E k).ncard : ℝ) *
              ((2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1)) * ((k + m : ℕ) : ℝ))) := by
            ring
        _ = _ := by rw [hq_comb, hsplit_2]; ring
    · simp only [A3, h3c, ↓reduceIte]
      positivity
  have hsum := sum_weighted_tail_le (-(2 * (d : ℝ) / pR)) hq_pos.le
    (by positivity) hα3_neg hexp_mon A3 hterm3 hsum_k
  refine hsum.trans_eq ?_
  dsimp [S3]
  ring

/-- Endpoint averaging estimate in even dimension `d ≥ 6`:
`‖averagingOp (diagQuadric a) f‖_{L^{d-1}(dx)} ≤ C_d ‖f‖_{L^{d(d-1)/(d^2-2d+2)}(dx)}`. -/
theorem lpNorm_averagingOp_endpoint_dim_ge_six_le {d : ℕ} (hd : Even d) (hd6 : 6 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (a : Fin d → F), (∀ i, a i ≠ 0) →
        ∀ (f : (Fin d → F) → ℂ),
          MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) ((d : ℝ≥0∞) - 1)
              (normCountMeasure F d) ≤
            C * MeasureTheory.lpNorm f
              (ENNReal.ofReal (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)))
              (normCountMeasure F d) := by
  classical
  let pR : ℝ := ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)
  let rR : ℝ := (d : ℝ) - 1
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hd4 : 4 ≤ d := by omega
  have hden_pos : 0 < (d : ℝ) ^ 2 - 2 * d + 2 := by nlinarith
  have hp_gt_one : 1 < pR := by
    dsimp [pR]
    rw [one_lt_div hden_pos]
    nlinarith
  have hp_pos : 0 < pR := by linarith
  have hr_gt_one : 1 < rR := by dsimp [rR]; linarith
  have hr2_ge_one : 1 ≤ rR / 2 := by dsimp [rR]; linarith
  let pE : ℝ≥0∞ := ENNReal.ofReal pR
  let rE : ℝ≥0∞ := ENNReal.ofReal rR
  have hrE_eq : rE = (d : ℝ≥0∞) - 1 := by
    dsimp [rE, rR]
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  let α1 : ℝ := -1 + pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))
  let ε : ℝ := (2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - d)
  let α2 : ℝ := -1 + pR * (1 - ε)
  let δ : ℝ := 4 / ((d : ℝ) ^ 2 - d)
  let α3 : ℝ := -1 + pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))
  have hα1_neg : α1 < 0 := by
    dsimp [α1, pR]
    rw [higherDim_alpha1_eq hd6]; exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hα2_neg : α2 < 0 := by
    dsimp [α2, ε, pR]
    rw [higherDim_alpha2_eq hd6]; exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hα3_neg : α3 < 0 := by
    dsimp [α3, δ, pR]
    rw [higherDim_alpha3_eq hd6]; exact div_neg_of_neg_of_pos (by linarith) hden_pos
  let S1 : ℝ := (1 - (2 : ℝ) ^ α1)⁻¹
  let S2 : ℝ := (1 - (2 : ℝ) ^ α2)⁻¹
  let S3 : ℝ := (1 - (2 : ℝ) ^ α3)⁻¹
  have hS1_pos : 0 < S1 :=
    inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα1_neg))
  have hS2_pos : 0 < S2 :=
    inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα2_neg))
  have hS3_pos : 0 < S3 :=
    inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα3_neg))
  let M : ℝ := 96 * (2 : ℝ) ^ pR * ((2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))) * S1 +
    (2 : ℝ) ^ (pR * (1 - ε)) * S2 + (2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))) * S3)
  have hM_pos : 0 < M := by positivity
  let C : ℝ := 2 * (Real.sqrt M + 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun F' _ _ hF' a' ha' f ↦ ?_⟩
  rw [← hrE_eq]
  have hpE_ge_one : 1 ≤ pE := by
    dsimp [pE]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp_gt_one.le
  have hrE_ge_one : 1 ≤ rE := by
    dsimp [rE]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr_gt_one.le
  have hpE_ne_zero : pE ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hpE_ne_top : pE ≠ ∞ := ENNReal.ofReal_ne_top
  let fAbs : (Fin d → F') → ℝ := fun x ↦ ‖f x‖
  have hf_le_abs : MeasureTheory.lpNorm (averagingOp (diagQuadric a') f) rE
      (normCountMeasure F' d) ≤
      MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (fAbs x : ℂ))) rE
        (normCountMeasure F' d) :=
    lpNorm_averagingOp_le_of_norm_le (diagQuadric a') f fAbs (fun _ ↦ le_rfl) rE
  have hfAbs_lp : MeasureTheory.lpNorm (fun x ↦ (fAbs x : ℂ)) pE (normCountMeasure F' d) =
      MeasureTheory.lpNorm f pE (normCountMeasure F' d) := by
    rw [lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top,
      lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [fAbs]
  let Ssum : ℝ := ∑ x : Fin d → F', (fAbs x) ^ pR
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) pR) :
      0 ≤ Ssum) with hS0 | hSpos
  · have hf0 : ∀ x, f x = 0 := fun x ↦ by
      have hterm0 : (fAbs x) ^ pR = 0 := by
        have hle := Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (norm_nonneg (f y)) pR)
          (Finset.mem_univ x)
        have hge : 0 ≤ (fAbs x) ^ pR := Real.rpow_nonneg (norm_nonneg (f x)) pR
        linarith
      have hnorm0 : fAbs x = 0 := by
        by_contra hne
        have hpos : 0 < (fAbs x) ^ pR :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg (f x)) (Ne.symm hne)) pR
        linarith
      exact norm_eq_zero.1 hnorm0
    have hfun0 : f = 0 := funext hf0
    have havg0 : averagingOp (diagQuadric a') 0 = 0 := by
      ext x
      simp [averagingOp_def]
    rw [hfun0, havg0]
    simp
  · let cNorm : ℝ := Ssum ^ (pR⁻¹)
    have hcNorm_pos : 0 < cNorm := Real.rpow_pos_of_pos hSpos _
    let g : (Fin d → F') → ℝ := fun x ↦ cNorm⁻¹ * fAbs x
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (by positivity) (norm_nonneg _)
    have hg_sum : ∑ x : Fin d → F', |g x| ^ pR = 1 := by
      calc ∑ x : Fin d → F', |g x| ^ pR
          = ∑ x : Fin d → F', (cNorm⁻¹) ^ pR * (fAbs x) ^ pR := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [abs_of_nonneg (hg0 x), Real.mul_rpow (by positivity) (norm_nonneg _)]
        _ = (cNorm⁻¹) ^ pR * Ssum := by rw [← Finset.mul_sum]
        _ = (Ssum ^ (-(pR⁻¹))) ^ pR * Ssum := by
            congr 2
            dsimp [cNorm]
            rw [Real.rpow_neg hSpos.le]
        _ = Ssum ^ (-1 : ℝ) * Ssum := by
            rw [← Real.rpow_mul hSpos.le, neg_mul, inv_mul_cancel₀ hp_pos.ne']
        _ = 1 := by
            rw [Real.rpow_neg_one, inv_mul_cancel₀ hSpos.ne']
    have hg1 : ∀ x, g x ≤ 1 := fun x ↦ by
      have h1 : (g x) ^ pR ≤ 1 := by
        calc (g x) ^ pR = |g x| ^ pR := by rw [abs_of_nonneg (hg0 x)]
          _ ≤ ∑ y : Fin d → F', |g y| ^ pR :=
            Finset.single_le_sum (f := fun y : Fin d → F' ↦ |g y| ^ pR)
              (fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) pR) (Finset.mem_univ x)
          _ = 1 := hg_sum
      by_contra hlt
      have hgt : 1 < g x := not_le.1 hlt
      have hpow_gt : 1 < (g x) ^ pR := Real.one_lt_rpow hgt hp_pos
      linarith
    have hnorm_g_lp : MeasureTheory.lpNorm (fun x ↦ (g x : ℂ)) pE (normCountMeasure F' d) =
        (Fintype.card F' : ℝ) ^ (-((d : ℝ) / pR)) := by
      rw [lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top]
      have hpE_toReal : pE.toReal = pR := ENNReal.toReal_ofReal hp_pos.le
      rw [hpE_toReal]
      have hsum_eq : (∑ x : Fin d → F', ‖(g x : ℂ)‖ ^ pR) = 1 := by
        simpa [Complex.norm_real] using hg_sum
      have hcard_pow : ((Fintype.card F' : ℝ) ^ d)⁻¹ =
          (Fintype.card F' : ℝ) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast (Fintype.card F' : ℝ) d, Real.rpow_neg (Nat.cast_nonneg _)]
      rw [hsum_eq, mul_one, hcard_pow, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    have hgoal_g :
        MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
          (normCountMeasure F' d) ≤ C * (Fintype.card F' : ℝ) ^ (-((d : ℝ) / pR)) := by
      let q : ℝ := Fintype.card F'
      have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
      have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
      obtain ⟨N, hN⟩ := exists_finite_dyadicSlice_dom hg0 hg1
      let E : ℕ → Set (Fin d → F') := dyadicSlice g
      let gDom : (Fin d → F') → ℝ := fun x ↦
        2 * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x
      have hdom_mono :
          MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
              (normCountMeasure F' d) ≤
            MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (gDom x : ℂ))) rE
              (normCountMeasure F' d) :=
        lpNorm_averagingOp_le_of_norm_le (diagQuadric a') (fun x ↦ (g x : ℂ)) gDom
          (fun x ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (hg0 x)]
            exact hN x) rE
      let gSum : (Fin d → F') → ℂ := fun x ↦
        ∑ k ∈ Finset.range N,
          (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * (E k).indicator (1 : (Fin d → F') → ℂ) x
      have hgDom_eq : (fun x ↦ (gDom x : ℂ)) = (2 : ℂ) • gSum := by
        ext x
        dsimp [gDom, gSum]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hx : x ∈ E k <;> simp [hx]
      let χ : AddChar F' ℂ := AddChar.FiniteField.primitiveChar_to_Complex F'
      have hχ : χ ≠ 1 := by
        intro h1
        have hprim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F'
        have hm1 := hprim one_ne_zero
        have hm2 : χ.mulShift (1 : F') = 1 := by
          ext x
          simp [h1]
        exact hm1 hm2
      have hsplit_op := averagingOp_eq_normConv_bochnerRiesz_add_one hχ (diagQuadric a') gSum
      have hgSum_le_two_g : ∀ x : Fin d → F', ‖gSum x‖ ≤ 2 * g x := by
        intro x
        have hreal : gSum x =
            ((∑ k ∈ Finset.range N,
              (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
          dsimp [gSum]
          have hcast : ∀ k : ℕ, (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) *
              (E k).indicator (1 : (Fin d → F') → ℂ) x =
              (((2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
            intro k
            by_cases hx : x ∈ E k <;> simp [hx]
          simp_rw [hcast, ← Complex.ofReal_sum]
        rw [hreal, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (Real.rpow_nonneg zero_le_two _)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))]
        rcases eq_or_lt_of_le (hg0 x) with hx0 | hxpos
        · have hzero : ∀ k : ℕ, x ∉ E k := fun k hx ↦ by
            have hpos_k : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
            linarith [hx.1]
          have hsum0 : ∑ k ∈ Finset.range N,
              (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
          rw [hsum0, ← hx0]
          norm_num
        · by_cases hmem : ∃ k ∈ Finset.range N, x ∈ E k
          · obtain ⟨k₀, hk₀N, hk₀⟩ := hmem
            have huniq : ∀ k ∈ Finset.range N, k ≠ k₀ → x ∉ E k := fun k _ hne hxk ↦
              Set.disjoint_left.1 (dyadicSlice_pairwiseDisjoint g hne) hxk hk₀
            have hsum_eq : ∑ k ∈ Finset.range N,
                (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x =
                (2 : ℝ) ^ (-(k₀ : ℝ)) := by
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k hk hne
                simp [huniq k hk hne]
              · intro hk0
                exact absurd hk₀N hk0
            rw [hsum_eq]
            have hpow_eq : (2 : ℝ) ^ (-(k₀ : ℝ)) = 2 * (2 : ℝ) ^ (-(k₀ + 1 : ℤ)) := by
              calc (2 : ℝ) ^ (-(k₀ : ℝ))
                  = (2 : ℝ) ^ (1 + (-(k₀ + 1 : ℝ))) := by congr 1; ring
                _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k₀ + 1 : ℝ)) := Real.rpow_add zero_lt_two _ _
                _ = 2 * (2 : ℝ) ^ (-(k₀ + 1 : ℤ)) := by
                    rw [Real.rpow_one, ← Real.rpow_intCast (2 : ℝ) (-(k₀ + 1 : ℤ))]
                    congr 2
                    push_cast; ring
            rw [hpow_eq]
            linarith [hk₀.1]
          · push Not at hmem
            have hsum0 : ∑ k ∈ Finset.range N,
                (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by simp [hmem k hk]
            rw [hsum0]
            exact mul_nonneg zero_le_two (hg0 x)
      have hK1_le : MeasureTheory.lpNorm (normConv gSum 1) rE (normCountMeasure F' d) ≤
          2 * q ^ (-((d : ℝ) / pR)) := by
        calc MeasureTheory.lpNorm (normConv gSum 1) rE (normCountMeasure F' d)
            ≤ MeasureTheory.lpNorm gSum pE (normCountMeasure F' d) :=
              lpNorm_normConv_one_le gSum hpE_ge_one
          _ ≤ MeasureTheory.lpNorm (fun x ↦ ((2 * g x : ℝ) : ℂ)) pE (normCountMeasure F' d) :=
              lpNorm_normCountMeasure_mono pE fun x ↦ by
                rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg zero_le_two (hg0 x))]
                exact hgSum_le_two_g x
          _ = 2 * MeasureTheory.lpNorm (fun x ↦ (g x : ℂ)) pE (normCountMeasure F' d) := by
              have hsm : (fun x ↦ ((2 * g x : ℝ) : ℂ)) = (2 : ℂ) • fun x ↦ (g x : ℂ) := by
                ext x; simp
              rw [hsm, lpNorm_normCountMeasure_const_smul]
              norm_num
          _ = 2 * q ^ (-((d : ℝ) / pR)) := by rw [hnorm_g_lp]
      let Khat : (Fin d → F') → ℂ := freqFourier χ (bochnerRieszKernel χ (diagQuadric a'))
      have hKer_le : MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' d) ≤
          Real.sqrt M * q ^ (-((d : ℝ) / pR)) := by
        have hsq_eq : MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' d) ^ 2 =
            MeasureTheory.lpNorm (fun x ↦ normConv gSum Khat x * normConv gSum Khat x) (rE / 2)
              (normCountMeasure F' d) :=
          lpNorm_normCountMeasure_sq_eq_mul_self _ (ENNReal.ofReal_pos.2 (by linarith))
            ENNReal.ofReal_ne_top
        have hgSum_eq : gSum = ∑ k ∈ Finset.range N,
            (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) • (E k).indicator (1 : (Fin d → F') → ℂ) := by
          ext x
          simp [gSum, Finset.sum_apply]
        have hconv_sum : normConv gSum Khat =
            ∑ k ∈ Finset.range N, (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) •
              normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat := by
          rw [hgSum_eq, normConv_sum_left]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [normConv_smul_left]
        let term : ℕ → ℕ → ℝ := fun k j ↦
          (2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) *
            MeasureTheory.lpNorm
              (fun x ↦ normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat x *
                normConv ((E j).indicator (1 : (Fin d → F') → ℂ)) Khat x)
              (rE / 2) (normCountMeasure F' d)
        have hterm_nonneg : ∀ k j, 0 ≤ term k j := fun _ _ ↦
          mul_nonneg (Real.rpow_nonneg zero_le_two _) MeasureTheory.lpNorm_nonneg
        have hterm_symm : ∀ k j, term k j = term j k := fun k j ↦ by
          dsimp [term]
          have hexp : -(k : ℝ) - (j : ℝ) = -(j : ℝ) - (k : ℝ) := by ring
          rw [hexp]
          congr 2
          ext x
          ring
        have hr2E_ge_one : 1 ≤ rE / 2 := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          dsimp [rE]
          rw [h2, ← ENNReal.ofReal_div_of_pos zero_lt_two, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hr2_ge_one
        have hsq_le_double :
            MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' d) ^ 2 ≤
              ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, term k j := by
          rw [hsq_eq, hconv_sum]
          have hprod : (fun x ↦ (∑ k ∈ Finset.range N, (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) •
                normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat) x *
              (∑ j ∈ Finset.range N, (((2 : ℝ) ^ (-(j : ℝ)) : ℝ) : ℂ) •
                normConv ((E j).indicator (1 : (Fin d → F') → ℂ)) Khat) x) =
              ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
                (((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                  (fun x ↦ normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat x *
                    normConv ((E j).indicator (1 : (Fin d → F') → ℂ)) Khat x) := by
            ext x
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : (2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) =
                (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) := by
              rw [sub_eq_add_neg, Real.rpow_add zero_lt_two]
            have hpow : (((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) =
                (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(j : ℝ)) : ℝ) : ℂ) := by
              rw [h1, Complex.ofReal_mul]
            rw [hpow]
            ring
          rw [hprod]
          calc MeasureTheory.lpNorm
                (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
                  (((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                    fun x ↦ normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat x *
                      normConv ((E j).indicator (1 : (Fin d → F') → ℂ)) Khat x)
                (rE / 2) (normCountMeasure F' d)
              ≤ ∑ k ∈ Finset.range N, MeasureTheory.lpNorm
                  (∑ j ∈ Finset.range N,
                    (((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                      fun x ↦ normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat x *
                        normConv ((E j).indicator (1 : (Fin d → F') → ℂ)) Khat x)
                  (rE / 2) (normCountMeasure F' d) :=
                lpNorm_normCountMeasure_sum_le (Finset.range N) _ hr2E_ge_one
            _ ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
                  MeasureTheory.lpNorm
                    ((((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                      fun x ↦ normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat x *
                        normConv ((E j).indicator (1 : (Fin d → F') → ℂ)) Khat x)
                    (rE / 2) (normCountMeasure F' d) :=
                Finset.sum_le_sum fun k _ ↦
                  lpNorm_normCountMeasure_sum_le (Finset.range N) _ hr2E_ge_one
            _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, term k j := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [lpNorm_normCountMeasure_const_smul, Complex.norm_real,
                  Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
        have hsymm_bound :
            MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' d) ^ 2 ≤
              2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) :=
          hsq_le_double.trans (sum_symm_double_le hterm_nonneg hterm_symm)
        have hterm_le : ∀ k m : ℕ,
            term k (k + m) ≤
              4 * q ^ (-(d - 1 : ℝ)) * (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                ((E k).ncard : ℝ) *
                MeasureTheory.lpNorm (normConv ((E (k + m)).indicator (1 : (Fin d → F') → ℂ)) Khat)
                  (rE / 2) (normCountMeasure F' d) := by
          intro k m
          have htop_k := lpNorm_indicator_bochnerRiesz_top_le hF' hχ hd hd4 ha' (E k)
          have hmul_le :
              MeasureTheory.lpNorm
                  (fun x ↦ normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat x *
                    normConv ((E (k + m)).indicator (1 : (Fin d → F') → ℂ)) Khat x)
                  (rE / 2) (normCountMeasure F' d) ≤
                (4 * q ^ (-(d - 1 : ℝ)) * ((E k).ncard : ℝ)) *
                  MeasureTheory.lpNorm
                    (normConv ((E (k + m)).indicator (1 : (Fin d → F') → ℂ)) Khat)
                    (rE / 2) (normCountMeasure F' d) :=
            (lpNorm_normCountMeasure_mul_le_top_left _ _ _).trans
              (mul_le_mul_of_nonneg_right htop_k MeasureTheory.lpNorm_nonneg)
          dsimp [term]
          have hexp : -(k : ℝ) - ((k + m : ℕ) : ℝ) = -((k : ℝ) + ((k + m : ℕ) : ℝ)) := by ring
          rw [hexp]
          calc (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                MeasureTheory.lpNorm
                  (fun x ↦ normConv ((E k).indicator (1 : (Fin d → F') → ℂ)) Khat x *
                    normConv ((E (k + m)).indicator (1 : (Fin d → F') → ℂ)) Khat x)
                  (rE / 2) (normCountMeasure F' d)
              ≤ (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                  ((4 * q ^ (-(d - 1 : ℝ)) * ((E k).ncard : ℝ)) *
                    MeasureTheory.lpNorm
                      (normConv ((E (k + m)).indicator (1 : (Fin d → F') → ℂ)) Khat)
                      (rE / 2) (normCountMeasure F' d)) :=
                mul_le_mul_of_nonneg_left hmul_le (by positivity)
            _ = _ := by ring
        have hker_r2 : ∀ j : ℕ,
            MeasureTheory.lpNorm (normConv ((E j).indicator (1 : (Fin d → F') → ℂ)) Khat)
              (rE / 2) (normCountMeasure F' d) ≤
              if ((E j).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2) then
                12 * q ^ ((-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1)) *
                  ((E j).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1))
              else if ((E j).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2) then
                12 * q ^ ((-(d : ℝ) ^ 2 + d - 1) / (d - 1)) * ((E j).ncard : ℝ)
              else
                8 * q ^ (-(d : ℝ) + 1) * ((E j).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by
          intro j
          have hr2E_eq : rE / 2 = ENNReal.ofReal (((d : ℝ) - 1) / 2) := by
            have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            dsimp [rE, rR]
            rw [h2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
          rw [hr2E_eq]
          exact lpNorm_indicator_bochnerRiesz_half_sub_one_le hF' hχ hd hd6 ha' (E j)
        let A1 : ℕ → ℕ → ℝ := fun k j ↦
          if ((E j).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2) then
            48 * q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1)) *
              (2 : ℝ) ^ (-((k : ℝ) + (j : ℝ))) * ((E k).ncard : ℝ) *
              ((E j).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) else 0
        let A2 : ℕ → ℕ → ℝ := fun k j ↦
          if ¬((E j).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2) ∧
              ((E j).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2) then
            48 * q ^ (-(d - 1 : ℝ) + (-(d : ℝ) ^ 2 + d - 1) / (d - 1)) *
              (2 : ℝ) ^ (-((k : ℝ) + (j : ℝ))) * ((E k).ncard : ℝ) * ((E j).ncard : ℝ) else 0
        let A3 : ℕ → ℕ → ℝ := fun k j ↦
          if ¬((E j).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2) then
            32 * q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) *
              (2 : ℝ) ^ (-((k : ℝ) + (j : ℝ))) * ((E k).ncard : ℝ) *
              ((E j).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) else 0
        have hterm_split : ∀ k m : ℕ,
            term k (k + m) ≤ A1 k (k + m) + A2 k (k + m) + A3 k (k + m) := by
          intro k m
          have h1 := (hterm_le k m).trans
            (mul_le_mul_of_nonneg_left (hker_r2 (k + m)) (by positivity))
          refine h1.trans_eq ?_
          by_cases h1c : ((E (k + m)).ncard : ℝ) ≤ q ^ (((d : ℝ) - 2) / 2)
          · simp only [A1, A2, A3, h1c, ↓reduceIte, not_true_eq_false, false_and, add_zero]
            have hle2 : ((E (k + m)).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2) :=
              h1c.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
            rw [ite_eq_right_iff.2 fun h ↦ absurd hle2 h, add_zero, Real.rpow_add hq_pos]
            ring
          · by_cases h2c : ((E (k + m)).ncard : ℝ) ≤ q ^ ((d : ℝ) / 2)
            · simp only [A1, A2, A3, h1c, h2c, ↓reduceIte, not_false_eq_true, and_self,
                not_true_eq_false, zero_add, add_zero]
              rw [Real.rpow_add hq_pos]
              ring
            · simp only [A1, A2, A3, h1c, h2c, ↓reduceIte, not_false_eq_true, and_false, zero_add]
              have hq3 : q ^ (-(d - 1 : ℝ)) * q ^ (-(d : ℝ) + 1) =
                  q ^ (-(d - 1 : ℝ) + -((d : ℝ) - 1)) := by
                rw [← Real.rpow_add hq_pos]
                congr 1; ring
              calc 4 * q ^ (-(d - 1 : ℝ)) * (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                    ((E k).ncard : ℝ) *
                    (8 * q ^ (-(d : ℝ) + 1) *
                      ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)))
                  = 32 * (q ^ (-(d - 1 : ℝ)) * q ^ (-(d : ℝ) + 1)) *
                      (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ) *
                      ((E (k + m)).ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by ring
                _ = _ := by rw [hq3]
        have hsum_k : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-pR * (k : ℝ)) * ((E k).ncard : ℝ) ≤
            (2 : ℝ) ^ pR :=
          sum_two_neg_pow_mul_dyadicSlice_le hp_pos hg_sum N
        have hEk_le : ∀ j : ℕ, ((E j).ncard : ℝ) ≤ (2 : ℝ) ^ (pR * ((j : ℝ) + 1)) := fun j ↦
          dyadicSlice_ncard_le hp_pos hg_sum j
        have hA1_sum :
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A1 k (k + m) ≤
              48 * (2 : ℝ) ^ pR * ((2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))) * S1) *
                q ^ (-(2 * (d : ℝ) / pR)) :=
          sum_A1_bound hd6 hq_pos hEk_le hsum_k
        have hA2_sum :
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A2 k (k + m) ≤
              48 * (2 : ℝ) ^ pR * ((2 : ℝ) ^ (pR * (1 - ε)) * S2) * q ^ (-(2 * (d : ℝ) / pR)) :=
          sum_A2_bound hd6 hq_pos hEk_le hsum_k
        have hA3_sum :
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A3 k (k + m) ≤
              48 * (2 : ℝ) ^ pR * ((2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))) * S3) *
                q ^ (-(2 * (d : ℝ) / pR)) :=
          sum_A3_bound hd6 hq_pos hEk_le hsum_k
        have hsq_M : MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' d) ^ 2 ≤
            (Real.sqrt M * q ^ (-((d : ℝ) / pR))) ^ 2 := by
          have hpow_q : (q ^ (-((d : ℝ) / pR))) ^ 2 = q ^ (-(2 * (d : ℝ) / pR)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
            congr 1; ring
          rw [mul_pow, Real.sq_sqrt hM_pos.le, hpow_q]
          calc MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' d) ^ 2
              ≤ 2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) := hsymm_bound
            _ ≤ 2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
                  (A1 k (k + m) + A2 k (k + m) + A3 k (k + m)) := by
                gcongr with k hk m hm
                exact hterm_split k m
            _ = 2 * ((∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A1 k (k + m)) +
                  (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A2 k (k + m)) +
                  (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A3 k (k + m))) := by
                simp only [← Finset.sum_add_distrib]
            _ ≤ 2 * (48 * (2 : ℝ) ^ pR * ((2 : ℝ) ^ (pR * (((d : ℝ) - 3) / ((d : ℝ) - 1))) * S1) *
                    q ^ (-(2 * (d : ℝ) / pR)) +
                  48 * (2 : ℝ) ^ pR * ((2 : ℝ) ^ (pR * (1 - ε)) * S2) * q ^ (-(2 * (d : ℝ) / pR)) +
                  48 * (2 : ℝ) ^ pR * ((2 : ℝ) ^ (pR * (δ + ((d : ℝ) - 3) / ((d : ℝ) - 1))) * S3) *
                    q ^ (-(2 * (d : ℝ) / pR))) := by gcongr
            _ = M * q ^ (-(2 * (d : ℝ) / pR)) := by dsimp [M]; ring
        exact (sq_le_sq₀ MeasureTheory.lpNorm_nonneg (by positivity)).1 hsq_M
      calc MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
              (normCountMeasure F' d)
          ≤ MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (gDom x : ℂ))) rE
              (normCountMeasure F' d) := hdom_mono
        _ = 2 * MeasureTheory.lpNorm (averagingOp (diagQuadric a') gSum) rE
              (normCountMeasure F' d) := by
            have hsm2 : averagingOp (diagQuadric a') ((2 : ℂ) • gSum) =
                (2 : ℂ) • averagingOp (diagQuadric a') gSum := by
              ext x
              simp only [averagingOp_def, Pi.smul_apply, smul_eq_mul]
              rw [mul_left_comm]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              by_cases hy : y ∈ diagQuadric a' <;> simp [hy]
            rw [hgDom_eq, hsm2, lpNorm_normCountMeasure_const_smul]
            norm_num
        _ = 2 * MeasureTheory.lpNorm (normConv gSum Khat + normConv gSum 1) rE
              (normCountMeasure F' d) := by rw [hsplit_op]
        _ ≤ 2 * (MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' d) +
              MeasureTheory.lpNorm (normConv gSum 1) rE (normCountMeasure F' d)) := by
            gcongr
            exact lpNorm_normCountMeasure_add_le _ _ hrE_ge_one
        _ ≤ 2 * (Real.sqrt M * q ^ (-((d : ℝ) / pR)) + 2 * q ^ (-((d : ℝ) / pR))) := by
            gcongr
        _ = C * q ^ (-((d : ℝ) / pR)) := by dsimp [C]; ring
    calc MeasureTheory.lpNorm (averagingOp (diagQuadric a') f) rE (normCountMeasure F' d)
        ≤ MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (fAbs x : ℂ))) rE
            (normCountMeasure F' d) := hf_le_abs
      _ = cNorm * MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
            (normCountMeasure F' d) := by
          have hscale : averagingOp (diagQuadric a') (fun x ↦ (fAbs x : ℂ)) =
              (cNorm : ℂ) • averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ)) := by
            ext x
            simp only [averagingOp_def, Pi.smul_apply, smul_eq_mul]
            rw [mul_left_comm]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hy : y ∈ diagQuadric a'
            · simp only [Set.indicator_of_mem hy, g, Complex.ofReal_mul]
              have hc0 : (cNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcNorm_pos.ne'
              rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
            · simp [hy]
          rw [hscale, lpNorm_normCountMeasure_const_smul, Complex.norm_real,
            Real.norm_of_nonneg hcNorm_pos.le]
      _ ≤ cNorm * (C * (Fintype.card F' : ℝ) ^ (-((d : ℝ) / pR))) :=
          mul_le_mul_of_nonneg_left hgoal_g hcNorm_pos.le
      _ = C * (cNorm * (Fintype.card F' : ℝ) ^ (-((d : ℝ) / pR))) := by ring
      _ = C * MeasureTheory.lpNorm f pE (normCountMeasure F' d) := by
          congr 1
          rw [← hfAbs_lp, lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top]
          have hpE_toReal : pE.toReal = pR := ENNReal.toReal_ofReal hp_pos.le
          rw [hpE_toReal]
          have hsum_eq : (∑ x : Fin d → F', ‖(fAbs x : ℂ)‖ ^ pR) = Ssum := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [fAbs]
          have hcard_pow : ((Fintype.card F' : ℝ) ^ d)⁻¹ =
              (Fintype.card F' : ℝ) ^ (-(d : ℝ)) := by
            rw [← Real.rpow_natCast (Fintype.card F' : ℝ) d, Real.rpow_neg (Nat.cast_nonneg _)]
          rw [hsum_eq, Real.mul_rpow (by positivity) hSpos.le, hcard_pow,
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm cNorm]
          have hSsum_c : Ssum ^ pR⁻¹ = cNorm := rfl
          rw [hSsum_c]
          congr 2
          ring

end Papers.arxiv_1209_1220

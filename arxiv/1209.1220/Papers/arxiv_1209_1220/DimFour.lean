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
public import Papers.arxiv_1209_1220.HigherDim
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# Endpoint Averaging Estimate in Dimension `d = 4`

This module proves the sharp endpoint averaging inequality in
dimension `d = 4` via the 9-region dyadic decomposition `I_1, ..., I_9`, formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1209_1220.lpNorm_averagingOp_endpoint_dim4_le`: the endpoint averaging estimate
  `‖A_S f‖_{L^3(dx)} ≤ C_4 ‖f‖_{L^{6/5}(dx)}` in dimension `d = 4` (Theorem 4.1 `\label{res2}`).

## Source correspondence

* Section 4 (lines 377–488, Theorem 4.1 `\label{res2}`, equations `\label{6sam}`, regions
  `I_1`–`I_9`): all declarations in this module.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1209_1220

private lemma sum_geom_tail_five {s : ℝ} (hs : s < 0) (k m : ℕ) :
    ∑ t ∈ Finset.range m, (2 : ℝ) ^ (s * ((k + t : ℕ) : ℝ)) ≤
      (1 - (2 : ℝ) ^ s)⁻¹ * (2 : ℝ) ^ (s * (k : ℝ)) := by
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ s := Real.rpow_nonneg zero_le_two s
  have hr_lt_one : (2 : ℝ) ^ s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs
  have h1r_pos : 0 < 1 - (2 : ℝ) ^ s := sub_pos.2 hr_lt_one
  have hsplit : (∑ t ∈ Finset.range m, (2 : ℝ) ^ (s * ((k + t : ℕ) : ℝ))) =
      (2 : ℝ) ^ (s * (k : ℝ)) * ∑ t ∈ Finset.range m, ((2 : ℝ) ^ s) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hexp : s * ((k + t : ℕ) : ℝ) = s * (k : ℝ) + s * (t : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ s) t,
      ← Real.rpow_mul zero_le_two]
  rw [hsplit, geom_sum_eq hr_lt_one.ne]
  have hnum : 1 - ((2 : ℝ) ^ s) ^ m ≤ 1 := sub_le_self 1 (pow_nonneg hr_nonneg m)
  calc (2 : ℝ) ^ (s * (k : ℝ)) * ((((2 : ℝ) ^ s) ^ m - 1) / ((2 : ℝ) ^ s - 1))
      = (2 : ℝ) ^ (s * (k : ℝ)) * ((1 - ((2 : ℝ) ^ s) ^ m) / (1 - (2 : ℝ) ^ s)) := by
        congr 1; rw [← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ (2 : ℝ) ^ (s * (k : ℝ)) * (1 / (1 - (2 : ℝ) ^ s)) := by gcongr
    _ = (1 - (2 : ℝ) ^ s)⁻¹ * (2 : ℝ) ^ (s * (k : ℝ)) := by rw [one_div, mul_comm]

private lemma sum_symm_double_dim4 {N : ℕ} {a : ℕ → ℕ → ℝ}
    (ha : ∀ k j, 0 ≤ a k j) (hsym : ∀ k j, a k j = a j k) :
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
    refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.1 hj
      have hjN : j < N := Finset.mem_range.1 hj'.1
      rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := (Finset.mem_filter.1 hj₁).2
      have h2 := (Finset.mem_filter.1 hj₂).2
      omega
    · intro m hm
      have hm' := Finset.mem_range.1 hm
      refine ⟨k + m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.le_add_right _ _⟩,
        by omega⟩
    · intro j hj
      rw [Nat.add_sub_cancel' (Finset.mem_filter.1 hj).2]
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
      (fun k hk ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2.le⟩)
      (fun k _ _ ↦ ha j k)
  calc ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, a k j
      = ∑ k ∈ Finset.range N,
          ((∑ j ∈ (Finset.range N).filter (· < k), a k j) +
            ∑ j ∈ (Finset.range N).filter (k ≤ ·), a k j) := Finset.sum_congr rfl hsplit
    _ = (∑ k ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (· < k), a k j) +
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl hupper
    _ ≤ (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m)) +
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by gcongr
    _ = 2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), a k (k + m) := by ring

private lemma dim4_const_sum_bound (N : ℕ) (c : ℝ) (hc : c < 0) :
    ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), (2 : ℝ) ^ (c * ((k + m : ℕ) : ℝ)) ≤
      (1 - (2 : ℝ) ^ c)⁻¹ ^ 2 := by
  have hS_nn : 0 ≤ (1 - (2 : ℝ) ^ c)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hc).le)
  calc ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), (2 : ℝ) ^ (c * ((k + m : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range N, (1 - (2 : ℝ) ^ c)⁻¹ * (2 : ℝ) ^ (c * (k : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ sum_geom_tail_five hc k (N - k)
    _ = (1 - (2 : ℝ) ^ c)⁻¹ * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (c * ((0 + k : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
    _ ≤ (1 - (2 : ℝ) ^ c)⁻¹ * ((1 - (2 : ℝ) ^ c)⁻¹ * (2 : ℝ) ^ (c * ((0 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_geom_tail_five hc 0 N) hS_nn
    _ = (1 - (2 : ℝ) ^ c)⁻¹ ^ 2 := by simp [sq]

private lemma dim4_Ek_tail_bound {α₀ : Type*} {N : ℕ} {E : ℕ → Set α₀}
    (hsum_k : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(6 / 5 : ℝ) * (k : ℝ)) * ((E k).ncard : ℝ) ≤
      (2 : ℝ) ^ (6 / 5 : ℝ))
    {s : ℝ} (hs : s < 0) (hexp : -1 + s ≤ -(6 / 5 : ℝ)) {A : ℕ → ℕ → ℝ}
    (hA_le : ∀ k m : ℕ, A k (k + m) ≤
      (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) * (2 : ℝ) ^ (s * ((k + m : ℕ) : ℝ))) :
    ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A k (k + m) ≤
      (1 - (2 : ℝ) ^ s)⁻¹ * (2 : ℝ) ^ (6 / 5 : ℝ) := by
  let S : ℝ := (1 - (2 : ℝ) ^ s)⁻¹
  have hS_nn : 0 ≤ S :=
    inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs).le)
  calc ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A k (k + m)
      ≤ ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
          ((2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) * (2 : ℝ) ^ (s * ((k + m : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ hA_le k m
    _ = ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
          ∑ m ∈ Finset.range (N - k), (2 : ℝ) ^ (s * ((k + m : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
          (S * (2 : ℝ) ^ (s * (k : ℝ)))) := by
        gcongr with k
        exact sum_geom_tail_five hs k (N - k)
    _ = S * ∑ k ∈ Finset.range N, (2 : ℝ) ^ ((-1 + s) * (k : ℝ)) * ((E k).ncard : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h2k : (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (s * (k : ℝ)) =
            (2 : ℝ) ^ ((-1 + s) * (k : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]
          congr 1; ring
        calc (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) * (S * (2 : ℝ) ^ (s * (k : ℝ)))
            = S * (((2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (s * (k : ℝ))) * ((E k).ncard : ℝ)) := by
              ring
          _ = _ := by rw [h2k]
    _ ≤ S * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(6 / 5 : ℝ) * (k : ℝ)) * ((E k).ncard : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hS_nn
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))
    _ ≤ S * (2 : ℝ) ^ (6 / 5 : ℝ) := mul_le_mul_of_nonneg_left hsum_k hS_nn

private noncomputable def dim4_f6 (q c : ℝ) : ℝ :=
  if c ≤ q then 12 * q ^ (-19 / 6 : ℝ) * c ^ (5 / 6 : ℝ)
  else if c ≤ q ^ (2 : ℝ) then 12 * q ^ (-10 / 3 : ℝ) * c
  else 8 * q ^ (-3 : ℝ) * c ^ (5 / 6 : ℝ)

private noncomputable def dim4_f2 (q c : ℝ) : ℝ :=
  if c ≤ q then 12 * q ^ (-7 / 2 : ℝ) * c ^ (1 / 2 : ℝ)
  else if c ≤ q ^ (2 : ℝ) then 12 * q ^ (-4 : ℝ) * c
  else 8 * q ^ (-3 : ℝ) * c ^ (1 / 2 : ℝ)

private lemma dim4_f6_nonneg {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) : 0 ≤ dim4_f6 q c := by
  dsimp [dim4_f6]; split_ifs <;> positivity

private lemma dim4_f2_nonneg {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) : 0 ≤ dim4_f2 q c := by
  dsimp [dim4_f2]; split_ifs <;> positivity

private lemma dim4_f6_mul_19_6_le {q : ℝ} (hq1 : 1 ≤ q) {n : ℕ} :
    q ^ (19 / 6 : ℝ) * dim4_f6 q (n : ℝ) ≤ 12 * (n : ℝ) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  dsimp [dim4_f6]
  split_ifs with h1 h2
  · have hq0 : q ^ (19 / 6 : ℝ) * q ^ (-19 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add hq_pos]; norm_num
    have hn_le : (n : ℝ) ^ (5 / 6 : ℝ) ≤ (n : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [Real.zero_rpow]
      · calc (n : ℝ) ^ (5 / 6 : ℝ)
            ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0))
                (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
    calc q ^ (19 / 6 : ℝ) * (12 * q ^ (-19 / 6 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ))
        = 12 * (q ^ (19 / 6 : ℝ) * q ^ (-19 / 6 : ℝ)) * (n : ℝ) ^ (5 / 6 : ℝ) := by ring
      _ = 12 * (n : ℝ) ^ (5 / 6 : ℝ) := by rw [hq0, mul_one]
      _ ≤ 12 * (n : ℝ) := mul_le_mul_of_nonneg_left hn_le (by norm_num)
  · have hqm : q ^ (19 / 6 : ℝ) * q ^ (-10 / 3 : ℝ) = q ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hqle : q ^ (-1 / 6 : ℝ) ≤ 1 := by
      calc q ^ (-1 / 6 : ℝ) ≤ (1 : ℝ) ^ (-1 / 6 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hq1 (by norm_num)
        _ = 1 := Real.one_rpow _
    calc q ^ (19 / 6 : ℝ) * (12 * q ^ (-10 / 3 : ℝ) * (n : ℝ))
        = 12 * q ^ (-1 / 6 : ℝ) * (n : ℝ) := by rw [← hqm]; ring
      _ ≤ 12 * 1 * (n : ℝ) := by gcongr
      _ = 12 * (n : ℝ) := by ring
  · have hn_pos : (0 : ℝ) < n :=
      lt_of_le_of_lt (Real.rpow_nonneg hq_pos.le _) (lt_of_not_ge h2)
    have hqm : q ^ (19 / 6 : ℝ) * q ^ (-3 : ℝ) = q ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hn_eq : (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) := by
      calc (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + (-1 / 6)) := by congr 1; norm_num
        _ = (n : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hq_n : q ^ (1 / 6 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) ≤ 1 := by
      have hgt : q ^ (2 : ℝ) ≤ (n : ℝ) := (lt_of_not_ge h2).le
      have hn1 : (n : ℝ) ^ (-1 / 6 : ℝ) ≤ (q ^ (2 : ℝ)) ^ (-1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq_pos _) hgt (by norm_num)
      have hn2 : (q ^ (2 : ℝ)) ^ (-1 / 6 : ℝ) = q ^ (-1 / 3 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      have hn3 : q ^ (-1 / 3 : ℝ) ≤ q ^ (-1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      calc q ^ (1 / 6 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ)
          ≤ q ^ (1 / 6 : ℝ) * q ^ (-1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left (hn1.trans (hn2 ▸ hn3)) (Real.rpow_nonneg hq_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hq_pos]; norm_num
    calc q ^ (19 / 6 : ℝ) * (8 * q ^ (-3 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ))
        = 8 * (n : ℝ) * (q ^ (1 / 6 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ)) := by
          rw [← hqm, hn_eq]; ring
      _ ≤ 8 * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_n (by positivity)
      _ ≤ 12 * (n : ℝ) := by linarith

private lemma dim4_f6_mul_10_3_le {q : ℝ} (hq1 : 1 ≤ q) {n : ℕ} (hgt : ¬(n : ℝ) ≤ q) :
    q ^ (10 / 3 : ℝ) * dim4_f6 q (n : ℝ) ≤ 12 * (n : ℝ) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  dsimp [dim4_f6]
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hgt]
  split_ifs with h2
  · have hq0 : q ^ (10 / 3 : ℝ) * q ^ (-10 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hq_pos]; norm_num
    exact le_of_eq <| calc q ^ (10 / 3 : ℝ) * (12 * q ^ (-10 / 3 : ℝ) * (n : ℝ))
        = 12 * (q ^ (10 / 3 : ℝ) * q ^ (-10 / 3 : ℝ)) * (n : ℝ) := by ring
      _ = 12 * (n : ℝ) := by rw [hq0, mul_one]
  · have hn_pos : (0 : ℝ) < n :=
      lt_of_le_of_lt (Real.rpow_nonneg hq_pos.le _) (lt_of_not_ge h2)
    have hqm : q ^ (10 / 3 : ℝ) * q ^ (-3 : ℝ) = q ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hn_eq : (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) := by
      calc (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + (-1 / 6)) := by congr 1; norm_num
        _ = (n : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hq_n : q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) ≤ 1 := by
      have hgt2 : q ^ (2 : ℝ) ≤ (n : ℝ) := (lt_of_not_ge h2).le
      have hn1 : (n : ℝ) ^ (-1 / 6 : ℝ) ≤ (q ^ (2 : ℝ)) ^ (-1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq_pos _) hgt2 (by norm_num)
      have hn2 : (q ^ (2 : ℝ)) ^ (-1 / 6 : ℝ) = q ^ (-1 / 3 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      calc q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ)
          ≤ q ^ (1 / 3 : ℝ) * q ^ (-1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (hn2 ▸ hn1) (Real.rpow_nonneg hq_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hq_pos]; norm_num
    calc q ^ (10 / 3 : ℝ) * (8 * q ^ (-3 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ))
        = 8 * (n : ℝ) * (q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ)) := by
          rw [← hqm, hn_eq]; ring
      _ ≤ 8 * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_n (by positivity)
      _ ≤ 12 * (n : ℝ) := by linarith

private lemma dim4_f2_mul_7_2_le {q : ℝ} (hq_pos : 0 < q) {n : ℕ} (hgt : ¬(n : ℝ) ≤ q) :
    q ^ (7 / 2 : ℝ) * dim4_f2 q (n : ℝ) ≤ 12 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt hq_pos.le (lt_of_not_ge hgt)
  dsimp [dim4_f2]
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hgt]
  split_ifs with h2
  · have hqm : q ^ (7 / 2 : ℝ) * q ^ (-4 : ℝ) = q ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hn_eq : (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hq_n : q ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := by
      have hn1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (q ^ (2 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hn_pos.le h2 (by norm_num)
      have hn2 : (q ^ (2 : ℝ)) ^ (1 / 4 : ℝ) = q ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      calc q ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          ≤ q ^ (-1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hn2 ▸ hn1) (Real.rpow_nonneg hq_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hq_pos]; norm_num
    calc q ^ (7 / 2 : ℝ) * (12 * q ^ (-4 : ℝ) * (n : ℝ))
        = 12 * (n : ℝ) ^ (3 / 4 : ℝ) * (q ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [← hqm]; nth_rw 1 [hn_eq]; ring
      _ ≤ 12 * (n : ℝ) ^ (3 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_n (by positivity)
      _ = 12 * (n : ℝ) ^ (3 / 4 : ℝ) := mul_one _
  · have hqm : q ^ (7 / 2 : ℝ) * q ^ (-3 : ℝ) = q ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hn_eq : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hq_n : q ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
      have hgt2 : q ^ (2 : ℝ) ≤ (n : ℝ) := (lt_of_not_ge h2).le
      have hn1 : (n : ℝ) ^ (-1 / 4 : ℝ) ≤ (q ^ (2 : ℝ)) ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq_pos _) hgt2 (by norm_num)
      have hn2 : (q ^ (2 : ℝ)) ^ (-1 / 4 : ℝ) = q ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      calc q ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ)
          ≤ q ^ (1 / 2 : ℝ) * q ^ (-1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hn2 ▸ hn1) (Real.rpow_nonneg hq_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hq_pos]; norm_num
    calc q ^ (7 / 2 : ℝ) * (8 * q ^ (-3 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
        = 8 * (n : ℝ) ^ (3 / 4 : ℝ) * (q ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ)) := by
          rw [← hqm, hn_eq]; ring
      _ ≤ 8 * (n : ℝ) ^ (3 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_n (by positivity)
      _ ≤ 12 * (n : ℝ) ^ (3 / 4 : ℝ) := by
          have : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hn_pos.le _
          linarith

private lemma dim4_f2_mul_10_3_le {q : ℝ} (hq_pos : 0 < q) {n : ℕ} (hgt : ¬(n : ℝ) ≤ q) :
    q ^ (10 / 3 : ℝ) * dim4_f2 q (n : ℝ) ≤ 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt hq_pos.le (lt_of_not_ge hgt)
  dsimp [dim4_f2]
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hgt]
  split_ifs with h2
  · have hqm : q ^ (10 / 3 : ℝ) * q ^ (-4 : ℝ) = q ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hn_eq : (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hq_n : q ^ (-2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ 1 := by
      have hn1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (q ^ (2 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hn_pos.le h2 (by norm_num)
      have hn2 : (q ^ (2 : ℝ)) ^ (1 / 3 : ℝ) = q ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      calc q ^ (-2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
          ≤ q ^ (-2 / 3 : ℝ) * q ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (hn2 ▸ hn1) (Real.rpow_nonneg hq_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hq_pos]; norm_num
    calc q ^ (10 / 3 : ℝ) * (12 * q ^ (-4 : ℝ) * (n : ℝ))
        = 12 * (n : ℝ) ^ (2 / 3 : ℝ) * (q ^ (-2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
          rw [← hqm]; nth_rw 1 [hn_eq]; ring
      _ ≤ 12 * (n : ℝ) ^ (2 / 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_n (by positivity)
      _ = 12 * (n : ℝ) ^ (2 / 3 : ℝ) := mul_one _
  · have hqm : q ^ (10 / 3 : ℝ) * q ^ (-3 : ℝ) = q ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hn_eq : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hq_n : q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ) ≤ 1 := by
      have hgt2 : q ^ (2 : ℝ) ≤ (n : ℝ) := (lt_of_not_ge h2).le
      have hn1 : (n : ℝ) ^ (-1 / 6 : ℝ) ≤ (q ^ (2 : ℝ)) ^ (-1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq_pos _) hgt2 (by norm_num)
      have hn2 : (q ^ (2 : ℝ)) ^ (-1 / 6 : ℝ) = q ^ (-1 / 3 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      calc q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ)
          ≤ q ^ (1 / 3 : ℝ) * q ^ (-1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (hn2 ▸ hn1) (Real.rpow_nonneg hq_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hq_pos]; norm_num
    calc q ^ (10 / 3 : ℝ) * (8 * q ^ (-3 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
        = 8 * (n : ℝ) ^ (2 / 3 : ℝ) * (q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 6 : ℝ)) := by
          rw [← hqm, hn_eq]; ring
      _ ≤ 8 * (n : ℝ) ^ (2 / 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_n (by positivity)
      _ ≤ 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
          have : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn_pos.le _
          linarith

private lemma dim4_I1_to_I9_sum_bound {F : Type*} [Field F] [Fintype F]
    {N : ℕ} {E : ℕ → Set (Fin 4 → F)}
    (hEk_le : ∀ j : ℕ, ((E j).ncard : ℝ) ≤ (2 : ℝ) ^ ((6 / 5 : ℝ) * ((j : ℝ) + 1)))
    (hsum_k : ∑ k ∈ Finset.range N,
      (2 : ℝ) ^ (-(6 / 5 : ℝ) * (k : ℝ)) * ((E k).ncard : ℝ) ≤ (2 : ℝ) ^ (6 / 5 : ℝ)) :
    let q : ℝ := Fintype.card F
    q ^ (20 / 3 : ℝ) * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
        (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
          dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ) ≤
      144 * ((2 : ℝ) ^ (9 / 5 : ℝ) * (1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ +
        (2 : ℝ) ^ (19 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 10 : ℝ))⁻¹ ^ 2 +
        (2 : ℝ) ^ (2 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹) := by
  intro q
  have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have hEk_nn : ∀ j : ℕ, (0 : ℝ) ≤ (E j).ncard := fun _ ↦ Nat.cast_nonneg _
  let term : ℕ → ℕ → ℝ := fun k j ↦
    q ^ (20 / 3 : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + (j : ℝ))) *
      dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E j).ncard : ℝ)
  let R_j1 : ℕ → ℕ → ℝ := fun k j ↦ if ((E j).ncard : ℝ) ≤ q then term k j else 0
  let R_k1_jgt : ℕ → ℕ → ℝ :=
    fun k j ↦ if ((E k).ncard : ℝ) ≤ q ∧ ¬((E j).ncard : ℝ) ≤ q then term k j else 0
  let R_both_gt : ℕ → ℕ → ℝ :=
    fun k j ↦ if ¬((E k).ncard : ℝ) ≤ q ∧ ¬((E j).ncard : ℝ) ≤ q then term k j else 0
  have hterm_split : ∀ k j : ℕ, term k j = R_j1 k j + R_k1_jgt k j + R_both_gt k j := by
    intro k j
    dsimp [R_j1, R_k1_jgt, R_both_gt]
    by_cases hk : ((E k).ncard : ℝ) ≤ q <;> by_cases hj : ((E j).ncard : ℝ) ≤ q <;>
      simp [hk, hj]
  have hsum_R_j1 : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_j1 k (k + m) ≤
      144 * (2 : ℝ) ^ (9 / 5 : ℝ) * (1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ := by
    let A : ℕ → ℕ → ℝ := fun k j ↦ R_j1 k j / (144 * (2 : ℝ) ^ (3 / 5 : ℝ))
    have hA_le : ∀ k m : ℕ, A k (k + m) ≤
        (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
          (2 : ℝ) ^ ((-2 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
      intro k m
      dsimp [A, R_j1]
      split_ifs with hj
      · dsimp [term]
        have hq_split : q ^ (20 / 3 : ℝ) = q ^ (19 / 6 : ℝ) * q ^ (7 / 2 : ℝ) := by
          rw [← Real.rpow_add hq_pos]; congr 1; norm_num
        have h6 := dim4_f6_mul_19_6_le hq1 (n := (E k).ncard)
        have h2 : q ^ (7 / 2 : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ) =
            12 * ((E (k + m)).ncard : ℝ) ^ (1 / 2 : ℝ) := by
          dsimp [dim4_f2]; rw [ite_eq_left_iff.2 fun h ↦ absurd hj h]
          have hq0 : q ^ (7 / 2 : ℝ) * q ^ (-7 / 2 : ℝ) = 1 := by
            rw [← Real.rpow_add hq_pos, show (7 / 2 : ℝ) + -7 / 2 = 0 by norm_num, Real.rpow_zero]
          calc q ^ (7 / 2 : ℝ) * (12 * q ^ (-7 / 2 : ℝ) * ((E (k + m)).ncard : ℝ) ^ (1 / 2 : ℝ))
              = 12 * (q ^ (7 / 2 : ℝ) * q ^ (-7 / 2 : ℝ)) *
                  ((E (k + m)).ncard : ℝ) ^ (1 / 2 : ℝ) := by ring
            _ = _ := by rw [hq0, mul_one]
        have hEj : ((E (k + m)).ncard : ℝ) ^ (1 / 2 : ℝ) ≤
            (2 : ℝ) ^ (3 / 5 : ℝ) * (2 : ℝ) ^ ((3 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
          calc ((E (k + m)).ncard : ℝ) ^ (1 / 2 : ℝ)
              ≤ ((2 : ℝ) ^ ((6 / 5 : ℝ) * (((k + m : ℕ) : ℝ) + 1))) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (hEk_nn _) (hEk_le (k + m)) (by norm_num)
            _ = (2 : ℝ) ^ ((3 / 5 : ℝ) + (3 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
                rw [← Real.rpow_mul zero_le_two]; congr 1; ring
            _ = _ := Real.rpow_add zero_lt_two _ _
        have h2pow : (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
            (2 : ℝ) ^ ((3 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) =
            (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ ((-2 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
        have hdiv : (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) ≠ 0 := by positivity
        calc q ^ (20 / 3 : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
              dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ) /
              (144 * (2 : ℝ) ^ (3 / 5 : ℝ))
            = (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (q ^ (19 / 6 : ℝ) * dim4_f6 q _) *
                (q ^ (7 / 2 : ℝ) * dim4_f2 q _) / (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) := by
              rw [hq_split]; ring
          _ ≤ (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (12 * ((E k).ncard : ℝ)) *
                (12 * ((E (k + m)).ncard : ℝ) ^ (1 / 2 : ℝ)) /
                (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) := by
              rw [h2]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg zero_le_two _)) (by positivity))
                (by positivity)
          _ ≤ (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (12 * ((E k).ncard : ℝ)) *
                (12 * ((2 : ℝ) ^ (3 / 5 : ℝ) * (2 : ℝ) ^ ((3 / 5 : ℝ) * ((k + m : ℕ) : ℝ)))) /
                (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) := by gcongr
          _ = (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) *
                (((2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                  (2 : ℝ) ^ ((3 / 5 : ℝ) * ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ)) /
                (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) := by ring
          _ = _ := by rw [h2pow, mul_div_cancel_left₀ _ hdiv]; ring
      · rw [zero_div]; positivity
    have hA_sum := dim4_Ek_tail_bound hsum_k (s := -2 / 5) (by norm_num) (by norm_num) hA_le
    calc ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_j1 k (k + m)
        = (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) *
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A k (k + m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [A]; rw [mul_div_cancel₀ _ (by positivity)]
      _ ≤ (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) *
            ((1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ * (2 : ℝ) ^ (6 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_sum (by positivity)
      _ = 144 * (2 : ℝ) ^ (9 / 5 : ℝ) * (1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ := by
          have h2eq : (2 : ℝ) ^ (3 / 5 : ℝ) * (2 : ℝ) ^ (6 / 5 : ℝ) = (2 : ℝ) ^ (9 / 5 : ℝ) := by
            rw [← Real.rpow_add zero_lt_two]; norm_num
          calc (144 * (2 : ℝ) ^ (3 / 5 : ℝ)) *
                ((1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ * (2 : ℝ) ^ (6 / 5 : ℝ))
              = 144 * ((2 : ℝ) ^ (3 / 5 : ℝ) * (2 : ℝ) ^ (6 / 5 : ℝ)) *
                  (1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ := by ring
            _ = _ := by rw [h2eq]
  have hsum_R_k1_jgt : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_k1_jgt k (k + m) ≤
      144 * (2 : ℝ) ^ (19 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 10 : ℝ))⁻¹ ^ 2 := by
    let A : ℕ → ℕ → ℝ := fun k j ↦ R_k1_jgt k j / (144 * (2 : ℝ) ^ (19 / 10 : ℝ))
    have hA_le : ∀ k m : ℕ, A k (k + m) ≤ (2 : ℝ) ^ ((-1 / 10 : ℝ) * ((k + m : ℕ) : ℝ)) := by
      intro k m
      dsimp [A, R_k1_jgt]
      split_ifs with hkj
      · dsimp [term]
        have hq_split : q ^ (20 / 3 : ℝ) = q ^ (19 / 6 : ℝ) * q ^ (7 / 2 : ℝ) := by
          rw [← Real.rpow_add hq_pos]; congr 1; norm_num
        have h6 : q ^ (19 / 6 : ℝ) * dim4_f6 q ((E k).ncard : ℝ) =
            12 * ((E k).ncard : ℝ) ^ (5 / 6 : ℝ) := by
          dsimp [dim4_f6]; rw [ite_eq_left_iff.2 fun h ↦ absurd hkj.1 h]
          have hq0 : q ^ (19 / 6 : ℝ) * q ^ (-19 / 6 : ℝ) = 1 := by
            rw [← Real.rpow_add hq_pos, show (19 / 6 : ℝ) + -19 / 6 = 0 by norm_num, Real.rpow_zero]
          calc q ^ (19 / 6 : ℝ) * (12 * q ^ (-19 / 6 : ℝ) * ((E k).ncard : ℝ) ^ (5 / 6 : ℝ))
              = 12 * (q ^ (19 / 6 : ℝ) * q ^ (-19 / 6 : ℝ)) *
                  ((E k).ncard : ℝ) ^ (5 / 6 : ℝ) := by ring
            _ = _ := by rw [hq0, mul_one]
        have h2 := dim4_f2_mul_7_2_le hq_pos hkj.2
        have hEk56 : (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) ^ (5 / 6 : ℝ) ≤ 2 := by
          have hE56 : ((E k).ncard : ℝ) ^ (5 / 6 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + 1) := by
            calc ((E k).ncard : ℝ) ^ (5 / 6 : ℝ)
                ≤ ((2 : ℝ) ^ ((6 / 5 : ℝ) * ((k : ℝ) + 1))) ^ (5 / 6 : ℝ) :=
                  Real.rpow_le_rpow (hEk_nn _) (hEk_le k) (by norm_num)
              _ = (2 : ℝ) ^ ((k : ℝ) + 1) := by
                  rw [← Real.rpow_mul zero_le_two]; congr 1; ring
          calc (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) ^ (5 / 6 : ℝ)
              ≤ (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ ((k : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hE56 (Real.rpow_nonneg zero_le_two _)
            _ = 2 := by
                rw [← Real.rpow_add zero_lt_two, show -(k : ℝ) + ((k : ℝ) + 1) = 1 by ring,
                  Real.rpow_one]
        have hEj34 : ((E (k + m)).ncard : ℝ) ^ (3 / 4 : ℝ) ≤
            (2 : ℝ) ^ (9 / 10 : ℝ) * (2 : ℝ) ^ ((9 / 10 : ℝ) * ((k + m : ℕ) : ℝ)) := by
          calc ((E (k + m)).ncard : ℝ) ^ (3 / 4 : ℝ)
              ≤ ((2 : ℝ) ^ ((6 / 5 : ℝ) * (((k + m : ℕ) : ℝ) + 1))) ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow (hEk_nn _) (hEk_le (k + m)) (by norm_num)
            _ = (2 : ℝ) ^ ((9 / 10 : ℝ) + (9 / 10 : ℝ) * ((k + m : ℕ) : ℝ)) := by
                rw [← Real.rpow_mul zero_le_two]; congr 1; ring
            _ = _ := Real.rpow_add zero_lt_two _ _
        have h2c : (2 : ℝ) * (2 : ℝ) ^ (9 / 10 : ℝ) = (2 : ℝ) ^ (19 / 10 : ℝ) := by
          nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_add zero_lt_two]; norm_num
        have h2e : (2 : ℝ) ^ (-((k + m : ℕ) : ℝ)) *
            (2 : ℝ) ^ ((9 / 10 : ℝ) * ((k + m : ℕ) : ℝ)) =
            (2 : ℝ) ^ ((-1 / 10 : ℝ) * ((k + m : ℕ) : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        have h2pow_k : (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) =
            (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-((k + m : ℕ) : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        have hdiv : (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) ≠ 0 := by positivity
        calc q ^ (20 / 3 : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
              dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ) /
              (144 * (2 : ℝ) ^ (19 / 10 : ℝ))
            = (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (q ^ (19 / 6 : ℝ) * dim4_f6 q _) *
                (q ^ (7 / 2 : ℝ) * dim4_f2 q _) / (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) := by
              rw [hq_split]; ring
          _ ≤ (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (12 * ((E k).ncard : ℝ) ^ (5 / 6 : ℝ)) *
                (12 * ((E (k + m)).ncard : ℝ) ^ (3 / 4 : ℝ)) /
                (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) := by
              rw [h6]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
                (by positivity)
          _ = 144 * ((2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) ^ (5 / 6 : ℝ)) *
                (2 : ℝ) ^ (-((k + m : ℕ) : ℝ)) * ((E (k + m)).ncard : ℝ) ^ (3 / 4 : ℝ) /
                (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) := by rw [h2pow_k]; ring
          _ ≤ 144 * 2 * (2 : ℝ) ^ (-((k + m : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (9 / 10 : ℝ) * (2 : ℝ) ^ ((9 / 10 : ℝ) * ((k + m : ℕ) : ℝ))) /
                (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) := by gcongr
          _ = (144 * (2 * (2 : ℝ) ^ (9 / 10 : ℝ))) *
                ((2 : ℝ) ^ (-((k + m : ℕ) : ℝ)) * (2 : ℝ) ^ ((9 / 10 : ℝ) * ((k + m : ℕ) : ℝ))) /
                (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) := by ring
          _ = _ := by rw [h2c, h2e, mul_div_cancel_left₀ _ hdiv]
      · rw [zero_div]; positivity
    have hsum := dim4_const_sum_bound N (-1 / 10 : ℝ) (by norm_num)
    calc ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_k1_jgt k (k + m)
        = (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) *
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A k (k + m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [A]; rw [mul_div_cancel₀ _ (by positivity)]
      _ ≤ (144 * (2 : ℝ) ^ (19 / 10 : ℝ)) *
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
              (2 : ℝ) ^ ((-1 / 10 : ℝ) * ((k + m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun m _ ↦ hA_le k m) (by positivity)
      _ ≤ 144 * (2 : ℝ) ^ (19 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 10 : ℝ))⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsum_R_both_gt : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_both_gt k (k + m) ≤
      144 * (2 : ℝ) ^ (2 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹ := by
    let A : ℕ → ℕ → ℝ := fun k j ↦ R_both_gt k j / (144 * (2 : ℝ) ^ (4 / 5 : ℝ))
    have hA_le : ∀ k m : ℕ, A k (k + m) ≤
        (2 : ℝ) ^ (-(k : ℝ)) * ((E k).ncard : ℝ) *
          (2 : ℝ) ^ ((-1 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
      intro k m
      dsimp [A, R_both_gt]
      split_ifs with hkj
      · dsimp [term]
        have hq_split : q ^ (20 / 3 : ℝ) = q ^ (10 / 3 : ℝ) * q ^ (10 / 3 : ℝ) := by
          rw [← Real.rpow_add hq_pos]; congr 1; norm_num
        have h6 := dim4_f6_mul_10_3_le hq1 hkj.1
        have h2 := dim4_f2_mul_10_3_le hq_pos hkj.2
        have hEj23 : ((E (k + m)).ncard : ℝ) ^ (2 / 3 : ℝ) ≤
            (2 : ℝ) ^ (4 / 5 : ℝ) * (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
          calc ((E (k + m)).ncard : ℝ) ^ (2 / 3 : ℝ)
              ≤ ((2 : ℝ) ^ ((6 / 5 : ℝ) * (((k + m : ℕ) : ℝ) + 1))) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow (hEk_nn _) (hEk_le (k + m)) (by norm_num)
            _ = (2 : ℝ) ^ ((4 / 5 : ℝ) + (4 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
                rw [← Real.rpow_mul zero_le_two]; congr 1; ring
            _ = _ := Real.rpow_add zero_lt_two _ _
        have h2pow : (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
            (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) =
            (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ ((-1 / 5 : ℝ) * ((k + m : ℕ) : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
        have hdiv : (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) ≠ 0 := by positivity
        calc q ^ (20 / 3 : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
              dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ) /
              (144 * (2 : ℝ) ^ (4 / 5 : ℝ))
            = (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (q ^ (10 / 3 : ℝ) * dim4_f6 q _) *
                (q ^ (10 / 3 : ℝ) * dim4_f2 q _) / (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) := by
              rw [hq_split]; ring
          _ ≤ (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (12 * ((E k).ncard : ℝ)) *
                (12 * ((E (k + m)).ncard : ℝ) ^ (2 / 3 : ℝ)) /
                (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) := by
              refine div_le_div_of_nonneg_right (mul_le_mul
                (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg zero_le_two _)) h2
                (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (dim4_f2_nonneg hq_pos.le (hEk_nn _)))
                (by positivity)) (by positivity)
          _ ≤ (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) * (12 * ((E k).ncard : ℝ)) *
                (12 * ((2 : ℝ) ^ (4 / 5 : ℝ) * (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k + m : ℕ) : ℝ)))) /
                (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) := by gcongr
          _ = (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) *
                (((2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                  (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k + m : ℕ) : ℝ))) * ((E k).ncard : ℝ)) /
                (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) := by ring
          _ = _ := by rw [h2pow, mul_div_cancel_left₀ _ hdiv]; ring
      · rw [zero_div]; positivity
    have hA_sum := dim4_Ek_tail_bound hsum_k (s := -1 / 5) (by norm_num) (by norm_num) hA_le
    calc ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_both_gt k (k + m)
        = (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) *
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), A k (k + m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [A]; rw [mul_div_cancel₀ _ (by positivity)]
      _ ≤ (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) *
            ((1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹ * (2 : ℝ) ^ (6 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_sum (by positivity)
      _ = 144 * (2 : ℝ) ^ (2 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹ := by
          have h2eq : (2 : ℝ) ^ (4 / 5 : ℝ) * (2 : ℝ) ^ (6 / 5 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
            rw [← Real.rpow_add zero_lt_two]; norm_num
          calc (144 * (2 : ℝ) ^ (4 / 5 : ℝ)) *
                ((1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹ * (2 : ℝ) ^ (6 / 5 : ℝ))
              = 144 * ((2 : ℝ) ^ (4 / 5 : ℝ) * (2 : ℝ) ^ (6 / 5 : ℝ)) *
                  (1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹ := by ring
            _ = _ := by rw [h2eq]
  have hsum_eq : q ^ (20 / 3 : ℝ) * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
      (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
        dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ) =
      (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_j1 k (k + m)) +
        (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_k1_jgt k (k + m)) +
        (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), R_both_gt k (k + m)) := by
    rw [Finset.mul_sum]
    have hL : (∑ k ∈ Finset.range N, q ^ (20 / 3 : ℝ) * ∑ m ∈ Finset.range (N - k),
        (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
          dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ)) =
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [term]; ring
    rw [hL]
    simp_rw [hterm_split, Finset.sum_add_distrib]
  rw [hsum_eq]
  linarith [hsum_R_j1, hsum_R_k1_jgt, hsum_R_both_gt]

/-- Endpoint averaging estimate in dimension `d = 4`:
`‖averagingOp (diagQuadric a) f‖_{L^3(dx)} ≤ C_4 ‖f‖_{L^{6/5}(dx)}`. -/
theorem lpNorm_averagingOp_endpoint_dim4_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (a : Fin 4 → F), (∀ i, a i ≠ 0) →
        ∀ (f : (Fin 4 → F) → ℂ),
          MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) 3 (normCountMeasure F 4) ≤
            C * MeasureTheory.lpNorm f (ENNReal.ofReal (6 / 5 : ℝ)) (normCountMeasure F 4) := by
  classical
  let pR : ℝ := 6 / 5
  let pE : ℝ≥0∞ := ENNReal.ofReal pR
  let rE : ℝ≥0∞ := 3
  let M : ℝ := 288 * ((2 : ℝ) ^ (9 / 5 : ℝ) * (1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ +
    (2 : ℝ) ^ (19 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 10 : ℝ))⁻¹ ^ 2 +
    (2 : ℝ) ^ (2 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹)
  have hM_pos : 0 < M := by
    have h1 : 0 < (1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ :=
      inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))
    have h2 : 0 < (1 - (2 : ℝ) ^ (-1 / 10 : ℝ))⁻¹ ^ 2 :=
      sq_pos_of_pos
        (inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))))
    have h3 : 0 < (1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹ :=
      inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))
    positivity
  let C : ℝ := 2 * (Real.sqrt M + 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun F' _ _ hF' a' ha' f ↦ ?_⟩
  have hp_pos : (0 : ℝ) < pR := by norm_num [pR]
  have hpE_ge_one : 1 ≤ pE := by
    dsimp [pE, pR]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hrE_ge_one : (1 : ℝ≥0∞) ≤ rE := by norm_num [rE]
  have hpE_ne_zero : pE ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hpE_ne_top : pE ≠ ∞ := ENNReal.ofReal_ne_top
  let fAbs : (Fin 4 → F') → ℝ := fun x ↦ ‖f x‖
  have hf_le_abs :
      MeasureTheory.lpNorm (averagingOp (diagQuadric a') f) rE (normCountMeasure F' 4) ≤
        MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (fAbs x : ℂ))) rE
          (normCountMeasure F' 4) :=
    lpNorm_averagingOp_le_of_norm_le (diagQuadric a') f fAbs (fun _ ↦ le_rfl) rE
  have hfAbs_lp : MeasureTheory.lpNorm (fun x ↦ (fAbs x : ℂ)) pE (normCountMeasure F' 4) =
      MeasureTheory.lpNorm f pE (normCountMeasure F' 4) := by
    rw [lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top,
      lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [fAbs]
  let Ssum : ℝ := ∑ x : Fin 4 → F', (fAbs x) ^ pR
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) pR) :
      0 ≤ Ssum) with hS0 | hSpos
  · have hf0 : ∀ x, f x = 0 := fun x ↦ by
      have hterm0 : (fAbs x) ^ pR = 0 := by
        have hle := Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (norm_nonneg (f y)) pR)
          (Finset.mem_univ x)
        have hge : 0 ≤ (fAbs x) ^ pR := Real.rpow_nonneg (norm_nonneg (f x)) pR
        linarith
      by_contra hne
      have hpos : 0 < (fAbs x) ^ pR := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) pR
      linarith
    have havg0 : averagingOp (diagQuadric a') f = 0 := by
      ext x
      simp [averagingOp_def, hf0]
    rw [havg0, MeasureTheory.lpNorm_zero]
    exact mul_nonneg hC_pos.le MeasureTheory.lpNorm_nonneg
  · let cNorm : ℝ := Ssum ^ pR⁻¹
    have hcNorm_pos : 0 < cNorm := Real.rpow_pos_of_pos hSpos _
    let g : (Fin 4 → F') → ℝ := fun x ↦ cNorm⁻¹ * fAbs x
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (inv_nonneg.2 hcNorm_pos.le) (norm_nonneg _)
    have hg_sum : ∑ x : Fin 4 → F', |g x| ^ pR = 1 := by
      have hpow : (cNorm⁻¹) ^ pR = Ssum⁻¹ := by
        rw [Real.inv_rpow hcNorm_pos.le, ← Real.rpow_mul hSpos.le, inv_mul_cancel₀ hp_pos.ne',
          Real.rpow_one]
      calc ∑ x : Fin 4 → F', |g x| ^ pR
          = ∑ x : Fin 4 → F', (cNorm⁻¹) ^ pR * (fAbs x) ^ pR := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [abs_of_nonneg (hg0 x), Real.mul_rpow (inv_nonneg.2 hcNorm_pos.le) (norm_nonneg _)]
        _ = (cNorm⁻¹) ^ pR * Ssum := (Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [hpow, inv_mul_cancel₀ hSpos.ne']
    have hg1 : ∀ x, g x ≤ 1 := fun x ↦ by
      have hle : |g x| ^ pR ≤ 1 := by
        rw [← hg_sum]
        exact Finset.single_le_sum (fun y _ ↦ (by positivity : (0 : ℝ) ≤ |g y| ^ pR))
          (Finset.mem_univ x)
      have hpow_le : (|g x| ^ pR) ^ pR⁻¹ ≤ (1 : ℝ) ^ pR⁻¹ :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
      rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
        Real.one_rpow, abs_of_nonneg (hg0 x)] at hpow_le
      exact hpow_le
    have hnorm_g_lp : MeasureTheory.lpNorm (fun x ↦ (g x : ℂ)) pE (normCountMeasure F' 4) =
        (Fintype.card F' : ℝ) ^ (-(4 : ℝ) / pR) := by
      rw [lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top]
      have hpE_toReal : pE.toReal = pR := ENNReal.toReal_ofReal hp_pos.le
      rw [hpE_toReal]
      have hsum_eq : (∑ x : Fin 4 → F', ‖(g x : ℂ)‖ ^ pR) = 1 := by
        simpa [Complex.norm_real] using hg_sum
      have hcard_pow : ((Fintype.card F' : ℝ) ^ 4)⁻¹ =
          (Fintype.card F' : ℝ) ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_natCast (Fintype.card F' : ℝ) 4, Real.rpow_neg (Nat.cast_nonneg _),
          Nat.cast_ofNat]
      rw [hsum_eq, mul_one, hcard_pow, ← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]
    have hgoal_g : MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
        (normCountMeasure F' 4) ≤ C * (Fintype.card F' : ℝ) ^ (-(4 : ℝ) / pR) := by
      let q : ℝ := Fintype.card F'
      have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
      obtain ⟨N, hN⟩ := exists_finite_dyadicSlice_dom hg0 hg1
      let E : ℕ → Set (Fin 4 → F') := dyadicSlice g
      let gDom : (Fin 4 → F') → ℝ := fun x ↦
        2 * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x
      have hdom_mono : MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
            (normCountMeasure F' 4) ≤
          MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (gDom x : ℂ))) rE
            (normCountMeasure F' 4) :=
        lpNorm_averagingOp_le_of_norm_le (diagQuadric a') (fun x ↦ (g x : ℂ)) gDom
          (fun x ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hg0 x)]; exact hN x) rE
      let gSum : (Fin 4 → F') → ℂ := fun x ↦
        ∑ k ∈ Finset.range N,
          (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * (E k).indicator (1 : (Fin 4 → F') → ℂ) x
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
        have hm2 : χ.mulShift (1 : F') = 1 := by ext x; simp [h1]
        exact hm1 hm2
      have hsplit_op := averagingOp_eq_normConv_bochnerRiesz_add_one hχ (diagQuadric a') gSum
      have hgSum_le_two_g : ∀ x : Fin 4 → F', ‖gSum x‖ ≤ 2 * g x := by
        intro x
        have hreal : gSum x = ((∑ k ∈ Finset.range N,
            (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
          dsimp [gSum]
          have hcast : ∀ k : ℕ, (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) *
              (E k).indicator (1 : (Fin 4 → F') → ℂ) x =
              (((2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
            intro k; by_cases hx : x ∈ E k <;> simp [hx]
          simp_rw [hcast, ← Complex.ofReal_sum]
        rw [hreal, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))]
        rcases eq_or_lt_of_le (hg0 x) with hx0 | hxpos
        · have hzero : ∀ k : ℕ, x ∉ E k := fun k hx ↦ by
            have : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
            linarith [(mem_dyadicSlice.1 hx).1]
          have hsum0 : ∑ k ∈ Finset.range N,
              (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
          rw [hsum0, ← hx0]; norm_num
        · by_cases hmem : ∃ k ∈ Finset.range N, x ∈ E k
          · obtain ⟨k₀, hk₀N, hk₀⟩ := hmem
            have huniq : ∀ k ∈ Finset.range N, k ≠ k₀ → x ∉ E k := fun k _ hne hxk ↦
              Set.disjoint_left.1 (dyadicSlice_pairwiseDisjoint g hne) hxk hk₀
            have hsum_eq : ∑ k ∈ Finset.range N,
                (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x =
                (2 : ℝ) ^ (-(k₀ : ℝ)) := by
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k hk hne; simp [huniq k hk hne]
              · intro hk0; exact absurd hk₀N hk0
            rw [hsum_eq]
            have hpow_eq : (2 : ℝ) ^ (-(k₀ : ℝ)) = 2 * (2 : ℝ) ^ (-(k₀ + 1 : ℤ)) := by
              calc (2 : ℝ) ^ (-(k₀ : ℝ))
                  = (2 : ℝ) ^ (1 + (-(k₀ + 1 : ℝ))) := by congr 1; ring
                _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k₀ + 1 : ℝ)) := Real.rpow_add zero_lt_two _ _
                _ = 2 * (2 : ℝ) ^ (-(k₀ + 1 : ℤ)) := by
                    rw [Real.rpow_one, ← Real.rpow_intCast (2 : ℝ) (-(k₀ + 1 : ℤ))]
                    congr 2; push_cast; ring
            rw [hpow_eq]; linarith [(mem_dyadicSlice.1 hk₀).1]
          · push Not at hmem
            have hsum0 : ∑ k ∈ Finset.range N,
                (2 : ℝ) ^ (-(k : ℝ)) * (E k).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by simp [hmem k hk]
            rw [hsum0]; exact mul_nonneg zero_le_two (hg0 x)
      have hK1_le : MeasureTheory.lpNorm (normConv gSum 1) rE (normCountMeasure F' 4) ≤
          2 * q ^ (-(4 : ℝ) / pR) := by
        calc MeasureTheory.lpNorm (normConv gSum 1) rE (normCountMeasure F' 4)
            ≤ MeasureTheory.lpNorm gSum pE (normCountMeasure F' 4) :=
              lpNorm_normConv_one_le gSum hpE_ge_one
          _ ≤ MeasureTheory.lpNorm (fun x ↦ ((2 * g x : ℝ) : ℂ)) pE (normCountMeasure F' 4) :=
              lpNorm_normCountMeasure_mono pE fun x ↦ by
                rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg zero_le_two (hg0 x))]
                exact hgSum_le_two_g x
          _ = 2 * MeasureTheory.lpNorm (fun x ↦ (g x : ℂ)) pE (normCountMeasure F' 4) := by
              have hsm : (fun x ↦ ((2 * g x : ℝ) : ℂ)) = (2 : ℂ) • fun x ↦ (g x : ℂ) := by
                ext x; simp
              rw [hsm, lpNorm_normCountMeasure_const_smul]; norm_num
          _ = 2 * q ^ (-(4 : ℝ) / pR) := by rw [hnorm_g_lp]
      let Khat : (Fin 4 → F') → ℂ := freqFourier χ (bochnerRieszKernel χ (diagQuadric a'))
      have hKer_le : MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' 4) ≤
          Real.sqrt M * q ^ (-(4 : ℝ) / pR) := by
        have hsq_eq : MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' 4) ^ 2 =
            MeasureTheory.lpNorm (fun x ↦ normConv gSum Khat x * normConv gSum Khat x)
              (ENNReal.ofReal (3 / 2 : ℝ)) (normCountMeasure F' 4) := by
          have hr3 : rE = ENNReal.ofReal 3 := by norm_num [rE]
          have hr2 : ENNReal.ofReal (3 / 2 : ℝ) = rE / 2 := by
            have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            rw [hr3, h2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
          rw [hr2]
          exact lpNorm_normCountMeasure_sq_eq_mul_self _ (by norm_num [rE]) (by norm_num [rE])
        have hgSum_eq : gSum = ∑ k ∈ Finset.range N,
            (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) • (E k).indicator (1 : (Fin 4 → F') → ℂ) := by
          ext x; simp [gSum, Finset.sum_apply]
        have hconv_sum : normConv gSum Khat =
            ∑ k ∈ Finset.range N, (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) •
              normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat := by
          rw [hgSum_eq, normConv_sum_left]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [normConv_smul_left]
        let term : ℕ → ℕ → ℝ := fun k j ↦
          (2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) *
            MeasureTheory.lpNorm
              (fun x ↦ normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat x *
                normConv ((E j).indicator (1 : (Fin 4 → F') → ℂ)) Khat x)
              (ENNReal.ofReal (3 / 2 : ℝ)) (normCountMeasure F' 4)
        have hterm_nonneg : ∀ k j, 0 ≤ term k j := fun _ _ ↦
          mul_nonneg (Real.rpow_nonneg zero_le_two _) MeasureTheory.lpNorm_nonneg
        have hterm_symm : ∀ k j, term k j = term j k := fun k j ↦ by
          dsimp [term]
          have hexp : -(k : ℝ) - (j : ℝ) = -(j : ℝ) - (k : ℝ) := by ring
          rw [hexp]; congr 2; ext x; ring
        have h32_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
        have hsq_le_double :
            MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' 4) ^ 2 ≤
              ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, term k j := by
          rw [hsq_eq, hconv_sum]
          have hprod : (fun x ↦ (∑ k ∈ Finset.range N, (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) •
                normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat) x *
              (∑ j ∈ Finset.range N, (((2 : ℝ) ^ (-(j : ℝ)) : ℝ) : ℂ) •
                normConv ((E j).indicator (1 : (Fin 4 → F') → ℂ)) Khat) x) =
              ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
                (((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                  (fun x ↦ normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat x *
                    normConv ((E j).indicator (1 : (Fin 4 → F') → ℂ)) Khat x) := by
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
            rw [hpow]; ring
          rw [hprod]
          calc MeasureTheory.lpNorm
                (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
                  (((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                    fun x ↦ normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat x *
                      normConv ((E j).indicator (1 : (Fin 4 → F') → ℂ)) Khat x)
                (ENNReal.ofReal (3 / 2 : ℝ)) (normCountMeasure F' 4)
              ≤ ∑ k ∈ Finset.range N, MeasureTheory.lpNorm
                  (∑ j ∈ Finset.range N,
                    (((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                      fun x ↦ normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat x *
                        normConv ((E j).indicator (1 : (Fin 4 → F') → ℂ)) Khat x)
                  (ENNReal.ofReal (3 / 2 : ℝ)) (normCountMeasure F' 4) :=
                lpNorm_normCountMeasure_sum_le (Finset.range N) _ h32_ge_one
            _ ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
                  MeasureTheory.lpNorm
                    ((((2 : ℝ) ^ (-(k : ℝ) - (j : ℝ)) : ℝ) : ℂ) •
                      fun x ↦ normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat x *
                        normConv ((E j).indicator (1 : (Fin 4 → F') → ℂ)) Khat x)
                    (ENNReal.ofReal (3 / 2 : ℝ)) (normCountMeasure F' 4) :=
                Finset.sum_le_sum fun k _ ↦
                  lpNorm_normCountMeasure_sum_le (Finset.range N) _ h32_ge_one
            _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, term k j := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [lpNorm_normCountMeasure_const_smul, Complex.norm_real,
                  Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
        have hsymm_bound :
            MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' 4) ^ 2 ≤
              2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) :=
          hsq_le_double.trans (sum_symm_double_dim4 hterm_nonneg hterm_symm)
        have hholder_term : ∀ k m : ℕ,
            term k (k + m) ≤
              (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                MeasureTheory.lpNorm (normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat)
                  6 (normCountMeasure F' 4) *
                MeasureTheory.lpNorm
                  (normConv ((E (k + m)).indicator (1 : (Fin 4 → F') → ℂ)) Khat)
                  2 (normCountMeasure F' 4) := by
          intro k m
          have hrecip : (ENNReal.ofReal (3 / 2 : ℝ))⁻¹ = (6 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
            have hinv : (ENNReal.ofReal (3 / 2 : ℝ))⁻¹ = ENNReal.ofReal (2 / 3 : ℝ) := by
              rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; congr 1; norm_num
            have h62 : (6 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 / 3 : ℝ) := by
              have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
              have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
              rw [h6, h2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
                ← ENNReal.ofReal_inv_of_pos (by norm_num),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; norm_num
            rw [hinv, h62]
          have hmul := lpNorm_normCountMeasure_mul_le_holder
            (normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat)
            (normConv ((E (k + m)).indicator (1 : (Fin 4 → F') → ℂ)) Khat) hrecip
          dsimp [term]
          have hexp : -(k : ℝ) - ((k + m : ℕ) : ℝ) = -((k : ℝ) + ((k + m : ℕ) : ℝ)) := by ring
          rw [hexp, mul_assoc]
          exact mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg zero_le_two _)
        have h6_bd : ∀ k : ℕ,
            MeasureTheory.lpNorm (normConv ((E k).indicator (1 : (Fin 4 → F') → ℂ)) Khat)
              6 (normCountMeasure F' 4) ≤ dim4_f6 q ((E k).ncard : ℝ) :=
          fun k ↦ lpNorm_indicator_bochnerRiesz_six_dim4_le hF' hχ ha' (E k)
        have h2_bd : ∀ j : ℕ,
            MeasureTheory.lpNorm (normConv ((E j).indicator (1 : (Fin 4 → F') → ℂ)) Khat)
              2 (normCountMeasure F' 4) ≤ dim4_f2 q ((E j).ncard : ℝ) := fun j ↦ by
          have hd4 : Even (4 : ℕ) := by decide
          have hraw := lpNorm_indicator_bochnerRiesz_two_piecewise_le hF' hχ hd4 le_rfl ha' (E j)
          have hthr1 : (Fintype.card F' : ℝ) ^ ((((4 : ℕ) : ℝ) - 2) / 2) = q := by
            rw [show (((4 : ℕ) : ℝ) - 2) / 2 = 1 by norm_num, Real.rpow_one]
          have hthr2 : (Fintype.card F' : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = q ^ (2 : ℝ) := by
            rw [show (((4 : ℕ) : ℝ) / 2) = 2 by norm_num]
          have hexp1 : -((2 * ((4 : ℕ) : ℝ) - 1) / 2) = (-7 / 2 : ℝ) := by norm_num
          have hexp2 : -((5 * ((4 : ℕ) : ℝ) - 4) / 4) = (-4 : ℝ) := by norm_num
          have hexp3 : -(((4 : ℕ) : ℝ) - 1) = (-3 : ℝ) := by norm_num
          simpa only [dim4_f2, hthr1, hthr2, hexp1, hexp2, hexp3] using hraw
        have hsum_k : ∑ k ∈ Finset.range N,
            (2 : ℝ) ^ (-(6 / 5 : ℝ) * (k : ℝ)) * ((E k).ncard : ℝ) ≤ (2 : ℝ) ^ (6 / 5 : ℝ) :=
          sum_two_neg_pow_mul_dyadicSlice_le hp_pos hg_sum N
        have hEk_le : ∀ j : ℕ, ((E j).ncard : ℝ) ≤ (2 : ℝ) ^ ((6 / 5 : ℝ) * ((j : ℝ) + 1)) :=
          fun j ↦ dyadicSlice_ncard_le hp_pos hg_sum j
        have hbig := dim4_I1_to_I9_sum_bound hEk_le hsum_k
        have hsq_M : MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' 4) ^ 2 ≤
            (Real.sqrt M * q ^ (-(4 : ℝ) / pR)) ^ 2 := by
          have hpow_q : (q ^ (-(4 : ℝ) / pR)) ^ 2 = q ^ (-20 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
            congr 1; dsimp [pR]; norm_num
          rw [mul_pow, Real.sq_sqrt hM_pos.le, hpow_q]
          have hq_20 : q ^ (-20 / 3 : ℝ) = (q ^ (20 / 3 : ℝ))⁻¹ := by
            rw [← Real.rpow_neg hq_pos.le]; norm_num
          have hsum_terms :
              ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) ≤
                q ^ (-20 / 3 : ℝ) * (M / 2) := by
            have hle_big :
                ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) ≤
                  ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
                    (2 : ℝ) ^ (-((k : ℝ) + ((k + m : ℕ) : ℝ))) *
                      dim4_f6 q ((E k).ncard : ℝ) * dim4_f2 q ((E (k + m)).ncard : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
              refine (hholder_term k m).trans ?_
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (h6_bd k) (Real.rpow_nonneg zero_le_two _))
                (h2_bd (k + m)) MeasureTheory.lpNorm_nonneg
                (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                  (dim4_f6_nonneg hq_pos.le (Nat.cast_nonneg _)))
            have hmul_big := mul_le_mul_of_nonneg_left hle_big (Real.rpow_nonneg hq_pos.le (20 / 3))
            have hM2 : M / 2 = 144 * ((2 : ℝ) ^ (9 / 5 : ℝ) * (1 - (2 : ℝ) ^ (-2 / 5 : ℝ))⁻¹ +
                (2 : ℝ) ^ (19 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 10 : ℝ))⁻¹ ^ 2 +
                (2 : ℝ) ^ (2 : ℝ) * (1 - (2 : ℝ) ^ (-1 / 5 : ℝ))⁻¹) := by
              dsimp [M]; ring
            have hcmp : q ^ (20 / 3 : ℝ) *
                ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) ≤ M / 2 :=
              hmul_big.trans (hbig.trans_eq hM2.symm)
            rw [hq_20]
            exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hq_pos (20 / 3))).2 hcmp
          calc MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' 4) ^ 2
              ≤ 2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k), term k (k + m) := hsymm_bound
            _ ≤ 2 * (q ^ (-20 / 3 : ℝ) * (M / 2)) := by gcongr
            _ = M * q ^ (-20 / 3 : ℝ) := by ring
        exact (sq_le_sq₀ MeasureTheory.lpNorm_nonneg (by positivity)).1 hsq_M
      calc MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
              (normCountMeasure F' 4)
          ≤ MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (gDom x : ℂ))) rE
              (normCountMeasure F' 4) := hdom_mono
        _ = 2 * MeasureTheory.lpNorm (averagingOp (diagQuadric a') gSum) rE
              (normCountMeasure F' 4) := by
            have hsm2 : averagingOp (diagQuadric a') ((2 : ℂ) • gSum) =
                (2 : ℂ) • averagingOp (diagQuadric a') gSum := by
              ext x
              simp only [averagingOp_def, Pi.smul_apply, smul_eq_mul]
              rw [mul_left_comm]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              by_cases hy : y ∈ diagQuadric a' <;> simp [hy]
            rw [hgDom_eq, hsm2, lpNorm_normCountMeasure_const_smul]; norm_num
        _ = 2 * MeasureTheory.lpNorm (normConv gSum Khat + normConv gSum 1) rE
              (normCountMeasure F' 4) := by rw [hsplit_op]
        _ ≤ 2 * (MeasureTheory.lpNorm (normConv gSum Khat) rE (normCountMeasure F' 4) +
              MeasureTheory.lpNorm (normConv gSum 1) rE (normCountMeasure F' 4)) := by
            gcongr; exact lpNorm_normCountMeasure_add_le _ _ hrE_ge_one
        _ ≤ 2 * (Real.sqrt M * q ^ (-(4 : ℝ) / pR) + 2 * q ^ (-(4 : ℝ) / pR)) := by gcongr
        _ = C * q ^ (-(4 : ℝ) / pR) := by dsimp [C]; ring
    calc MeasureTheory.lpNorm (averagingOp (diagQuadric a') f) rE (normCountMeasure F' 4)
        ≤ MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (fAbs x : ℂ))) rE
            (normCountMeasure F' 4) := hf_le_abs
      _ = cNorm * MeasureTheory.lpNorm (averagingOp (diagQuadric a') (fun x ↦ (g x : ℂ))) rE
            (normCountMeasure F' 4) := by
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
      _ ≤ cNorm * (C * (Fintype.card F' : ℝ) ^ (-(4 : ℝ) / pR)) :=
          mul_le_mul_of_nonneg_left hgoal_g hcNorm_pos.le
      _ = C * (cNorm * (Fintype.card F' : ℝ) ^ (-(4 : ℝ) / pR)) := by ring
      _ = C * MeasureTheory.lpNorm f pE (normCountMeasure F' 4) := by
          congr 1
          rw [← hfAbs_lp, lpNorm_normCountMeasure_eq_sum _ hpE_ne_zero hpE_ne_top]
          have hpE_toReal : pE.toReal = pR := ENNReal.toReal_ofReal hp_pos.le
          rw [hpE_toReal]
          have hsum_eq : (∑ x : Fin 4 → F', ‖(fAbs x : ℂ)‖ ^ pR) = Ssum := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [fAbs]
          have hcard_pow : ((Fintype.card F' : ℝ) ^ 4)⁻¹ =
              (Fintype.card F' : ℝ) ^ (-(4 : ℝ)) := by
            rw [← Real.rpow_natCast (Fintype.card F' : ℝ) 4, Real.rpow_neg (Nat.cast_nonneg _),
              Nat.cast_ofNat]
          rw [hsum_eq, Real.mul_rpow (by positivity) hSpos.le, hcard_pow,
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm cNorm]
          have hSsum_c : Ssum ^ pR⁻¹ = cNorm := rfl
          rw [hSsum_c, div_eq_mul_inv]

end Papers.arxiv_1209_1220

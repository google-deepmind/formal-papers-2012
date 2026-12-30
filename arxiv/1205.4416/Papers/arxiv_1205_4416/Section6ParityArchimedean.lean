/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.GaussianProductEnsemble
public import Papers.arxiv_1205_4416.Section6Archimedean
public import Papers.arxiv_1205_4416.Section6ParityOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Parity-Class Gaussian Archimedean Lower Bound

Proves the Section 6 coprime elliptical-annulus lower bound in each of the three parity classes
`i ∈ {1, 2, 3}` and lifts it to the Gaussian-windowed Section 6 Archimedean weight:
- `ellipticAnnulus_oddLeft_coprime_card_ge`: odd-first-coordinate coprime elliptical-annulus
  lower bound via `ellipticAnnulus_card_bounds` and `∑_{d ≥ 3 odd} 1/d^2 ≤ 5/18`,
- `ellipticAnnulus_parity_card_ge`: uniform coprime elliptical-annulus lower bound in all three
  parity classes `i ∈ {1, 2, 3}`,
- `hatFuncFT_ge_of_abs_le_half`: `(2 / π)^2 ≤ hatFuncFT t` for `|t| ≤ 1/2`, and
- `gaussProdArchWeight` & `gaussProdArchWeight_lower_of_sector`: Section 6 Gaussian Archimedean
  lower bound `c_arch * T^(δ - 1) ≤ gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real

/-! ### 1. Odd-Divisor Sieve & Parity-Class Coprime Elliptical-Annulus Lower Bound -/

private lemma odd_telescope (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Icc 2 M,
      ((1 : ℝ) / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) =
      1 / 3 - 1 / ((2 * M + 1 : ℕ) : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have h3 : ((2 * 2 - 1 : ℕ) : ℝ) = 3 := by norm_num
    have h5 : ((2 * 2 + 1 : ℕ) : ℝ) = 5 := by norm_num
    rw [h3, h5]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1]; ring

private lemma odd_inv_sq_sum_le (D : ℕ) :
    ∑ d ∈ (Finset.Icc 3 D).filter Odd, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 5 / 18 := by
  have htel : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have h1 : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : ((2 * k + 1 : ℕ) : ℝ) - ((2 * k - 1 : ℕ) : ℝ) = 2 := by
      have hnat : (2 * k - 1 : ℕ) + 2 = 2 * k + 1 := by omega
      have hcast : (((2 * k - 1 : ℕ) : ℝ) + (2 : ℝ)) = ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, hdiff]
    have hmul : (1 / 2 : ℝ) * (2 / (((2 * k - 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) =
        1 / (((2 * k - 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by ring
    rw [hmul]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) (by
      have hle : ((2 * k - 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * k - 1 ≤ 2 * k + 1)
      rw [sq]
      exact mul_le_mul_of_nonneg_right hle h2.le)
  have hsum_k : ∀ M : ℕ,
      ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 5 / 18 := by
    intro M
    by_cases hM0 : M = 0
    · subst hM0; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
    · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1_val : (1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ) ^ 2 = 1 / 9 := by norm_num
      rw [h1_val]
      by_cases hM1 : M < 2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
      · have htele := odd_telescope M (by omega)
        have htail : ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 6 := by
          calc ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2
              ≤ ∑ k ∈ Finset.Icc 2 M,
                  (1 / 2 : ℝ) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun k hk ↦ htel k (by have := (Finset.mem_Icc.mp hk).1; omega)
            _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 M,
                  (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
            _ = (1 / 2 : ℝ) * (1 / 3 - 1 / ((2 * M + 1 : ℕ) : ℝ)) := by rw [htele]
            _ ≤ 1 / 6 := by
                have : (0 : ℝ) ≤ 1 / ((2 * M + 1 : ℕ) : ℝ) := by positivity
                linarith
        linarith
  have hsub : (Finset.Icc 3 D).filter Odd ⊆
      (Finset.Icc 1 (D / 2)).image (fun k : ℕ ↦ 2 * k + 1) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2 with ⟨k, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  calc ∑ d ∈ (Finset.Icc 3 D).filter Odd, (1 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ (Finset.Icc 1 (D / 2)).image (fun k : ℕ ↦ 2 * k + 1), (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.Icc 1 (D / 2), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
        Finset.sum_image (fun a _ b _ h ↦ by omega)
    _ ≤ 5 / 18 := hsum_k (D / 2)

/-- **Odd-First-Coordinate Coprime Elliptical-Annulus Lower Bound**:
counts `(x, y) ∈ ellipticAnnulus A B C a R₁ R₂` with `Int.gcd x y = 1` and `x % 2 ≠ 0`. -/
theorem ellipticAnnulus_oddLeft_coprime_card_ge {A B C a : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ha : 0 < a) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    let D : ℕ := Nat.ceil (Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ)) + 1
    (2 * semicircleArea / (9 * (a : ℝ))) * (R₂ - R₁) -
      48 * (1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) *
        (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) -
      72 * (D : ℝ) ≤
      (((ellipticAnnulus A B C a R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)).card : ℝ) := by
  intro D
  have hA_r : (0 : ℝ) < (A : ℝ) := Int.cast_pos.mpr hA
  have hC_r : (0 : ℝ) < (C : ℝ) := Int.cast_pos.mpr hC
  have ha_r : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  set S := ellipticAnnulus A B C a R₁ R₂
  set Seven := S.filter (fun p ↦ p.1 % 2 = 0)
  set Sbad : ℕ → Finset (ℤ × ℤ) := fun d ↦ S.filter (fun p ↦ d ∣ Int.gcd p.1 p.2)
  set Sgood := S.filter (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)
  have hcover : S ⊆ Sgood ∪ Seven ∪ ((Finset.Icc 3 D).filter Odd).biUnion Sbad := by
    intro p hp
    by_cases hodd : p.1 % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, hodd⟩))
    · by_cases hcop : Int.gcd p.1 p.2 = 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, hcop, hodd⟩))
      · refine Finset.mem_union_right _ ?_
        have hmem := (mem_ellipticAnnulus hA hC hdisc ha hR₂ p).mp hp
        have hfp : (0 : ℝ) < (A : ℝ) * (p.1 : ℝ) ^ 2 + 2 * (B : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) +
            (C : ℝ) * (p.2 : ℝ) ^ 2 := by
          have h1 : R₁ < (A : ℝ) * (p.1 : ℝ) ^ 2 + 2 * (B : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) +
              (C : ℝ) * (p.2 : ℝ) ^ 2 := by exact_mod_cast hmem.1
          linarith
        have hne0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
          by_contra hall; push Not at hall
          rw [hall.1, hall.2] at hfp; simp at hfp
        have hgcd_pos : 0 < Int.gcd p.1 p.2 := by
          rcases hne0 with h1 | h2
          · exact Nat.pos_of_ne_zero fun h ↦
              h1 (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h))
          · exact Nat.pos_of_ne_zero fun h ↦
              h2 (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h))
        set g := Int.gcd p.1 p.2
        have hg_ge2 : 2 ≤ g := by omega
        have hg_odd : Odd g := by
          rw [Nat.odd_iff]
          by_contra hev
          have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
          have h2x : (2 : ℤ) ∣ p.1 := (Int.ofNat_dvd_left.mpr h2g).trans (Int.gcd_dvd_left _ _)
          exact hodd (Int.emod_eq_zero_of_dvd h2x)
        have hg_ge3 : 3 ≤ g := by rcases hg_odd with ⟨k, hk⟩; omega
        have hcoord : (a : ℝ) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ ((A : ℝ) + (C : ℝ)) * R₂ := by
          have hdisc_r : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
          have hmem2 : (A : ℝ) * (p.1 : ℝ) ^ 2 + 2 * (B : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) +
              (C : ℝ) * (p.2 : ℝ) ^ 2 < R₂ := by exact_mod_cast hmem.2
          have h1 : (a : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 ≤ (A : ℝ) * R₂ := by
            have := sq_nonneg ((A : ℝ) * (p.1 : ℝ) + (B : ℝ) * (p.2 : ℝ))
            nlinarith
          have h2 : (a : ℝ) ^ 2 * (p.1 : ℝ) ^ 2 ≤ (C : ℝ) * R₂ := by
            have := sq_nonneg ((B : ℝ) * (p.1 : ℝ) + (C : ℝ) * (p.2 : ℝ))
            nlinarith
          linarith
        have hg_sq : (g : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
          rcases hne0 with h1 | h2
          · have hle : (g : ℝ) ≤ (p.1.natAbs : ℝ) := by
              exact_mod_cast Nat.gcd_le_left _ (Int.natAbs_pos.mpr h1)
            have hsq : ((p.1.natAbs : ℝ)) ^ 2 = (p.1 : ℝ) ^ 2 := by
              rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
            nlinarith [sq_nonneg (p.2 : ℝ)]
          · have hle : (g : ℝ) ≤ (p.2.natAbs : ℝ) := by
              exact_mod_cast Nat.gcd_le_right _ (Int.natAbs_pos.mpr h2)
            have hsq : ((p.2.natAbs : ℝ)) ^ 2 = (p.2 : ℝ) ^ 2 := by
              rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
            nlinarith [sq_nonneg (p.1 : ℝ)]
        have hg_le_D : g ≤ D := by
          have h1 : (g : ℝ) ≤ Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
            rw [le_div_iff₀ ha_r, ← Real.sqrt_sq (by positivity : 0 ≤ (g : ℝ) * (a : ℝ))]
            apply Real.sqrt_le_sqrt
            nlinarith
          exact (Nat.cast_le (α := ℝ).mp (h1.trans (Nat.le_ceil _))).trans (Nat.le_succ _)
        exact Finset.mem_biUnion.mpr ⟨g,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_ge3, hg_le_D⟩, hg_odd⟩,
          Finset.mem_filter.mpr ⟨hp, dvd_refl g⟩⟩
  have hcard_union : (S.card : ℝ) ≤ (Sgood.card : ℝ) + (Seven.card : ℝ) +
      ∑ d ∈ (Finset.Icc 3 D).filter Odd, ((Sbad d).card : ℝ) := by
    have h1 : S.card ≤ Sgood.card + Seven.card +
        ∑ d ∈ (Finset.Icc 3 D).filter Odd, (Sbad d).card :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le))
    exact_mod_cast h1
  have hS_lb : (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) -
      24 * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ)) + 1) ≤ (S.card : ℝ) := by
    have h := (abs_sub_le_iff.mp (ellipticAnnulus_card_bounds hA hC hdisc ha hR₁ hR₁₂)).2
    linarith
  have hSeven_ub : (Seven.card : ℝ) ≤
      (semicircleArea / (a : ℝ)) * (R₂ - R₁) +
        24 * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ)) + 1) := by
    have hdisc2 : (4 * A) * C - (2 * B) ^ 2 = (2 * a) ^ 2 := by linear_combination 4 * hdisc
    have hinj : Seven.card ≤ (ellipticAnnulus (4 * A) (2 * B) C (2 * a) R₁ R₂).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 / 2, p.2)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hmem := (mem_ellipticAnnulus hA hC hdisc ha hR₂ p).mp hp'.1
        have h2x : 2 * (p.1 / 2) = p.1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp'.2)
        have h2x_r : (2 : ℝ) * ((p.1 / 2 : ℤ) : ℝ) = (p.1 : ℝ) := by exact_mod_cast h2x
        simp only [Finset.mem_coe]
        rw [mem_ellipticAnnulus (by omega) hC hdisc2 (by omega) hR₂]
        have hq : (((4 * A) * (p.1 / 2) ^ 2 + 2 * (2 * B) * (p.1 / 2) * p.2 +
            C * p.2 ^ 2 : ℤ) : ℝ) =
            ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) := by
          push_cast; rw [← h2x_r]; ring
        rw [hq]; exact hmem
      · intro p₁ hp₁ p₂ hp₂ h
        have hp₁' := Finset.mem_filter.mp hp₁
        have hp₂' := Finset.mem_filter.mp hp₂
        simp only [Prod.mk.injEq] at h
        have h1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp₁'.2)
        have h2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp₂'.2)
        exact Prod.ext (by omega) h.2
    have hub := (abs_sub_le_iff.mp (ellipticAnnulus_card_bounds (by omega : 0 < 4 * A) hC hdisc2
      (by omega : 0 < 2 * a) hR₁ hR₁₂)).1
    have hsim1 : 2 * semicircleArea / ((2 * a : ℤ) : ℝ) * (R₂ - R₁) =
        (semicircleArea / (a : ℝ)) * (R₂ - R₁) := by push_cast; field_simp
    have hsim2 : Real.sqrt (((4 * A : ℤ) : ℝ) * R₂) / ((2 * a : ℤ) : ℝ) =
        Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) := by
      push_cast
      rw [show (4 : ℝ) * (A : ℝ) * R₂ = 2 ^ 2 * ((A : ℝ) * R₂) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have hsim3 : Real.sqrt (R₂ / ((4 * A : ℤ) : ℝ)) ≤ Real.sqrt (R₂ / (A : ℝ)) := by
      apply Real.sqrt_le_sqrt; push_cast
      exact div_le_div_of_nonneg_left hR₂.le hA_r (by linarith)
    have hcard_r : (Seven.card : ℝ) ≤
        ((ellipticAnnulus (4 * A) (2 * B) C (2 * a) R₁ R₂).card : ℝ) := by exact_mod_cast hinj
    linarith
  have hSbad_ub : ∀ d ∈ (Finset.Icc 3 D).filter Odd,
      ((Sbad d).card : ℝ) ≤
        (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) * ((1 : ℝ) / (d : ℝ) ^ 2) +
        24 * ((1 : ℝ) / (d : ℝ)) *
          (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) + 24 := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
    have hd_sq_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
    have hR₁d : 0 < R₁ / (d : ℝ) ^ 2 := div_pos hR₁ hd_sq_pos
    have hR₂d : 0 < R₂ / (d : ℝ) ^ 2 := div_pos hR₂ hd_sq_pos
    have hR₁₂d : R₁ / (d : ℝ) ^ 2 < R₂ / (d : ℝ) ^ 2 := div_lt_div_of_pos_right hR₁₂ hd_sq_pos
    have hinj : (Sbad d).card ≤
        (ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 / (d : ℤ), p.2 / (d : ℤ))) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hmem := (mem_ellipticAnnulus hA hC hdisc ha hR₂ p).mp hp'.1
        have hdx : (d : ℤ) * (p.1 / (d : ℤ)) = p.1 :=
          Int.mul_ediv_cancel' ((Int.ofNat_dvd_left.mpr hp'.2).trans (Int.gcd_dvd_left _ _))
        have hdy : (d : ℤ) * (p.2 / (d : ℤ)) = p.2 :=
          Int.mul_ediv_cancel' ((Int.ofNat_dvd_left.mpr hp'.2).trans (Int.gcd_dvd_right _ _))
        have hdx_r : (d : ℝ) * ((p.1 / (d : ℤ) : ℤ) : ℝ) = (p.1 : ℝ) := by exact_mod_cast hdx
        have hdy_r : (d : ℝ) * ((p.2 / (d : ℤ) : ℤ) : ℝ) = (p.2 : ℝ) := by exact_mod_cast hdy
        simp only [Finset.mem_coe]
        rw [mem_ellipticAnnulus hA hC hdisc ha hR₂d]
        have hscale : (d : ℝ) ^ 2 * ((A * (p.1 / (d : ℤ)) ^ 2 +
            2 * B * (p.1 / (d : ℤ)) * (p.2 / (d : ℤ)) + C * (p.2 / (d : ℤ)) ^ 2 : ℤ) : ℝ) =
            ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) := by
          push_cast; rw [← hdx_r, ← hdy_r]; ring
        constructor
        · rw [div_lt_iff₀ hd_sq_pos]; linarith [hmem.1]
        · rw [lt_div_iff₀ hd_sq_pos]; linarith [hmem.2]
      · intro p₁ hp₁ p₂ hp₂ h
        have hp₁' := Finset.mem_filter.mp hp₁
        have hp₂' := Finset.mem_filter.mp hp₂
        simp only [Prod.mk.injEq] at h
        have h1x := Int.mul_ediv_cancel'
          ((Int.ofNat_dvd_left.mpr hp₁'.2).trans (Int.gcd_dvd_left _ _))
        have h1y := Int.mul_ediv_cancel'
          ((Int.ofNat_dvd_left.mpr hp₁'.2).trans (Int.gcd_dvd_right _ _))
        have h2x := Int.mul_ediv_cancel'
          ((Int.ofNat_dvd_left.mpr hp₂'.2).trans (Int.gcd_dvd_left _ _))
        have h2y := Int.mul_ediv_cancel'
          ((Int.ofNat_dvd_left.mpr hp₂'.2).trans (Int.gcd_dvd_right _ _))
        exact Prod.ext (by rw [← h1x, ← h2x, h.1]) (by rw [← h1y, ← h2y, h.2])
    have hub := (abs_sub_le_iff.mp (ellipticAnnulus_card_bounds hA hC hdisc ha hR₁d hR₁₂d)).1
    have hsim1 : (2 * semicircleArea / (a : ℝ)) * (R₂ / (d : ℝ) ^ 2 - R₁ / (d : ℝ) ^ 2) =
        (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
    have hsim2 : Real.sqrt ((A : ℝ) * (R₂ / (d : ℝ) ^ 2)) / (a : ℝ) =
        ((1 : ℝ) / (d : ℝ)) * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) := by
      rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]; ring
    have hsim3 : Real.sqrt (R₂ / (d : ℝ) ^ 2 / (A : ℝ)) =
        ((1 : ℝ) / (d : ℝ)) * Real.sqrt (R₂ / (A : ℝ)) := by
      rw [div_right_comm, Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]; ring
    have hcard_r : ((Sbad d).card : ℝ) ≤
        ((ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).card : ℝ) := by
      exact_mod_cast hinj
    linarith
  have hsum_bad : ∑ d ∈ (Finset.Icc 3 D).filter Odd, ((Sbad d).card : ℝ) ≤
      (5 / 9 : ℝ) * (semicircleArea / (a : ℝ)) * (R₂ - R₁) +
        24 * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) *
          (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) +
        24 * (D : ℝ) := by
    have hsub2 : (Finset.Icc 3 D).filter Odd ⊆ Finset.Icc 2 D := by
      intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; omega
    have hcard_le : (((Finset.Icc 3 D).filter Odd).card : ℝ) ≤ (D : ℝ) := by
      have : ((Finset.Icc 3 D).filter Odd).card ≤ D :=
        (Finset.card_le_card hsub2).trans (by simp)
      exact_mod_cast this
    have hinv_le : ∑ d ∈ (Finset.Icc 3 D).filter Odd, (1 : ℝ) / (d : ℝ) ≤
        ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by positivity
    calc ∑ d ∈ (Finset.Icc 3 D).filter Odd, ((Sbad d).card : ℝ)
        ≤ ∑ d ∈ (Finset.Icc 3 D).filter Odd,
            ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) * ((1 : ℝ) / (d : ℝ) ^ 2) +
              24 * ((1 : ℝ) / (d : ℝ)) *
                (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) + 24) :=
          Finset.sum_le_sum hSbad_ub
      _ = (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) *
            (∑ d ∈ (Finset.Icc 3 D).filter Odd, (1 : ℝ) / (d : ℝ) ^ 2) +
          24 * (∑ d ∈ (Finset.Icc 3 D).filter Odd, (1 : ℝ) / (d : ℝ)) *
            (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) +
          24 * (((Finset.Icc 3 D).filter Odd).card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul]; ring
      _ ≤ (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) * (5 / 18) +
          24 * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) *
            (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) +
          24 * (D : ℝ) := by
          have h1 := odd_inv_sq_sum_le D
          have hsemi_nn : 0 ≤ (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) := by
            have := one_half_le_semicircleArea
            nlinarith [div_pos (by linarith : 0 < 2 * semicircleArea) ha_r]
          have hsq_nn : 0 ≤ Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ)) := by
            positivity
          nlinarith
      _ = _ := by ring
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hsq_nn : 0 ≤ Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ)) := by positivity
  have hlog_nn : 0 ≤ ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsemi_nn : 0 ≤ (semicircleArea / (a : ℝ)) * (R₂ - R₁) := by
    have := one_half_le_semicircleArea; positivity
  have hmain_id1 : (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) =
      2 * ((semicircleArea / (a : ℝ)) * (R₂ - R₁)) := by ring
  have hmain_id2 : (2 * semicircleArea / (9 * (a : ℝ))) * (R₂ - R₁) =
      (2 / 9 : ℝ) * ((semicircleArea / (a : ℝ)) * (R₂ - R₁)) := by ring
  nlinarith

/-- **Parity-Class Coprime Elliptical-Annulus Lower Bound** for all three parity classes
`i ∈ {1, 2, 3}`. -/
theorem ellipticAnnulus_parity_card_ge {A B C a : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ha : 0 < a) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (i : Fin 4) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    let D : ℕ := Nat.ceil (Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ)) + 1
    (semicircleArea / (9 * (a : ℝ))) * (R₂ - R₁) -
      48 * (1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) *
        (Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) +
          Real.sqrt (R₂ / (A : ℝ)) + Real.sqrt (R₂ / (C : ℝ)) +
          Real.sqrt (R₂ * ((A : ℝ) + (C : ℝ))) / (a : ℝ)) -
      72 * (D : ℝ) ≤
      (((ellipticAnnulus A B C a R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ parityCoord p.1 p.2 = i)).card : ℝ) := by
  intro D
  have hA_r : (0 : ℝ) < (A : ℝ) := Int.cast_pos.mpr hA
  have hC_r : (0 : ℝ) < (C : ℝ) := Int.cast_pos.mpr hC
  have ha_r : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hlog_mono : ∀ D' : ℕ, D' ≤ D →
      ∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) :=
    fun D' hle ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle)
      (fun _ _ _ ↦ by positivity)
  rcases hi with rfl | rfl | rfl
  · have hdisc1 : A * (4 * C) - (2 * B) ^ 2 = (2 * a) ^ 2 := by linear_combination 4 * hdisc
    have hinj : ((ellipticAnnulus A (2 * B) (4 * C) (2 * a) R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)).card ≤
        ((ellipticAnnulus A B C a R₁ R₂).filter
          (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ parityCoord p.1 p.2 = 1)).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, 2 * p.2)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hmem := (mem_ellipticAnnulus hA (by omega) hdisc1 (by omega) hR₂ p).mp hp'.1
        refine Finset.mem_filter.mpr
          ⟨(mem_ellipticAnnulus hA hC hdisc ha hR₂ (p.1, 2 * p.2)).mpr ?_, ?_, ?_⟩
        · have hq : ((A * p.1 ^ 2 + 2 * B * p.1 * (2 * p.2) + C * (2 * p.2) ^ 2 : ℤ) : ℝ) =
              ((A * p.1 ^ 2 + 2 * (2 * B) * p.1 * p.2 + (4 * C) * p.2 ^ 2 : ℤ) : ℝ) := by
            push_cast; ring
          rw [hq]; exact hmem
        · have hcop2 : Nat.Coprime p.1.natAbs 2 := by
            rw [Nat.coprime_two_right, Nat.odd_iff]
            have : (p.1.natAbs : ℤ) % 2 ≠ 0 := by omega
            omega
          have hcop_y : Nat.Coprime p.1.natAbs p.2.natAbs := hp'.2.1
          simpa [Int.gcd, Int.natAbs_mul] using hcop2.mul_right hcop_y
        · unfold parityCoord
          simp [hp'.2.2, Int.mul_emod_right]
      · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    have hlb := ellipticAnnulus_oddLeft_coprime_card_ge hA (by omega : 0 < 4 * C) hdisc1
      (by omega : 0 < 2 * a) hR₁ hR₁₂
    set D₁ := Nat.ceil (Real.sqrt (((A : ℝ) + ((4 * C : ℤ) : ℝ)) * R₂) / ((2 * a : ℤ) : ℝ)) + 1
    have hD₁_le : D₁ ≤ D := by
      dsimp only [D₁, D]
      have h1 : Real.sqrt (((A : ℝ) + ((4 * C : ℤ) : ℝ)) * R₂) / ((2 * a : ℤ) : ℝ) ≤
          Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
        push_cast
        calc Real.sqrt (((A : ℝ) + 4 * (C : ℝ)) * R₂) / (2 * (a : ℝ))
            ≤ Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (2 * (a : ℝ)) := by gcongr; nlinarith
          _ ≤ Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha_r (by linarith)
      exact Nat.add_le_add_right (Nat.ceil_mono h1) 1
    have hmain : 2 * semicircleArea / (9 * ((2 * a : ℤ) : ℝ)) * (R₂ - R₁) =
        semicircleArea / (9 * (a : ℝ)) * (R₂ - R₁) := by push_cast; field_simp
    have hsq1 : Real.sqrt ((A : ℝ) * R₂) / ((2 * a : ℤ) : ℝ) ≤
        Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
      push_cast
      calc Real.sqrt ((A : ℝ) * R₂) / (2 * (a : ℝ))
          ≤ Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (2 * (a : ℝ)) := by gcongr; nlinarith
        _ ≤ Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha_r (by linarith)
    have hlog1 : 1 + ∑ d ∈ Finset.Icc 2 D₁, (1 : ℝ) / (d : ℝ) ≤
        1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) := by linarith [hlog_mono D₁ hD₁_le]
    have hD1_r : (D₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD₁_le
    have hlog_nn : 0 ≤ 1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hcard_r : (((ellipticAnnulus A (2 * B) (4 * C) (2 * a) R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)).card : ℝ) ≤
        (((ellipticAnnulus A B C a R₁ R₂).filter
          (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ parityCoord p.1 p.2 = 1)).card : ℝ) := by
      exact_mod_cast hinj
    have hsq_nn : 0 ≤ Real.sqrt ((A : ℝ) * R₂) / ((2 * a : ℤ) : ℝ) + Real.sqrt (R₂ / (A : ℝ)) := by
      positivity
    have hC_nn : 0 ≤ Real.sqrt (R₂ / (C : ℝ)) := Real.sqrt_nonneg _
    have hAC_nn : 0 ≤ Real.sqrt (R₂ * ((A : ℝ) + (C : ℝ))) / (a : ℝ) := by positivity
    nlinarith [hmain]
  · have hdisc2 : C * (4 * A) - (2 * B) ^ 2 = (2 * a) ^ 2 := by linear_combination 4 * hdisc
    have hinj : ((ellipticAnnulus C (2 * B) (4 * A) (2 * a) R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)).card ≤
        ((ellipticAnnulus A B C a R₁ R₂).filter
          (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ parityCoord p.1 p.2 = 2)).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (2 * p.2, p.1)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hmem := (mem_ellipticAnnulus hC (by omega) hdisc2 (by omega) hR₂ p).mp hp'.1
        refine Finset.mem_filter.mpr
          ⟨(mem_ellipticAnnulus hA hC hdisc ha hR₂ (2 * p.2, p.1)).mpr ?_, ?_, ?_⟩
        · have hq : ((A * (2 * p.2) ^ 2 + 2 * B * (2 * p.2) * p.1 + C * p.1 ^ 2 : ℤ) : ℝ) =
              ((C * p.1 ^ 2 + 2 * (2 * B) * p.1 * p.2 + (4 * A) * p.2 ^ 2 : ℤ) : ℝ) := by
            push_cast; ring
          rw [hq]; exact hmem
        · have hcop2 : Nat.Coprime 2 p.1.natAbs := by
            rw [Nat.coprime_two_left, Nat.odd_iff]
            have : (p.1.natAbs : ℤ) % 2 ≠ 0 := by omega
            omega
          have hcop_y : Nat.Coprime p.2.natAbs p.1.natAbs := Nat.Coprime.symm hp'.2.1
          simpa [Int.gcd, Int.natAbs_mul] using hcop2.mul_left hcop_y
        · unfold parityCoord
          simp [hp'.2.2, Int.mul_emod_right]
      · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (by omega)
    have hlb := ellipticAnnulus_oddLeft_coprime_card_ge hC (by omega : 0 < 4 * A) hdisc2
      (by omega : 0 < 2 * a) hR₁ hR₁₂
    set D₂ := Nat.ceil (Real.sqrt (((C : ℝ) + ((4 * A : ℤ) : ℝ)) * R₂) / ((2 * a : ℤ) : ℝ)) + 1
    have hD₂_le : D₂ ≤ D := by
      dsimp only [D₂, D]
      have h1 : Real.sqrt (((C : ℝ) + ((4 * A : ℤ) : ℝ)) * R₂) / ((2 * a : ℤ) : ℝ) ≤
          Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
        push_cast
        calc Real.sqrt (((C : ℝ) + 4 * (A : ℝ)) * R₂) / (2 * (a : ℝ))
            ≤ Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (2 * (a : ℝ)) := by gcongr; nlinarith
          _ ≤ Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha_r (by linarith)
      exact Nat.add_le_add_right (Nat.ceil_mono h1) 1
    have hmain : 2 * semicircleArea / (9 * ((2 * a : ℤ) : ℝ)) * (R₂ - R₁) =
        semicircleArea / (9 * (a : ℝ)) * (R₂ - R₁) := by push_cast; field_simp
    have hsq1 : Real.sqrt ((C : ℝ) * R₂) / ((2 * a : ℤ) : ℝ) ≤
        Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
      push_cast
      calc Real.sqrt ((C : ℝ) * R₂) / (2 * (a : ℝ))
          ≤ Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (2 * (a : ℝ)) := by gcongr; nlinarith
        _ ≤ Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha_r (by linarith)
    have hlog2 : 1 + ∑ d ∈ Finset.Icc 2 D₂, (1 : ℝ) / (d : ℝ) ≤
        1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) := by linarith [hlog_mono D₂ hD₂_le]
    have hD2_r : (D₂ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD₂_le
    have hlog_nn : 0 ≤ 1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hcard_r : (((ellipticAnnulus C (2 * B) (4 * A) (2 * a) R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)).card : ℝ) ≤
        (((ellipticAnnulus A B C a R₁ R₂).filter
          (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ parityCoord p.1 p.2 = 2)).card : ℝ) := by
      exact_mod_cast hinj
    have hsq_nn : 0 ≤ Real.sqrt ((C : ℝ) * R₂) / ((2 * a : ℤ) : ℝ) + Real.sqrt (R₂ / (C : ℝ)) := by
      positivity
    have hA_nn : 0 ≤ Real.sqrt (R₂ / (A : ℝ)) := Real.sqrt_nonneg _
    have hAC_nn : 0 ≤ Real.sqrt (R₂ * ((A : ℝ) + (C : ℝ))) / (a : ℝ) := by positivity
    nlinarith [hmain]
  · set A' : ℤ := A - 2 * B + C
    have hA'_pos : 0 < A' := by
      have h1 : A * A' = (A - B) ^ 2 + a ^ 2 := by dsimp only [A']; linear_combination hdisc
      have h2 : 0 < A * A' := by nlinarith [sq_nonneg (A - B), sq_pos_of_pos ha]
      nlinarith
    have hA'_le : (A' : ℝ) ≤ 2 * ((A : ℝ) + (C : ℝ)) := by
      have hB2 : (B : ℝ) ^ 2 ≤ (A : ℝ) * (C : ℝ) := by
        have : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
        nlinarith [sq_nonneg (a : ℝ)]
      have h2B : -2 * (B : ℝ) ≤ (A : ℝ) + (C : ℝ) := by
        nlinarith [sq_nonneg ((A : ℝ) + (C : ℝ) + 2 * (B : ℝ)), sq_nonneg ((A : ℝ) - (C : ℝ))]
      dsimp only [A']; push_cast; linarith
    have hA'_ge : (a : ℝ) ^ 2 / ((A : ℝ) + (C : ℝ)) ≤ (A' : ℝ) := by
      have h1 : ((A : ℝ) + (C : ℝ)) * (A' : ℝ) ≥ (a : ℝ) ^ 2 := by
        have hdisc_r : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
        have : (A : ℝ) * (A' : ℝ) = ((A : ℝ) - (B : ℝ)) ^ 2 + (a : ℝ) ^ 2 := by
          dsimp only [A']; push_cast; linear_combination hdisc_r
        have hA'_r : (0 : ℝ) < (A' : ℝ) := Int.cast_pos.mpr hA'_pos
        nlinarith [sq_nonneg ((A : ℝ) - (B : ℝ))]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hdisc3 : A' * (4 * C) - (2 * B - 2 * C) ^ 2 = (2 * a) ^ 2 := by
      dsimp only [A']; linear_combination 4 * hdisc
    have hinj : ((ellipticAnnulus A' (2 * B - 2 * C) (4 * C) (2 * a) R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)).card ≤
        ((ellipticAnnulus A B C a R₁ R₂).filter
          (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ parityCoord p.1 p.2 = 3)).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, 2 * p.2 - p.1)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hmem := (mem_ellipticAnnulus hA'_pos (by omega) hdisc3 (by omega) hR₂ p).mp hp'.1
        refine Finset.mem_filter.mpr
          ⟨(mem_ellipticAnnulus hA hC hdisc ha hR₂ (p.1, 2 * p.2 - p.1)).mpr ?_, ?_, ?_⟩
        · have hq : ((A * p.1 ^ 2 + 2 * B * p.1 * (2 * p.2 - p.1) +
              C * (2 * p.2 - p.1) ^ 2 : ℤ) : ℝ) =
              ((A' * p.1 ^ 2 + 2 * (2 * B - 2 * C) * p.1 * p.2 + (4 * C) * p.2 ^ 2 : ℤ) : ℝ) := by
            dsimp only [A']; push_cast; ring
          rw [hq]; exact hmem
        · rw [← Int.isCoprime_iff_gcd_eq_one]
          have hcop_uw : IsCoprime p.1 p.2 := Int.isCoprime_iff_gcd_eq_one.mpr hp'.2.1
          have hcop_u2 : IsCoprime p.1 2 := by
            rw [Int.isCoprime_iff_gcd_eq_one]
            have : Nat.Coprime p.1.natAbs 2 := by
              rw [Nat.coprime_two_right, Nat.odd_iff]
              have : (p.1.natAbs : ℤ) % 2 ≠ 0 := by omega
              omega
            exact this
          obtain ⟨s, t, hst⟩ := hcop_u2.mul_right hcop_uw
          exact ⟨s + t, t, by linarith⟩
        · unfold parityCoord
          simp [hp'.2.2]
      · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    have hlb := ellipticAnnulus_oddLeft_coprime_card_ge hA'_pos (by omega : 0 < 4 * C) hdisc3
      (by omega : 0 < 2 * a) hR₁ hR₁₂
    set D₃ := Nat.ceil (Real.sqrt (((A' : ℝ) + ((4 * C : ℤ) : ℝ)) * R₂) / ((2 * a : ℤ) : ℝ)) + 1
    have hD₃_le : D₃ ≤ D := by
      dsimp only [D₃, D]
      have h1 : Real.sqrt (((A' : ℝ) + ((4 * C : ℤ) : ℝ)) * R₂) / ((2 * a : ℤ) : ℝ) ≤
          Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
        push_cast
        have hle16 : ((A' : ℝ) + 4 * (C : ℝ)) * R₂ ≤ 16 * ((A : ℝ) + (C : ℝ)) * R₂ := by nlinarith
        calc Real.sqrt (((A' : ℝ) + 4 * (C : ℝ)) * R₂) / (2 * (a : ℝ))
            ≤ Real.sqrt (16 * ((A : ℝ) + (C : ℝ)) * R₂) / (2 * (a : ℝ)) := by gcongr
          _ = Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
              rw [show (16 : ℝ) * ((A : ℝ) + (C : ℝ)) * R₂ =
                2 ^ 2 * (4 * ((A : ℝ) + (C : ℝ)) * R₂) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              field_simp
      exact Nat.add_le_add_right (Nat.ceil_mono h1) 1
    have hmain : 2 * semicircleArea / (9 * ((2 * a : ℤ) : ℝ)) * (R₂ - R₁) =
        semicircleArea / (9 * (a : ℝ)) * (R₂ - R₁) := by push_cast; field_simp
    have hsq1 : Real.sqrt ((A' : ℝ) * R₂) / ((2 * a : ℤ) : ℝ) ≤
        Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
      push_cast
      calc Real.sqrt ((A' : ℝ) * R₂) / (2 * (a : ℝ))
          ≤ Real.sqrt (4 * ((A : ℝ) + (C : ℝ)) * R₂) / (2 * (a : ℝ)) := by gcongr; nlinarith
        _ = Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
            rw [show (4 : ℝ) * ((A : ℝ) + (C : ℝ)) * R₂ =
              2 ^ 2 * (((A : ℝ) + (C : ℝ)) * R₂) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp
    have hsq2 : Real.sqrt (R₂ / (A' : ℝ)) ≤ Real.sqrt (R₂ * ((A : ℝ) + (C : ℝ))) / (a : ℝ) := by
      have hA'_r : (0 : ℝ) < (A' : ℝ) := Int.cast_pos.mpr hA'_pos
      have hle : R₂ / (A' : ℝ) ≤ R₂ * ((A : ℝ) + (C : ℝ)) / (a : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hA'_r (sq_pos_of_pos ha_r)]
        have := (div_le_iff₀ (by positivity : 0 < (A : ℝ) + (C : ℝ))).mp hA'_ge
        nlinarith
      calc Real.sqrt (R₂ / (A' : ℝ))
          ≤ Real.sqrt (R₂ * ((A : ℝ) + (C : ℝ)) / (a : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (R₂ * ((A : ℝ) + (C : ℝ))) / (a : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq ha_r.le]
    have hlog3 : 1 + ∑ d ∈ Finset.Icc 2 D₃, (1 : ℝ) / (d : ℝ) ≤
        1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) := by linarith [hlog_mono D₃ hD₃_le]
    have hD3_r : (D₃ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD₃_le
    have hlog_nn : 0 ≤ 1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hcard_r : (((ellipticAnnulus A' (2 * B - 2 * C) (4 * C) (2 * a) R₁ R₂).filter
        (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 % 2 ≠ 0)).card : ℝ) ≤
        (((ellipticAnnulus A B C a R₁ R₂).filter
          (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ parityCoord p.1 p.2 = 3)).card : ℝ) := by
      exact_mod_cast hinj
    have hsq_nn : 0 ≤ Real.sqrt ((A' : ℝ) * R₂) / ((2 * a : ℤ) : ℝ) +
        Real.sqrt (R₂ / (A' : ℝ)) := by
      positivity
    have hA_nn : 0 ≤ Real.sqrt (R₂ / (A : ℝ)) := Real.sqrt_nonneg _
    have hC_nn : 0 ≤ Real.sqrt (R₂ / (C : ℝ)) := Real.sqrt_nonneg _
    nlinarith [hmain]

/-! ### 2. Lower Bound on `hatFuncFT` and Section 6 Gaussian Archimedean Weight -/

/-- For `|t| ≤ 1/2`, `(2 / π)^2 ≤ hatFuncFT t`. -/
theorem hatFuncFT_ge_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (2 / Real.pi) ^ 2 ≤ hatFuncFT t := by
  by_cases h0 : t = 0
  · subst h0
    simp only [hatFuncFT, ↓reduceIte]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h1 : 2 / Real.pi ≤ 1 := (div_le_one (by positivity)).mpr hpi
    have h0' : 0 ≤ 2 / Real.pi := by positivity
    nlinarith
  · simp only [hatFuncFT, h0, ↓reduceIte]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) := by
      have h1 : 0 ≤ Real.pi * |t| := by positivity
      have h2 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith
      exact Real.mul_le_sin h1 h2
    have hrat : 2 / Real.pi ≤ |Real.sin (Real.pi * t) / (Real.pi * t)| := by
      rw [abs_div, abs_mul, abs_of_pos hpi, le_div_iff₀ (mul_pos hpi (abs_pos.mpr h0))]
      have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by positivity) (by nlinarith [abs_of_nonneg h]))]
        · have hneg : 0 ≤ Real.sin (Real.pi * (-t)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [abs_of_nonpos h])
          have hsin_neg : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (-t)) := by
            rw [mul_neg, Real.sin_neg, neg_neg]
          rw [abs_of_nonpos h, hsin_neg, abs_neg, abs_of_nonneg hneg]
      rw [hsin_eq]; exact hsin
    rw [← sq_abs (Real.sin (Real.pi * t) / (Real.pi * t))]
    exact pow_le_pow_left₀ (by positivity) hrat 2

/-- Section 6 parity-`i` Gaussian Archimedean weight for `i ∈ Fin 4`. -/
@[expose] noncomputable def gaussProdArchWeight (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X N K₀ : ℝ)
    (i : Fin 4) (n : ℤ) : ℝ :=
  ∑ p ∈ spinProdEnsemble R₁ R₂,
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    gaussProdWeight v₀ cCurv R₁ R₂ p *
      ∑' xy : ℤ × ℤ,
        if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
            (K₀ / N) * hatFuncFT (K₀ / N * ((parabolicQuad v xy.1 xy.2 - v 0 - n : ℤ) : ℝ))
        else 0

lemma gaussProdArchWeight_nonneg (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ)
    {N K₀ : ℝ} (hN : 0 < N) (hK₀ : 0 < K₀) (i : Fin 4) (n : ℤ) :
    0 ≤ gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n := by
  unfold gaussProdArchWeight
  refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (sectorRamp_nonneg _ _ _) ?_
  refine tsum_nonneg fun xy ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_pos hK₀ hN).le) (hatFuncFT_nonneg _)
  · exact le_rfl

/-- **Section 6 Archimedean Lower Bound for Each Parity Class `i ∈ {1, 2, 3}`**. -/
theorem gaussProdArchWeight_lower_of_sector
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    {cSec cCurv R₁ R₂ X N K₀ : ℝ}
    (_hcSec : 0 < cSec) (hcCurv : 0 < cCurv) (hX : 0 < X) (hN : 0 < N)
    (hK₀ : 2 ≤ K₀) (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    (hsec : cSec * Real.exp (apollonianCriticalExponent * (R₁ + R₂)) ≤
      (((spinProdEnsemble R₁ R₂).filter (fun p ↦
        cCurv * Real.exp (R₁ + R₂) ≤ ((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℝ))).card : ℝ))
    {C_v : ℝ} (hC_v_pos : 0 < C_v)
    (hcurv_ub : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    (hN_large : 16 * C_v * Real.exp (R₁ + R₂) ≤ N)
    (hK₀_small :
      let Dmax : ℕ := Nat.ceil (Real.sqrt (32 * C_v * N / (cCurv ^ 2 * Real.exp (R₁ + R₂)))) + 1
      48 * (1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)) *
        (Real.sqrt (8 * C_v * N / (cCurv ^ 2 * Real.exp (R₁ + R₂))) +
          2 * Real.sqrt (4 * C_v * N / (cCurv ^ 2 * Real.exp (R₁ + R₂))) +
          Real.sqrt (8 * C_v * N / (cCurv ^ 2 * Real.exp (R₁ + R₂)))) +
        72 * (Dmax : ℝ) ≤
      (semicircleArea / (18 * C_v * Real.exp (R₁ + R₂))) * (N / (2 * K₀)))
    {n : ℤ} (hn_lo : N / 2 < (n : ℝ)) (hn_hi : (n : ℝ) ≤ N)
    (i : Fin 4) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    (cSec * Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (2 / Real.pi) ^ 2 *
      (semicircleArea / (72 * C_v))) *
      (Real.exp (R₁ + R₂)) ^ (apollonianCriticalExponent - 1) ≤
      gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n := by
  set T := Real.exp (R₁ + R₂)
  have hT_pos : 0 < T := Real.exp_pos _
  have hK₀_pos : 0 < K₀ := by linarith
  set c0 := Real.pi / X ^ 2
  have hc0 : 0 < c0 := by positivity
  have hsum0 := summable_exp_neg_sq hc0
  have hprod0 : Summable (fun xy : ℤ × ℤ ↦
      Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) :=
    (hsum0.mul_of_nonneg hsum0 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)).congr fun xy ↦ by rw [← Real.exp_add]; congr 1; ring
  set Ssec := (spinProdEnsemble R₁ R₂).filter
    (fun p ↦ cCurv * T ≤ ((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℝ))
  have hper_p : ∀ p ∈ Ssec,
      Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (2 / Real.pi) ^ 2 *
        (semicircleArea / (72 * C_v * T)) ≤
      gaussProdWeight v₀ cCurv R₁ R₂ p *
        ∑' xy : ℤ × ℤ,
          if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              (K₀ / N) * hatFuncFT (K₀ / N *
                ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ))
          else 0 := by
    intro p hp
    have hp_mem : p ∈ spinProdEnsemble R₁ R₂ := (Finset.mem_filter.mp hp).1
    have ha_ge : cCurv * T ≤ ((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℝ) := (Finset.mem_filter.mp hp).2
    have hw1 : gaussProdWeight v₀ cCurv R₁ R₂ p = 1 :=
      sectorRamp_eq_one_of_ge hcCurv hT_pos ha_ge
    rw [hw1, one_mul]
    set v := spinProdMat R₁ R₂ p *ᵥ v₀
    have hg_mon : spinProdMat R₁ R₂ p ∈ apollonianMonoid := spinProdMat_mem_apollonianMonoid R₁ R₂ p
    have hdesc_v : descartesForm v = 0 := by
      rw [(apollonianMonoid_preserves hg_mon).2 v₀, hdesc]
    have hsum_v : 0 < v 0 + v 1 + v 2 + v 3 :=
      apollonianMonoid_preserves_sum_pos hg_mon hdesc hsum
    have ha_pos : 0 < v 0 := by exact_mod_cast ((mul_pos hcCurv hT_pos).trans_le ha_ge)
    have hAC_pos := parabolicAC_pos_of_pos_cone hdesc_v hsum_v ha_pos
    have hdisc_v : parabolicA v * parabolicC v - parabolicB v ^ 2 = (v 0) ^ 2 :=
      parabolicQuad_disc hdesc_v
    have ha_le : (v 0 : ℝ) ≤ C_v * T := (le_abs_self _).trans (hcurv_ub p hp_mem 0)
    have hA_le : (parabolicA v : ℝ) ≤ 2 * C_v * T := by
      dsimp only [parabolicA]; push_cast
      linarith [(le_abs_self _).trans (hcurv_ub p hp_mem 0),
        (le_abs_self _).trans (hcurv_ub p hp_mem 1)]
    have hC_le : (parabolicC v : ℝ) ≤ 2 * C_v * T := by
      dsimp only [parabolicC]; push_cast
      linarith [(le_abs_self _).trans (hcurv_ub p hp_mem 0),
        (le_abs_self _).trans (hcurv_ub p hp_mem 2)]
    set R₁_a : ℝ := (n : ℝ) + (v 0 : ℝ) - N / (4 * K₀)
    set R₂_a : ℝ := (n : ℝ) + (v 0 : ℝ) + N / (4 * K₀)
    have hR₁_a_pos : 0 < R₁_a := by
      have : N / (4 * K₀) ≤ N / 8 :=
        div_le_div_of_nonneg_left hN.le (by norm_num) (by linarith)
      have ha_nn : (0 : ℝ) ≤ (v 0 : ℝ) := by positivity
      linarith
    have hR₁₂_a : R₁_a < R₂_a := by
      have : 0 < N / (4 * K₀) := by positivity
      linarith
    have hR₂_a_le : R₂_a ≤ 2 * N := by
      have : N / (4 * K₀) ≤ N / 8 :=
        div_le_div_of_nonneg_left hN.le (by norm_num) (by linarith)
      linarith
    set Sann :=
      (ellipticAnnulus (parabolicA v) (parabolicB v) (parabolicC v) (v 0) R₁_a R₂_a).filter
      (fun xy ↦ Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i)
    have hterm_sum : Summable (fun xy : ℤ × ℤ ↦
        if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
            (K₀ / N) * hatFuncFT (K₀ / N *
              ((parabolicQuad v xy.1 xy.2 - v 0 - n : ℤ) : ℝ))
        else 0) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_pos hK₀_pos hN).le)
            (hatFuncFT_nonneg _)
        · exact le_rfl) (fun xy ↦ ?_) (hprod0.mul_right (K₀ / N))
      split_ifs
      · calc Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * hatFuncFT _
            ≤ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * 1 := by
              gcongr; exact hatFuncFT_le_one _
          _ = Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) := mul_one _
      · positivity
    have htsum_ge_fin : ∑ xy ∈ Sann,
        (Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          (K₀ / N) * hatFuncFT (K₀ / N *
            ((parabolicQuad v xy.1 xy.2 - v 0 - n : ℤ) : ℝ))) ≤
        ∑' xy : ℤ × ℤ,
          if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              (K₀ / N) * hatFuncFT (K₀ / N *
                ((parabolicQuad v xy.1 xy.2 - v 0 - n : ℤ) : ℝ))
          else 0 := by
      calc ∑ xy ∈ Sann, _
          = ∑ xy ∈ Sann, (if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
              Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                (K₀ / N) * hatFuncFT (K₀ / N *
                  ((parabolicQuad v xy.1 xy.2 - v 0 - n : ℤ) : ℝ)) else 0) := by
            refine Finset.sum_congr rfl fun xy hxy ↦ ?_
            simp [(Finset.mem_filter.mp hxy).2]
        _ ≤ _ := hterm_sum.sum_le_tsum Sann (fun _ _ ↦ by
            split_ifs
            · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_pos hK₀_pos hN).le)
                (hatFuncFT_nonneg _)
            · exact le_rfl)
    have hpt_lb : ∀ xy ∈ Sann,
        Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (K₀ / N) * (2 / Real.pi) ^ 2 ≤
        Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          (K₀ / N) * hatFuncFT (K₀ / N *
            ((parabolicQuad v xy.1 xy.2 - v 0 - n : ℤ) : ℝ)) := by
      intro xy hxy
      have hR₂_a_pos : 0 < R₂_a := hR₁_a_pos.trans hR₁₂_a
      have hmem := (mem_ellipticAnnulus hAC_pos.1 hAC_pos.2 hdisc_v ha_pos hR₂_a_pos xy).mp
        (Finset.mem_filter.mp hxy).1
      have hcoord := parabolicQuad_coord_bounds hdesc_v xy.1 xy.2
      have hfq_lt : (parabolicQuad v xy.1 xy.2 : ℝ) < R₂_a := by
        simpa [parabolicQuad] using hmem.2
      have hx2y2 : (xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2 ≤ (8 * C_v / cCurv ^ 2) * X ^ 2 := by
        have h1 : (v 0 : ℝ) ^ 2 * (xy.2 : ℝ) ^ 2 ≤
            (parabolicA v : ℝ) * (parabolicQuad v xy.1 xy.2 : ℝ) := by
          exact_mod_cast hcoord.1
        have h2 : (v 0 : ℝ) ^ 2 * (xy.1 : ℝ) ^ 2 ≤
            (parabolicC v : ℝ) * (parabolicQuad v xy.1 xy.2 : ℝ) := by
          exact_mod_cast hcoord.2
        have hsum_xy : (v 0 : ℝ) ^ 2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) ≤
            ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a := by
          have hAC_nn : (0 : ℝ) ≤ (parabolicA v : ℝ) + (parabolicC v : ℝ) := by
            have := Int.cast_pos (R := ℝ).mpr hAC_pos.1
            have := Int.cast_pos (R := ℝ).mpr hAC_pos.2
            linarith
          calc (v 0 : ℝ) ^ 2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)
              = (v 0 : ℝ) ^ 2 * (xy.2 : ℝ) ^ 2 + (v 0 : ℝ) ^ 2 * (xy.1 : ℝ) ^ 2 := by ring
            _ ≤ (parabolicA v : ℝ) * (parabolicQuad v xy.1 xy.2 : ℝ) +
                (parabolicC v : ℝ) * (parabolicQuad v xy.1 xy.2 : ℝ) := add_le_add h1 h2
            _ = ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * (parabolicQuad v xy.1 xy.2 : ℝ) := by
                ring
            _ ≤ ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a :=
                mul_le_mul_of_nonneg_left hfq_lt.le hAC_nn
        have ha2_ge : (cCurv * T) ^ 2 ≤ (v 0 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ha_ge 2
        have hnum : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a ≤ 8 * C_v * T * N := by
          calc ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a
              ≤ (4 * C_v * T) * (2 * N) :=
                mul_le_mul (by linarith) hR₂_a_le hR₂_a_pos.le (by positivity)
            _ = 8 * C_v * T * N := by ring
        have h3 : (cCurv * T) ^ 2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) ≤ 8 * C_v * T * N :=
          (mul_le_mul_of_nonneg_right ha2_ge (by positivity)).trans (hsum_xy.trans hnum)
        rw [← hTX] at h3
        have hcT2 : 0 < (cCurv * T) ^ 2 := by positivity
        rw [show 8 * C_v / cCurv ^ 2 * X ^ 2 = (8 * C_v * T * (T * X ^ 2)) / (cCurv * T) ^ 2 by
          field_simp]
        exact (le_div_iff₀ hcT2).mpr (by linarith)
      have hexp_ge : Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) ≤
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hmul : c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) ≤ 8 * Real.pi * C_v / cCurv ^ 2 := by
          calc c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)
              ≤ (Real.pi / X ^ 2) * ((8 * C_v / cCurv ^ 2) * X ^ 2) := by gcongr
            _ = 8 * Real.pi * C_v / cCurv ^ 2 := by field_simp
        linarith
      have hhat_ge : (2 / Real.pi) ^ 2 ≤
          hatFuncFT (K₀ / N * ((parabolicQuad v xy.1 xy.2 - v 0 - n : ℤ) : ℝ)) := by
        refine hatFuncFT_ge_of_abs_le_half ?_
        have hdiff : |(parabolicQuad v xy.1 xy.2 : ℝ) - (v 0 : ℝ) - (n : ℝ)| ≤ N / (4 * K₀) := by
          rw [abs_le]
          have h1 : R₁_a < (parabolicQuad v xy.1 xy.2 : ℝ) := by simpa [parabolicQuad] using hmem.1
          constructor <;> linarith
        push_cast
        rw [abs_mul, abs_of_pos (div_pos hK₀_pos hN)]
        calc K₀ / N * |(parabolicQuad v xy.1 xy.2 : ℝ) - (v 0 : ℝ) - (n : ℝ)|
            ≤ K₀ / N * (N / (4 * K₀)) := by gcongr
          _ = 1 / 4 := by field_simp
          _ ≤ 1 / 2 := by norm_num
      have hK_nn : 0 ≤ K₀ / N := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_right hexp_ge hK_nn) hhat_ge
        (by positivity) (mul_nonneg (Real.exp_pos _).le hK_nn)
    have hcard_lb := ellipticAnnulus_parity_card_ge hAC_pos.1 hAC_pos.2 hdisc_v ha_pos
      hR₁_a_pos hR₁₂_a i hi
    have hSann_ge : (semicircleArea / (36 * C_v * T)) * (N / K₀) ≤ (Sann.card : ℝ) := by
      have hdiff_R : R₂_a - R₁_a = N / (2 * K₀) := by dsimp only [R₁_a, R₂_a]; ring
      have hmain_ge : (semicircleArea / (9 * C_v * T)) * (N / (2 * K₀)) ≤
          (semicircleArea / (9 * (v 0 : ℝ))) * (R₂_a - R₁_a) := by
        rw [hdiff_R]
        have hsemi_pos : 0 < semicircleArea := by linarith [one_half_le_semicircleArea]
        have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Int.cast_pos (R := ℝ).mpr ha_pos
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hsemi_pos.le (by positivity) (by linarith [ha_le]))
          (by positivity)
      set D_v : ℕ := Nat.ceil (Real.sqrt (4 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) /
        (v 0 : ℝ)) + 1
      set Dmax : ℕ := Nat.ceil (Real.sqrt (32 * C_v * N / (cCurv ^ 2 * T))) + 1
      have hA_lb_v : cCurv ^ 2 * T / (2 * C_v) ≤ (parabolicA v : ℝ) := by
        have hdisc_r : (parabolicA v : ℝ) * (parabolicC v : ℝ) - (parabolicB v : ℝ) ^ 2 =
            (v 0 : ℝ) ^ 2 := by exact_mod_cast hdisc_v
        have hAC_ge : (cCurv * T) ^ 2 ≤ (parabolicA v : ℝ) * (parabolicC v : ℝ) := by
          have h1 := pow_le_pow_left₀ (by positivity) ha_ge 2
          have h2 := sq_nonneg (parabolicB v : ℝ)
          linarith
        rw [div_le_iff₀ (by positivity)]
        have hA_nn : (0 : ℝ) ≤ (parabolicA v : ℝ) := (Int.cast_pos (R := ℝ).mpr hAC_pos.1).le
        have h3 : (parabolicA v : ℝ) * (parabolicC v : ℝ) ≤ (parabolicA v : ℝ) * (2 * C_v * T) :=
          mul_le_mul_of_nonneg_left hC_le hA_nn
        have h4 : cCurv ^ 2 * T * (2 * C_v) * T = (cCurv * T) ^ 2 * (2 * C_v) := by ring
        have h5 : (cCurv * T) ^ 2 ≤ (parabolicA v : ℝ) * (2 * C_v * T) := hAC_ge.trans h3
        have h6 : (cCurv ^ 2 * T) * T ≤ ((parabolicA v : ℝ) * (2 * C_v)) * T := by
          linarith [show (cCurv * T) ^ 2 = (cCurv ^ 2 * T) * T by ring,
            show (parabolicA v : ℝ) * (2 * C_v * T) = ((parabolicA v : ℝ) * (2 * C_v)) * T by ring]
        exact le_of_mul_le_mul_right h6 hT_pos
      have hC_lb_v : cCurv ^ 2 * T / (2 * C_v) ≤ (parabolicC v : ℝ) := by
        have hdisc_r : (parabolicA v : ℝ) * (parabolicC v : ℝ) - (parabolicB v : ℝ) ^ 2 =
            (v 0 : ℝ) ^ 2 := by exact_mod_cast hdisc_v
        have hAC_ge : (cCurv * T) ^ 2 ≤ (parabolicA v : ℝ) * (parabolicC v : ℝ) := by
          have h1 := pow_le_pow_left₀ (by positivity) ha_ge 2
          have h2 := sq_nonneg (parabolicB v : ℝ)
          linarith
        rw [div_le_iff₀ (by positivity)]
        have hC_nn : (0 : ℝ) ≤ (parabolicC v : ℝ) := (Int.cast_pos (R := ℝ).mpr hAC_pos.2).le
        have h3 : (parabolicA v : ℝ) * (parabolicC v : ℝ) ≤ (2 * C_v * T) * (parabolicC v : ℝ) :=
          mul_le_mul_of_nonneg_right hA_le hC_nn
        have h5 : (cCurv * T) ^ 2 ≤ (2 * C_v * T) * (parabolicC v : ℝ) := hAC_ge.trans h3
        have h6 : (cCurv ^ 2 * T) * T ≤ ((parabolicC v : ℝ) * (2 * C_v)) * T := by
          linarith [show (cCurv * T) ^ 2 = (cCurv ^ 2 * T) * T by ring,
            show (2 * C_v * T) * (parabolicC v : ℝ) = ((parabolicC v : ℝ) * (2 * C_v)) * T by ring]
        exact le_of_mul_le_mul_right h6 hT_pos
      have hDv_le : D_v ≤ Dmax := by
        dsimp only [D_v, Dmax]
        have h1 : Real.sqrt (4 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) / (v 0 : ℝ) ≤
            Real.sqrt (32 * C_v * N / (cCurv ^ 2 * T)) := by
          calc Real.sqrt (4 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) / (v 0 : ℝ)
              ≤ Real.sqrt (4 * (4 * C_v * T) * (2 * N)) / (cCurv * T) :=
                div_le_div₀ (Real.sqrt_nonneg _)
                  (Real.sqrt_le_sqrt (mul_le_mul (by linarith [hA_le, hC_le]) hR₂_a_le
                    (hR₁_a_pos.trans hR₁₂_a).le (by positivity)))
                  (mul_pos hcCurv hT_pos) ha_ge
            _ = Real.sqrt (32 * C_v * T * N / (cCurv * T) ^ 2) := by
                rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring_nf
            _ = Real.sqrt (32 * C_v * N / (cCurv ^ 2 * T)) := by congr 1; field_simp
        exact Nat.add_le_add_right (Nat.ceil_mono h1) 1
      have hsq_AC : Real.sqrt (((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) / (v 0 : ℝ) ≤
          Real.sqrt (8 * C_v * N / (cCurv ^ 2 * T)) := by
        calc Real.sqrt (((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) / (v 0 : ℝ)
            ≤ Real.sqrt ((4 * C_v * T) * (2 * N)) / (cCurv * T) :=
              div_le_div₀ (Real.sqrt_nonneg _)
                (Real.sqrt_le_sqrt (mul_le_mul (by linarith [hA_le, hC_le]) hR₂_a_le
                  (hR₁_a_pos.trans hR₁₂_a).le (by positivity)))
                (mul_pos hcCurv hT_pos) ha_ge
          _ = Real.sqrt (8 * C_v * T * N / (cCurv * T) ^ 2) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring_nf
          _ = Real.sqrt (8 * C_v * N / (cCurv ^ 2 * T)) := by congr 1; field_simp
      have hsq_AC2 : Real.sqrt (R₂_a * ((parabolicA v : ℝ) + (parabolicC v : ℝ))) / (v 0 : ℝ) ≤
          Real.sqrt (8 * C_v * N / (cCurv ^ 2 * T)) := by
        rw [mul_comm R₂_a]; exact hsq_AC
      have hsq_A : Real.sqrt (R₂_a / (parabolicA v : ℝ)) ≤
          Real.sqrt (4 * C_v * N / (cCurv ^ 2 * T)) := by
        apply Real.sqrt_le_sqrt
        have hA_r : (0 : ℝ) < (parabolicA v : ℝ) := Int.cast_pos.mpr hAC_pos.1
        calc R₂_a / (parabolicA v : ℝ)
            ≤ (2 * N) / (cCurv ^ 2 * T / (2 * C_v)) :=
              div_le_div₀ (by positivity) hR₂_a_le (by positivity) hA_lb_v
          _ = 4 * C_v * N / (cCurv ^ 2 * T) := by field_simp; ring
      have hsq_C : Real.sqrt (R₂_a / (parabolicC v : ℝ)) ≤
          Real.sqrt (4 * C_v * N / (cCurv ^ 2 * T)) := by
        apply Real.sqrt_le_sqrt
        have hC_r : (0 : ℝ) < (parabolicC v : ℝ) := Int.cast_pos.mpr hAC_pos.2
        calc R₂_a / (parabolicC v : ℝ)
            ≤ (2 * N) / (cCurv ^ 2 * T / (2 * C_v)) :=
              div_le_div₀ (by positivity) hR₂_a_le (by positivity) hC_lb_v
          _ = 4 * C_v * N / (cCurv ^ 2 * T) := by field_simp; ring
      have hlog_le : 1 + ∑ d ∈ Finset.Icc 2 D_v, (1 : ℝ) / (d : ℝ) ≤
          1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ) := by
        linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hDv_le)
          (fun _ _ _ ↦ by positivity : ∀ d ∈ Finset.Icc 2 Dmax, d ∉ Finset.Icc 2 D_v →
            (0 : ℝ) ≤ 1 / (d : ℝ))]
      have hDv_r : (D_v : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hDv_le
      have hlog_nn : 0 ≤ 1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ) :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hsum_sq_nn :
          0 ≤ Real.sqrt (((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) / (v 0 : ℝ) +
          Real.sqrt (R₂_a / (parabolicA v : ℝ)) + Real.sqrt (R₂_a / (parabolicC v : ℝ)) +
          Real.sqrt (R₂_a * ((parabolicA v : ℝ) + (parabolicC v : ℝ))) / (v 0 : ℝ) := by positivity
      have herr_le :
          48 * (1 + ∑ d ∈ Finset.Icc 2 D_v, (1 : ℝ) / (d : ℝ)) *
            (Real.sqrt (((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) / (v 0 : ℝ) +
              Real.sqrt (R₂_a / (parabolicA v : ℝ)) + Real.sqrt (R₂_a / (parabolicC v : ℝ)) +
              Real.sqrt (R₂_a * ((parabolicA v : ℝ) + (parabolicC v : ℝ))) / (v 0 : ℝ)) +
            72 * (D_v : ℝ) ≤
          (semicircleArea / (18 * C_v * T)) * (N / (2 * K₀)) := by
        have h1 : 48 * (1 + ∑ d ∈ Finset.Icc 2 D_v, (1 : ℝ) / (d : ℝ)) *
            (Real.sqrt (((parabolicA v : ℝ) + (parabolicC v : ℝ)) * R₂_a) / (v 0 : ℝ) +
              Real.sqrt (R₂_a / (parabolicA v : ℝ)) + Real.sqrt (R₂_a / (parabolicC v : ℝ)) +
              Real.sqrt (R₂_a * ((parabolicA v : ℝ) + (parabolicC v : ℝ))) / (v 0 : ℝ)) ≤
            48 * (1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)) *
            (Real.sqrt (8 * C_v * N / (cCurv ^ 2 * T)) +
              2 * Real.sqrt (4 * C_v * N / (cCurv ^ 2 * T)) +
              Real.sqrt (8 * C_v * N / (cCurv ^ 2 * T))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
            (by linarith [hsq_AC, hsq_A, hsq_C, hsq_AC2]) hsum_sq_nn (by positivity)
        linarith [hK₀_small]
      have hhalf : (semicircleArea / (36 * C_v * T)) * (N / K₀) =
          (semicircleArea / (9 * C_v * T)) * (N / (2 * K₀)) -
            (semicircleArea / (18 * C_v * T)) * (N / (2 * K₀)) := by ring
      linarith [hcard_lb, hmain_ge, herr_le, hhalf]
    refine le_trans ?_ ((Finset.sum_le_sum hpt_lb).trans htsum_ge_fin)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (K₀ / N) *
        (2 / Real.pi) ^ 2 := by positivity
    have h1 : (semicircleArea / (36 * C_v * T)) * (N / K₀) *
        (Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (K₀ / N) * (2 / Real.pi) ^ 2) ≤
        (Sann.card : ℝ) *
        (Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (K₀ / N) * (2 / Real.pi) ^ 2) :=
      mul_le_mul_of_nonneg_right hSann_ge hnn
    have hsemi_nn : 0 ≤ semicircleArea := by linarith [one_half_le_semicircleArea]
    have heq : Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (2 / Real.pi) ^ 2 *
        (semicircleArea / (72 * C_v * T)) =
        (semicircleArea / (36 * C_v * T)) * (N / K₀) *
          (Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (K₀ / N) * (2 / Real.pi) ^ 2) / 2 := by
      field_simp; ring
    have h2 : 0 ≤ (semicircleArea / (36 * C_v * T)) * (N / K₀) *
        (Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (K₀ / N) * (2 / Real.pi) ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg hsemi_nn (by positivity))
        (div_nonneg hN.le hK₀_pos.le)) hnn
    linarith [h1, heq, h2]
  have hsub_sec : Ssec ⊆ spinProdEnsemble R₁ R₂ := Finset.filter_subset _ _
  have htot : (Ssec.card : ℝ) *
      (Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (2 / Real.pi) ^ 2 *
        (semicircleArea / (72 * C_v * T))) ≤
      gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n := by
    unfold gaussProdArchWeight
    calc (Ssec.card : ℝ) * _
        = ∑ _p ∈ Ssec, _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Ssec, _ := Finset.sum_le_sum hper_p
      _ ≤ ∑ p ∈ spinProdEnsemble R₁ R₂, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sec fun p _ _ ↦
            mul_nonneg (sectorRamp_nonneg _ _ _) (tsum_nonneg fun _ ↦ by
              split_ifs
              · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_pos hK₀_pos hN).le)
                  (hatFuncFT_nonneg _)
              · exact le_rfl)
  have hT_pow : Real.exp (apollonianCriticalExponent * (R₁ + R₂)) / T =
      T ^ (apollonianCriticalExponent - 1) := by
    dsimp only [T]
    rw [Real.rpow_sub hT_pos, Real.rpow_one, Real.rpow_def_of_pos hT_pos, Real.log_exp]
    rw [mul_comm (R₁ + R₂)]
  calc (cSec * Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (2 / Real.pi) ^ 2 *
        (semicircleArea / (72 * C_v))) * T ^ (apollonianCriticalExponent - 1)
      = (cSec * Real.exp (apollonianCriticalExponent * (R₁ + R₂))) *
          (Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (2 / Real.pi) ^ 2 *
            (semicircleArea / (72 * C_v * T))) := by
        rw [← hT_pow]; ring
    _ ≤ (Ssec.card : ℝ) *
          (Real.exp (-(8 * Real.pi * C_v / cCurv ^ 2)) * (2 / Real.pi) ^ 2 *
            (semicircleArea / (72 * C_v * T))) := by
        have hsemi_nn : 0 ≤ semicircleArea := by linarith [one_half_le_semicircleArea]
        exact mul_le_mul_of_nonneg_right hsec (by positivity)
    _ ≤ gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n := htot

end Papers.arxiv_1205_4416

/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section89BilinearCore
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8 `q`-Sum Bounds for Trivial and CRT-Split Pair Sums

Provides the elementary arithmetic series bounds and per-pair `q ∈ [Q₀, X_nat)` sum bounds used
in Section 8 (`Section8MinorArcs.lean`):
1. `sum_inv_Icc_le`: `∑ m ∈ Icc 1 B, 1 / m ≤ 1 + log B`.
2. `sum_inv_rpow_nine_eighths_le`: `∑ m ∈ Icc 1 B, m^(-9/8) ≤ 9`.
3. `sum_smooth_inv_rpow_le`: `∑_{n ≤ B, pf(n) ⊆ pf(M)} n^(-7/16) ≤ τ(M)^2`.
4. `section8_trivial_q_sum_le`: Case 1 & Case 2 `q`-sum bound via `pairExpSum_q_q0_trivial_le`.
5. `section8_case3_q_sum_le`: Case 3 (`a ≠ a'`, `gcd(a, a') ≤ H`) `q`-sum bound via the 8-factor
   CRT splitting into `(qt, q_d, q_a, q_good, g₁, g₂, g₃, m)`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Elementary Harmonic, `p`-Series, and Smooth-Number Sums -/

/-- Harmonic sum bound: `∑ m ∈ Icc 1 B, (1 : ℝ) / m ≤ 1 + Real.log B` for all `B ≥ 1`. -/
theorem sum_inv_Icc_le {B : ℕ} (hB : 1 ≤ B) :
    ∑ m ∈ Finset.Icc 1 B, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (B : ℝ) := by
  induction B with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        rw [inv_div] at h2
        linarith
      linarith [ih hk1]

/-- Elementary `p`-series bound: `∑ m ∈ Icc 1 B, (m : ℝ) ^ (-(9/8)) ≤ 9` for all `B : ℕ`. -/
theorem sum_inv_rpow_nine_eighths_le (B : ℕ) :
    ∑ m ∈ Finset.Icc 1 B, (m : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 9 := by
  have hstep : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ^ (-(9 / 8 : ℝ)) ≤
        8 * (((m - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - (m : ℝ) ^ (-(1 / 8 : ℝ))) := by
    intro m hm
    set x : ℝ := ((m - 1 : ℕ) : ℝ)
    set y : ℝ := (m : ℝ)
    have hx : 0 < x := by
      dsimp only [x]
      have h1 : 0 < m - 1 := by omega
      exact_mod_cast h1
    have hy : 0 < y := by
      dsimp only [y]
      exact_mod_cast (show 0 < m by omega)
    have hxy : y = x + 1 := by
      dsimp only [x, y]
      have h1 : m - 1 + 1 = m := by omega
      have h2 : (((m - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) := by exact_mod_cast h1
      push_cast at h2; exact h2.symm
    set u : ℝ := x ^ (-(1 / 8 : ℝ))
    set v : ℝ := y ^ (-(1 / 8 : ℝ))
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hx _
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hy _
    have hvu : v ≤ u := by
      dsimp only [u, v]
      rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx _)
        (Real.rpow_le_rpow hx.le (by linarith) (by norm_num))
    have hu8 : u ^ 8 = 1 / x := by
      dsimp only [u]
      rw [← Real.rpow_natCast (x ^ (-(1 / 8 : ℝ))) 8, ← Real.rpow_mul hx.le]
      norm_num; rw [Real.rpow_neg_one]
    have hv8 : v ^ 8 = 1 / y := by
      dsimp only [v]
      rw [← Real.rpow_natCast (y ^ (-(1 / 8 : ℝ))) 8, ← Real.rpow_mul hy.le]
      norm_num; rw [Real.rpow_neg_one]
    have hdiff8 : u ^ 8 - v ^ 8 = (u - v) * (∑ k ∈ Finset.range 8, u ^ k * v ^ (7 - k)) := by
      simp [Finset.sum_range_succ]; ring
    have hsum_le : ∑ k ∈ Finset.range 8, u ^ k * v ^ (7 - k) ≤ 8 * u ^ 7 := by
      calc ∑ k ∈ Finset.range 8, u ^ k * v ^ (7 - k)
          ≤ ∑ k ∈ Finset.range 8, u ^ k * u ^ (7 - k) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hv_pos.le hvu _) (pow_nonneg hu_pos.le _)
        _ = ∑ k ∈ Finset.range 8, u ^ 7 := Finset.sum_congr rfl fun k hk ↦ by
            rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.mp hk; omega)]
        _ = 8 * u ^ 7 := by simp
    have h1 : 1 / (x * y) = u ^ 8 - v ^ 8 := by
      rw [hu8, hv8, hxy]; field_simp; ring
    have h2 : 1 / (x * y) ≤ 8 * u ^ 7 * (u - v) := by
      rw [h1, hdiff8]
      have := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hvu)
      linarith
    have hdiv : y ^ (-(9 / 8 : ℝ)) ≤ 1 / (x * y) / u ^ 7 := by
      rw [le_div_iff₀ (pow_pos hu_pos 7)]
      have hu7 : u ^ 7 = x ^ (-(7 / 8 : ℝ)) := by
        dsimp only [u]
        rw [← Real.rpow_natCast (x ^ (-(1 / 8 : ℝ))) 7, ← Real.rpow_mul hx.le]; norm_num
      rw [hu7]
      have h1' : y ^ (-(9 / 8 : ℝ)) = y ^ (-1 : ℝ) * y ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hy]; norm_num
      have h2' : x ^ (-1 : ℝ) = x ^ (-(7 / 8 : ℝ)) * x ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx]; norm_num
      have hinv_eq : 1 / (x * y) = y ^ (-1 : ℝ) * x ^ (-1 : ℝ) := by
        rw [one_div, mul_inv, mul_comm x⁻¹ y⁻¹, Real.rpow_neg_one, Real.rpow_neg_one]
      rw [h1', hinv_eq, h2']
      have h3' : y ^ (-(1 / 8 : ℝ)) * x ^ (-(7 / 8 : ℝ)) ≤
          x ^ (-(7 / 8 : ℝ)) * x ^ (-(1 / 8 : ℝ)) := by
        rw [mul_comm (y ^ (-(1 / 8 : ℝ))) _]
        exact mul_le_mul_of_nonneg_left hvu (Real.rpow_pos_of_pos hx _).le
      have h4' : y ^ (-1 : ℝ) * y ^ (-(1 / 8 : ℝ)) * x ^ (-(7 / 8 : ℝ)) =
          y ^ (-1 : ℝ) * (y ^ (-(1 / 8 : ℝ)) * x ^ (-(7 / 8 : ℝ))) := by ring
      rw [h4']
      exact mul_le_mul_of_nonneg_left h3' (Real.rpow_pos_of_pos hy _).le
    have h3 : 1 / (x * y) / u ^ 7 ≤ 8 * (u - v) := by
      rw [div_le_iff₀ (pow_pos hu_pos 7)]; linarith
    exact hdiv.trans h3
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ (-(9 / 8 : ℝ)) ≤
        9 - 8 * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ r ihr =>
      by_cases hr : r = 0
      · subst hr; norm_num
      · have hr1 : 1 ≤ r := by omega
        have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hs := hstep (r + 1) (by omega)
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub] at hs
        linarith [ihr hr1]
  by_cases hB : B = 0
  · subst hB; norm_num
  · have h1 := htel B (by omega)
    have hpos : (0 : ℝ) ≤ 8 * (B : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
    linarith

/-- Smooth-number `7/16`-series bound: for any `B, M : ℕ` with `1 ≤ M`,
`∑_{n ∈ Icc 1 B, n.primeFactors ⊆ M.primeFactors} n^(-7/16) ≤ (M.divisors.card : ℝ)^2`. -/
theorem sum_smooth_inv_rpow_le (B : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ (Finset.Icc 1 B).filter (fun n ↦ n.primeFactors ⊆ M.primeFactors),
      (n : ℝ) ^ (-(7 / 16 : ℝ)) ≤ (M.divisors.card : ℝ) ^ 2 := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∑ n ∈ (Finset.Icc 1 B).filter (fun n ↦ n.primeFactors ⊆ S),
        (n : ℝ) ^ (-(7 / 16 : ℝ)) ≤ (4 : ℝ) ^ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      have hsub : (Finset.Icc 1 B).filter (fun n ↦ n.primeFactors ⊆ ∅) ⊆ {1} := by
        intro n hn
        have h1 := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp h1.1).1
        have hemp : n.primeFactors = ∅ := Finset.subset_empty.mp h1.2
        have hne1 : n = 1 := by
          by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
          rw [hemp] at hmem; exact Finset.notMem_empty p hmem
        simp [hne1]
      calc ∑ n ∈ (Finset.Icc 1 B).filter (fun n ↦ n.primeFactors ⊆ ∅),
              (n : ℝ) ^ (-(7 / 16 : ℝ))
          ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (-(7 / 16 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 1 := by simp
        _ = (4 : ℝ) ^ (∅ : Finset ℕ).card := by simp
    | @insert p S hp_not ih =>
      intro hpr
      have hp : Nat.Prime p := hpr p (Finset.mem_insert_self p S)
      have hS_pr : ∀ r ∈ S, Nat.Prime r := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
      rw [Finset.card_insert_of_notMem hp_not, pow_succ']
      let f : ℕ → ℕ × ℕ := fun n ↦ (n.factorization p, n / p ^ n.factorization p)
      let dom := (Finset.Icc 1 B).filter (fun n ↦ n.primeFactors ⊆ insert p S)
      let cod := (Finset.range (B + 1)) ×ˢ ((Finset.Icc 1 B).filter (fun m ↦ m.primeFactors ⊆ S))
      have hf_mem : ∀ n ∈ dom, f n ∈ cod := by
        intro n hn
        have h1 := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp h1.1).1
        have hnB : n ≤ B := (Finset.mem_Icc.mp h1.1).2
        have hn0 : n ≠ 0 := by omega
        set k := n.factorization p
        set m := n / p ^ k
        have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
        have hk_le : k < B + 1 := by
          have h2k : k < 2 ^ k := Nat.lt_two_pow_self
          have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          have hle_n : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
          omega
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (Nat.pow_pos hp.pos)
        have hmB : m ≤ B := (Nat.div_le_self n _).trans hnB
        have hm_pf : m.primeFactors ⊆ S := by
          intro r hr
          have hr_pr := Nat.prime_of_mem_primeFactors hr
          have hr_dvd_m : r ∣ m := Nat.dvd_of_mem_primeFactors hr
          have hr_dvd_n : r ∣ n := hr_dvd_m.trans (by rw [← hmul]; exact dvd_mul_left m _)
          have hr_mem : r ∈ insert p S := h1.2 (Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_n, hn0⟩)
          rcases Finset.mem_insert.mp hr_mem with hreq | hrS
          · exfalso
            rw [hreq] at hr_dvd_m
            have hp_dvd_pk1 : p ^ (k + 1) ∣ n := by
              rw [← hmul, pow_succ]; exact mul_dvd_mul_left (p ^ k) hr_dvd_m
            have hle_k : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hn0).mp hp_dvd_pk1
            omega
          · exact hrS
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_le,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmB⟩, hm_pf⟩⟩
      have hf_inj : Set.InjOn f dom := by
        intro n₁ _ n₂ _ heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        have hmul1 : p ^ n₁.factorization p * (n₁ / p ^ n₁.factorization p) = n₁ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)
        have hmul2 : p ^ n₂.factorization p * (n₂ / p ^ n₂.factorization p) = n₂ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)
        rw [← hmul1, ← hmul2, h2, h1]
      have hterm : ∀ n ∈ dom, (n : ℝ) ^ (-(7 / 16 : ℝ)) =
          ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ (f n).1 * ((f n).2 : ℝ) ^ (-(7 / 16 : ℝ)) := by
        intro n _
        have hmul : p ^ (f n).1 * (f n).2 = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
          ← Real.rpow_natCast (p : ℝ) (f n).1, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm ((f n).1 : ℝ) _, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      have hgeom : ∑ k ∈ Finset.range (B + 1), ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ k ≤ 4 := by
        set r : ℝ := (p : ℝ) ^ (-(7 / 16 : ℝ))
        have hr_nn : 0 ≤ r := by positivity
        have hr_le : r ≤ 3 / 4 := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have h1 : (p : ℝ) ^ (-(7 / 16 : ℝ)) ≤ (2 : ℝ) ^ (-(7 / 16 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
          have h2 : (2 : ℝ) ^ (-(7 / 16 : ℝ)) ≤ 3 / 4 := by
            rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
            have hpow : ((4 / 3 : ℝ) ^ (16 : ℝ)) ≤ ((2 : ℝ) ^ (7 / 16 : ℝ)) ^ (16 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]
              norm_num
            have hlt := Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 4 / 3)
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 / 16 : ℝ)) (by norm_num : (0 : ℝ) < 16)
            have hinv34 : (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
            rw [hinv34]; exact hlt.mp hpow
          exact h1.trans h2
        have hr_lt1 : r < 1 := by linarith
        rw [geom_sum_eq hr_lt1.ne]
        rw [div_le_iff_of_neg (by linarith : r - 1 < 0)]
        have : 0 ≤ r ^ (B + 1) := pow_nonneg hr_nn _
        linarith
      calc ∑ n ∈ dom, (n : ℝ) ^ (-(7 / 16 : ℝ))
          = ∑ n ∈ dom, ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ (f n).1 * ((f n).2 : ℝ) ^ (-(7 / 16 : ℝ)) :=
            Finset.sum_congr rfl hterm
        _ = ∑ km ∈ dom.image f,
              ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ km.1 * (km.2 : ℝ) ^ (-(7 / 16 : ℝ)) :=
            (Finset.sum_image (f := fun km : ℕ × ℕ ↦
              ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ km.1 * (km.2 : ℝ) ^ (-(7 / 16 : ℝ))) hf_inj).symm
        _ ≤ ∑ km ∈ cod, ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ km.1 * (km.2 : ℝ) ^ (-(7 / 16 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hf_mem) (fun _ _ _ ↦ by positivity)
        _ = (∑ k ∈ Finset.range (B + 1), ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ k) *
              (∑ m ∈ (Finset.Icc 1 B).filter (fun m ↦ m.primeFactors ⊆ S),
                (m : ℝ) ^ (-(7 / 16 : ℝ))) := by
            dsimp only [cod]
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (4 : ℝ) ^ S.card :=
            mul_le_mul hgeom (ih hS_pr) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have h1 := hgen M.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  have h2 : (4 : ℝ) ^ M.primeFactors.card ≤ (M.divisors.card : ℝ) ^ 2 := by
    have htw : (2 : ℝ) ^ M.primeFactors.card ≤ (M.divisors.card : ℝ) := by
      exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega : M ≠ 0)
    calc (4 : ℝ) ^ M.primeFactors.card
        = ((2 : ℝ) ^ M.primeFactors.card) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (M.divisors.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) htw 2
  exact h1.trans h2

/-! ### 2. Per-Pair `q`-Sum Bounds for Cases 1, 2, 3 (`Q₀ ≤ q < X_nat`) -/

/-- **Case 1 & Case 2 `q`-sum bound** (using `pairExpSum_q_q0_trivial_le`):
for any `1 ≤ a, a'`, `1 ≤ d`, `1 ≤ X_nat`:
`∑ q ∈ Ico Q₀ X_nat, 4 * gcd(d^2, q) * √((a^2, q₀)((a')^2, q₀)) / q₀ ≤
  4 * d^4 * τ(a^2) * τ((a')^2) * (1 + log X_nat)`. -/
theorem section8_trivial_q_sum_le {d Q₀ X_nat a a' : ℕ} (hd : 1 ≤ d) (hX : 1 ≤ X_nat)
    (ha : 1 ≤ a) (ha' : 1 ≤ a') :
    ∑ q ∈ Finset.Ico Q₀ X_nat,
      4 * (Nat.gcd (d ^ 2) q : ℝ) *
        Real.sqrt ((Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) *
          (Nat.gcd (a' ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ)) /
        ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ) ≤
      4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) * ((a' ^ 2).divisors.card : ℝ) *
        (1 + Real.log (X_nat : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hterm : ∀ q ∈ Finset.Ico Q₀ X_nat,
      4 * (Nat.gcd (d ^ 2) q : ℝ) *
        Real.sqrt ((Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) *
          (Nat.gcd (a' ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ)) /
        ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ) ≤
      4 * (d : ℝ) ^ 4 *
        (Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ)) := by
    intro q _
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hq_pos : 0 < q := by omega
      set qt := Nat.gcd (d ^ 2) q
      have hqt_pos : 0 < qt := Nat.pos_of_ne_zero (by
        intro h0; exact hq0 (Nat.gcd_eq_zero_iff.mp h0).2)
      have hq₀_pos : 0 < q / qt :=
        Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_right _ _)) hqt_pos
      have hmul : (q / qt : ℕ) * qt = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hqt_le : (qt : ℝ) ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left (d ^ 2) q)
      have hgcd1 : Nat.gcd (a ^ 2) (q / qt) ≤ Nat.gcd (a ^ 2) q :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq_pos)
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))))
      have hgcd2 : Nat.gcd (a' ^ 2) (q / qt) ≤ Nat.gcd (a' ^ 2) q :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq_pos)
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))))
      have hdiv_eq : (qt : ℝ) / ((q / qt : ℕ) : ℝ) = (qt : ℝ) ^ 2 / (q : ℝ) := by
        have hqR : ((q / qt : ℕ) : ℝ) * (qt : ℝ) = (q : ℝ) := by exact_mod_cast hmul
        have hq₀R : ((q / qt : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq₀_pos.ne'
        have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        rw [div_eq_div_iff hq₀R hqR_ne, ← hqR]; ring
      have hsqrt_le : Real.sqrt ((Nat.gcd (a ^ 2) (q / qt) : ℝ) *
            (Nat.gcd (a' ^ 2) (q / qt) : ℝ)) ≤
          Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hgcd1) (by exact_mod_cast hgcd2)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hqt2_le : (qt : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by
        calc (qt : ℝ) ^ 2 ≤ ((d : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqt_le 2
          _ = (d : ℝ) ^ 4 := by ring
      calc 4 * (qt : ℝ) * Real.sqrt ((Nat.gcd (a ^ 2) (q / qt) : ℝ) *
              (Nat.gcd (a' ^ 2) (q / qt) : ℝ)) / ((q / qt : ℕ) : ℝ)
          = 4 * ((qt : ℝ) / ((q / qt : ℕ) : ℝ)) *
              Real.sqrt ((Nat.gcd (a ^ 2) (q / qt) : ℝ) *
                (Nat.gcd (a' ^ 2) (q / qt) : ℝ)) := by ring
        _ = 4 * ((qt : ℝ) ^ 2 / (q : ℝ)) *
              Real.sqrt ((Nat.gcd (a ^ 2) (q / qt) : ℝ) * (Nat.gcd (a' ^ 2) (q / qt) : ℝ)) := by
            rw [hdiv_eq]
        _ ≤ 4 * ((d : ℝ) ^ 4 / (q : ℝ)) *
              Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hqt2_le (Nat.cast_nonneg _)) (by norm_num))
              hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * (d : ℝ) ^ 4 *
              (Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ)) := by ring
  have hqsum : ∑ q ∈ (Finset.Ico Q₀ X_nat).filter (fun q ↦ 1 ≤ q),
      Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ) ≤
      ((a ^ 2).divisors.card : ℝ) * ((a' ^ 2).divisors.card : ℝ) *
        (1 + Real.log (X_nat : ℝ)) := by
    let S := (Finset.Ico Q₀ X_nat).filter (fun q ↦ 1 ≤ q)
    let f : ℕ → (ℕ × ℕ) × ℕ := fun q ↦
      ((Nat.gcd (a ^ 2) q, Nat.gcd (a' ^ 2) q),
        q / Nat.lcm (Nat.gcd (a ^ 2) q) (Nat.gcd (a' ^ 2) q))
    let cod := ((a ^ 2).divisors ×ˢ (a' ^ 2).divisors) ×ˢ Finset.Icc 1 X_nat
    have hf_mem : ∀ q ∈ S, f q ∈ cod := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2
      have hqX : q ≤ X_nat := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2.le
      set g₁ := Nat.gcd (a ^ 2) q
      set g₂ := Nat.gcd (a' ^ 2) q
      set L := Nat.lcm g₁ g₂
      have hL_dvd : L ∣ q := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
      have hm1 : 1 ≤ q / L := Nat.div_pos (Nat.le_of_dvd (by omega) hL_dvd) hL_pos
      have hmX : q / L ≤ X_nat := (Nat.div_le_self q L).trans hqX
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩⟩,
        Finset.mem_Icc.mpr ⟨hm1, hmX⟩⟩
    have hf_inj : Set.InjOn f S := by
      intro q₁ _ q₂ _ heq
      have hg1 : Nat.gcd (a ^ 2) q₁ = Nat.gcd (a ^ 2) q₂ :=
        (Prod.mk.inj (Prod.mk.inj heq).1).1
      have hg2 : Nat.gcd (a' ^ 2) q₁ = Nat.gcd (a' ^ 2) q₂ :=
        (Prod.mk.inj (Prod.mk.inj heq).1).2
      have hm : q₁ / Nat.lcm (Nat.gcd (a ^ 2) q₁) (Nat.gcd (a' ^ 2) q₁) =
          q₂ / Nat.lcm (Nat.gcd (a ^ 2) q₂) (Nat.gcd (a' ^ 2) q₂) := (Prod.mk.inj heq).2
      have h1 : Nat.lcm (Nat.gcd (a ^ 2) q₁) (Nat.gcd (a' ^ 2) q₁) *
          (q₁ / Nat.lcm (Nat.gcd (a ^ 2) q₁) (Nat.gcd (a' ^ 2) q₁)) = q₁ :=
        Nat.mul_div_cancel' (Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      have h2 : Nat.lcm (Nat.gcd (a ^ 2) q₂) (Nat.gcd (a' ^ 2) q₂) *
          (q₂ / Nat.lcm (Nat.gcd (a ^ 2) q₂) (Nat.gcd (a' ^ 2) q₂)) = q₂ :=
        Nat.mul_div_cancel' (Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      rw [← h1, ← h2, hm, hg1, hg2]
    have hpt : ∀ q ∈ S,
        Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ) ≤
        (1 : ℝ) / ((f q).2 : ℝ) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2
      set g₁ := Nat.gcd (a ^ 2) q
      set g₂ := Nat.gcd (a' ^ 2) q
      set L := Nat.lcm g₁ g₂
      have hL_dvd : L ∣ q := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
      have hm_pos : 0 < q / L := Nat.div_pos (Nat.le_of_dvd (by omega) hL_dvd) hL_pos
      have hq_eq : (q : ℝ) = (L : ℝ) * ((q / L : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hL_dvd).symm
      have hsqrt_le_L : Real.sqrt ((g₁ : ℝ) * (g₂ : ℝ)) ≤ (L : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg L, ?_⟩
        have hgl : g₁ * g₂ = Nat.gcd g₁ g₂ * L := (Nat.gcd_mul_lcm g₁ g₂).symm
        have hgcd_le_L : Nat.gcd g₁ g₂ ≤ L :=
          Nat.le_of_dvd hL_pos ((Nat.gcd_dvd_left g₁ g₂).trans (Nat.dvd_lcm_left g₁ g₂))
        have : g₁ * g₂ ≤ L * L := by rw [hgl]; exact Nat.mul_le_mul_right L hgcd_le_L
        exact_mod_cast (show g₁ * g₂ ≤ L ^ 2 by simpa [sq] using this)
      rw [hq_eq]
      calc Real.sqrt ((g₁ : ℝ) * (g₂ : ℝ)) / ((L : ℝ) * ((q / L : ℕ) : ℝ))
          ≤ (L : ℝ) / ((L : ℝ) * ((q / L : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hsqrt_le_L (by positivity)
        _ = 1 / ((q / L : ℕ) : ℝ) := by
            have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
            field_simp
    calc ∑ q ∈ S, Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ)
        ≤ ∑ q ∈ S, (1 : ℝ) / ((f q).2 : ℝ) := Finset.sum_le_sum hpt
      _ = ∑ x ∈ S.image f, (1 : ℝ) / (x.2 : ℝ) :=
          (Finset.sum_image (f := fun x : (ℕ × ℕ) × ℕ ↦ (1 : ℝ) / (x.2 : ℝ)) hf_inj).symm
      _ ≤ ∑ x ∈ cod, (1 : ℝ) / (x.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hf_mem) (fun _ _ _ ↦ by positivity)
      _ = ((a ^ 2).divisors.card : ℝ) * ((a' ^ 2).divisors.card : ℝ) *
            ∑ m ∈ Finset.Icc 1 X_nat, (1 : ℝ) / (m : ℝ) := by
          dsimp only [cod]
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ ((a ^ 2).divisors.card : ℝ) * ((a' ^ 2).divisors.card : ℝ) *
            (1 + Real.log (X_nat : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le hX) (by positivity)
  have hzero : ∑ q ∈ Finset.Ico Q₀ X_nat,
        Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ) =
      ∑ q ∈ (Finset.Ico Q₀ X_nat).filter (fun q ↦ 1 ≤ q),
        Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
    have hq0 : q = 0 := by
      simp only [Finset.mem_filter, hq, true_and, not_le] at hnot; omega
    subst hq0; simp
  calc ∑ q ∈ Finset.Ico Q₀ X_nat, _
      ≤ ∑ q ∈ Finset.Ico Q₀ X_nat, 4 * (d : ℝ) ^ 4 *
          (Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 4 * (d : ℝ) ^ 4 * ∑ q ∈ Finset.Ico Q₀ X_nat,
          Real.sqrt ((Nat.gcd (a ^ 2) q : ℝ) * (Nat.gcd (a' ^ 2) q : ℝ)) / (q : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (d : ℝ) ^ 4 * (((a ^ 2).divisors.card : ℝ) * ((a' ^ 2).divisors.card : ℝ) *
          (1 + Real.log (X_nat : ℝ))) := by
        rw [hzero]; exact mul_le_mul_of_nonneg_left hqsum (by positivity)
    _ = 4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) * ((a' ^ 2).divisors.card : ℝ) *
          (1 + Real.log (X_nat : ℝ)) := by ring

/-- **Case 3 `q`-sum bound** (`a ≠ a'`, `h = gcd(a, a') ≤ H`):
summing the CRT-split off-diagonal bound over `q ∈ Ico Q₀ X_nat` yields
`≤ 4608 * C_{1/16} * d^7 * H^(9/4) * Q₀^(-1/16) * τ(a₁ a₁')^2 * τ(a₁^2) * τ((a₁')^2) * τ(Δ₁)`. -/
theorem section8_case3_q_sum_le {d Q₀ X_nat H a a' : ℕ}
    (hd : 1 ≤ d) (hQ₀ : 1 ≤ Q₀) (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (hne : a ≠ a') (hh_le : Nat.gcd a a' ≤ H) :
    let h := Nat.gcd a a'
    let a₁ := a / h
    let a₁' := a' / h
    let Δ₁ := if a₁ ≤ a₁' then a₁' - a₁ else a₁ - a₁'
    let C16 := Nat.divisorRpowBoundConst (1 / 16 : ℝ)
    ∑ q ∈ Finset.Ico Q₀ X_nat,
      (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
        let qt := Nat.gcd (d ^ 2) q
        let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
        let q_sf := sp.choose
        let q_sq := sp.choose_spec.choose
        let q_d := sp.choose_spec.choose_spec.choose
        16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
          Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
          ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
          (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
            (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
       else 0) ≤
      4608 * C16 * (d : ℝ) ^ 7 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) *
        ((a₁ * a₁').divisors.card : ℝ) ^ 2 * ((a₁ ^ 2).divisors.card : ℝ) *
        ((a₁' ^ 2).divisors.card : ℝ) * (Δ₁.divisors.card : ℝ) := by
  intro h a₁ a₁' Δ₁ C16
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left _ ha
  have ha₁_pos : 1 ≤ a₁ := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a a')) hh_pos
  have ha₁'_pos : 1 ≤ a₁' := Nat.div_pos (Nat.le_of_dvd ha' (Nat.gcd_dvd_right a a')) hh_pos
  have ha_eq : a = h * a₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a a')).symm
  have ha'_eq : a' = h * a₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a a')).symm
  have hcop12 : Nat.Coprime a₁ a₁' := Nat.coprime_div_gcd_div_gcd hh_pos
  have hne12 : a₁ ≠ a₁' := by intro heq; apply hne; rw [ha_eq, ha'_eq, heq]
  have hΔ₁_pos : 1 ≤ Δ₁ := by dsimp only [Δ₁]; split_ifs <;> omega
  have hdiff_eq : ((a' : ℤ) - (a : ℤ)).natAbs = h * Δ₁ := by
    dsimp only [Δ₁]
    split_ifs with hle
    · have : (a' : ℤ) - (a : ℤ) = ((h * (a₁' - a₁) : ℕ) : ℤ) := by
        rw [ha_eq, ha'_eq]; push_cast [hle]; ring
      rw [this, Int.natAbs_natCast]
    · have hle' : a₁' ≤ a₁ := by omega
      have : (a' : ℤ) - (a : ℤ) = -((h * (a₁ - a₁') : ℕ) : ℤ) := by
        rw [ha_eq, ha'_eq]; push_cast [hle']; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  have hcop1Δ : Nat.Coprime a₁ Δ₁ := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hp1 : p ∣ a₁ := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpΔ : p ∣ Δ₁ := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp2 : p ∣ a₁' := by
      dsimp only [Δ₁] at hpΔ
      split_ifs at hpΔ with hle
      · have := dvd_add hp1 hpΔ; rwa [Nat.add_sub_of_le hle] at this
      · have hle' : a₁' ≤ a₁ := by omega
        have hsub := Nat.dvd_sub hp1 hpΔ
        rwa [Nat.sub_sub_self hle'] at hsub
    exact hp.not_dvd_one (hcop12 ▸ Nat.dvd_gcd hp1 hp2)
  have hcop2Δ : Nat.Coprime a₁' Δ₁ := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hp2 : p ∣ a₁' := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpΔ : p ∣ Δ₁ := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp1 : p ∣ a₁ := by
      dsimp only [Δ₁] at hpΔ
      split_ifs at hpΔ with hle
      · have hsub := Nat.dvd_sub hp2 hpΔ
        rwa [Nat.sub_sub_self hle] at hsub
      · have hle' : a₁' ≤ a₁ := by omega
        have := dvd_add hp2 hpΔ; rwa [Nat.add_sub_of_le hle'] at this
    exact hp.not_dvd_one (hcop12 ▸ Nat.dvd_gcd hp1 hp2)
  let q_split : ∀ q ∈ Finset.Ico Q₀ X_nat, ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun q hq ↦
    let hq1 : 1 ≤ q := le_trans hQ₀ (Finset.mem_Ico.mp hq).1
    let qt := Nat.gcd (d ^ 2) q
    let hq₀ : 1 ≤ q / qt := Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
      (Nat.pos_of_ne_zero (by intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega))
    let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
    let q_sf := sp.choose
    let q_sq := sp.choose_spec.choose
    let q_d := sp.choose_spec.choose_spec.choose
    let q_a := ∏ p ∈ q_sq.primeFactors.filter (fun p ↦ p ∣ a₁ * a₁'), p ^ q_sq.factorization p
    let q_good := q_sq / q_a
    let g₁ := Nat.gcd (a₁ ^ 2) q_sf
    let g₂ := Nat.gcd (a₁' ^ 2) q_sf
    let g₃ := Nat.gcd Δ₁ q_sf
    let m := q_sf / (g₁ * g₂ * g₃)
    (qt, q_d, q_a, q_good, g₁, g₂, g₃, m)
  let S_qa := (Finset.Icc 1 X_nat).filter (fun n ↦ n.primeFactors ⊆ (a₁ * a₁').primeFactors)
  let S_qg := (Finset.Icc 1 X_nat).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ 2 ∣ n)
  let cod := (d ^ 2).divisors ×ˢ ((d ^ 2).divisors ×ˢ (S_qa ×ˢ (S_qg ×ˢ
    ((a₁ ^ 2).divisors ×ˢ ((a₁' ^ 2).divisors ×ˢ (Δ₁.divisors ×ˢ Finset.Icc 1 X_nat))))))
  have hsplit_props : ∀ (q : ℕ) (hq : q ∈ Finset.Ico Q₀ X_nat),
      let t := q_split q hq
      t ∈ cod ∧
      q = t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2.1 * t.2.2.2.2.2.1 *
        t.2.2.2.2.2.2.1 * t.2.2.2.2.2.2.2 ∧
      ((if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
          let qt := Nat.gcd (d ^ 2) q
          let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
          let q_sf := sp.choose
          let q_sq := sp.choose_spec.choose
          let q_d := sp.choose_spec.choose_spec.choose
          16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
            Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
            ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
            (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
            (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
              (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
        else 0) ≤
       16 * C16 * (d : ℝ) ^ 3 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) *
         (t.2.2.1 : ℝ) ^ (-(7 / 16 : ℝ)) * (t.2.2.2.1 : ℝ) ^ (-(3 / 4 : ℝ)) *
         (t.2.2.2.2.2.2.2 : ℝ) ^ (-(9 / 8 : ℝ))) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hQ₀ (Finset.mem_Ico.mp hq).1
    have hqX : q ≤ X_nat := (Finset.mem_Ico.mp hq).2.le
    set qt := Nat.gcd (d ^ 2) q
    have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    have hq₀_pos : 1 ≤ q / qt :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
    set sp := exists_q0_qtilde_split (qtilde := qt) hq₀_pos
    set q_sf := sp.choose
    set q_sq := sp.choose_spec.choose
    set q_d := sp.choose_spec.choose_spec.choose
    obtain ⟨hsf_pos, hsq_pos, hd_pos, hq₀_eq, _, _, hcop_sf_rest, hsq_full, hd_dvd_qt, hcop_sq_d⟩ :=
      sp.choose_spec.choose_spec.choose_spec
    set S_a := q_sq.primeFactors.filter (fun p ↦ p ∣ a₁ * a₁')
    set S_g := q_sq.primeFactors.filter (fun p ↦ ¬ (p ∣ a₁ * a₁'))
    set q_a := ∏ p ∈ S_a, p ^ q_sq.factorization p
    set q_good := q_sq / q_a
    have hqa_pos : 1 ≤ q_a := Finset.one_le_prod fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hqa_dvd : q_a ∣ q_sq := by
      have hself := (Nat.prod_factorization_pow_eq_self (by omega : q_sq ≠ 0)).symm
      change q_sq = ∏ p ∈ q_sq.primeFactors, p ^ q_sq.factorization p at hself
      have hdisj : Disjoint S_a S_g := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : S_a ∪ S_g = q_sq.primeFactors := Finset.filter_union_filter_not_eq _ _
      rw [← hunion, Finset.prod_union hdisj] at hself
      exact ⟨∏ p ∈ S_g, p ^ q_sq.factorization p, hself⟩
    have hqgood_eq : q_good = ∏ p ∈ S_g, p ^ q_sq.factorization p := by
      have hself := (Nat.prod_factorization_pow_eq_self (by omega : q_sq ≠ 0)).symm
      change q_sq = ∏ p ∈ q_sq.primeFactors, p ^ q_sq.factorization p at hself
      have hdisj : Disjoint S_a S_g := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : S_a ∪ S_g = q_sq.primeFactors := Finset.filter_union_filter_not_eq _ _
      rw [← hunion, Finset.prod_union hdisj] at hself
      exact (Nat.mul_right_inj (by omega : q_a ≠ 0)).mp
        ((Nat.mul_div_cancel' hqa_dvd).trans hself)
    have hqgood_pos : 1 ≤ q_good := by
      rw [hqgood_eq]; exact Finset.one_le_prod fun p hp ↦
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hsq_eq : q_sq = q_a * q_good := (Nat.mul_div_cancel' hqa_dvd).symm
    have hcop_ag : Nat.Coprime q_a q_good := by
      rw [hqgood_eq]
      refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
      have hpr_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hpr_r := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have hne_pr : p ≠ r := fun h ↦ (Finset.mem_filter.mp hr).2 (h ▸ (Finset.mem_filter.mp hp).2)
      exact ((Nat.coprime_primes hpr_p hpr_r).mpr hne_pr).pow _ _
    have hcop_g_aa : Nat.Coprime q_good (a₁ * a₁') := by
      rw [hqgood_eq]
      refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ ?_
      have h1 := Finset.mem_filter.mp hp
      exact ((Nat.prime_of_mem_primeFactors h1.1).coprime_iff_not_dvd.mpr h1.2).pow_left _
    have hqa_pf : q_a.primeFactors ⊆ (a₁ * a₁').primeFactors := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ q_a := Nat.dvd_of_mem_primeFactors hp
      have hmem_Sa : p ∈ S_a := by
        have hrec : ∃ r ∈ S_a, p ∣ r ^ q_sq.factorization r := by
          have : ∀ T : Finset ℕ, p ∣ (∏ r ∈ T, r ^ q_sq.factorization r) →
              ∃ r ∈ T, p ∣ r ^ q_sq.factorization r := by
            intro T; induction T using Finset.induction with
            | empty => intro h; simp only [Finset.prod_empty] at h; exact (hpr.not_dvd_one h).elim
            | @insert x T hx ih =>
              intro h; rw [Finset.prod_insert hx] at h
              rcases hpr.dvd_mul.mp h with h1 | h2
              · exact ⟨x, Finset.mem_insert_self x T, h1⟩
              · obtain ⟨r, hr, hr'⟩ := ih h2; exact ⟨r, Finset.mem_insert_of_mem hr, hr'⟩
          exact this S_a hpd
        obtain ⟨r, hr, hpr_d⟩ := hrec
        have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
        rwa [(Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp (hpr.dvd_of_dvd_pow hpr_d)]
      exact Nat.mem_primeFactors.mpr ⟨hpr, (Finset.mem_filter.mp hmem_Sa).2, by positivity⟩
    have hqgood_full : ∀ p ∈ q_good.primeFactors, p ≠ 2 → p ^ 2 ∣ q_good := by
      intro p hp hp2
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd_g : p ∣ q_good := Nat.dvd_of_mem_primeFactors hp
      have hpd_sq : p ∣ q_sq := hpd_g.trans (by rw [hsq_eq]; exact dvd_mul_left _ _)
      have hp2_sq : p ^ 2 ∣ q_sq :=
        hsq_full p (Nat.mem_primeFactors.mpr ⟨hpr, hpd_sq, by omega⟩) hp2
      have hcop_p_qa : Nat.Coprime (p ^ 2) q_a :=
        (hcop_ag.symm.coprime_dvd_left hpd_g).pow_left 2
      rw [hsq_eq] at hp2_sq
      exact hcop_p_qa.dvd_of_dvd_mul_left hp2_sq
    set g₁ := Nat.gcd (a₁ ^ 2) q_sf
    set g₂ := Nat.gcd (a₁' ^ 2) q_sf
    set g₃ := Nat.gcd Δ₁ q_sf
    have hg1_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right _ hsf_pos
    have hg2_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_right _ hsf_pos
    have hg3_pos : 1 ≤ g₃ := Nat.gcd_pos_of_pos_right _ hsf_pos
    have hcop_g12 : Nat.Coprime g₁ g₂ :=
      (hcop12.pow 2 2).coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right
        (Nat.gcd_dvd_left _ _)
    have hcop_g13 : Nat.Coprime g₁ g₃ :=
      (hcop1Δ.pow_left 2).coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right
        (Nat.gcd_dvd_left _ _)
    have hcop_g23 : Nat.Coprime g₂ g₃ :=
      (hcop2Δ.pow_left 2).coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right
        (Nat.gcd_dvd_left _ _)
    have hg123_dvd : g₁ * g₂ * g₃ ∣ q_sf :=
      (hcop_g13.mul_left hcop_g23).mul_dvd_of_dvd_of_dvd
        (hcop_g12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_right _ _)
    set m := q_sf / (g₁ * g₂ * g₃)
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hsf_pos hg123_dvd) (by positivity)
    have hsf_eq : q_sf = g₁ * g₂ * g₃ * m := (Nat.mul_div_cancel' hg123_dvd).symm
    have hq_full_eq : q = qt * q_d * q_a * q_good * g₁ * g₂ * g₃ * m := by
      have h1 : q = qt * (q / qt) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      calc q = qt * (q / qt) := h1
        _ = qt * (q_sf * (q_sq * q_d)) := by rw [hq₀_eq]
        _ = qt * ((g₁ * g₂ * g₃ * m) * ((q_a * q_good) * q_d)) := by rw [hsf_eq, hsq_eq]
        _ = qt * q_d * q_a * q_good * g₁ * g₂ * g₃ * m := by ring
    have hqa_le : q_a ≤ X_nat := (Nat.le_of_dvd (by omega)
      (by rw [hq_full_eq]; exact ⟨qt * q_d * q_good * g₁ * g₂ * g₃ * m, by ring⟩)).trans hqX
    have hqgood_le : q_good ≤ X_nat := (Nat.le_of_dvd (by omega)
      (by rw [hq_full_eq]; exact ⟨qt * q_d * q_a * g₁ * g₂ * g₃ * m, by ring⟩)).trans hqX
    have hm_le : m ≤ X_nat := (Nat.le_of_dvd (by omega)
      (by rw [hq_full_eq]; exact ⟨qt * q_d * q_a * q_good * g₁ * g₂ * g₃, by ring⟩)).trans hqX
    refine ⟨?_, hq_full_eq, ?_⟩
    · refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨hd_dvd_qt.trans (Nat.gcd_dvd_left _ _), by positivity⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hqa_pos, hqa_le⟩, hqa_pf⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hqgood_pos, hqgood_le⟩, hqgood_full⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩,
        Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩⟩⟩⟩⟩⟩⟩
    · simp only [hq₀_pos, ↓reduceDIte]
      have hgcd_mul_le : ∀ x y z : ℕ, 1 ≤ x → Nat.gcd (x * y) z ≤ x * Nat.gcd y z :=
        fun x y z hx ↦ by
        by_cases h0 : z = 0
        · subst h0; simp
        · have hpos : 0 < x * Nat.gcd y z :=
            Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_right y (by omega))
          have hdvd : Nat.gcd (x * y) z ∣ x * Nat.gcd y z := by
            rw [← Nat.gcd_mul_left]
            exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
              ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left z x))
          exact Nat.le_of_dvd hpos hdvd
      have h2omega : (2 : ℝ) ^ q_sf.primeFactors.card ≤ C16 * (q_sf : ℝ) ^ (1 / 16 : ℝ) := by
        have h1 : (2 : ℝ) ^ q_sf.primeFactors.card ≤ (q_sf.divisors.card : ℝ) := by
          exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega : q_sf ≠ 0)
        exact h1.trans (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num) q_sf)
      have hC16_nn : 0 ≤ C16 := by
        have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
          (by norm_num : (0 : ℝ) < 1 / 16) 1
        simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow,
          mul_one] at h1
        dsimp only [C16]; linarith
      have hqt_le_d2 : (qt : ℝ) ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left (d ^ 2) q)
      have hqd_le_d2 : (q_d : ℝ) ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast (Nat.le_of_dvd hqt_pos hd_dvd_qt).trans
          (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left (d ^ 2) q))
      have hprod_lb : (Q₀ : ℝ) ≤ (d : ℝ) ^ 4 * ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ)) := by
        have hqQ : (Q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq).1
        have hq_eq' : (q : ℝ) =
            ((qt : ℝ) * (q_d : ℝ)) * ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ)) := by
          have : q = qt * q_d * (q_sf * q_a * q_good) := by rw [hq_full_eq, hsf_eq]; ring
          exact_mod_cast this
        have hqtd : (qt : ℝ) * (q_d : ℝ) ≤ (d : ℝ) ^ 4 := by nlinarith
        rw [hq_eq'] at hqQ
        exact hqQ.trans (mul_le_mul_of_nonneg_right hqtd (by positivity))
      have hQ_save : ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ)) ^ (-(1 / 16 : ℝ)) ≤
          (d : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) := by
        have hpos_p : 0 < (q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ) := by positivity
        have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hd4_rpow : ((d : ℝ) ^ 4) ^ (1 / 16 : ℝ) ≤ (d : ℝ) := by
          rw [← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_mul (by positivity)]
          calc (d : ℝ) ^ ((4 : ℝ) * (1 / 16 : ℝ)) ≤ (d : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
            _ = (d : ℝ) := Real.rpow_one _
        have h1 : (Q₀ : ℝ) ^ (1 / 16 : ℝ) ≤
            (d : ℝ) * ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ)) ^ (1 / 16 : ℝ) := by
          calc (Q₀ : ℝ) ^ (1 / 16 : ℝ)
              ≤ ((d : ℝ) ^ 4 * ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ))) ^ (1 / 16 : ℝ) :=
                Real.rpow_le_rpow hQ₀_pos.le hprod_lb (by norm_num)
            _ = ((d : ℝ) ^ 4) ^ (1 / 16 : ℝ) *
                  ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ)) ^ (1 / 16 : ℝ) :=
                Real.mul_rpow (by positivity) hpos_p.le
            _ ≤ (d : ℝ) * ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ)) ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right hd4_rpow (by positivity)
        rw [Real.rpow_neg hpos_p.le, Real.rpow_neg hQ₀_pos.le]
        rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos_p (1 / 16 : ℝ))]
        have hQpos16 : (0 : ℝ) < (Q₀ : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hQ₀_pos _
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hQpos16.le)
        rw [mul_inv_cancel₀ hQpos16.ne'] at h2
        linarith
      have hcop_sf_sqd : Nat.Coprime q_sf (q_sq * q_d) :=
        (Nat.coprime_mul_iff_right.mp hcop_sf_rest).1
      have hprod_a : Nat.gcd (a ^ 2) q_sf * Nat.gcd (a ^ 2) (q_sq * q_d) ≤
          h ^ 2 * g₁ * Nat.gcd (a₁ ^ 2) (q_sq * q_d) := by
        rw [← hcop_sf_sqd.gcd_mul (a ^ 2), ha_eq, mul_pow]
        calc Nat.gcd (h ^ 2 * a₁ ^ 2) (q_sf * (q_sq * q_d))
            ≤ h ^ 2 * Nat.gcd (a₁ ^ 2) (q_sf * (q_sq * q_d)) :=
              hgcd_mul_le _ _ _ (Nat.pow_pos hh_pos)
          _ = h ^ 2 * (g₁ * Nat.gcd (a₁ ^ 2) (q_sq * q_d)) := by
              rw [hcop_sf_sqd.gcd_mul (a₁ ^ 2)]
          _ = h ^ 2 * g₁ * Nat.gcd (a₁ ^ 2) (q_sq * q_d) := by ring
      have hprod_a' : Nat.gcd (a' ^ 2) q_sf * Nat.gcd (a' ^ 2) (q_sq * q_d) ≤
          h ^ 2 * g₂ * Nat.gcd (a₁' ^ 2) (q_sq * q_d) := by
        rw [← hcop_sf_sqd.gcd_mul (a' ^ 2), ha'_eq, mul_pow]
        calc Nat.gcd (h ^ 2 * a₁' ^ 2) (q_sf * (q_sq * q_d))
            ≤ h ^ 2 * Nat.gcd (a₁' ^ 2) (q_sf * (q_sq * q_d)) :=
              hgcd_mul_le _ _ _ (Nat.pow_pos hh_pos)
          _ = h ^ 2 * (g₂ * Nat.gcd (a₁' ^ 2) (q_sq * q_d)) := by
              rw [hcop_sf_sqd.gcd_mul (a₁' ^ 2)]
          _ = h ^ 2 * g₂ * Nat.gcd (a₁' ^ 2) (q_sq * q_d) := by ring
      have hsqd_gcd : Nat.gcd (a₁ ^ 2) (q_sq * q_d) * Nat.gcd (a₁' ^ 2) (q_sq * q_d) ≤
          q_a * q_d ^ 2 := by
        have h1 := hcop_sq_d.gcd_mul (a₁ ^ 2)
        have h2 := hcop_sq_d.gcd_mul (a₁' ^ 2)
        change Nat.gcd (a₁ ^ 2) (q_sq * q_d) = Nat.gcd (a₁ ^ 2) q_sq * Nat.gcd (a₁ ^ 2) q_d at h1
        change Nat.gcd (a₁' ^ 2) (q_sq * q_d) = Nat.gcd (a₁' ^ 2) q_sq * Nat.gcd (a₁' ^ 2) q_d at h2
        rw [h1, h2, hsq_eq, hcop_ag.gcd_mul (a₁ ^ 2), hcop_ag.gcd_mul (a₁' ^ 2)]
        have hcg1 : Nat.gcd (a₁ ^ 2) q_good = 1 :=
          ((Nat.coprime_mul_iff_right.mp hcop_g_aa).1.symm.pow_left 2)
        have hcg2 : Nat.gcd (a₁' ^ 2) q_good = 1 :=
          ((Nat.coprime_mul_iff_right.mp hcop_g_aa).2.symm.pow_left 2)
        rw [hcg1, hcg2, mul_one, mul_one]
        have hqa_bound : Nat.gcd (a₁ ^ 2) q_a * Nat.gcd (a₁' ^ 2) q_a ≤ q_a := by
          have hcop_qa : Nat.Coprime (Nat.gcd (a₁ ^ 2) q_a) (Nat.gcd (a₁' ^ 2) q_a) :=
            (hcop12.pow 2 2).coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right
              (Nat.gcd_dvd_left _ _)
          exact Nat.le_of_dvd hqa_pos
            (hcop_qa.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        have hqd1 : Nat.gcd (a₁ ^ 2) q_d ≤ q_d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right _ _)
        have hqd2 : Nat.gcd (a₁' ^ 2) q_d ≤ q_d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right _ _)
        have hqd_bound : Nat.gcd (a₁ ^ 2) q_d * Nat.gcd (a₁' ^ 2) q_d ≤ q_d ^ 2 :=
          (Nat.mul_le_mul hqd1 hqd2).trans_eq (sq q_d).symm
        calc Nat.gcd (a₁ ^ 2) q_a * Nat.gcd (a₁ ^ 2) q_d *
              (Nat.gcd (a₁' ^ 2) q_a * Nat.gcd (a₁' ^ 2) q_d)
            = (Nat.gcd (a₁ ^ 2) q_a * Nat.gcd (a₁' ^ 2) q_a) *
              (Nat.gcd (a₁ ^ 2) q_d * Nat.gcd (a₁' ^ 2) q_d) := by ring
          _ ≤ q_a * q_d ^ 2 := Nat.mul_le_mul hqa_bound hqd_bound
      have hsqrt_comb :
          Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
            Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
              (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) ≤
          (h : ℝ) ^ 2 * (q_d : ℝ) * (g₁ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
            (q_a : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hprod_le : ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
            ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) * (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) ≤
            ((h : ℝ) ^ 2 * (q_d : ℝ)) ^ 2 * ((g₁ : ℝ) * (g₂ : ℝ) * (q_a : ℝ)) := by
          have hnat : (Nat.gcd (a ^ 2) q_sf * Nat.gcd (a' ^ 2) q_sf) *
              (Nat.gcd (a ^ 2) (q_sq * q_d) * Nat.gcd (a' ^ 2) (q_sq * q_d)) ≤
              (h ^ 2 * q_d) ^ 2 * (g₁ * g₂ * q_a) := by
            calc (Nat.gcd (a ^ 2) q_sf * Nat.gcd (a' ^ 2) q_sf) *
                  (Nat.gcd (a ^ 2) (q_sq * q_d) * Nat.gcd (a' ^ 2) (q_sq * q_d))
                = (Nat.gcd (a ^ 2) q_sf * Nat.gcd (a ^ 2) (q_sq * q_d)) *
                  (Nat.gcd (a' ^ 2) q_sf * Nat.gcd (a' ^ 2) (q_sq * q_d)) := by ring
              _ ≤ (h ^ 2 * g₁ * Nat.gcd (a₁ ^ 2) (q_sq * q_d)) *
                  (h ^ 2 * g₂ * Nat.gcd (a₁' ^ 2) (q_sq * q_d)) :=
                  Nat.mul_le_mul hprod_a hprod_a'
              _ = h ^ 4 * g₁ * g₂ *
                  (Nat.gcd (a₁ ^ 2) (q_sq * q_d) * Nat.gcd (a₁' ^ 2) (q_sq * q_d)) := by ring
              _ ≤ h ^ 4 * g₁ * g₂ * (q_a * q_d ^ 2) :=
                  Nat.mul_le_mul_left _ hsqd_gcd
              _ = (h ^ 2 * q_d) ^ 2 * (g₁ * g₂ * q_a) := by ring
          exact_mod_cast hnat
        calc Real.sqrt _ ≤ Real.sqrt (((h : ℝ) ^ 2 * (q_d : ℝ)) ^ 2 *
                ((g₁ : ℝ) * (g₂ : ℝ) * (q_a : ℝ))) := Real.sqrt_le_sqrt hprod_le
          _ = (h : ℝ) ^ 2 * (q_d : ℝ) * Real.sqrt ((g₁ : ℝ) * (g₂ : ℝ) * (q_a : ℝ)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          _ = (h : ℝ) ^ 2 * (q_d : ℝ) * (g₁ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
                (q_a : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
      have hg3_rpow : (Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ) ≤
          (h : ℝ) ^ (1 / 4 : ℝ) * (g₃ : ℝ) ^ (1 / 4 : ℝ) := by
        have h3 : (Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ≤ (h : ℝ) * (g₃ : ℝ) := by
          rw [hdiff_eq]; exact_mod_cast hgcd_mul_le h Δ₁ q_sf hh_pos
        calc _ ≤ ((h : ℝ) * (g₃ : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num)
          _ = (h : ℝ) ^ (1 / 4 : ℝ) * (g₃ : ℝ) ^ (1 / 4 : ℝ) :=
              Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hsf_split : (q_sf : ℝ) ^ (1 / 16 : ℝ) * (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) =
          (q_sf : ℝ) ^ (-(1 / 16 : ℝ)) *
          ((g₁ : ℝ) ^ (-(9 / 8 : ℝ)) * (g₂ : ℝ) ^ (-(9 / 8 : ℝ)) *
            (g₃ : ℝ) ^ (-(9 / 8 : ℝ)) * (m : ℝ) ^ (-(9 / 8 : ℝ))) := by
        have h1' : (q_sf : ℝ) ^ (1 / 16 : ℝ) * (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) =
            (q_sf : ℝ) ^ (-(1 / 16 : ℝ)) * (q_sf : ℝ) ^ (-(9 / 8 : ℝ)) := by
          rw [← Real.rpow_add (by exact_mod_cast hsf_pos),
            ← Real.rpow_add (by exact_mod_cast hsf_pos)]; norm_num
        rw [h1']; congr 1
        have hqsfR : (q_sf : ℝ) = (g₁ : ℝ) * (g₂ : ℝ) * (g₃ : ℝ) * (m : ℝ) := by
          exact_mod_cast hsf_eq
        rw [hqsfR, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
      have hqa_split : (q_a : ℝ) ^ (1 / 2 : ℝ) / (q_a : ℝ) =
          (q_a : ℝ) ^ (-(1 / 16 : ℝ)) * (q_a : ℝ) ^ (-(7 / 16 : ℝ)) := by
        have hpos : (0 : ℝ) < (q_a : ℝ) := by exact_mod_cast hqa_pos
        rw [← Real.rpow_add hpos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
        norm_num
      have hqgood_split : (1 : ℝ) / (q_good : ℝ) ≤
          (q_good : ℝ) ^ (-(1 / 16 : ℝ)) * (q_good : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have hpos : (0 : ℝ) < (q_good : ℝ) := by exact_mod_cast hqgood_pos
        rw [← Real.rpow_add hpos, one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hqgood_pos) (by norm_num)
      have hg1_le1 : (g₁ : ℝ) ^ (1 / 2 : ℝ) * (g₁ : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add (by exact_mod_cast hg1_pos)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hg1_pos) (by norm_num)
      have hg2_le1 : (g₂ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add (by exact_mod_cast hg2_pos)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hg2_pos) (by norm_num)
      have hg3_le1 : (g₃ : ℝ) ^ (1 / 4 : ℝ) * (g₃ : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add (by exact_mod_cast hg3_pos)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hg3_pos) (by norm_num)
      have hh_le_H : (h : ℝ) ^ 2 * (h : ℝ) ^ (1 / 4 : ℝ) ≤ (H : ℝ) ^ (9 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_add (by exact_mod_cast hh_pos)]
        norm_num
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hh_le) (by norm_num)
      have hprod_rpow : (q_sf : ℝ) ^ (-(1 / 16 : ℝ)) * (q_a : ℝ) ^ (-(1 / 16 : ℝ)) *
            (q_good : ℝ) ^ (-(1 / 16 : ℝ)) =
          ((q_sf : ℝ) * (q_a : ℝ) * (q_good : ℝ)) ^ (-(1 / 16 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
      have hsqd_cast : ((q_sq * q_d : ℕ) : ℝ) = (q_a : ℝ) * (q_good : ℝ) * (q_d : ℝ) := by
        rw [hsq_eq]; push_cast; rfl
      have hqd_ne : (q_d : ℝ) ≠ 0 := by exact_mod_cast (show q_d ≠ 0 by omega)
      calc 16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
            Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
            ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
            (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
            (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
              (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
          = 16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
            (Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
              Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
                (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ))) *
            ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
            (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) / ((q_sq * q_d : ℕ) : ℝ) := by ring
        _ ≤ 16 * (C16 * (q_sf : ℝ) ^ (1 / 16 : ℝ)) * (d : ℝ) ^ 2 *
            ((h : ℝ) ^ 2 * (q_d : ℝ) * (g₁ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
              (q_a : ℝ) ^ (1 / 2 : ℝ)) *
            ((h : ℝ) ^ (1 / 4 : ℝ) * (g₃ : ℝ) ^ (1 / 4 : ℝ)) *
            (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) / ((q_sq * q_d : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul ?_ hg3_rpow (by positivity) (by positivity)
            refine mul_le_mul ?_ hsqrt_comb (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h2omega (by norm_num)) hqt_le_d2
              (Nat.cast_nonneg _) (by positivity)
        _ = 16 * C16 * (d : ℝ) ^ 2 * ((h : ℝ) ^ 2 * (h : ℝ) ^ (1 / 4 : ℝ)) *
            ((q_sf : ℝ) ^ (1 / 16 : ℝ) * (q_sf : ℝ) ^ (-(5 / 4 : ℝ))) *
            ((g₁ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) * (g₃ : ℝ) ^ (1 / 4 : ℝ)) *
            ((q_a : ℝ) ^ (1 / 2 : ℝ) / (q_a : ℝ)) * (1 / (q_good : ℝ)) := by
            rw [hsqd_cast]; field_simp
        _ ≤ 16 * C16 * (d : ℝ) ^ 2 * (H : ℝ) ^ (9 / 4 : ℝ) *
            ((q_sf : ℝ) ^ (-(1 / 16 : ℝ)) *
              ((g₁ : ℝ) ^ (-(9 / 8 : ℝ)) * (g₂ : ℝ) ^ (-(9 / 8 : ℝ)) *
                (g₃ : ℝ) ^ (-(9 / 8 : ℝ)) * (m : ℝ) ^ (-(9 / 8 : ℝ)))) *
            ((g₁ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) * (g₃ : ℝ) ^ (1 / 4 : ℝ)) *
            ((q_a : ℝ) ^ (-(1 / 16 : ℝ)) * (q_a : ℝ) ^ (-(7 / 16 : ℝ))) *
            ((q_good : ℝ) ^ (-(1 / 16 : ℝ)) * (q_good : ℝ) ^ (-(3 / 4 : ℝ))) := by
            rw [hsf_split, hqa_split]
            refine mul_le_mul ?_ hqgood_split (by positivity) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hh_le_H (by positivity)
        _ = 16 * C16 * (d : ℝ) ^ 2 * (H : ℝ) ^ (9 / 4 : ℝ) *
            ((q_sf : ℝ) ^ (-(1 / 16 : ℝ)) * (q_a : ℝ) ^ (-(1 / 16 : ℝ)) *
              (q_good : ℝ) ^ (-(1 / 16 : ℝ))) *
            ((g₁ : ℝ) ^ (1 / 2 : ℝ) * (g₁ : ℝ) ^ (-(9 / 8 : ℝ))) *
            ((g₂ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (-(9 / 8 : ℝ))) *
            ((g₃ : ℝ) ^ (1 / 4 : ℝ) * (g₃ : ℝ) ^ (-(9 / 8 : ℝ))) *
            ((q_a : ℝ) ^ (-(7 / 16 : ℝ)) * (q_good : ℝ) ^ (-(3 / 4 : ℝ)) *
              (m : ℝ) ^ (-(9 / 8 : ℝ))) := by ring
        _ ≤ 16 * C16 * (d : ℝ) ^ 2 * (H : ℝ) ^ (9 / 4 : ℝ) *
            ((d : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ))) * 1 * 1 * 1 *
            ((q_a : ℝ) ^ (-(7 / 16 : ℝ)) * (q_good : ℝ) ^ (-(3 / 4 : ℝ)) *
              (m : ℝ) ^ (-(9 / 8 : ℝ))) := by
            rw [hprod_rpow]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul ?_ hg3_le1 (by positivity) (by positivity)
            refine mul_le_mul ?_ hg2_le1 (by positivity) (by positivity)
            refine mul_le_mul ?_ hg1_le1 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hQ_save (by positivity)
        _ = 16 * C16 * (d : ℝ) ^ 3 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) *
            (q_a : ℝ) ^ (-(7 / 16 : ℝ)) * (q_good : ℝ) ^ (-(3 / 4 : ℝ)) *
            (m : ℝ) ^ (-(9 / 8 : ℝ)) := by ring
  let F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun t ↦
    16 * C16 * (d : ℝ) ^ 3 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) *
      (t.2.2.1 : ℝ) ^ (-(7 / 16 : ℝ)) * (t.2.2.2.1 : ℝ) ^ (-(3 / 4 : ℝ)) *
      (t.2.2.2.2.2.2.2 : ℝ) ^ (-(9 / 8 : ℝ))
  have hC16_nn : 0 ≤ C16 := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
      (by norm_num : (0 : ℝ) < 1 / 16) 1
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    dsimp only [C16]; linarith
  have hF_nn : ∀ t, 0 ≤ F t := fun _ ↦ by dsimp only [F]; positivity
  let emb : {q // q ∈ Finset.Ico Q₀ X_nat} → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun q ↦ q_split q.val q.property
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ heq
    have h1 := (hsplit_props q₁.val q₁.property).2.1
    have h2 := (hsplit_props q₂.val q₂.property).2.1
    exact Subtype.ext (by rw [h1, h2]; exact congrArg (fun t ↦
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2.1 * t.2.2.2.2.2.1 *
        t.2.2.2.2.2.2.1 * t.2.2.2.2.2.2.2) heq)
  have hsum_cod : ∑ t ∈ cod, F t ≤
      4608 * C16 * (d : ℝ) ^ 7 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) *
        ((a₁ * a₁').divisors.card : ℝ) ^ 2 * ((a₁ ^ 2).divisors.card : ℝ) *
        ((a₁' ^ 2).divisors.card : ℝ) * (Δ₁.divisors.card : ℝ) := by
    have hprod_eval : ∑ t ∈ cod, F t =
        (16 * C16 * (d : ℝ) ^ 3 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ))) *
        (((d ^ 2).divisors.card : ℝ) * ((d ^ 2).divisors.card : ℝ) *
          (∑ q_a ∈ S_qa, (q_a : ℝ) ^ (-(7 / 16 : ℝ))) *
          (∑ q_good ∈ S_qg, (q_good : ℝ) ^ (-(3 / 4 : ℝ))) *
          ((a₁ ^ 2).divisors.card : ℝ) * ((a₁' ^ 2).divisors.card : ℝ) *
          (Δ₁.divisors.card : ℝ) *
          (∑ m ∈ Finset.Icc 1 X_nat, (m : ℝ) ^ (-(9 / 8 : ℝ)))) := by
      dsimp only [cod, F]
      simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [hprod_eval]
    have hd_div : ((d ^ 2).divisors.card : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h1 : (d ^ 2).divisors.card ≤ d ^ 2 := by
        have hsub : (d ^ 2).divisors ⊆ Finset.Icc 1 (d ^ 2) := fun x hx ↦
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx,
            Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors hx)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact_mod_cast h1
    have hqa_sum : ∑ q_a ∈ S_qa, (q_a : ℝ) ^ (-(7 / 16 : ℝ)) ≤
        ((a₁ * a₁').divisors.card : ℝ) ^ 2 :=
      sum_smooth_inv_rpow_le X_nat (Nat.mul_pos ha₁_pos ha₁'_pos)
    have hqg_sum : ∑ q_good ∈ S_qg, (q_good : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 32 :=
      squarefull_sum_inv_rpow_le X_nat
    have hm_sum : ∑ m ∈ Finset.Icc 1 X_nat, (m : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 9 :=
      sum_inv_rpow_nine_eighths_le X_nat
    have hqa_nn : 0 ≤ ∑ q_a ∈ S_qa, (q_a : ℝ) ^ (-(7 / 16 : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hqg_nn : 0 ≤ ∑ q_good ∈ S_qg, (q_good : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hm_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 X_nat, (m : ℝ) ^ (-(9 / 8 : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hinner : ((d ^ 2).divisors.card : ℝ) * ((d ^ 2).divisors.card : ℝ) *
          (∑ q_a ∈ S_qa, (q_a : ℝ) ^ (-(7 / 16 : ℝ))) *
          (∑ q_good ∈ S_qg, (q_good : ℝ) ^ (-(3 / 4 : ℝ))) *
          ((a₁ ^ 2).divisors.card : ℝ) * ((a₁' ^ 2).divisors.card : ℝ) *
          (Δ₁.divisors.card : ℝ) *
          (∑ m ∈ Finset.Icc 1 X_nat, (m : ℝ) ^ (-(9 / 8 : ℝ))) ≤
        (d : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((a₁ * a₁').divisors.card : ℝ) ^ 2 * 32 *
          ((a₁ ^ 2).divisors.card : ℝ) * ((a₁' ^ 2).divisors.card : ℝ) *
          (Δ₁.divisors.card : ℝ) * 9 := by
      have hnn1 : 0 ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((a₁ * a₁').divisors.card : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      have hnn2 : 0 ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((a₁ * a₁').divisors.card : ℝ) ^ 2 * 32 *
          ((a₁ ^ 2).divisors.card : ℝ) * ((a₁' ^ 2).divisors.card : ℝ) *
          (Δ₁.divisors.card : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hnn1 (by norm_num))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      refine mul_le_mul ?_ hm_sum hm_nn hnn2
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul ?_ hqg_sum hqg_nn hnn1
      refine mul_le_mul ?_ hqa_sum hqa_nn (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      exact mul_le_mul hd_div hd_div (Nat.cast_nonneg _) (sq_nonneg _)
    have hpre_nn : 0 ≤ 16 * C16 * (d : ℝ) ^ 3 * (H : ℝ) ^ (9 / 4 : ℝ) *
        (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC16_nn) (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg H) _)) (Real.rpow_nonneg (Nat.cast_nonneg Q₀) _)
    calc (16 * C16 * (d : ℝ) ^ 3 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ))) * _
        ≤ (16 * C16 * (d : ℝ) ^ 3 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ))) *
            ((d : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((a₁ * a₁').divisors.card : ℝ) ^ 2 * 32 *
              ((a₁ ^ 2).divisors.card : ℝ) * ((a₁' ^ 2).divisors.card : ℝ) *
              (Δ₁.divisors.card : ℝ) * 9) :=
          mul_le_mul_of_nonneg_left hinner hpre_nn
      _ = 4608 * C16 * (d : ℝ) ^ 7 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) *
            ((a₁ * a₁').divisors.card : ℝ) ^ 2 * ((a₁ ^ 2).divisors.card : ℝ) *
            ((a₁' ^ 2).divisors.card : ℝ) * (Δ₁.divisors.card : ℝ) := by ring
  classical
  calc ∑ q ∈ Finset.Ico Q₀ X_nat, _
      = ∑ q ∈ (Finset.Ico Q₀ X_nat).attach, _ := (Finset.sum_attach _ _).symm
    _ ≤ ∑ q ∈ (Finset.Ico Q₀ X_nat).attach, F (emb q) :=
        Finset.sum_le_sum fun q _ ↦ (hsplit_props q.val q.property).2.2
    _ = ∑ t ∈ (Finset.Ico Q₀ X_nat).attach.image emb, F t :=
        (Finset.sum_image fun a _ b _ h ↦ hemb_inj h).symm
    _ ≤ ∑ t ∈ cod, F t :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun q _ ↦ (hsplit_props q.val q.property).1)
          (fun t _ _ ↦ hF_nn t)
    _ ≤ _ := hsum_cod

end Papers.arxiv_1205_4416

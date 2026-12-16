/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.GaussianBilinearEnsemble
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Archimedean Elliptical-Annulus Coprime Lattice Count

Proves the unconditional 2D elliptical-annulus coprime lattice-point lower bound used to
discharge the Section 6 Archimedean lower bound (`thm:cMNis`) for the Gaussian-windowed
bilinear ensemble:
- `ellipticAnnulus_card_bounds`: for any positive-definite binary quadratic form
  $f(x, y) = A x^2 + 2 B x y + C y^2$ with $A > 0$, $C > 0$, $A C - B^2 = a^2$ ($a > 0$), and
  $0 < R_1 < R_2$,
  $$\left|\#\{(x, y) \in \mathbb{Z}^2 : R_1 < f(x, y) < R_2\} - \frac{2 I_0 (R_2 - R_1)}{a}\right|
    \le 24 \left(\frac{\sqrt{A R_2}}{a} + \sqrt{\frac{R_2}{A}} + 1\right),$$
  where $I_0 = \int_{-1}^{1} \sqrt{1 - u^2}\, du \ge 1/2$.
- `ellipticAnnulus_coprime_card_ge`: elementary $d \ge 2$ union-bound sieve
  ($\sum_{d \ge 2} 1/d^2 \le 3/4 < 1$) yielding a positive-density coprime lattice count
  lower bound $\ge \frac{I_0 (R_2 - R_1)}{2 a} - O(\text{boundary error})$.
-/

public section

namespace Papers.arxiv_1205_4416

open Finset MeasureTheory Real

/-! ### 1. Semicircle Area Constant $I_0 = \int_{-1}^1 \sqrt{1 - u^2}\, du \ge 1/2$ -/

/-- The semicircle integral constant $I_0 = \int_{-1}^{1} \sqrt{1 - u^2}\, du$. -/
@[expose] noncomputable def semicircleArea : ℝ :=
  ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2)

/-- Elementary lower bound `1 / 2 ≤ semicircleArea`. -/
theorem one_half_le_semicircleArea : (1 / 2 : ℝ) ≤ semicircleArea := by
  unfold semicircleArea
  have hcont : Continuous (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) := by fun_prop
  have hnn : ∀ u : ℝ, 0 ≤ Real.sqrt (1 - u ^ 2) := fun _ ↦ Real.sqrt_nonneg _
  have h1 : 0 ≤ ∫ u in (-1 : ℝ)..(-1 / 2 : ℝ), Real.sqrt (1 - u ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ ↦ hnn u)
  have h3 : 0 ≤ ∫ u in (1 / 2 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ ↦ hnn u)
  have h2 : (1 / 2 : ℝ) ≤ ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.sqrt (1 - u ^ 2) := by
    calc (1 / 2 : ℝ)
        = ∫ _u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      _ ≤ ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.sqrt (1 - u ^ 2) := by
          apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (hcont.intervalIntegrable _ _)
          intro u hu
          have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
          have h14 : (1 / 2 : ℝ) ^ 2 ≤ 1 - u ^ 2 := by linarith
          calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_le_sqrt h14
  have hsplit1 : ∫ u in (-1 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) =
      (∫ u in (-1 : ℝ)..(-1 / 2 : ℝ), Real.sqrt (1 - u ^ 2)) +
      (∫ u in (-1 / 2 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ u in (-1 / 2 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) =
      (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.sqrt (1 - u ^ 2)) +
      (∫ u in (1 / 2 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  linarith

/-- Scaled semicircle integral identity on `[0, √(A R)/a]`: for `0 < A`, `0 < a`, `0 < R`,
$$\int_{0}^{\sqrt{A R}/a} \sqrt{A R - a^2 y^2}\, dy =
  \frac{A R}{2 a} \cdot \mathrm{semicircleArea}.$$ -/
theorem integral_sqrt_sub_sq_nonneg {A a R : ℝ} (hA : 0 < A) (ha : 0 < a) (hR : 0 < R) :
    ∫ y in (0 : ℝ)..(Real.sqrt (A * R) / a), Real.sqrt (A * R - a ^ 2 * y ^ 2) =
      (A * R / (2 * a)) * semicircleArea := by
  set L : ℝ := Real.sqrt (A * R) / a
  have hL_pos : 0 < L := by positivity
  have hL_sq : a ^ 2 * L ^ 2 = A * R := by
    simp only [L]
    have h1 : Real.sqrt (A * R) ^ 2 = A * R := Real.sq_sqrt (by positivity)
    field_simp [ha.ne']
    rw [h1]
  have heven : ∫ u in (-1 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) =
      2 * ∫ u in (0 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) := by
    have hcont : Continuous (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) := by fun_prop
    have hsplit : ∫ u in (-1 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) =
        (∫ u in (-1 : ℝ)..(0 : ℝ), Real.sqrt (1 - u ^ 2)) +
        (∫ u in (0 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hneg : ∫ u in (-1 : ℝ)..(0 : ℝ), Real.sqrt (1 - u ^ 2) =
        ∫ u in (0 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) := by
      have h := intervalIntegral.integral_comp_neg
        (f := fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) (a := (0 : ℝ)) (b := 1)
      simpa [neg_sq] using h.symm
    linarith
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun y : ℝ ↦ Real.sqrt (A * R - a ^ 2 * y ^ 2)) (a := (0 : ℝ)) (b := 1) hL_pos.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hrew : ∀ u : ℝ, Real.sqrt (A * R - a ^ 2 * (L * u) ^ 2) =
      Real.sqrt (A * R) * Real.sqrt (1 - u ^ 2) := by
    intro u
    have h1 : A * R - a ^ 2 * (L * u) ^ 2 = (A * R) * (1 - u ^ 2) := by
      have : a ^ 2 * (L * u) ^ 2 = (a ^ 2 * L ^ 2) * u ^ 2 := by ring
      rw [this, hL_sq]; ring
    rw [h1, Real.sqrt_mul (by positivity)]
  simp_rw [hrew] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  have hhalf : ∫ u in (0 : ℝ)..(1 : ℝ), Real.sqrt (1 - u ^ 2) = semicircleArea / 2 := by
    unfold semicircleArea; linarith
  calc ∫ y in (0 : ℝ)..L, Real.sqrt (A * R - a ^ 2 * y ^ 2)
      = L * ((L⁻¹ : ℝ) * (∫ y in (0 : ℝ)..L, Real.sqrt (A * R - a ^ 2 * y ^ 2))) := by
        field_simp [hL_pos.ne']
    _ = L * (Real.sqrt (A * R) * (semicircleArea / 2)) := by rw [← hhalf, ← hsub]
    _ = (A * R / (2 * a)) * semicircleArea := by
        simp only [L]
        have hsq : Real.sqrt (A * R) * Real.sqrt (A * R) = A * R :=
          Real.mul_self_sqrt (by positivity)
        calc (Real.sqrt (A * R) / a) * (Real.sqrt (A * R) * (semicircleArea / 2))
            = ((Real.sqrt (A * R) * Real.sqrt (A * R)) / (2 * a)) * semicircleArea := by ring
          _ = (A * R / (2 * a)) * semicircleArea := by rw [hsq]

/-! ### 2. 1D Integer Interval Counting & Antitone Sum-Integral Comparison -/

/-- Exact 1D open-interval integer count bounds: for any `α < β`,
`β - α - 1 ≤ #(S) ≤ β - α + 1` where `k ∈ S ↔ α < (k : ℝ) < β`. -/
private lemma int_open_interval_card_bounds {α β : ℝ} (hαβ : α < β) (S : Finset ℤ)
    (hS : ∀ k : ℤ, k ∈ S ↔ α < (k : ℝ) ∧ (k : ℝ) < β) :
    β - α - 1 ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ β - α + 1 := by
  let lo : ℤ := Int.floor α + 1
  let hi : ℤ := Int.ceil β - 1
  have hmem : S = Finset.Icc lo hi := by
    ext k
    rw [hS, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by have := Int.floor_lt.mpr h1; omega, by have := Int.lt_ceil.mpr h2; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Int.floor_lt.mp (by omega), Int.lt_ceil.mp (by omega)⟩
  rw [hmem, Int.card_Icc]
  have hlo1 : α < (lo : ℝ) := by
    simp only [lo, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one α
  have hlo2 : (lo : ℝ) ≤ α + 1 := by
    simp only [lo, Int.cast_add, Int.cast_one]; linarith [Int.floor_le α]
  have hhi1 : β - 1 ≤ (hi : ℝ) := by
    simp only [hi, Int.cast_sub, Int.cast_one]; linarith [Int.le_ceil β]
  have hhi2 : (hi : ℝ) < β := by
    simp only [hi, Int.cast_sub, Int.cast_one]; linarith [Int.ceil_lt_add_one β]
  by_cases hle : lo ≤ hi + 1
  · have hcast : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      have h1 : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [hcast]; constructor <;> linarith
  · have hzero : (hi + 1 - lo).toNat = 0 := by omega
    rw [hzero, Nat.cast_zero]
    have hhi_lo : (hi : ℝ) + 1 ≤ (lo : ℝ) := by
      have : hi + 1 ≤ lo := by omega
      exact_mod_cast this
    constructor <;> linarith

/-- Antitone nonnegative sum-integral comparison on `[0, N]`:
for any continuous, nonnegative, antitone `f : ℝ → ℝ` on `[0, N]`,
$$\int_0^N f(t)\, dt \le \sum_{k = 0}^{N - 1} f(k) \le \int_0^N f(t)\, dt + f(0).$$ -/
private lemma sum_range_antitone_bounds {f : ℝ → ℝ} {N : ℕ}
    (hcont : ContinuousOn f (Set.Icc 0 (N : ℝ)))
    (hnn : ∀ t ∈ Set.Icc 0 (N : ℝ), 0 ≤ f t)
    (hanti : AntitoneOn f (Set.Icc 0 (N : ℝ))) :
    (∫ t in (0 : ℝ)..(N : ℝ), f t) ≤ ∑ k ∈ Finset.range N, f (k : ℝ) ∧
      ∑ k ∈ Finset.range N, f (k : ℝ) ≤ (∫ t in (0 : ℝ)..(N : ℝ), f t) + f 0 := by
  have hint : ∀ k < N, IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ k)
    refine hcont.mono fun t ht ↦ ⟨le_trans (Nat.cast_nonneg k) ht.1,
      le_trans ht.2 (by exact_mod_cast hk)⟩
  have hsum_int : ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t =
      ∫ t in (0 : ℝ)..(N : ℝ), f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := f) (a := fun k : ℕ ↦ (k : ℝ)) hint
    simpa only [Nat.cast_zero] using h
  constructor
  · rw [← hsum_int]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t
        ≤ ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k : ℝ) := by
          apply intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
            (hint k hkN) intervalIntegrable_const
          intro t ht
          exact hanti ⟨Nat.cast_nonneg k, by exact_mod_cast hkN.le⟩
            ⟨le_trans (Nat.cast_nonneg k) ht.1, le_trans ht.2 (by exact_mod_cast hkN)⟩ ht.1
      _ = f (k : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  · rcases N with _ | N'
    · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, intervalIntegral.integral_same,
        zero_add]
      exact hnn 0 ⟨le_rfl, by simp⟩
    · have hshift : ∑ k ∈ Finset.range (N' + 1), f (k : ℝ) =
          f 0 + ∑ k ∈ Finset.range N', f ((k + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      rw [hshift]
      have hle_int : ∑ k ∈ Finset.range N', f ((k + 1 : ℕ) : ℝ) ≤
          ∫ t in (0 : ℝ)..((N' + 1 : ℕ) : ℝ), f t := by
        rw [← hsum_int, Finset.sum_range_succ]
        have hstep : ∑ k ∈ Finset.range N', f ((k + 1 : ℕ) : ℝ) ≤
            ∑ k ∈ Finset.range N', ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : k < N' := Finset.mem_range.mp hk
          calc f ((k + 1 : ℕ) : ℝ)
              = ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f ((k + 1 : ℕ) : ℝ) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
            _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
                apply intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
                  intervalIntegrable_const (hint k (by omega))
                intro t ht
                exact hanti ⟨le_trans (Nat.cast_nonneg k) ht.1,
                  le_trans ht.2 (by exact_mod_cast (by omega : k + 1 ≤ N' + 1))⟩
                  ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : k + 1 ≤ N' + 1)⟩ ht.2
        have hlast : 0 ≤ ∫ t in (N' : ℝ)..((N' + 1 : ℕ) : ℝ), f t :=
          intervalIntegral.integral_nonneg (by exact_mod_cast Nat.le_succ N') (fun t ht ↦
            hnn t ⟨le_trans (Nat.cast_nonneg N') ht.1, ht.2⟩)
        linarith
      linarith

/-- Symmetric semicircle lattice-sum approximation: for `0 < A`, `0 < a`, `0 < R`, and any
`M : ℕ` with `√(A R) / a ≤ M`,
$$\left|\sum_{y = -M}^{M} \sqrt{\max(0, A R - a^2 y^2)} - \frac{A R}{a} I_0\right|
  \le 3 \sqrt{A R}.$$ -/
private lemma sum_Icc_sqrt_sub_sq_bounds {A a R : ℝ} (hA : 0 < A) (ha : 0 < a) (hR : 0 < R)
    {M : ℕ} (hM : Real.sqrt (A * R) / a ≤ (M : ℝ)) :
    |(∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Real.sqrt (max 0 (A * R - a ^ 2 * (y : ℝ) ^ 2))) -
      (A * R / a) * semicircleArea| ≤ 3 * Real.sqrt (A * R) := by
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (max 0 (A * R - a ^ 2 * t ^ 2))
  have hf_cont : Continuous f := by fun_prop
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun _ ↦ Real.sqrt_nonneg _
  have hf_anti : AntitoneOn f (Set.Icc 0 ((M + 1 : ℕ) : ℝ)) := by
    intro s hs t ht hst
    apply Real.sqrt_le_sqrt
    apply max_le_max_left 0
    have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith [hs.1, ht.1]
    nlinarith [sq_nonneg a]
  have hbd := sum_range_antitone_bounds (N := M + 1) hf_cont.continuousOn
    (fun t _ ↦ hf_nn t) hf_anti
  set L : ℝ := Real.sqrt (A * R) / a
  have hL_pos : 0 < L := by positivity
  have hL_le : L ≤ ((M + 1 : ℕ) : ℝ) := by
    have : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
    linarith
  have hf_zero : ∀ t : ℝ, L ≤ t → f t = 0 := by
    intro t ht
    have hsq : A * R ≤ a ^ 2 * t ^ 2 := by
      have h1 : Real.sqrt (A * R) ≤ t * a := (div_le_iff₀ ha).mp ht
      have h2 : Real.sqrt (A * R) ^ 2 ≤ (t * a) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith
    simp only [f]
    rw [max_eq_left (by linarith), Real.sqrt_zero]
  have hint_eq : ∫ t in (0 : ℝ)..((M + 1 : ℕ) : ℝ), f t = (A * R / (2 * a)) * semicircleArea := by
    have hsplit : ∫ t in (0 : ℝ)..((M + 1 : ℕ) : ℝ), f t =
        (∫ t in (0 : ℝ)..L, f t) + (∫ t in L..((M + 1 : ℕ) : ℝ), f t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have htail : ∫ t in L..((M + 1 : ℕ) : ℝ), f t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by
        rw [Set.uIcc_of_le hL_le] at ht; exact hf_zero t ht.1)]
      simp
    have hmain : ∫ t in (0 : ℝ)..L, f t =
        ∫ t in (0 : ℝ)..L, Real.sqrt (A * R - a ^ 2 * t ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hL_pos.le] at ht
      have hle : a ^ 2 * t ^ 2 ≤ A * R := by
        have h1 : a * t ≤ Real.sqrt (A * R) := by
          have := (le_div_iff₀ ha).mp ht.2; linarith
        have h2 : (a * t) ^ 2 ≤ Real.sqrt (A * R) ^ 2 :=
          pow_le_pow_left₀ (by nlinarith [ht.1]) h1 2
        rw [Real.sq_sqrt (by positivity)] at h2
        linarith
      simp only [f, max_eq_right (by linarith : 0 ≤ A * R - a ^ 2 * t ^ 2)]
    rw [hsplit, htail, add_zero, hmain]
    exact integral_sqrt_sub_sq_nonneg hA ha hR
  -- Relate ∑_{y = -M}^M f(y) to 2 * ∑_{k = 0}^M f(k) - f(0)
  have hsymm : ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (y : ℝ) =
      2 * (∑ k ∈ Finset.range (M + 1), f (k : ℝ)) - f 0 := by
    have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by simp only [f, neg_sq]
    have hpart : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        ((Finset.range (M + 1)).image (fun k : ℕ ↦ (k : ℤ))) ∪
        ((Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hy : 0 ≤ y
        · left; exact ⟨y.toNat, by omega, by omega⟩
        · right; exact ⟨(-y).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint
        ((Finset.range (M + 1)).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hy1 hy2
      obtain ⟨k₁, _, rfl⟩ := hy1
      obtain ⟨k₂, ⟨hk₂1, _⟩, h⟩ := hy2
      omega
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
    have hneg_sum : ∑ k ∈ Finset.Icc 1 M, f ((-(k : ℤ) : ℤ) : ℝ) =
        ∑ k ∈ Finset.range (M + 1), f (k : ℝ) - f 0 := by
      have h1 : ∀ k ∈ Finset.Icc 1 M, f ((-(k : ℤ) : ℤ) : ℝ) = f (k : ℝ) := fun k _ ↦ by
        rw [Int.cast_neg, Int.cast_natCast, hf_even]
      rw [Finset.sum_congr rfl h1]
      have h2 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h2, Finset.sum_insert (by simp), Nat.cast_zero]; ring
    simp_rw [Int.cast_natCast]
    rw [hneg_sum]; ring
  have hf0 : f 0 = Real.sqrt (A * R) := by
    simp only [f, zero_pow two_ne_zero, mul_zero, sub_zero,
      max_eq_right (by positivity : 0 ≤ A * R)]
  rw [hint_eq, hf0] at hbd
  rw [show (∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Real.sqrt (max 0 (A * R - a ^ 2 * (y : ℝ) ^ 2))) =
      ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (y : ℝ) from rfl, hsymm, hf0]
  have hsqrt_nn : 0 ≤ Real.sqrt (A * R) := Real.sqrt_nonneg _
  have h2half : 2 * (A * R / (2 * a) * semicircleArea) =
      A * R / a * semicircleArea := by ring
  rw [abs_le]
  constructor <;> linarith

/-! ### 3. 2D Elliptical-Annulus Lattice Point Count & Coprime Sieve -/

/-- The finite set of integer lattice points `(x, y) ∈ ℤ × ℤ` inside the open elliptical annulus
`R₁ < A x² + 2 B x y + C y² < R₂`, computed inside a bounding box `[-Bx, Bx] × [-By, By]`. -/
@[expose] noncomputable def ellipticAnnulus (A B C : ℤ) (a : ℤ) (R₁ R₂ : ℝ) : Finset (ℤ × ℤ) :=
  let Bx : ℤ := Int.ceil (Real.sqrt ((C : ℝ) * R₂) / (a : ℝ)) + 1
  let By : ℤ := Int.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) + 1
  (Finset.Icc (-Bx) Bx ×ˢ Finset.Icc (-By) By).filter (fun p : ℤ × ℤ ↦
    R₁ < ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) ∧
    ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) < R₂)

/-- Membership characterization of `ellipticAnnulus`: for `0 < A`, `0 < C`, `A C - B² = a²`,
`0 < a`, and `0 < R₂`, `(x, y) ∈ ellipticAnnulus A B C a R₁ R₂` iff
`R₁ < A x² + 2 B x y + C y² < R₂`. -/
theorem mem_ellipticAnnulus {A B C a : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ha : 0 < a) {R₁ R₂ : ℝ} (_hR₂ : 0 < R₂) (p : ℤ × ℤ) :
    p ∈ ellipticAnnulus A B C a R₁ R₂ ↔
      R₁ < ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) ∧
      ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) < R₂ := by
  unfold ellipticAnnulus
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · have hC_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
      have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hdisc_r : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
      have hsq : (a : ℝ) ^ 2 * (p.1 : ℝ) ^ 2 ≤ (C : ℝ) * R₂ := by
        have h1 : (C : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) -
            (a : ℝ) ^ 2 * (p.1 : ℝ) ^ 2 = ((C : ℝ) * (p.2 : ℝ) + (B : ℝ) * (p.1 : ℝ)) ^ 2 := by
          push_cast; linear_combination (p.1 : ℝ) ^ 2 * hdisc_r
        have h2 : (C : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) ≤
            (C : ℝ) * R₂ := mul_le_mul_of_nonneg_left h.2.le hC_r.le
        nlinarith [sq_nonneg ((C : ℝ) * (p.2 : ℝ) + (B : ℝ) * (p.1 : ℝ))]
      have habs : |(p.1 : ℝ)| ≤ Real.sqrt ((C : ℝ) * R₂) / (a : ℝ) := by
        rw [le_div_iff₀ ha_r]
        have h1 : (|(p.1 : ℝ)| * (a : ℝ)) ^ 2 ≤ (C : ℝ) * R₂ := by
          rw [mul_pow, sq_abs]; linarith
        calc |(p.1 : ℝ)| * (a : ℝ) = Real.sqrt ((|(p.1 : ℝ)| * (a : ℝ)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((C : ℝ) * R₂) := Real.sqrt_le_sqrt h1
      have hceil : Real.sqrt ((C : ℝ) * R₂) / (a : ℝ) ≤
          (Int.ceil (Real.sqrt ((C : ℝ) * R₂) / (a : ℝ)) : ℝ) := Int.le_ceil _
      have hbd := abs_le.mp (habs.trans hceil)
      have h1 : -((Int.ceil (Real.sqrt ((C : ℝ) * R₂) / (a : ℝ)) + 1 : ℤ) : ℝ) ≤ (p.1 : ℝ) := by
        push_cast; linarith
      have h2 : (p.1 : ℝ) ≤ ((Int.ceil (Real.sqrt ((C : ℝ) * R₂) / (a : ℝ)) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hdisc_r : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
      have hsq : (a : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 ≤ (A : ℝ) * R₂ := by
        have h1 : (A : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) -
            (a : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 = ((A : ℝ) * (p.1 : ℝ) + (B : ℝ) * (p.2 : ℝ)) ^ 2 := by
          push_cast; linear_combination (p.2 : ℝ) ^ 2 * hdisc_r
        have h2 : (A : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) ≤
            (A : ℝ) * R₂ := mul_le_mul_of_nonneg_left h.2.le hA_r.le
        nlinarith [sq_nonneg ((A : ℝ) * (p.1 : ℝ) + (B : ℝ) * (p.2 : ℝ))]
      have habs : |(p.2 : ℝ)| ≤ Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) := by
        rw [le_div_iff₀ ha_r]
        have h1 : (|(p.2 : ℝ)| * (a : ℝ)) ^ 2 ≤ (A : ℝ) * R₂ := by
          rw [mul_pow, sq_abs]; linarith
        calc |(p.2 : ℝ)| * (a : ℝ) = Real.sqrt ((|(p.2 : ℝ)| * (a : ℝ)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((A : ℝ) * R₂) := Real.sqrt_le_sqrt h1
      have hceil : Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) ≤
          (Int.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) : ℝ) := Int.le_ceil _
      have hbd := abs_le.mp (habs.trans hceil)
      have h1 : -((Int.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) + 1 : ℤ) : ℝ) ≤ (p.2 : ℝ) := by
        push_cast; linarith
      have h2 : (p.2 : ℝ) ≤ ((Int.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **2D Elliptical-Annulus Lattice Point Count Bounds**:
for any positive-definite binary quadratic form $f(x, y) = A x^2 + 2 B x y + C y^2$ with
$A > 0$, $C > 0$, $A C - B^2 = a^2$ ($a > 0$), and $0 < R_1 < R_2$,
$$\left|\#\mathrm{ellipticAnnulus}(A, B, C, a, R_1, R_2) - \frac{2 I_0 (R_2 - R_1)}{a}\right|
  \le 24 \left(\frac{\sqrt{A R_2}}{a} + \sqrt{\frac{R_2}{A}} + 1\right).$$ -/
theorem ellipticAnnulus_card_bounds {A B C a : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ha : 0 < a) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    |((ellipticAnnulus A B C a R₁ R₂).card : ℝ) -
        (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)| ≤
      24 * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ)) + 1) := by
  have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR₁₂
  have hdisc_r : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
  -- Fiber decomposition by y ∈ [-My, My]
  let My : ℕ := Nat.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) + 1
  have hMy_ge : Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) ≤ (My : ℝ) := by
    have h1 : Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) ≤
        (Nat.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) : ℝ) ≤ (My : ℝ) := by
      simp only [My]; push_cast; linarith
    linarith
  have hMy_le : (My : ℝ) ≤ Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + 2 := by
    have h1 : (Nat.ceil (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) : ℝ) <
        Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    simp only [My]; push_cast; linarith
  -- For each y ∈ [-My, My], count the fiber S_y = {x : (x, y) ∈ ellipticAnnulus}
  let fiber : ℤ → Finset ℤ := fun y ↦
    ((ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ p.2 = y)).image Prod.fst
  have hcard_sum : ((ellipticAnnulus A B C a R₁ R₂).card : ℝ) =
      ∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ), ((fiber y).card : ℝ) := by
    have hnat : (ellipticAnnulus A B C a R₁ R₂).card =
        ∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ), (fiber y).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.Icc (-(My : ℤ)) (My : ℤ))]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        exact (Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ hfst ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext hfst (hp₁.2.trans hp₂.2.symm))).symm
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hmem := (mem_ellipticAnnulus hA hC hdisc ha hR₂ p).mp hp
        have hsq : (a : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 ≤ (A : ℝ) * R₂ := by
          have h1 : (A : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) -
              (a : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 = ((A : ℝ) * (p.1 : ℝ) + (B : ℝ) * (p.2 : ℝ)) ^ 2 := by
            push_cast; linear_combination (p.2 : ℝ) ^ 2 * hdisc_r
          have h2 : (A : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) ≤
              (A : ℝ) * R₂ := mul_le_mul_of_nonneg_left hmem.2.le hA_r.le
          nlinarith [sq_nonneg ((A : ℝ) * (p.1 : ℝ) + (B : ℝ) * (p.2 : ℝ))]
        have habs : |(p.2 : ℝ)| ≤ Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) := by
          rw [le_div_iff₀ ha_r]
          have h1 : (|(p.2 : ℝ)| * (a : ℝ)) ^ 2 ≤ (A : ℝ) * R₂ := by
            rw [mul_pow, sq_abs]; linarith
          calc |(p.2 : ℝ)| * (a : ℝ) = Real.sqrt ((|(p.2 : ℝ)| * (a : ℝ)) ^ 2) :=
                (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt ((A : ℝ) * R₂) := Real.sqrt_le_sqrt h1
        have hbd := abs_le.mp (habs.trans hMy_ge)
        exact ⟨by exact_mod_cast hbd.1, by exact_mod_cast hbd.2⟩
    exact_mod_cast hnat
  -- Per-y fiber bound: |#(fiber y) - (2/A)(√max(0, A R₂ - a² y²) - √max(0, A R₁ - a² y²))| ≤ 4
  have hfiber_bd : ∀ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ),
      |((fiber y).card : ℝ) - (2 / (A : ℝ)) *
          (Real.sqrt (max 0 ((A : ℝ) * R₂ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2)) -
            Real.sqrt (max 0 ((A : ℝ) * R₁ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2)))| ≤ 4 := by
    intro y _
    set D₂ : ℝ := (A : ℝ) * R₂ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2
    set D₁ : ℝ := (A : ℝ) * R₁ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2
    have hD12 : D₁ < D₂ := by simp only [D₁, D₂]; nlinarith
    have hmem_fib : ∀ x : ℤ, x ∈ fiber y ↔
        D₁ < ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 ∧
        ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 < D₂ := by
      intro x
      simp only [fiber, Finset.mem_image, Finset.mem_filter, Prod.exists, exists_and_right,
        exists_eq_right]
      rw [mem_ellipticAnnulus hA hC hdisc ha hR₂ (x, y)]
      have hid : (A : ℝ) * ((A * x ^ 2 + 2 * B * x * y + C * y ^ 2 : ℤ) : ℝ) =
          ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 + (a : ℝ) ^ 2 * (y : ℝ) ^ 2 := by
        push_cast; linear_combination (y : ℝ) ^ 2 * hdisc_r
      constructor
      · intro ⟨h1, h2⟩
        have h1' : (A : ℝ) * R₁ < (A : ℝ) * ((A * x ^ 2 + 2 * B * x * y + C * y ^ 2 : ℤ) : ℝ) :=
          mul_lt_mul_of_pos_left h1 hA_r
        have h2' : (A : ℝ) * ((A * x ^ 2 + 2 * B * x * y + C * y ^ 2 : ℤ) : ℝ) < (A : ℝ) * R₂ :=
          mul_lt_mul_of_pos_left h2 hA_r
        simp only [D₁, D₂]; constructor <;> linarith
      · intro ⟨h1, h2⟩
        simp only [D₁, D₂] at h1 h2
        exact ⟨lt_of_mul_lt_mul_left (by linarith) hA_r.le,
          lt_of_mul_lt_mul_left (by linarith) hA_r.le⟩
    by_cases hD₂ : D₂ ≤ 0
    · -- Empty fiber!
      have hemp : fiber y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h := (hmem_fib x).mp hx
        linarith [sq_nonneg ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))]
      rw [hemp, Finset.card_empty, Nat.cast_zero, max_eq_left hD₂,
        max_eq_left (le_of_lt (lt_of_lt_of_le hD12 hD₂))]
      norm_num
    · push Not at hD₂
      set s₁ : ℝ := Real.sqrt (max 0 D₁)
      set s₂ : ℝ := Real.sqrt D₂
      have hs₁_lt_s₂ : s₁ < s₂ := by
        apply Real.sqrt_lt_sqrt (le_max_left 0 D₁)
        exact max_lt hD₂ hD12
      -- Partition fiber y into A x + B y > 0, A x + B y < 0, and A x + B y = 0
      let fibPos := (fiber y).filter (fun x : ℤ ↦ 0 < (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))
      let fibNeg := (fiber y).filter (fun x : ℤ ↦ (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) < 0)
      let fibZero := (fiber y).filter (fun x : ℤ ↦ (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) = 0)
      have hpart : (fiber y).card = fibPos.card + fibNeg.card + fibZero.card := by
        have hdisj1 : Disjoint fibPos fibNeg := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [fibPos, fibNeg, Finset.mem_filter] at hx1 hx2; linarith
        have hdisj2 : Disjoint (fibPos ∪ fibNeg) fibZero := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [fibPos, fibNeg, fibZero, Finset.mem_union, Finset.mem_filter] at hx1 hx2
          rcases hx1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hunion : fiber y = (fibPos ∪ fibNeg) ∪ fibZero := by
          ext x; simp only [fibPos, fibNeg, fibZero, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hx
            rcases lt_trichotomy ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) 0 with h | h | h
            · exact Or.inl (Or.inr ⟨hx, h⟩)
            · exact Or.inr ⟨hx, h⟩
            · exact Or.inl (Or.inl ⟨hx, h⟩)
          · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
      have hpos_bd : (s₂ - s₁) / (A : ℝ) - 1 ≤ (fibPos.card : ℝ) ∧
          (fibPos.card : ℝ) ≤ (s₂ - s₁) / (A : ℝ) + 1 := by
        have hαβ : (s₁ - (B : ℝ) * (y : ℝ)) / (A : ℝ) < (s₂ - (B : ℝ) * (y : ℝ)) / (A : ℝ) :=
          div_lt_div_of_pos_right (by linarith) hA_r
        have hbd := int_open_interval_card_bounds hαβ fibPos (fun x ↦ by
          simp only [fibPos, Finset.mem_filter, hmem_fib x, div_lt_iff₀ hA_r, lt_div_iff₀ hA_r]
          constructor
          · rintro ⟨⟨h1, h2⟩, hpos⟩
            have hs1 : s₁ < (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) := by
              have hsq : max 0 D₁ < ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 :=
                max_lt (sq_pos_of_pos hpos) h1
              calc s₁ < Real.sqrt (((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2) :=
                    Real.sqrt_lt_sqrt (le_max_left 0 D₁) hsq
                _ = (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) := Real.sqrt_sq hpos.le
            have hs2 : (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) < s₂ := by
              calc (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)
                  = Real.sqrt (((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2) :=
                    (Real.sqrt_sq hpos.le).symm
                _ < s₂ := Real.sqrt_lt_sqrt (sq_nonneg _) h2
            constructor <;> linarith
          · rintro ⟨h1, h2⟩
            have hpos : 0 < (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) := by
              have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
              linarith
            have hlt1 : D₁ < ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 := by
              have hs1_lt : s₁ < (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) := by linarith
              have hsq : s₁ ^ 2 < ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 :=
                sq_lt_sq' (by linarith [Real.sqrt_nonneg (max 0 D₁)]) hs1_lt
              rw [Real.sq_sqrt (le_max_left 0 D₁)] at hsq
              exact lt_of_le_of_lt (le_max_right 0 D₁) hsq
            have hlt2 : ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 < D₂ := by
              have hs2_lt : (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) < s₂ := by linarith
              have hsq : ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 < s₂ ^ 2 :=
                sq_lt_sq' (by linarith [Real.sqrt_nonneg D₂]) hs2_lt
              rwa [Real.sq_sqrt hD₂.le] at hsq
            exact ⟨⟨hlt1, hlt2⟩, hpos⟩)
        have hlen : (s₂ - (B : ℝ) * (y : ℝ)) / (A : ℝ) - (s₁ - (B : ℝ) * (y : ℝ)) / (A : ℝ) =
            (s₂ - s₁) / (A : ℝ) := by ring
        rw [hlen] at hbd; exact hbd
      have hneg_bd : (s₂ - s₁) / (A : ℝ) - 1 ≤ (fibNeg.card : ℝ) ∧
          (fibNeg.card : ℝ) ≤ (s₂ - s₁) / (A : ℝ) + 1 := by
        have hαβ : (-s₂ - (B : ℝ) * (y : ℝ)) / (A : ℝ) < (-s₁ - (B : ℝ) * (y : ℝ)) / (A : ℝ) :=
          div_lt_div_of_pos_right (by linarith) hA_r
        have hbd := int_open_interval_card_bounds hαβ fibNeg (fun x ↦ by
          simp only [fibNeg, Finset.mem_filter, hmem_fib x, div_lt_iff₀ hA_r, lt_div_iff₀ hA_r]
          constructor
          · rintro ⟨⟨h1, h2⟩, hneg⟩
            have hpos : 0 < -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) := by linarith
            have hs1 : s₁ < -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) := by
              have hsq : max 0 D₁ < (-((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))) ^ 2 := by
                rw [neg_sq]; exact max_lt (sq_pos_of_neg hneg) h1
              calc s₁ < Real.sqrt ((-((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))) ^ 2) :=
                    Real.sqrt_lt_sqrt (le_max_left 0 D₁) hsq
                _ = -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) := Real.sqrt_sq hpos.le
            have hs2 : -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) < s₂ := by
              calc -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))
                  = Real.sqrt ((-((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))) ^ 2) :=
                    (Real.sqrt_sq hpos.le).symm
                _ < s₂ := by rw [neg_sq]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
            constructor <;> linarith
          · rintro ⟨h1, h2⟩
            have hneg : (A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ) < 0 := by
              have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
              linarith
            have hpos : 0 < -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) := by linarith
            have hlt1 : D₁ < ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 := by
              have hs1_lt : s₁ < -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) := by linarith
              have hsq : s₁ ^ 2 < (-((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))) ^ 2 :=
                sq_lt_sq' (by linarith [Real.sqrt_nonneg (max 0 D₁)]) hs1_lt
              rw [Real.sq_sqrt (le_max_left 0 D₁), neg_sq] at hsq
              exact lt_of_le_of_lt (le_max_right 0 D₁) hsq
            have hlt2 : ((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) ^ 2 < D₂ := by
              have hs2_lt : -((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ)) < s₂ := by linarith
              have hsq : (-((A : ℝ) * (x : ℝ) + (B : ℝ) * (y : ℝ))) ^ 2 < s₂ ^ 2 :=
                sq_lt_sq' (by linarith [Real.sqrt_nonneg D₂]) hs2_lt
              rwa [Real.sq_sqrt hD₂.le, neg_sq] at hsq
            exact ⟨⟨hlt1, hlt2⟩, hneg⟩)
        have hlen : (-s₁ - (B : ℝ) * (y : ℝ)) / (A : ℝ) - (-s₂ - (B : ℝ) * (y : ℝ)) / (A : ℝ) =
            (s₂ - s₁) / (A : ℝ) := by ring
        rw [hlen] at hbd; exact hbd
      have hzero_bd : (fibZero.card : ℝ) ≤ 1 := by
        have hle1 : fibZero.card ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
          simp only [fibZero, Finset.mem_filter] at hx₁ hx₂
          have hmul : (A : ℝ) * ((x₁ : ℝ) - (x₂ : ℝ)) = 0 := by linarith
          have hsub : (x₁ : ℝ) = (x₂ : ℝ) :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA_r.ne')
          exact_mod_cast hsub
        exact_mod_cast hle1
      have hpart_r : ((fiber y).card : ℝ) =
          (fibPos.card : ℝ) + (fibNeg.card : ℝ) + (fibZero.card : ℝ) := by
        exact_mod_cast hpart
      rw [hpart_r, max_eq_right hD₂.le]
      have h2A : (2 / (A : ℝ)) * (s₂ - s₁) = (s₂ - s₁) / (A : ℝ) + (s₂ - s₁) / (A : ℝ) := by ring
      rw [h2A, abs_le]
      have hz_nn : (0 : ℝ) ≤ (fibZero.card : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
  -- Sum hfiber_bd over y ∈ [-My, My] and combine with sum_Icc_sqrt_sub_sq_bounds
  have hsum_err : |((ellipticAnnulus A B C a R₁ R₂).card : ℝ) -
      (2 / (A : ℝ)) * ((∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ),
          Real.sqrt (max 0 ((A : ℝ) * R₂ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2))) -
        (∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ),
          Real.sqrt (max 0 ((A : ℝ) * R₁ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2))))| ≤
      4 * (2 * (My : ℝ) + 1) := by
    rw [hcard_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ),
            (((fiber y).card : ℝ) - (2 / (A : ℝ)) *
              (Real.sqrt (max 0 ((A : ℝ) * R₂ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2)) -
                Real.sqrt (max 0 ((A : ℝ) * R₁ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2))))|
        ≤ ∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ),
            |((fiber y).card : ℝ) - (2 / (A : ℝ)) *
              (Real.sqrt (max 0 ((A : ℝ) * R₂ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2)) -
                Real.sqrt (max 0 ((A : ℝ) * R₁ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ), (4 : ℝ) :=
          Finset.sum_le_sum hfiber_bd
      _ = ((Finset.Icc (-(My : ℤ)) (My : ℤ)).card : ℝ) * 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (2 * (My : ℝ) + 1) := by
          rw [Int.card_Icc]
          have hcard_eq : (((My : ℤ) + 1 - -(My : ℤ)).toNat : ℝ) = 2 * (My : ℝ) + 1 := by
            have h1 : ((My : ℤ) + 1 - -(My : ℤ)).toNat = 2 * My + 1 := by omega
            rw [h1]; push_cast; ring
          rw [hcard_eq]; ring
  have hS2 := sum_Icc_sqrt_sub_sq_bounds hA_r ha_r hR₂ hMy_ge
  have hMy_ge1 : Real.sqrt ((A : ℝ) * R₁) / (a : ℝ) ≤ (My : ℝ) := by
    have : Real.sqrt ((A : ℝ) * R₁) / (a : ℝ) ≤ Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) ha_r.le
    linarith
  have hS1 := sum_Icc_sqrt_sub_sq_bounds hA_r ha_r hR₁ hMy_ge1
  have hmain_eq : (2 / (A : ℝ)) *
      (((A : ℝ) * R₂ / (a : ℝ)) * semicircleArea - ((A : ℝ) * R₁ / (a : ℝ)) * semicircleArea) =
      (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) := by
    field_simp [hA_r.ne', ha_r.ne']
  have hsqrt_le : Real.sqrt ((A : ℝ) * R₁) ≤ Real.sqrt ((A : ℝ) * R₂) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_div : Real.sqrt ((A : ℝ) * R₂) / (A : ℝ) = Real.sqrt (R₂ / (A : ℝ)) := by
    rw [Real.sqrt_mul hA_r.le, Real.sqrt_div hR₂.le]
    have hne : Real.sqrt (A : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hA_r).ne'
    field_simp [hA_r.ne', hne]
    exact Real.sq_sqrt hA_r.le
  have htri :
      |((ellipticAnnulus A B C a R₁ R₂).card : ℝ) -
          (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)| ≤
        4 * (2 * (My : ℝ) + 1) +
        (2 / (A : ℝ)) * (3 * Real.sqrt ((A : ℝ) * R₂) + 3 * Real.sqrt ((A : ℝ) * R₁)) := by
    set S₂ := ∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ),
      Real.sqrt (max 0 ((A : ℝ) * R₂ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2))
    set S₁ := ∑ y ∈ Finset.Icc (-(My : ℤ)) (My : ℤ),
      Real.sqrt (max 0 ((A : ℝ) * R₁ - (a : ℝ) ^ 2 * (y : ℝ) ^ 2))
    set I₂ := ((A : ℝ) * R₂ / (a : ℝ)) * semicircleArea
    set I₁ := ((A : ℝ) * R₁ / (a : ℝ)) * semicircleArea
    have hdiff : ((ellipticAnnulus A B C a R₁ R₂).card : ℝ) -
        (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) =
        (((ellipticAnnulus A B C a R₁ R₂).card : ℝ) - (2 / (A : ℝ)) * (S₂ - S₁)) +
        (2 / (A : ℝ)) * ((S₂ - I₂) - (S₁ - I₁)) := by
      rw [← hmain_eq]; ring
    rw [hdiff]
    calc |(((ellipticAnnulus A B C a R₁ R₂).card : ℝ) - (2 / (A : ℝ)) * (S₂ - S₁)) +
            (2 / (A : ℝ)) * ((S₂ - I₂) - (S₁ - I₁))|
        ≤ |((ellipticAnnulus A B C a R₁ R₂).card : ℝ) - (2 / (A : ℝ)) * (S₂ - S₁)| +
          |(2 / (A : ℝ)) * ((S₂ - I₂) - (S₁ - I₁))| := abs_add_le _ _
      _ ≤ 4 * (2 * (My : ℝ) + 1) + (2 / (A : ℝ)) * (|S₂ - I₂| + |S₁ - I₁|) := by
          gcongr
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (A : ℝ))]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ 4 * (2 * (My : ℝ) + 1) +
          (2 / (A : ℝ)) * (3 * Real.sqrt ((A : ℝ) * R₂) + 3 * Real.sqrt ((A : ℝ) * R₁)) := by
          gcongr
  have hterm2 : (2 / (A : ℝ)) * (3 * Real.sqrt ((A : ℝ) * R₂) + 3 * Real.sqrt ((A : ℝ) * R₁)) ≤
      12 * Real.sqrt (R₂ / (A : ℝ)) := by
    calc (2 / (A : ℝ)) * (3 * Real.sqrt ((A : ℝ) * R₂) + 3 * Real.sqrt ((A : ℝ) * R₁))
        ≤ (2 / (A : ℝ)) * (3 * Real.sqrt ((A : ℝ) * R₂) + 3 * Real.sqrt ((A : ℝ) * R₂)) := by
          gcongr
      _ = 12 * (Real.sqrt ((A : ℝ) * R₂) / (A : ℝ)) := by ring
      _ = 12 * Real.sqrt (R₂ / (A : ℝ)) := by rw [hsqrt_div]
  have h1 : 4 * (2 * (My : ℝ) + 1) ≤ 8 * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) + 20 := by
    linarith
  have hnn1 : 0 ≤ Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) := by positivity
  have hnn2 : 0 ≤ Real.sqrt (R₂ / (A : ℝ)) := by positivity
  linarith

/-- Telescoping bound `∑_{d = 2}^{D} 1 / d² ≤ 3 / 4` for all `D : ℕ`. -/
private lemma sum_Icc_inv_sq_from_two_le (D : ℕ) :
    ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 := by
  by_cases hD : D < 2
  · have hemp : Finset.Icc 2 D = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; norm_num
  · push Not at hD
    have hsplit : Finset.Icc 2 D = insert 2 (Finset.Icc 3 D) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∑ d ∈ Finset.Icc 3 D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 2 := by
      have htele : ∀ d ∈ Finset.Icc 3 D,
          (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
        have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          have : (d - 1 : ℕ) + 1 = d := by omega
          have h' : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast this
          linarith
        rw [hd1_eq]
        have hsub : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
          field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, hd_pos.ne']
          ring
        rw [hsub]
        apply div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
      calc ∑ d ∈ Finset.Icc 3 D, (1 : ℝ) / (d : ℝ) ^ 2
          ≤ ∑ d ∈ Finset.Icc 3 D, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
            Finset.sum_le_sum htele
        _ ≤ 1 / 2 := by
            clear htele
            induction D with
            | zero => simp
            | succ k ih =>
              by_cases hk : k + 1 < 3
              · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
              · push Not at hk
                have hsplit_k : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
                  ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                -- Direct closed form: ∑_{d=3}^{m} (1/(d-1) - 1/d) = 1/2 - 1/m for m ≥ 2
                have hclosed : ∀ m : ℕ, 2 ≤ m →
                    ∑ d ∈ Finset.Icc 3 m, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
                      1 / 2 - 1 / (m : ℝ) := by
                  intro m hm
                  induction m with
                  | zero => omega
                  | succ j ihj =>
                    by_cases hj : j < 2
                    · have : j + 1 = 2 := by omega
                      rw [this, Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
                    · push Not at hj
                      have hsp : Finset.Icc 3 (j + 1) = insert (j + 1) (Finset.Icc 3 j) := by
                        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                      rw [hsp, Finset.sum_insert (by simp), ihj hj]
                      simp only [Nat.add_sub_cancel]; ring
                rw [hclosed (k + 1) (by omega)]
                have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
                linarith
    have h2 : (1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
    linarith

/-- **Section 6 Coprime Elliptical-Annulus Lower Bound**:
for $A > 0$, $C > 0$, $A C - B^2 = a^2$ ($a > 0$), $0 < R_1 < R_2$, and
$D = \lceil \sqrt{(A + C) R_2} / a \rceil + 1$:
$$\#\{(x, y) \in \mathrm{ellipticAnnulus}(A, B, C, a, R_1, R_2) : \gcd(x, y) = 1\}
  \ge \frac{\mathrm{semicircleArea} \cdot (R_2 - R_1)}{2 a}
    - 24 \left(1 + \sum_{d = 2}^{D} \frac{1}{d}\right)
        \left(\frac{\sqrt{A R_2}}{a} + \sqrt{\frac{R_2}{A}}\right) - 24 D.$$ -/
theorem ellipticAnnulus_coprime_card_ge {A B C a : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ha : 0 < a) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    let D : ℕ := Nat.ceil (Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ)) + 1
    (semicircleArea / (2 * (a : ℝ))) * (R₂ - R₁) -
      24 * (1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) *
        (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) -
      24 * (D : ℝ) ≤
      (((ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ Int.gcd p.1 p.2 = 1)).card : ℝ) := by
  intro D
  have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hC_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR₁₂
  have hdisc_r : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
  -- Every non-coprime point p ∈ ellipticAnnulus has gcd(p.1, p.2) ∈ Icc 2 D
  have hnoncop_sub :
      (ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ Int.gcd p.1 p.2 ≠ 1) ⊆
        (Finset.Icc 2 D).biUnion (fun d ↦
          (ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).image
            (fun q ↦ ((d : ℤ) * q.1, (d : ℤ) * q.2))) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hmem := (mem_ellipticAnnulus hA hC hdisc ha hR₂ p).mp hp.1
    set g := Int.gcd p.1 p.2
    have hg_ne0 : g ≠ 0 := by
      intro h0
      have hp1 : p.1 = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
      have hp2 : p.2 = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
      rw [hp1, hp2] at hmem
      simp at hmem
      linarith
    have hg_ge2 : 2 ≤ g := by omega
    have hg_dvd1 : (g : ℤ) ∣ p.1 := Int.gcd_dvd_left p.1 p.2
    have hg_dvd2 : (g : ℤ) ∣ p.2 := Int.gcd_dvd_right p.1 p.2
    obtain ⟨u, hu⟩ := hg_dvd1
    obtain ⟨v, hv⟩ := hg_dvd2
    -- Show g ≤ D from a² (p.1² + p.2²) ≤ (A + C) R₂ and p.1² + p.2² ≥ g²
    have hsq1 : (a : ℝ) ^ 2 * (p.1 : ℝ) ^ 2 ≤ (C : ℝ) * R₂ := by
      have h1 : (C : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) -
          (a : ℝ) ^ 2 * (p.1 : ℝ) ^ 2 = ((C : ℝ) * (p.2 : ℝ) + (B : ℝ) * (p.1 : ℝ)) ^ 2 := by
        push_cast; linear_combination (p.1 : ℝ) ^ 2 * hdisc_r
      have h2 : (C : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) ≤
          (C : ℝ) * R₂ := mul_le_mul_of_nonneg_left hmem.2.le hC_r.le
      nlinarith [sq_nonneg ((C : ℝ) * (p.2 : ℝ) + (B : ℝ) * (p.1 : ℝ))]
    have hsq2 : (a : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 ≤ (A : ℝ) * R₂ := by
      have h1 : (A : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) -
          (a : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 = ((A : ℝ) * (p.1 : ℝ) + (B : ℝ) * (p.2 : ℝ)) ^ 2 := by
        push_cast; linear_combination (p.2 : ℝ) ^ 2 * hdisc_r
      have h2 : (A : ℝ) * ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) ≤
          (A : ℝ) * R₂ := mul_le_mul_of_nonneg_left hmem.2.le hA_r.le
      nlinarith [sq_nonneg ((A : ℝ) * (p.1 : ℝ) + (B : ℝ) * (p.2 : ℝ))]
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall
      have hp1 : p.1 = 0 := by rw [hu, hall.1, mul_zero]
      have hp2 : p.2 = 0 := by rw [hv, hall.2, mul_zero]
      rw [hp1, hp2] at hmem; simp at hmem; linarith
    have huv_sq : (1 : ℝ) ≤ (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
      rcases huv_ne with h | h
      · have h1 : (1 : ℤ) ≤ u ^ 2 := by
          have ha1 : 1 ≤ |u| := Int.one_le_abs h
          rw [← sq_abs]; nlinarith
        have h1' : (1 : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast h1
        linarith [sq_nonneg (v : ℝ)]
      · have h1 : (1 : ℤ) ≤ v ^ 2 := by
          have ha1 : 1 ≤ |v| := Int.one_le_abs h
          rw [← sq_abs]; nlinarith
        have h1' : (1 : ℝ) ≤ (v : ℝ) ^ 2 := by exact_mod_cast h1
        linarith [sq_nonneg (u : ℝ)]
    have hg_sq : (a : ℝ) ^ 2 * (g : ℝ) ^ 2 ≤ ((A : ℝ) + (C : ℝ)) * R₂ := by
      have hp_eq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = (g : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
        rw [hu, hv]; push_cast; ring
      have hge : (g : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        rw [hp_eq]; nlinarith [sq_nonneg (g : ℝ)]
      nlinarith [sq_nonneg (a : ℝ)]
    have hg_le_D : g ≤ D := by
      have hg_r : (g : ℝ) ≤ Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ) := by
        rw [le_div_iff₀ ha_r]
        have h1 : ((g : ℝ) * (a : ℝ)) ^ 2 ≤ ((A : ℝ) + (C : ℝ)) * R₂ := by linarith
        calc (g : ℝ) * (a : ℝ) = Real.sqrt (((g : ℝ) * (a : ℝ)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) := Real.sqrt_le_sqrt h1
      have hceil := Nat.le_ceil (Real.sqrt (((A : ℝ) + (C : ℝ)) * R₂) / (a : ℝ))
      have hle : (g : ℝ) ≤ (D : ℝ) := by
        simp only [D]; push_cast; linarith
      exact_mod_cast hle
    rw [Finset.mem_biUnion]
    refine ⟨g, Finset.mem_Icc.mpr ⟨hg_ge2, hg_le_D⟩, Finset.mem_image.mpr ⟨(u, v), ?_, ?_⟩⟩
    · have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
      rw [mem_ellipticAnnulus hA hC hdisc ha (by positivity)]
      have hquad_eq : ((A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2 : ℤ) : ℝ) =
          (g : ℝ) ^ 2 * ((A * u ^ 2 + 2 * B * u * v + C * v ^ 2 : ℤ) : ℝ) := by
        rw [hu, hv]; push_cast; ring
      rw [hquad_eq] at hmem
      exact ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith),
        (lt_div_iff₀ (by positivity)).mpr (by linarith)⟩
    · ext <;> [exact hu.symm; exact hv.symm]
  -- Card identity: #all = #coprime + #noncoprime
  have hsplit_card :
      ((ellipticAnnulus A B C a R₁ R₂).card : ℝ) =
      (((ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ Int.gcd p.1 p.2 = 1)).card : ℝ) +
      (((ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ Int.gcd p.1 p.2 ≠ 1)).card : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := ellipticAnnulus A B C a R₁ R₂) (p := fun p ↦ Int.gcd p.1 p.2 = 1)
    exact_mod_cast hnat.symm
  -- Upper bound on #noncoprime by union bound over d ∈ Icc 2 D
  have hnoncop_le :
      (((ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ Int.gcd p.1 p.2 ≠ 1)).card : ℝ) ≤
      ∑ d ∈ Finset.Icc 2 D,
        ((ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).card : ℝ) := by
    have hnat : ((ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ Int.gcd p.1 p.2 ≠ 1)).card ≤
        ∑ d ∈ Finset.Icc 2 D,
          (ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).card := by
      calc ((ellipticAnnulus A B C a R₁ R₂).filter (fun p ↦ Int.gcd p.1 p.2 ≠ 1)).card
          ≤ ((Finset.Icc 2 D).biUnion (fun d ↦
              (ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).image
                (fun q ↦ ((d : ℤ) * q.1, (d : ℤ) * q.2)))).card :=
            Finset.card_le_card hnoncop_sub
        _ ≤ ∑ d ∈ Finset.Icc 2 D,
              ((ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).image
                (fun q ↦ ((d : ℤ) * q.1, (d : ℤ) * q.2))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc 2 D,
              (ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    exact_mod_cast hnat
  -- Apply ellipticAnnulus_card_bounds to d = 1 (lower) and each d ∈ Icc 2 D (upper)
  have hlow1 := (abs_le.mp (ellipticAnnulus_card_bounds hA hC hdisc ha hR₁ hR₁₂)).1
  have hup_d : ∀ d ∈ Finset.Icc 2 D,
      ((ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).card : ℝ) ≤
        ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) * ((1 : ℝ) / (d : ℝ) ^ 2) +
        24 * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) *
          ((1 : ℝ) / (d : ℝ)) + 24 := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      rw [Finset.mem_Icc] at hd; exact_mod_cast (by omega : 0 < d)
    have hbd := (abs_le.mp (ellipticAnnulus_card_bounds hA hC hdisc ha
      (div_pos hR₁ (pow_pos hd_pos 2)) (div_lt_div_of_pos_right hR₁₂ (pow_pos hd_pos 2)))).2
    have hsqrt1 : Real.sqrt ((A : ℝ) * (R₂ / (d : ℝ) ^ 2)) / (a : ℝ) =
        (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ)) * (1 / (d : ℝ)) := by
      rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]; ring
    have hsqrt2 : Real.sqrt ((R₂ / (d : ℝ) ^ 2) / (A : ℝ)) =
        Real.sqrt (R₂ / (A : ℝ)) * (1 / (d : ℝ)) := by
      rw [div_right_comm, Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]; ring
    have hdiff : R₂ / (d : ℝ) ^ 2 - R₁ / (d : ℝ) ^ 2 = (R₂ - R₁) * (1 / (d : ℝ) ^ 2) := by ring
    rw [hsqrt1, hsqrt2, hdiff] at hbd
    linarith
  have hsum_up :
      ∑ d ∈ Finset.Icc 2 D,
        ((ellipticAnnulus A B C a (R₁ / (d : ℝ) ^ 2) (R₂ / (d : ℝ) ^ 2)).card : ℝ) ≤
      (3 / 4 : ℝ) * ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) +
      24 * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) *
        (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) +
      24 * ((D : ℝ) - 1) := by
    calc ∑ d ∈ Finset.Icc 2 D, _
        ≤ ∑ d ∈ Finset.Icc 2 D,
            (((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) * ((1 : ℝ) / (d : ℝ) ^ 2) +
              24 * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) *
                ((1 : ℝ) / (d : ℝ)) + 24) := Finset.sum_le_sum hup_d
      _ = ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) *
            (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) ^ 2) +
          24 * (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) *
            (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) +
          ((Finset.Icc 2 D).card : ℝ) * 24 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 / 4 : ℝ) * ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) +
          24 * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) *
            (Real.sqrt ((A : ℝ) * R₂) / (a : ℝ) + Real.sqrt (R₂ / (A : ℝ))) +
          24 * ((D : ℝ) - 1) := by
            have hinv2 := sum_Icc_inv_sq_from_two_le D
            have hmain_nn : 0 ≤ (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) := by
              have hsc : 0 ≤ semicircleArea := le_trans (by norm_num) one_half_le_semicircleArea
              have hRdiff : 0 ≤ R₂ - R₁ := by linarith
              positivity
            have hcard_D : ((Finset.Icc 2 D).card : ℝ) ≤ (D : ℝ) - 1 := by
              rw [Nat.card_Icc]
              have hD_ge1 : 1 ≤ D := by simp only [D]; omega
              have hle : D + 1 - 2 ≤ D - 1 := by omega
              have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
                have : (D - 1 : ℕ) + 1 = D := by omega
                have h' : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast this
                linarith
              calc ((D + 1 - 2 : ℕ) : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by exact_mod_cast hle
                _ = (D : ℝ) - 1 := hcast
            have h1 : ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) *
                (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) ^ 2) ≤
                (3 / 4 : ℝ) * ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) := by
              rw [mul_comm (3 / 4 : ℝ)]
              exact mul_le_mul_of_nonneg_left hinv2 hmain_nn
            linarith
  have hquarter : (2 * semicircleArea / (a : ℝ)) * (R₂ - R₁) -
      (3 / 4 : ℝ) * ((2 * semicircleArea / (a : ℝ)) * (R₂ - R₁)) =
      (semicircleArea / (2 * (a : ℝ))) * (R₂ - R₁) := by ring
  linarith

end Papers.arxiv_1205_4416


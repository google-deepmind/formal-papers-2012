/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ExponentialSums
public import Papers.arxiv_1205_4416.FourierCircleMethod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillatory Integral Bounds for Sections 5 & 7

Formalizes the Archimedean oscillatory integral estimates used in Sections 5 and 7
(`prop_7_2_hatRfu_bound` / `cJ`):
- `oscillatoryIntegral_trivial_bound`: $L^1$ bound $\le (b - a) M$,
- `oscillatoryIntegral_ibp_bound`: first-derivative Van der Corput / integration-by-parts
  bound $O(1 / |\beta|)$ for $\int_a^b g(y) e(\beta \psi(y)) \, dy$,
- `oscillatoryIntegral_min_bound`: combined $\min((b - a) M, C / |\beta|)$ bound.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex MeasureTheory

/-- Trivial $L^1$ bound for the oscillatory integral $\int_a^b g(y) e(\beta \psi(y)) \, dy$. -/
theorem oscillatoryIntegral_trivial_bound
    {a b β M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    {g : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hψ_cont : ContinuousOn ψ (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M) :
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ ≤
      (b - a) * M := by
  have hint : IntervalIntegrable
      (fun y ↦ g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    refine hg_cont.mul ?_
    refine ContinuousOn.cexp ?_
    exact (continuous_const.continuousOn).mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq ?_
  · intro y hy
    rw [Set.uIoc_of_le hab] at hy
    have hy_icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2⟩
    have hexp_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ = 1 := by
      have hre : (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_mul, hexp_norm, mul_one]
    exact hg_bd y hy_icc
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

/-- Integration-by-parts (first-derivative Van der Corput) bound for
$\int_a^b g(y) e(\beta \psi(y)) \, dy$ with $g \in C^1([a, b])$, $\psi \in C^2([a, b])$,
and $|\psi'(y)| \ge \lambda > 0$ on $[a, b]$. -/
theorem oscillatoryIntegral_ibp_bound
    {a b β M M' lam L : ℝ} (hab : a ≤ b) (hβ : β ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam) (hL : 0 ≤ L)
    {g g' : ℝ → ℂ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hψ_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ (ψ' y) y)
    (hψ'_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hψ''_cont : ContinuousOn ψ'' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc a b, lam ≤ |ψ' y|)
    (hψ''_bd : ∀ y ∈ Set.Icc a b, |ψ'' y| ≤ L) :
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ ≤
      ((2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi)) / |β| := by
  let c : ℂ := 2 * Real.pi * Complex.I * (β : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    simp [hpi, Complex.I_ne_zero, hβc]
  have hc_norm : ‖c‖ = 2 * Real.pi * |β| := by
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  let h : ℝ → ℂ := fun y ↦ g y / (ψ' y : ℂ)
  let h' : ℝ → ℂ := fun y ↦
    (g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)) / ((ψ' y : ℂ) ^ 2)
  let e : ℝ → ℂ := fun y ↦ Complex.exp (c * (ψ y : ℂ))
  let F : ℝ → ℂ := fun y ↦ (h y / c) * e y
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun y hy ↦
    (hg_deriv y hy).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) := fun y hy ↦
    (hψ_deriv y hy).continuousAt.continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) := fun y hy ↦
    (hψ'_deriv y hy).continuousAt.continuousWithinAt
  have hψ'_ne : ∀ y ∈ Set.Icc a b, (ψ' y : ℂ) ≠ 0 := fun y hy ↦ by
    have h1 : 0 < |ψ' y| := lt_of_lt_of_le hlam (hψ'_lb y hy)
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp h1)
  have hh_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt h (h' y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t ↦ (ψ' t : ℂ)) (ψ'' y : ℂ) y :=
      (hψ'_deriv y hy).ofReal_comp
    exact (hg_deriv y hy).div h1 (hψ'_ne y hy)
  have he_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt e (c * (ψ' y : ℂ) * e y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t ↦ c * (ψ t : ℂ)) (c * (ψ' y : ℂ)) y := by
      simpa using ((hψ_deriv y hy).ofReal_comp).const_mul c
    simpa [e, mul_comm] using h1.cexp
  have hF_deriv : ∀ y ∈ Set.Icc a b,
      HasDerivAt F (g y * e y + (h' y / c) * e y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t ↦ h t / c) (h' y / c) y := (hh_deriv y hy).div_const c
    have hprod := h1.mul (he_deriv y hy)
    have hid : (h' y / c) * e y + (h y / c) * (c * (ψ' y : ℂ) * e y) =
        g y * e y + (h' y / c) * e y := by
      have hψ0 := hψ'_ne y hy
      dsimp only [h]
      field_simp [hc_ne, hψ0]
      ring
    exact hprod.congr_deriv hid
  have hint1 : IntervalIntegrable (fun y ↦ g y * e y) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact hg_cont.mul (ContinuousOn.cexp
      (continuous_const.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont)))
  have hint2 : IntervalIntegrable (fun y ↦ (h' y / c) * e y) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have hh'_cont : ContinuousOn h' (Set.Icc a b) := by
      dsimp only [h']
      refine ((hg'_cont.mul (Complex.continuous_ofReal.comp_continuousOn hψ'_cont)).sub
        (hg_cont.mul (Complex.continuous_ofReal.comp_continuousOn hψ''_cont))).div ?_
        (fun y hy ↦ pow_ne_zero 2 (hψ'_ne y hy))
      exact (Complex.continuous_ofReal.comp_continuousOn hψ'_cont).pow 2
    exact (hh'_cont.div_const c).mul (ContinuousOn.cexp
      (continuous_const.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont)))
  have hftc : ∫ y in a..b, (g y * e y + (h' y / c) * e y) = F b - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_) (hint1.add hint2)
    rw [Set.uIcc_of_le hab] at hy
    exact hF_deriv y hy
  have hint_eq : ∫ y in a..b, g y * e y =
      F b - F a - ∫ y in a..b, (h' y / c) * e y := by
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    exact eq_sub_of_add_eq hftc
  have he_norm : ∀ y, ‖e y‖ = 1 := fun y ↦ by
    dsimp only [e, c]
    have hre : (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hF_bd : ∀ y ∈ Set.Icc a b, ‖F y‖ ≤ (M / lam) / (2 * Real.pi * |β|) := fun y hy ↦ by
    dsimp only [F, h]
    rw [norm_mul, he_norm y, mul_one, norm_div, norm_div, Complex.norm_real, hc_norm]
    have h1 : ‖g y‖ / |ψ' y| ≤ M / lam := by
      gcongr
      · exact hg_bd y hy
      · exact hψ'_lb y hy
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hh'_bd : ∀ y ∈ Set.Icc a b, ‖h' y‖ ≤ M' / lam + M * L / lam ^ 2 := fun y hy ↦ by
    dsimp only [h']
    have hψ_abs : lam ≤ |ψ' y| := hψ'_lb y hy
    have hψ_pos : 0 < |ψ' y| := lt_of_lt_of_le hlam hψ_abs
    rw [norm_div, norm_pow, Complex.norm_real]
    have hnum : ‖g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)‖ ≤
        M' * |ψ' y| + M * L := by
      calc ‖g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)‖
          ≤ ‖g' y * (ψ' y : ℂ)‖ + ‖g y * (ψ'' y : ℂ)‖ := norm_sub_le _ _
        _ = ‖g' y‖ * |ψ' y| + ‖g y‖ * |ψ'' y| := by
            simp [Complex.norm_real]
        _ ≤ M' * |ψ' y| + M * L := by
            gcongr
            · exact hg'_bd y hy
            · exact hg_bd y hy
            · exact hψ''_bd y hy
    calc ‖g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)‖ / |ψ' y| ^ 2
        ≤ (M' * |ψ' y| + M * L) / |ψ' y| ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = M' / |ψ' y| + M * L / |ψ' y| ^ 2 := by
          field_simp [hψ_pos.ne']
      _ ≤ M' / lam + M * L / lam ^ 2 := by gcongr
  have hint2_bd : ‖∫ y in a..b, (h' y / c) * e y‖ ≤
      (b - a) * ((M' / lam + M * L / lam ^ 2) / (2 * Real.pi * |β|)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (M' / lam + M * L / lam ^ 2) / (2 * Real.pi * |β|)) ?_).trans_eq ?_
    · intro y hy
      rw [Set.uIoc_of_le hab] at hy
      have hy_icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2⟩
      rw [norm_mul, he_norm y, mul_one, norm_div, hc_norm]
      exact div_le_div_of_nonneg_right (hh'_bd y hy_icc) (by positivity)
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      ring
  have ha_icc : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_icc : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hmain : ‖∫ y in a..b, g y * e y‖ ≤
      (2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi * |β|) := by
    rw [hint_eq]
    calc ‖F b - F a - ∫ y in a..b, (h' y / c) * e y‖
        ≤ ‖F b - F a‖ + ‖∫ y in a..b, (h' y / c) * e y‖ := norm_sub_le _ _
      _ ≤ (‖F b‖ + ‖F a‖) + ‖∫ y in a..b, (h' y / c) * e y‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ((M / lam) / (2 * Real.pi * |β|) + (M / lam) / (2 * Real.pi * |β|)) +
            (b - a) * ((M' / lam + M * L / lam ^ 2) / (2 * Real.pi * |β|)) := by
          gcongr
          · exact hF_bd b hb_icc
          · exact hF_bd a ha_icc
      _ = (2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi * |β|) := by
          ring
  refine hmain.trans_eq ?_
  ring

/-- Combined `min ((b - a) * M) (C / |β|)` bound for oscillatory integrals. -/
theorem oscillatoryIntegral_min_bound
    {a b β M M' lam L : ℝ} (hab : a ≤ b) (hβ : β ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam) (hL : 0 ≤ L)
    {g g' : ℝ → ℂ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hψ_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ (ψ' y) y)
    (hψ'_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hψ''_cont : ContinuousOn ψ'' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc a b, lam ≤ |ψ' y|)
    (hψ''_bd : ∀ y ∈ Set.Icc a b, |ψ'' y| ≤ L) :
    let C := (2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi)
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ ≤
      min ((b - a) * M) (C / |β|) := by
  refine le_min ?_ ?_
  · exact oscillatoryIntegral_trivial_bound hab hM
      (fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hψ_deriv y hy).continuousAt.continuousWithinAt) hg_bd
  · exact oscillatoryIntegral_ibp_bound hab hβ hM hM' hlam hL hg_deriv hψ_deriv hψ'_deriv
      hg'_cont hψ''_cont hg_bd hg'_bd hψ'_lb hψ''_bd

/-- Specialization of `oscillatoryIntegral_min_bound` to a quadratic phase
$\psi(y) = A y^2 + B y + C$ on $[a, b]$ with $|2 A y + B| \ge \lambda > 0$. -/
theorem oscillatoryIntegral_quadratic_min_bound
    {a b β A B C M M' lam : ℝ} (hab : a ≤ b) (hβ : β ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam)
    {g g' : ℝ → ℂ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc a b, lam ≤ |2 * A * y + B|) :
    let K := (2 * M / lam + (b - a) * (M' / lam + M * (2 * |A|) / lam ^ 2)) / (2 * Real.pi)
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        ((A * y ^ 2 + B * y + C : ℝ) : ℂ))‖ ≤
      min ((b - a) * M) (K / |β|) := by
  have hψ_deriv : ∀ y ∈ Set.Icc a b,
      HasDerivAt (fun t ↦ A * t ^ 2 + B * t + C) (2 * A * y + B) y := by
    intro y _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      have hm : HasDerivAt (fun t : ℝ ↦ t * t) (1 * y + y * 1) y :=
        (hasDerivAt_id y).mul (hasDerivAt_id y)
      simpa [sq] using hm.congr_deriv (by ring)
    have h1 := (hsq.const_mul A).add ((hasDerivAt_id y).const_mul B)
    have h2 := h1.add_const C
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp)
  have hψ'_deriv : ∀ y ∈ Set.Icc a b,
      HasDerivAt (fun t ↦ 2 * A * t + B) (2 * A) y := by
    intro y _
    simpa using ((hasDerivAt_id y).const_mul (2 * A)).add_const B
  have hψ''_bd : ∀ y ∈ Set.Icc a b, |2 * A| ≤ 2 * |A| := by
    intro _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact oscillatoryIntegral_min_bound hab hβ hM hM' hlam (by positivity)
    hg_deriv hψ_deriv hψ'_deriv hg'_cont continuousOn_const hg_bd hg'_bd hψ'_lb hψ''_bd

private lemma inv_sq_sub_integral_le {u v y₀ ρ : ℝ} (huv : u ≤ v) (hρ : 0 < ρ)
    (hdist : ∀ y ∈ Set.Icc u v, ρ ≤ |y - y₀|) :
    ∫ y in u..v, (1 : ℝ) / (y - y₀) ^ 2 ≤ 1 / ρ := by
  have hne : ∀ y ∈ Set.Icc u v, y - y₀ ≠ 0 := fun y hy ↦ by
    have h1 := lt_of_lt_of_le hρ (hdist y hy)
    exact abs_pos.mp h1
  have hderiv : ∀ y ∈ Set.uIcc u v,
      HasDerivAt (fun t ↦ -(1 : ℝ) / (t - y₀)) (1 / (y - y₀) ^ 2) y := by
    intro y hy
    rw [Set.uIcc_of_le huv] at hy
    have hsub : HasDerivAt (fun t ↦ t - y₀) 1 y := (hasDerivAt_id y).sub_const y₀
    have hinv := hsub.inv (hne y hy)
    exact ((hinv.neg).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp; rw [sub_eq_neg_add, neg_div, one_div])
  have hcont : ContinuousOn (fun y ↦ (1 : ℝ) / (y - y₀) ^ 2) (Set.Icc u v) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun y hy ↦ pow_ne_zero 2 (hne y hy))
  have hint : IntervalIntegrable (fun y ↦ (1 : ℝ) / (y - y₀) ^ 2) volume u v :=
    hcont.intervalIntegrable_of_Icc huv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hno_cross : v ≤ y₀ - ρ ∨ y₀ + ρ ≤ u := by
    by_cases hu : u ≤ y₀
    · left
      by_contra hgt
      push Not at hgt
      by_cases hv : y₀ ≤ v
      · have hy₀ : y₀ ∈ Set.Icc u v := ⟨hu, hv⟩
        have hbad := hdist y₀ hy₀
        rw [sub_self, abs_zero] at hbad
        linarith
      · have hv_icc : v ∈ Set.Icc u v := ⟨huv, le_rfl⟩
        have hbad := hdist v hv_icc
        rw [abs_of_neg (by linarith)] at hbad
        linarith
    · right
      have hu_icc : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
      have hbad := hdist u hu_icc
      rw [abs_of_pos (by linarith)] at hbad
      linarith
  rcases hno_cross with hv_le | hu_ge
  · have hv0 : 0 < y₀ - v := by linarith
    have hu0 : 0 < y₀ - u := by linarith
    have h1 : -(1 : ℝ) / (v - y₀) = 1 / (y₀ - v) := by
      field_simp [hv0.ne', (by linarith : v - y₀ ≠ 0)]
      ring
    have h2 : -(1 : ℝ) / (u - y₀) = 1 / (y₀ - u) := by
      field_simp [hu0.ne', (by linarith : u - y₀ ≠ 0)]
      ring
    rw [h1, h2]
    have hle1 : 1 / (y₀ - v) ≤ 1 / ρ := one_div_le_one_div_of_le hρ (by linarith)
    have hpos2 : 0 ≤ 1 / (y₀ - u) := by positivity
    linarith
  · have hu0 : 0 < u - y₀ := by linarith
    have hv0 : 0 < v - y₀ := by linarith
    have h1 : -(1 : ℝ) / (v - y₀) - -(1 : ℝ) / (u - y₀) =
        1 / (u - y₀) - 1 / (v - y₀) := by ring
    rw [h1]
    have hle1 : 1 / (u - y₀) ≤ 1 / ρ := one_div_le_one_div_of_le hρ (by linarith)
    have hpos2 : 0 ≤ 1 / (v - y₀) := by positivity
    linarith

private lemma oscillatoryIntegral_quad_tail_bound
    {u v β A B C M M' ρ : ℝ} (huv : u ≤ v) (hβ : β ≠ 0) (hA : A ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hρ : 0 < ρ)
    {g g' : ℝ → ℂ}
    (hg_deriv : ∀ y ∈ Set.Icc u v, HasDerivAt g (g' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc u v))
    (hg_bd : ∀ y ∈ Set.Icc u v, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc u v, ‖g' y‖ ≤ M')
    (hdist : ∀ y ∈ Set.Icc u v, ρ ≤ |y - (-B / (2 * A))|) :
    let lam := |2 * A| * ρ
    ‖∫ y in u..v, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        ((A * y ^ 2 + B * y + C : ℝ) : ℂ))‖ ≤
      (3 * M + (v - u) * M') / (2 * Real.pi * |β| * lam) := by
  intro lam
  let y₀ : ℝ := -B / (2 * A)
  let c : ℂ := 2 * Real.pi * Complex.I * (β : ℂ)
  let ψ : ℝ → ℝ := fun t ↦ A * t ^ 2 + B * t + C
  let ψ' : ℝ → ℝ := fun t ↦ 2 * A * t + B
  let e : ℝ → ℂ := fun y ↦ Complex.exp (c * (ψ y : ℂ))
  let h : ℝ → ℂ := fun y ↦ g y / (ψ' y : ℂ)
  let h' : ℝ → ℂ := fun y ↦
    (g' y * (ψ' y : ℂ) - g y * ((2 * A : ℝ) : ℂ)) / ((ψ' y : ℂ) ^ 2)
  let F : ℝ → ℂ := fun y ↦ (h y / c) * e y
  have h2A : (2 * A : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hA
  have hlam : 0 < lam := mul_pos (abs_pos.mpr h2A) hρ
  have hψ'_eq : ∀ y, ψ' y = 2 * A * (y - y₀) := fun y ↦ by
    dsimp only [ψ', y₀]
    field_simp [hA]
    ring
  have hψ'_lb : ∀ y ∈ Set.Icc u v, lam ≤ |ψ' y| := fun y hy ↦ by
    rw [hψ'_eq y, abs_mul]
    exact mul_le_mul_of_nonneg_left (hdist y hy) (abs_nonneg _)
  have hψ'_ne : ∀ y ∈ Set.Icc u v, (ψ' y : ℂ) ≠ 0 := fun y hy ↦
    Complex.ofReal_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le hlam (hψ'_lb y hy)))
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero,
      Complex.ofReal_ne_zero.mpr hβ]
  have hc_norm : ‖c‖ = 2 * Real.pi * |β| := by
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hg_cont : ContinuousOn g (Set.Icc u v) := fun y hy ↦
    (hg_deriv y hy).continuousAt.continuousWithinAt
  have hψ_deriv : ∀ y ∈ Set.Icc u v, HasDerivAt ψ (ψ' y) y := fun y _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      have hm : HasDerivAt (fun t : ℝ ↦ t * t) (1 * y + y * 1) y :=
        (hasDerivAt_id y).mul (hasDerivAt_id y)
      simpa [sq] using hm.congr_deriv (by ring)
    have h1 := (hsq.const_mul A).add ((hasDerivAt_id y).const_mul B)
    exact ((h1.add_const C).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [ψ])
  have hψ'_deriv : ∀ y ∈ Set.Icc u v, HasDerivAt ψ' (2 * A) y := fun y _ ↦ by
    simpa [ψ'] using ((hasDerivAt_id y).const_mul (2 * A)).add_const B
  have hh_deriv : ∀ y ∈ Set.Icc u v, HasDerivAt h (h' y) y := fun y hy ↦
    (hg_deriv y hy).div ((hψ'_deriv y hy).ofReal_comp) (hψ'_ne y hy)
  have he_deriv : ∀ y ∈ Set.Icc u v, HasDerivAt e (c * (ψ' y : ℂ) * e y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t ↦ c * (ψ t : ℂ)) (c * (ψ' y : ℂ)) y := by
      simpa using ((hψ_deriv y hy).ofReal_comp).const_mul c
    simpa [e, mul_comm] using h1.cexp
  have hF_deriv : ∀ y ∈ Set.Icc u v, HasDerivAt F (g y * e y + (h' y / c) * e y) y :=
    fun y hy ↦ by
      have hprod := ((hh_deriv y hy).div_const c).mul (he_deriv y hy)
      have hid : (h' y / c) * e y + (h y / c) * (c * (ψ' y : ℂ) * e y) =
          g y * e y + (h' y / c) * e y := by
        have hψ0 := hψ'_ne y hy
        dsimp only [h]
        field_simp [hc_ne, hψ0]
        ring
      exact hprod.congr_deriv hid
  have hψ_cont : ContinuousOn ψ (Set.Icc u v) := fun y hy ↦
    (hψ_deriv y hy).continuousAt.continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Set.Icc u v) := fun y hy ↦
    (hψ'_deriv y hy).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun y ↦ g y * e y) volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc huv (hg_cont.mul (ContinuousOn.cexp
      (continuous_const.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont))))
  have hh'_cont : ContinuousOn h' (Set.Icc u v) := by
    dsimp only [h']
    refine ((hg'_cont.mul (Complex.continuous_ofReal.comp_continuousOn hψ'_cont)).sub
      (hg_cont.mul continuousOn_const)).div ?_ (fun y hy ↦ pow_ne_zero 2 (hψ'_ne y hy))
    exact (Complex.continuous_ofReal.comp_continuousOn hψ'_cont).pow 2
  have hint2 : IntervalIntegrable (fun y ↦ (h' y / c) * e y) volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc huv ((hh'_cont.div_const c).mul (ContinuousOn.cexp
      (continuous_const.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont))))
  have hftc : ∫ y in u..v, (g y * e y + (h' y / c) * e y) = F v - F u := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_) (hint1.add hint2)
    rw [Set.uIcc_of_le huv] at hy
    exact hF_deriv y hy
  have hint_eq : ∫ y in u..v, g y * e y = F v - F u - ∫ y in u..v, (h' y / c) * e y := by
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    exact eq_sub_of_add_eq hftc
  have he_norm : ∀ y, ‖e y‖ = 1 := fun y ↦ by
    dsimp only [e, c]
    have hre : (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hF_bd : ∀ y ∈ Set.Icc u v, ‖F y‖ ≤ M / (2 * Real.pi * |β| * lam) := fun y hy ↦ by
    dsimp only [F, h]
    rw [norm_mul, he_norm y, mul_one, norm_div, norm_div, Complex.norm_real, hc_norm]
    have h1 : ‖g y‖ / |ψ' y| ≤ M / lam := by
      gcongr
      · exact hg_bd y hy
      · exact hψ'_lb y hy
    calc (‖g y‖ / |ψ' y|) / (2 * Real.pi * |β|)
        ≤ (M / lam) / (2 * Real.pi * |β|) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = M / (2 * Real.pi * |β| * lam) := by ring
  let maj : ℝ → ℝ := fun y ↦
    (M' / lam + M / |2 * A| * (1 / (y - y₀) ^ 2)) / (2 * Real.pi * |β|)
  have hmaj_int : IntervalIntegrable maj volume u v := by
    have hcont : ContinuousOn maj (Set.Icc u v) := by
      refine (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.div
        ((continuousOn_id.sub continuousOn_const).pow 2) fun y hy ↦ ?_))).div_const _
      exact pow_ne_zero 2 (abs_pos.mp (lt_of_lt_of_le hρ (hdist y hy)))
    exact hcont.intervalIntegrable_of_Icc huv
  have hint2_le : ‖∫ y in u..v, (h' y / c) * e y‖ ≤ ∫ y in u..v, maj y := by
    refine intervalIntegral.norm_integral_le_of_norm_le huv
      (Filter.Eventually.of_forall fun y hy ↦ ?_) hmaj_int
    have hy_icc : y ∈ Set.Icc u v := ⟨hy.1.le, hy.2⟩
    rw [norm_mul, he_norm y, mul_one, norm_div, hc_norm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp only [h']
    have hψ_pos : 0 < |ψ' y| := lt_of_lt_of_le hlam (hψ'_lb y hy_icc)
    rw [norm_div, norm_pow, Complex.norm_real]
    have hnum : ‖g' y * (ψ' y : ℂ) - g y * ((2 * A : ℝ) : ℂ)‖ ≤
        M' * |ψ' y| + M * |2 * A| := by
      calc ‖g' y * (ψ' y : ℂ) - g y * ((2 * A : ℝ) : ℂ)‖
          ≤ ‖g' y * (ψ' y : ℂ)‖ + ‖g y * ((2 * A : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖g' y‖ * |ψ' y| + ‖g y‖ * |2 * A| := by simp [Complex.norm_real]
        _ ≤ M' * |ψ' y| + M * |2 * A| := by
            gcongr
            · exact hg'_bd y hy_icc
            · exact hg_bd y hy_icc
    calc ‖g' y * (ψ' y : ℂ) - g y * ((2 * A : ℝ) : ℂ)‖ / |ψ' y| ^ 2
        ≤ (M' * |ψ' y| + M * |2 * A|) / |ψ' y| ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = M' / |ψ' y| + M * |2 * A| / |ψ' y| ^ 2 := by field_simp [hψ_pos.ne']
      _ = M' / |ψ' y| + M / |2 * A| * (1 / (y - y₀) ^ 2) := by
          have hy0_ne : y - y₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hρ (hdist y hy_icc))
          rw [hψ'_eq y, abs_mul, mul_pow]
          field_simp [abs_pos.mpr h2A, hy0_ne]
          rw [← sq_abs (y - y₀)]
          ring
      _ ≤ M' / lam + M / |2 * A| * (1 / (y - y₀) ^ 2) := by
          gcongr
          exact hψ'_lb y hy_icc
  have hinv_int : IntervalIntegrable (fun y ↦ (1 : ℝ) / (y - y₀) ^ 2) volume u v := by
    have hcont : ContinuousOn (fun y ↦ (1 : ℝ) / (y - y₀) ^ 2) (Set.Icc u v) :=
      continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
        (fun y hy ↦ pow_ne_zero 2 (abs_pos.mp (lt_of_lt_of_le hρ (hdist y hy))))
    exact hcont.intervalIntegrable_of_Icc huv
  have hmaj_eval : ∫ y in u..v, maj y ≤
      ((v - u) * M' + M) / (2 * Real.pi * |β| * lam) := by
    have h1 : ∫ y in u..v, maj y =
        ((v - u) * (M' / lam) + M / |2 * A| * ∫ y in u..v, (1 : ℝ) / (y - y₀) ^ 2) /
          (2 * Real.pi * |β|) := by
      dsimp only [maj]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        intervalIntegrable_const (hinv_int.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
    rw [h1]
    have h2 : ∫ y in u..v, (1 : ℝ) / (y - y₀) ^ 2 ≤ 1 / ρ :=
      inv_sq_sub_integral_le huv hρ hdist
    have h3 : (v - u) * (M' / lam) + M / |2 * A| * ∫ y in u..v, (1 : ℝ) / (y - y₀) ^ 2 ≤
        ((v - u) * M' + M) / lam := by
      calc (v - u) * (M' / lam) + M / |2 * A| * ∫ y in u..v, (1 : ℝ) / (y - y₀) ^ 2
          ≤ (v - u) * (M' / lam) + M / |2 * A| * (1 / ρ) := by gcongr
        _ = ((v - u) * M' + M) / lam := by
            dsimp only [lam]
            field_simp [abs_pos.mpr h2A, hρ.ne']
    calc ((v - u) * (M' / lam) + M / |2 * A| * ∫ y in u..v, (1 : ℝ) / (y - y₀) ^ 2) /
            (2 * Real.pi * |β|)
        ≤ (((v - u) * M' + M) / lam) / (2 * Real.pi * |β|) :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = ((v - u) * M' + M) / (2 * Real.pi * |β| * lam) := by ring
  have hu_icc : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
  have hv_icc : v ∈ Set.Icc u v := ⟨huv, le_rfl⟩
  rw [hint_eq]
  calc ‖F v - F u - ∫ y in u..v, (h' y / c) * e y‖
      ≤ ‖F v - F u‖ + ‖∫ y in u..v, (h' y / c) * e y‖ := norm_sub_le _ _
    _ ≤ (‖F v‖ + ‖F u‖) + ∫ y in u..v, maj y := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ (M / (2 * Real.pi * |β| * lam) + M / (2 * Real.pi * |β| * lam)) +
          ((v - u) * M' + M) / (2 * Real.pi * |β| * lam) := by
        gcongr
        · exact hF_bd v hv_icc
        · exact hF_bd u hu_icc
    _ = (3 * M + (v - u) * M') / (2 * Real.pi * |β| * lam) := by ring

/-- **Second-derivative Van der Corput bound** for a quadratic phase $\psi(y) = A y^2 + B y + C$
($A \ne 0$) on $[a, b]$, valid even when $2 A y + B = 0$ has a stationary point inside $[a, b]$:
$$\|\int_a^b g(y) e(\beta (A y^2 + B y + C)) \, dy\| \le
  \frac{2 M + (6 M + 2 (b - a) M') / (2 \pi)}{\sqrt{|2 A| |\beta|}}.$$ -/
theorem oscillatoryIntegral_quadratic_vdc2_bound
    {a b β A B C M M' : ℝ} (hab : a ≤ b) (hβ : β ≠ 0) (hA : A ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M')
    {g g' : ℝ → ℂ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M') :
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        ((A * y ^ 2 + B * y + C : ℝ) : ℂ))‖ ≤
      (2 * M + (6 * M + 2 * (b - a) * M') / (2 * Real.pi)) /
        Real.sqrt (|2 * A| * |β|) := by
  have h2A_pos : 0 < |2 * A| := abs_pos.mpr (mul_ne_zero two_ne_zero hA)
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hsq_pos : 0 < Real.sqrt (|2 * A| * |β|) := Real.sqrt_pos.mpr (mul_pos h2A_pos hβ_pos)
  let ρ : ℝ := 1 / Real.sqrt (|2 * A| * |β|)
  have hρ : 0 < ρ := one_div_pos.mpr hsq_pos
  let y₀ : ℝ := -B / (2 * A)
  let c₁ : ℝ := min b (max a (y₀ - ρ))
  let c₂ : ℝ := min b (max a (y₀ + ρ))
  have ha_c1 : a ≤ c₁ := le_min hab (le_max_left _ _)
  have hc1_c2 : c₁ ≤ c₂ := min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have hc2_b : c₂ ≤ b := min_le_left _ _
  let f : ℝ → ℂ := fun y ↦ g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
      ((A * y ^ 2 + B * y + C : ℝ) : ℂ))
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun y hy ↦
    (hg_deriv y hy).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    refine hg_cont.mul (ContinuousOn.cexp ?_)
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    fun_prop
  have hint_sub : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v :=
    fun u v hau huv hvb ↦
      (hf_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  have hsplit : ∫ y in a..b, f y =
      (∫ y in a..c₁, f y) + (∫ y in c₁..c₂, f y) + (∫ y in c₂..b, f y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub a c₁ le_rfl ha_c1 (hc1_c2.trans hc2_b))
      (hint_sub c₁ b ha_c1 (hc1_c2.trans hc2_b) le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub c₁ c₂ ha_c1 hc1_c2 hc2_b)
      (hint_sub c₂ b (ha_c1.trans hc1_c2) hc2_b le_rfl)
    rw [← h2] at h1
    rw [← h1, add_assoc]
  have hlam_eq : 2 * Real.pi * |β| * (|2 * A| * ρ) =
      2 * Real.pi * Real.sqrt (|2 * A| * |β|) := by
    dsimp only [ρ]
    have hmul : |β| * (|2 * A| * (1 / Real.sqrt (|2 * A| * |β|))) =
        Real.sqrt (|2 * A| * |β|) := by
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt (by positivity), mul_comm]
    calc 2 * Real.pi * |β| * (|2 * A| * (1 / Real.sqrt (|2 * A| * |β|)))
        = 2 * Real.pi * (|β| * (|2 * A| * (1 / Real.sqrt (|2 * A| * |β|)))) := by ring
      _ = 2 * Real.pi * Real.sqrt (|2 * A| * |β|) := by rw [hmul]
  have htail1 : ‖∫ y in a..c₁, f y‖ ≤
      (3 * M + (b - a) * M') / (2 * Real.pi * Real.sqrt (|2 * A| * |β|)) := by
    by_cases hc1_a : c₁ = a
    · rw [hc1_a, intervalIntegral.integral_same, norm_zero]
      positivity
    · have ha_lt_c1 : a < c₁ := lt_of_le_of_ne ha_c1 (Ne.symm hc1_a)
      have hc1_le_yr : c₁ ≤ y₀ - ρ := by
        have hmax : c₁ ≤ max a (y₀ - ρ) := min_le_right _ _
        rcases le_or_gt a (y₀ - ρ) with h | h
        · rwa [max_eq_right h] at hmax
        · rw [max_eq_left h.le] at hmax
          linarith
      have hc1_b : c₁ ≤ b := hc1_c2.trans hc2_b
      have hsub := Set.Icc_subset_Icc (le_rfl : a ≤ a) hc1_b
      have hdist1 : ∀ y ∈ Set.Icc a c₁, ρ ≤ |y - (-B / (2 * A))| := fun y hy ↦ by
        have hy_le : y ≤ y₀ - ρ := hy.2.trans hc1_le_yr
        have hneg : y - y₀ < 0 := by linarith
        change ρ ≤ |y - y₀|
        rw [abs_of_neg hneg]
        linarith
      have hbd := oscillatoryIntegral_quad_tail_bound (C := C) ha_c1 hβ hA hM hM' hρ
        (fun y hy ↦ hg_deriv y (hsub hy)) (hg'_cont.mono hsub)
        (fun y hy ↦ hg_bd y (hsub hy)) (fun y hy ↦ hg'_bd y (hsub hy)) hdist1
      dsimp only at hbd
      rw [hlam_eq] at hbd
      refine hbd.trans ?_
      gcongr
  have hmid : ‖∫ y in c₁..c₂, f y‖ ≤ 2 * M / Real.sqrt (|2 * A| * |β|) := by
    have hsub := Set.Icc_subset_Icc ha_c1 hc2_b
    have htriv := oscillatoryIntegral_trivial_bound (β := β) hc1_c2 hM
      (hg_cont.mono hsub)
      ((by fun_prop : Continuous (fun y : ℝ ↦ A * y ^ 2 + B * y + C)).continuousOn)
      (fun y hy ↦ hg_bd y (hsub hy))
    have hc21 : c₂ - c₁ ≤ 2 * ρ := by
      have hmax_le : max a (y₀ + ρ) ≤ max a (y₀ - ρ) + 2 * ρ :=
        max_le (by linarith [le_max_left a (y₀ - ρ)]) (by linarith [le_max_right a (y₀ - ρ)])
      by_cases hb : b ≤ max a (y₀ - ρ)
      · have hc1_eq : c₁ = b := min_eq_left hb
        have hc2_eq : c₂ = b := le_antisymm hc2_b (hc1_eq ▸ hc1_c2)
        linarith
      · push Not at hb
        have hc1_eq : c₁ = max a (y₀ - ρ) := min_eq_right hb.le
        have hc2_le : c₂ ≤ max a (y₀ + ρ) := min_le_right _ _
        linarith
    calc ‖∫ y in c₁..c₂, f y‖
        ≤ (c₂ - c₁) * M := htriv
      _ ≤ (2 * ρ) * M := mul_le_mul_of_nonneg_right hc21 hM
      _ = 2 * M / Real.sqrt (|2 * A| * |β|) := by dsimp only [ρ]; ring
  have htail2 : ‖∫ y in c₂..b, f y‖ ≤
      (3 * M + (b - a) * M') / (2 * Real.pi * Real.sqrt (|2 * A| * |β|)) := by
    by_cases hc2_eq_b : c₂ = b
    · rw [hc2_eq_b, intervalIntegral.integral_same, norm_zero]
      positivity
    · have hc2_lt_b : c₂ < b := lt_of_le_of_ne hc2_b hc2_eq_b
      have hc2_ge_yr : y₀ + ρ ≤ c₂ := by
        have hmax : c₂ = max a (y₀ + ρ) := by
          dsimp only [c₂] at hc2_lt_b ⊢
          exact min_eq_right (min_lt_iff.mp hc2_lt_b |> fun h ↦ by
            rcases h with h | h <;> linarith [min_le_right b (max a (y₀ + ρ))])
        rw [hmax]
        exact le_max_right _ _
      have hsub := Set.Icc_subset_Icc (ha_c1.trans hc1_c2) (le_rfl : b ≤ b)
      have hdist2 : ∀ y ∈ Set.Icc c₂ b, ρ ≤ |y - (-B / (2 * A))| := fun y hy ↦ by
        have hy_ge : y₀ + ρ ≤ y := hc2_ge_yr.trans hy.1
        have hpos : 0 < y - y₀ := by linarith
        change ρ ≤ |y - y₀|
        rw [abs_of_pos hpos]
        linarith
      have hbd := oscillatoryIntegral_quad_tail_bound (C := C) hc2_b hβ hA hM hM' hρ
        (fun y hy ↦ hg_deriv y (hsub hy)) (hg'_cont.mono hsub)
        (fun y hy ↦ hg_bd y (hsub hy)) (fun y hy ↦ hg'_bd y (hsub hy)) hdist2
      dsimp only at hbd
      rw [hlam_eq] at hbd
      refine hbd.trans ?_
      gcongr
      exact ha_c1.trans hc1_c2
  rw [hsplit]
  calc ‖(∫ y in a..c₁, f y) + (∫ y in c₁..c₂, f y) + (∫ y in c₂..b, f y)‖
      ≤ ‖(∫ y in a..c₁, f y) + (∫ y in c₁..c₂, f y)‖ + ‖∫ y in c₂..b, f y‖ := norm_add_le _ _
    _ ≤ (‖∫ y in a..c₁, f y‖ + ‖∫ y in c₁..c₂, f y‖) + ‖∫ y in c₂..b, f y‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((3 * M + (b - a) * M') / (2 * Real.pi * Real.sqrt (|2 * A| * |β|)) +
          2 * M / Real.sqrt (|2 * A| * |β|)) +
          (3 * M + (b - a) * M') / (2 * Real.pi * Real.sqrt (|2 * A| * |β|)) := by
        gcongr
    _ = (2 * M + (6 * M + 2 * (b - a) * M') / (2 * Real.pi)) /
          Real.sqrt (|2 * A| * |β|) := by
        ring

/-- Packaging of `oscillatoryIntegral_quadratic_min_bound` into the exact two-part `cJ`
hypothesis required by Proposition 7.2 (`thm_7_1_IQ0_from_prop_7_2`):
`‖cJ β‖ ≤ C_J * (N / K₀) / T` for all `β`, and `‖cJ β‖ ≤ C_J / (|β| * T)` for `β ≠ 0`. -/
theorem cJ_quadratic_prop_7_2_bound
    {a b A B C M M' lam N K₀ T : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T)
    {g g' : ℝ → ℂ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc a b, lam ≤ |2 * A * y + B|) :
    let K := (2 * M / lam + (b - a) * (M' / lam + M * (2 * |A|) / lam ^ 2)) / (2 * Real.pi)
    let C_J := max ((b - a) * M * (K₀ / N)) K
    let cJ : ℝ → ℂ := fun β ↦ (1 / (T : ℂ)) *
      ∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        ((A * y ^ 2 + B * y + C : ℝ) : ℂ))
    (∀ β : ℝ, ‖cJ β‖ ≤ C_J * (N / K₀) / T) ∧
    (∀ β : ℝ, β ≠ 0 → ‖cJ β‖ ≤ C_J / (|β| * T)) := by
  intro K C_J cJ
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun y hy ↦
    (hg_deriv y hy).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn (fun y ↦ A * y ^ 2 + B * y + C) (Set.Icc a b) :=
    (by fun_prop : Continuous (fun y : ℝ ↦ A * y ^ 2 + B * y + C)).continuousOn
  have hC_J_left : (b - a) * M * (K₀ / N) ≤ C_J := le_max_left _ _
  have hC_J_right : K ≤ C_J := le_max_right _ _
  have hnorm_T : ‖(1 / (T : ℂ))‖ = 1 / T := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, one_div]
  constructor
  · intro β
    dsimp only [cJ]
    rw [norm_mul, hnorm_T]
    have htriv := oscillatoryIntegral_trivial_bound (β := β) hab hM hg_cont hψ_cont hg_bd
    have h1 : (1 / T) * ((b - a) * M) ≤ C_J * (N / K₀) / T := by
      have hmul : (b - a) * M ≤ C_J * (N / K₀) := by
        calc (b - a) * M
            = ((b - a) * M * (K₀ / N)) * (N / K₀) := by field_simp [hN.ne', hK₀.ne']
          _ ≤ C_J * (N / K₀) := mul_le_mul_of_nonneg_right hC_J_left (div_pos hN hK₀).le
      calc (1 / T) * ((b - a) * M)
          ≤ (1 / T) * (C_J * (N / K₀)) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = C_J * (N / K₀) / T := by ring
    exact (mul_le_mul_of_nonneg_left htriv (by positivity)).trans h1
  · intro β hβ
    dsimp only [cJ]
    rw [norm_mul, hnorm_T]
    have hmin := oscillatoryIntegral_quadratic_min_bound (C := C) hab hβ hM hM' hlam
      hg_deriv hg'_cont hg_bd hg'_bd hψ'_lb
    have hibp : ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        ((A * y ^ 2 + B * y + C : ℝ) : ℂ))‖ ≤ K / |β| := hmin.trans (min_le_right _ _)
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ
    calc (1 / T) * ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
          ((A * y ^ 2 + B * y + C : ℝ) : ℂ))‖
        ≤ (1 / T) * (K / |β|) := mul_le_mul_of_nonneg_left hibp (by positivity)
      _ ≤ (1 / T) * (C_J / |β|) := by gcongr
      _ = C_J / (|β| * T) := by ring

/-- **Abel summation (summation by parts)** on `Finset.Ico a b` ($a < b$ in $\mathbb{Z}$):
with partial sums $S(k) = \sum_{x \in [a, k)} e(x)$,
$$\sum_{x \in [a, b)} w(x) e(x) = w(b - 1) S(b)
  - \sum_{k \in [a, b - 1)} (w(k + 1) - w(k)) S(k + 1).$$ -/
theorem abel_summation_Ico {a b : ℤ} (hab : a < b) (w e : ℤ → ℂ) :
    let S : ℤ → ℂ := fun k ↦ ∑ x ∈ Finset.Ico a k, e x
    ∑ x ∈ Finset.Ico a b, w x * e x =
      w (b - 1) * S b - ∑ k ∈ Finset.Ico a (b - 1), (w (k + 1) - w k) * S (k + 1) := by
  intro S
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + (n + 1 : ℕ) := by
    refine ⟨(b - a - 1).toNat, ?_⟩
    omega
  subst hn
  induction n with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, add_sub_cancel_right]
    have h1 : Finset.Ico a (a + 1) = {a} := by
      ext x; simp [Finset.mem_Ico]; omega
    simp [S, h1]
  | succ n ih =>
    have hab' : a < a + ((n + 1 : ℕ) : ℤ) := by omega
    have hih := ih hab'
    have hsplit1 : Finset.Ico a (a + ((n + 1 + 1 : ℕ) : ℤ)) =
        insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Ico a (a + ((n + 1 : ℕ) : ℤ))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot1 : (a + ((n + 1 : ℕ) : ℤ)) ∉ Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) := by
      simp [Finset.mem_Ico]
    have hsplit2 : Finset.Ico a (a + ((n + 1 + 1 : ℕ) : ℤ) - 1) =
        insert (a + ((n + 1 : ℕ) : ℤ) - 1)
          (Finset.Ico a (a + ((n + 1 : ℕ) : ℤ) - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot2 : (a + ((n + 1 : ℕ) : ℤ) - 1) ∉
        Finset.Ico a (a + ((n + 1 : ℕ) : ℤ) - 1) := by
      simp [Finset.mem_Ico]
    have hS_step : S (a + ((n + 1 + 1 : ℕ) : ℤ)) =
        S (a + ((n + 1 : ℕ) : ℤ)) + e (a + ((n + 1 : ℕ) : ℤ)) := by
      dsimp only [S]
      rw [hsplit1, Finset.sum_insert hnot1, add_comm]
    have heq_sub : a + ((n + 1 + 1 : ℕ) : ℤ) - 1 = a + ((n + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have heq_sub2 : a + ((n + 1 : ℕ) : ℤ) - 1 + 1 = a + ((n + 1 : ℕ) : ℤ) := by ring
    rw [hsplit1, Finset.sum_insert hnot1, hih, hsplit2, Finset.sum_insert hnot2,
      hS_step, heq_sub, heq_sub2]
    ring

/-- Norm bound from `abel_summation_Ico`:
`‖∑ x ∈ Finset.Ico a b, w x * e x‖ ≤
  (‖w (b - 1)‖ + ∑ k ∈ Finset.Ico a (b - 1), ‖w (k + 1) - w k‖) * M_S`. -/
theorem abel_summation_Ico_norm_le {a b : ℤ} (hab : a < b) (w e : ℤ → ℂ) {M_S : ℝ}
    (hM_S : ∀ k ∈ Finset.Icc (a + 1) b, ‖∑ x ∈ Finset.Ico a k, e x‖ ≤ M_S) :
    ‖∑ x ∈ Finset.Ico a b, w x * e x‖ ≤
      (‖w (b - 1)‖ + ∑ k ∈ Finset.Ico a (b - 1), ‖w (k + 1) - w k‖) * M_S := by
  rw [abel_summation_Ico hab w e]
  have hb_mem : b ∈ Finset.Icc (a + 1) b := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hS_b : ‖∑ x ∈ Finset.Ico a b, e x‖ ≤ M_S := hM_S b hb_mem
  have hM_nn : 0 ≤ M_S := (norm_nonneg _).trans hS_b
  have h1 : ‖w (b - 1) * ∑ x ∈ Finset.Ico a b, e x‖ ≤ ‖w (b - 1)‖ * M_S := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hS_b (norm_nonneg _)
  have h2 : ‖∑ k ∈ Finset.Ico a (b - 1),
      (w (k + 1) - w k) * ∑ x ∈ Finset.Ico a (k + 1), e x‖ ≤
      (∑ k ∈ Finset.Ico a (b - 1), ‖w (k + 1) - w k‖) * M_S := by
    calc ‖∑ k ∈ Finset.Ico a (b - 1),
            (w (k + 1) - w k) * ∑ x ∈ Finset.Ico a (k + 1), e x‖
        ≤ ∑ k ∈ Finset.Ico a (b - 1),
            ‖(w (k + 1) - w k) * ∑ x ∈ Finset.Ico a (k + 1), e x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico a (b - 1), ‖w (k + 1) - w k‖ * M_S := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul]
          have hk_mem := Finset.mem_Ico.mp hk
          have hk1_mem : k + 1 ∈ Finset.Icc (a + 1) b :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact mul_le_mul_of_nonneg_left (hM_S (k + 1) hk1_mem) (norm_nonneg _)
      _ = (∑ k ∈ Finset.Ico a (b - 1), ‖w (k + 1) - w k‖) * M_S := by
          rw [Finset.sum_mul]
  calc ‖w (b - 1) * ∑ x ∈ Finset.Ico a b, e x -
        ∑ k ∈ Finset.Ico a (b - 1), (w (k + 1) - w k) * ∑ x ∈ Finset.Ico a (k + 1), e x‖
      ≤ ‖w (b - 1) * ∑ x ∈ Finset.Ico a b, e x‖ +
          ‖∑ k ∈ Finset.Ico a (b - 1),
            (w (k + 1) - w k) * ∑ x ∈ Finset.Ico a (k + 1), e x‖ := norm_sub_le _ _
    _ ≤ ‖w (b - 1)‖ * M_S + (∑ k ∈ Finset.Ico a (b - 1), ‖w (k + 1) - w k‖) * M_S :=
        add_le_add h1 h2
    _ = (‖w (b - 1)‖ + ∑ k ∈ Finset.Ico a (b - 1), ‖w (k + 1) - w k‖) * M_S := by ring

/-- **2D Abel summation (Hardy–Krause variation bound)** on a product box
`Finset.Ico a₁ b₁ ×ˢ Finset.Ico a₂ b₂` ($a_1 < b_1$, $a_2 < b_2$):
if every partial box sum $\sum_{x \in [a_1, k_1)} \sum_{y \in [a_2, k_2)} e(x, y)$ has norm
at most $M_S$, then $\left\|\sum_{(x, y)} w(x, y) e(x, y)\right\| \le V(w) \cdot M_S$. -/
theorem abel_summation_box_norm_le {a₁ b₁ a₂ b₂ : ℤ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (w e : ℤ × ℤ → ℂ) {M_S : ℝ}
    (hM_S : ∀ k₁ ∈ Finset.Icc (a₁ + 1) b₁, ∀ k₂ ∈ Finset.Icc (a₂ + 1) b₂,
      ‖∑ x ∈ Finset.Ico a₁ k₁, ∑ y ∈ Finset.Ico a₂ k₂, e (x, y)‖ ≤ M_S) :
    ‖∑ xy ∈ Finset.Ico a₁ b₁ ×ˢ Finset.Ico a₂ b₂, w xy * e xy‖ ≤
      ((‖w (b₁ - 1, b₂ - 1)‖ +
          ∑ k₁ ∈ Finset.Ico a₁ (b₁ - 1), ‖w (k₁ + 1, b₂ - 1) - w (k₁, b₂ - 1)‖) +
        ∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
          (‖w (b₁ - 1, k₂ + 1) - w (b₁ - 1, k₂)‖ +
            ∑ k₁ ∈ Finset.Ico a₁ (b₁ - 1),
              ‖(w (k₁ + 1, k₂ + 1) - w (k₁ + 1, k₂)) -
                (w (k₁, k₂ + 1) - w (k₁, k₂))‖)) * M_S := by
  let T : ℤ → ℤ → ℂ := fun x k₂ ↦ ∑ y ∈ Finset.Ico a₂ k₂, e (x, y)
  have hinner : ∀ x ∈ Finset.Ico a₁ b₁,
      ∑ y ∈ Finset.Ico a₂ b₂, w (x, y) * e (x, y) =
        w (x, b₂ - 1) * T x b₂ -
          ∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
            (w (x, k₂ + 1) - w (x, k₂)) * T x (k₂ + 1) := by
    intro x _
    exact abel_summation_Ico ha₂ (fun y ↦ w (x, y)) (fun y ↦ e (x, y))
  have hrewrite :
      ∑ xy ∈ Finset.Ico a₁ b₁ ×ˢ Finset.Ico a₂ b₂, w xy * e xy =
        (∑ x ∈ Finset.Ico a₁ b₁, w (x, b₂ - 1) * T x b₂) -
          ∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
            ∑ x ∈ Finset.Ico a₁ b₁, (w (x, k₂ + 1) - w (x, k₂)) * T x (k₂ + 1) := by
    rw [Finset.sum_product, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib,
      Finset.sum_comm]
  have hb₂_mem : b₂ ∈ Finset.Icc (a₂ + 1) b₂ := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h1 :
      ‖∑ x ∈ Finset.Ico a₁ b₁, w (x, b₂ - 1) * T x b₂‖ ≤
        (‖w (b₁ - 1, b₂ - 1)‖ +
          ∑ k₁ ∈ Finset.Ico a₁ (b₁ - 1),
            ‖w (k₁ + 1, b₂ - 1) - w (k₁, b₂ - 1)‖) * M_S :=
    abel_summation_Ico_norm_le ha₁ (fun x ↦ w (x, b₂ - 1)) (fun x ↦ T x b₂)
      (fun k₁ hk₁ ↦ hM_S k₁ hk₁ b₂ hb₂_mem)
  have h2 :
      ‖∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
          ∑ x ∈ Finset.Ico a₁ b₁, (w (x, k₂ + 1) - w (x, k₂)) * T x (k₂ + 1)‖ ≤
        (∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
          (‖w (b₁ - 1, k₂ + 1) - w (b₁ - 1, k₂)‖ +
            ∑ k₁ ∈ Finset.Ico a₁ (b₁ - 1),
              ‖(w (k₁ + 1, k₂ + 1) - w (k₁ + 1, k₂)) -
                (w (k₁, k₂ + 1) - w (k₁, k₂))‖)) * M_S := by
    calc ‖∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
            ∑ x ∈ Finset.Ico a₁ b₁, (w (x, k₂ + 1) - w (x, k₂)) * T x (k₂ + 1)‖
        ≤ ∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
            ‖∑ x ∈ Finset.Ico a₁ b₁,
              (w (x, k₂ + 1) - w (x, k₂)) * T x (k₂ + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
            (‖w (b₁ - 1, k₂ + 1) - w (b₁ - 1, k₂)‖ +
              ∑ k₁ ∈ Finset.Ico a₁ (b₁ - 1),
                ‖(w (k₁ + 1, k₂ + 1) - w (k₁ + 1, k₂)) -
                  (w (k₁, k₂ + 1) - w (k₁, k₂))‖) * M_S := by
          refine Finset.sum_le_sum fun k₂ hk₂ ↦ ?_
          have hk₂_mem := Finset.mem_Ico.mp hk₂
          have hk₂1_mem : k₂ + 1 ∈ Finset.Icc (a₂ + 1) b₂ :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact abel_summation_Ico_norm_le ha₁ (fun x ↦ w (x, k₂ + 1) - w (x, k₂))
            (fun x ↦ T x (k₂ + 1)) (fun k₁ hk₁ ↦ hM_S k₁ hk₁ (k₂ + 1) hk₂1_mem)
      _ = _ := by rw [Finset.sum_mul]
  rw [hrewrite]
  calc ‖(∑ x ∈ Finset.Ico a₁ b₁, w (x, b₂ - 1) * T x b₂) -
          ∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
            ∑ x ∈ Finset.Ico a₁ b₁, (w (x, k₂ + 1) - w (x, k₂)) * T x (k₂ + 1)‖
      ≤ ‖∑ x ∈ Finset.Ico a₁ b₁, w (x, b₂ - 1) * T x b₂‖ +
          ‖∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
            ∑ x ∈ Finset.Ico a₁ b₁, (w (x, k₂ + 1) - w (x, k₂)) * T x (k₂ + 1)‖ :=
          norm_sub_le _ _
    _ ≤ _ := by
        have hsum := add_le_add h1 h2
        linarith

/-- **Geometric / linear exponential sum bound** on `Finset.Ico a b`:
for any $a \le b$ in $\mathbb{Z}$ and $\theta \in \mathbb{R}$ with $e(\theta) \ne 1$,
$$\left\|\sum_{x \in [a, b)} e(\theta x)\right\|
  \le \frac{2}{\|e(\theta) - 1\|}.$$ -/
theorem linear_expSum_Ico_bound {a b : ℤ} (hab : a ≤ b) {θ : ℝ}
    (hθ : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) ≠ 1) :
    ‖∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖ ≤
      2 / ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + (n : ℤ) := ⟨(b - a).toNat, by omega⟩
  subst hn
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    have hre : (2 * Real.pi * Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hsum_eq :
      ∑ x ∈ Finset.Ico a (a + (n : ℤ)),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)) *
          ∑ k ∈ Finset.range n, z ^ k := by
    have hbij :
        ∑ x ∈ Finset.Ico a (a + (n : ℤ)),
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)) =
          ∑ k ∈ Finset.range n,
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((a + (k : ℤ) : ℤ) : ℂ)) := by
      refine Finset.sum_nbij (fun x ↦ (x - a).toNat) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_Ico] at hx
        rw [Finset.mem_range]
        omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
        dsimp only at hxy
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨a + (k : ℤ), Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only
        omega
      · intro x hx
        rw [Finset.mem_Ico] at hx
        congr 2
        have hx_eq : a + (((x - a).toNat : ℤ)) = x := by omega
        exact_mod_cast hx_eq.symm
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : z ^ k = Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((k : ℕ) : ℂ)) := by
      dsimp only [z]
      rw [← Complex.exp_natCast_mul]
      congr 1; ring
    rw [hpow, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hgeom : ∑ k ∈ Finset.range n, z ^ k = (z ^ n - 1) / (z - 1) := geom_sum_eq hθ n
  have hza_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ))‖ = 1 := by
    have hre : (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hnum_le : ‖z ^ n - 1‖ ≤ 2 := by
    calc ‖z ^ n - 1‖
        ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ n + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  rw [hsum_eq, hgeom, norm_mul, hza_norm, one_mul, norm_div]
  exact div_le_div_of_nonneg_right hnum_le (norm_nonneg _)

/-- **Textbook linear exponential sum bound** $\min(N, \frac{1}{2 \|\theta\|_{\mathbb{Z}}})$:
for $a \le b$ in $\mathbb{Z}$ and $\theta \notin \mathbb{Z}$,
$$\left\|\sum_{x \in [a, b)} e(\theta x)\right\| \le
  \min\left((b - a)_{\ge 0}, \frac{1}{2 |\theta - \mathrm{round}(\theta)|}\right).$$ -/
theorem linear_expSum_Ico_min_bound {a b : ℤ} (hab : a ≤ b) {θ : ℝ}
    (hθ_nonint : θ - (round θ : ℝ) ≠ 0) :
    ‖∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖ ≤
      min (((b - a).toNat : ℕ) : ℝ) (1 / (2 * |θ - (round θ : ℝ)|)) := by
  let t : ℝ := θ - (round θ : ℝ)
  have ht_ne : t ≠ 0 := hθ_nonint
  have ht_abs_pos : 0 < |t| := abs_pos.mpr ht_ne
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round θ
  have hpi_t_nn : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have hpi_t_le : Real.pi * |t| ≤ Real.pi / 2 := by
    calc Real.pi * |t| ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left ht_le Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin_lb : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have hjordan := Real.mul_le_sin hpi_t_nn hpi_t_le
    have h2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
      field_simp [Real.pi_ne_zero]
    rw [h2] at hjordan
    have hsin_abs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have hpos : 0 ≤ Real.sin (Real.pi * t) := by
          rw [abs_of_nonneg ht0] at hjordan
          linarith
        rw [abs_of_nonneg ht0, abs_of_nonneg hpos]
      · have hneg : Real.sin (Real.pi * t) ≤ 0 := by
          rw [abs_of_neg ht0, mul_neg Real.pi, Real.sin_neg] at hjordan
          linarith
        rw [abs_of_neg ht0, mul_neg Real.pi, Real.sin_neg, abs_of_nonpos hneg]
    linarith
  have hexp_shift :
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
    have harg : 2 * Real.pi * Complex.I * (θ : ℂ) =
        2 * Real.pi * Complex.I * (t : ℂ) + (round θ : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [t]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp_diff :
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          ((2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)) := by
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    have h2 : (1 : ℂ) =
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsin : (Real.sin (Real.pi * t) : ℂ) =
        (Complex.exp (Real.pi * Complex.I * (t : ℂ)) -
          Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have harg : ((Real.pi * t : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (t : ℂ) := by
        push_cast; ring
      rw [harg]
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [h2I]
      rw [Complex.I_sq]
      push_cast
      ring_nf
    rw [h1]
    nth_rw 1 [h2]
    rw [← mul_sub, hsin]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2I]
  have hnorm_diff :
      4 * |t| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ := by
    rw [hexp_shift, hexp_diff, norm_mul]
    have he1 : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
      have hre : (Real.pi * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have he2 : ‖(2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)‖ =
        2 * |Real.sin (Real.pi * t)| := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [he1, one_mul, he2]
    linarith
  have hθ_ne : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hnorm_diff
    linarith
  refine le_min ?_ ?_
  · calc ‖∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖
        ≤ ∑ x ∈ Finset.Ico a b,
            ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _x ∈ Finset.Ico a b, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hre : (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          rw [Complex.norm_exp, hre, Real.exp_zero]
      _ = ((Finset.Ico a b).card : ℝ) := by simp
      _ = (((b - a).toNat : ℕ) : ℝ) := by rw [Int.card_Ico]
  · calc ‖∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖
        ≤ 2 / ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ :=
          linear_expSum_Ico_bound hab hθ_ne
      _ ≤ 2 / (4 * |t|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_diff
      _ = 1 / (2 * |t|) := by ring

/-- **Weyl differencing** on `Finset.Ico a b` ($a \le b$ in $\mathbb{Z}$, $N = (b - a)_{\ge 0}$):
for any phase $\varphi : \mathbb{Z} \to \mathbb{R}$,
$$\left\|\sum_{x \in [a, b)} e(\varphi(x))\right\|^2 \le N +
  2 \sum_{h = 1}^{N - 1} \left\|\sum_{x \in [a, b - h)} e(\varphi(x + h) - \varphi(x))\right\|.$$ -/
theorem weyl_differencing_Ico_bound {a b : ℤ} (hab : a ≤ b) (φ : ℤ → ℝ) :
    let N : ℕ := (b - a).toNat
    ‖∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N,
        ‖∑ x ∈ Finset.Ico a (b - (h : ℤ)),
          Complex.exp (2 * Real.pi * Complex.I * ((φ (x + (h : ℤ)) - φ x : ℝ) : ℂ))‖ := by
  intro N
  let f : ℤ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))
  have hf_norm : ∀ x, ‖f x‖ = 1 := fun x ↦ by
    dsimp only [f]
    have hre : (2 * Real.pi * Complex.I * (φ x : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hconj : ∀ x y, f y * starRingEnd ℂ (f x) =
      Complex.exp (2 * Real.pi * Complex.I * ((φ y - φ x : ℝ) : ℂ)) := fun x y ↦ by
    dsimp only [f]
    have hstar : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (φ x : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hstar, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsq_eq : ‖∑ x ∈ Finset.Ico a b, f x‖ ^ 2 =
      ((∑ x ∈ Finset.Ico a b, f x) * starRingEnd ℂ (∑ x ∈ Finset.Ico a b, f x)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  let P := Finset.Ico a b ×ˢ Finset.Ico a b
  let g : ℤ × ℤ → ℂ := fun p ↦ f p.2 * starRingEnd ℂ (f p.1)
  have hsum_prod :
      (∑ x ∈ Finset.Ico a b, f x) * starRingEnd ℂ (∑ x ∈ Finset.Ico a b, f x) =
        ∑ p ∈ P, g p := by
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    dsimp only [P, g]
    rw [Finset.sum_product, Finset.sum_comm]
  have hsplit1 : ∑ p ∈ P, g p =
      (∑ p ∈ P.filter (fun p ↦ p.1 = p.2), g p) +
        (∑ p ∈ P.filter (fun p ↦ p.1 ≠ p.2), g p) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1 = p.2) g).symm
  have hsplit2 : ∑ p ∈ P.filter (fun p ↦ p.1 ≠ p.2), g p =
      (∑ p ∈ P.filter (fun p ↦ p.1 < p.2), g p) +
        (∑ p ∈ P.filter (fun p ↦ p.2 < p.1), g p) := by
    have heq1 : (P.filter (fun p ↦ p.1 ≠ p.2)).filter (fun p ↦ p.1 < p.2) =
        P.filter (fun p ↦ p.1 < p.2) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> rintro h <;> simp_all; omega
    have heq2 : (P.filter (fun p ↦ p.1 ≠ p.2)).filter (fun p ↦ ¬ p.1 < p.2) =
        P.filter (fun p ↦ p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> rintro h <;> simp_all <;> omega
    rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun p ↦ p.1 ≠ p.2))
      (fun p ↦ p.1 < p.2) g, heq1, heq2]
  have hdiag : ∑ p ∈ P.filter (fun p ↦ p.1 = p.2), g p = (N : ℂ) := by
    have hbij : ∑ p ∈ P.filter (fun p ↦ p.1 = p.2), g p = ∑ x ∈ Finset.Ico a b, (1 : ℂ) := by
      refine Finset.sum_nbij (fun p ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, P] at hp
        exact hp.1.1
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        ext <;> [exact hpq; exact hp.2.symm.trans (hpq.trans hq.2)]
      · intro x hx
        simp only [Finset.mem_coe] at hx
        exact ⟨(x, x), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩), rfl⟩
      · intro p hp
        simp only [Finset.mem_filter] at hp
        dsimp only [g]
        rw [hp.2, hconj, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hbij, Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
  let D := (Finset.Ico 1 N).sigma (fun h ↦ Finset.Ico a (b - (h : ℤ)))
  have hupper : ∑ p ∈ P.filter (fun p ↦ p.1 < p.2), g p =
      ∑ q ∈ D, Complex.exp (2 * Real.pi * Complex.I *
        ((φ (q.2 + (q.1 : ℤ)) - φ q.2 : ℝ) : ℂ)) := by
    refine Finset.sum_nbij (fun p ↦ ⟨(p.2 - p.1).toNat, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_sigma, P, D] at hp ⊢
      refine ⟨⟨by omega, by omega⟩, hp.1.1.1, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ hpeq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hf1 : (p₁.2 - p₁.1).toNat = (p₂.2 - p₂.1).toNat := congrArg Sigma.fst hpeq
      have hf2 : p₁.1 = p₂.1 := by
        have h := congrArg Sigma.snd hpeq
        simpa using h
      ext <;> [exact hf2; omega]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico, D] at hq
      refine ⟨(q.2, q.2 + (q.1 : ℤ)), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hq.2.1, by omega⟩,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, by omega⟩), ?_⟩
      ext <;> simp
    · intro p hp
      simp only [Finset.mem_filter] at hp
      dsimp only [g]
      rw [hconj]
      congr 2
      have hp2 : p.1 + (((p.2 - p.1).toNat : ℤ)) = p.2 := by omega
      rw [hp2]
  have hlower : ∑ p ∈ P.filter (fun p ↦ p.2 < p.1), g p =
      starRingEnd ℂ (∑ p ∈ P.filter (fun p ↦ p.1 < p.2), g p) := by
    rw [map_sum]
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, P] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      ext <;> [exact (Prod.ext_iff.mp h).2; exact (Prod.ext_iff.mp h).1]
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, P] at hp
      exact ⟨(p.2, p.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩), rfl⟩
    · intro p _
      dsimp only [g]
      rw [map_mul, Complex.conj_conj, mul_comm]
  have hre_total : ‖∑ x ∈ Finset.Ico a b, f x‖ ^ 2 =
      (N : ℝ) + 2 * (∑ q ∈ D, Complex.exp (2 * Real.pi * Complex.I *
        ((φ (q.2 + (q.1 : ℤ)) - φ q.2 : ℝ) : ℂ))).re := by
    rw [hsq_eq, hsum_prod, hsplit1, hsplit2, hdiag, hlower, hupper]
    simp only [Complex.add_re, Complex.natCast_re, Complex.conj_re]
    ring
  rw [hre_total]
  have hsigma : ∑ q ∈ D, Complex.exp (2 * Real.pi * Complex.I *
      ((φ (q.2 + (q.1 : ℤ)) - φ q.2 : ℝ) : ℂ)) =
      ∑ h ∈ Finset.Ico 1 N, ∑ x ∈ Finset.Ico a (b - (h : ℤ)),
        Complex.exp (2 * Real.pi * Complex.I * ((φ (x + (h : ℤ)) - φ x : ℝ) : ℂ)) := by
    dsimp only [D]
    rw [Finset.sum_sigma]
  rw [hsigma, Complex.re_sum]
  gcongr with h _
  exact Complex.re_le_norm _

/-- **Weyl quadratic exponential sum bound** on `Finset.Ico a b` ($a \le b$ in $\mathbb{Z}$,
$N = (b - a)_{\ge 0}$): for any quadratic phase $\varphi(x) = \alpha x^2 + \beta x + \gamma$,
$$\left\|\sum_{x \in [a, b)} e(\alpha x^2 + \beta x + \gamma)\right\|^2 \le N +
  2 \sum_{h = 1}^{N - 1} \begin{cases} N - h & \text{if } 2\alpha h \in \mathbb{Z}, \\
    \min\left(N - h, \frac{1}{2 \|2\alpha h\|_{\mathbb{Z}}}\right) & \text{otherwise.}
  \end{cases}$$ -/
theorem weyl_quadratic_Ico_bound {a b : ℤ} (hab : a ≤ b) (α β γ : ℝ) :
    let N : ℕ := (b - a).toNat
    ‖∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I *
        ((α * (x : ℝ) ^ 2 + β * (x : ℝ) + γ : ℝ) : ℂ))‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N,
        if 2 * α * (h : ℝ) - (round (2 * α * (h : ℝ)) : ℝ) = 0 then ((N - h : ℕ) : ℝ)
        else min ((N - h : ℕ) : ℝ)
          (1 / (2 * |2 * α * (h : ℝ) - (round (2 * α * (h : ℝ)) : ℝ)|)) := by
  intro N
  let φ : ℤ → ℝ := fun x ↦ α * (x : ℝ) ^ 2 + β * (x : ℝ) + γ
  refine (weyl_differencing_Ico_bound hab φ).trans ?_
  gcongr with h hh
  rw [Finset.mem_Ico] at hh
  have hba_eq : ((N : ℤ)) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have hab_h : a ≤ b - (h : ℤ) := by omega
  have hlen : (b - (h : ℤ) - a).toNat = N - h := by omega
  have hphase : ∀ x : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * ((φ (x + (h : ℤ)) - φ x : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((α * (h : ℝ) ^ 2 + β * (h : ℝ) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 * α * (h : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    dsimp only [φ]
    push_cast
    ring
  have hsum_norm :
      ‖∑ x ∈ Finset.Ico a (b - (h : ℤ)),
          Complex.exp (2 * Real.pi * Complex.I * ((φ (x + (h : ℤ)) - φ x : ℝ) : ℂ))‖ =
        ‖∑ x ∈ Finset.Ico a (b - (h : ℤ)),
          Complex.exp (2 * Real.pi * Complex.I * ((2 * α * (h : ℝ) : ℝ) : ℂ) * (x : ℂ))‖ := by
    simp_rw [hphase, ← Finset.mul_sum, norm_mul]
    have hnorm_exp_real : ∀ r : ℝ,
        ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := fun r ↦ by
      have hre : (2 * Real.pi * Complex.I * (r : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hnorm_exp_real, one_mul]
  rw [hsum_norm]
  split_ifs with hθ
  · calc ‖∑ x ∈ Finset.Ico a (b - (h : ℤ)),
            Complex.exp (2 * Real.pi * Complex.I * ((2 * α * (h : ℝ) : ℝ) : ℂ) * (x : ℂ))‖
        ≤ ∑ x ∈ Finset.Ico a (b - (h : ℤ)),
            ‖Complex.exp (2 * Real.pi * Complex.I *
              ((2 * α * (h : ℝ) : ℝ) : ℂ) * (x : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _x ∈ Finset.Ico a (b - (h : ℤ)), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have harg : (2 * Real.pi * Complex.I * ((2 * α * (h : ℝ) : ℝ) : ℂ) * (x : ℂ)) =
              2 * Real.pi * Complex.I * ((2 * α * (h : ℝ) * (x : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
          have hre : (2 * Real.pi * Complex.I * ((2 * α * (h : ℝ) * (x : ℝ) : ℝ) : ℂ)).re =
              0 := by simp [Complex.mul_re]
          rw [harg, Complex.norm_exp, hre, Real.exp_zero]
      _ = ((Finset.Ico a (b - (h : ℤ))).card : ℝ) := by simp
      _ = ((N - h : ℕ) : ℝ) := by rw [Int.card_Ico, hlen]
  · simpa [hlen] using linear_expSum_Ico_min_bound hab_h hθ

/-- Specialization of `weyl_quadratic_Ico_bound` when $2\alpha h \notin \mathbb{Z}$ for all
$1 \le h < N$. -/
theorem weyl_quadratic_Ico_bound_of_nonint {a b : ℤ} (hab : a ≤ b) (α β γ : ℝ)
    (h_nonint : ∀ h ∈ Finset.Ico 1 (b - a).toNat,
      2 * α * (h : ℝ) - (round (2 * α * (h : ℝ)) : ℝ) ≠ 0) :
    let N : ℕ := (b - a).toNat
    ‖∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I *
        ((α * (x : ℝ) ^ 2 + β * (x : ℝ) + γ : ℝ) : ℂ))‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N,
        min ((N - h : ℕ) : ℝ)
          (1 / (2 * |2 * α * (h : ℝ) - (round (2 * α * (h : ℝ)) : ℝ)|)) := by
  intro N
  refine (weyl_quadratic_Ico_bound hab α β γ).trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  split_ifs with h0
  · exact absurd h0 (h_nonint h hh)
  · rfl

/-- **Linear modular character sum bound** on `Finset.Ico a b`: for $1 \le q$ and
$0 < n < q$,
$$\left\|\sum_{x \in [a, b)} e_q(-n x)\right\| \le \min\bigl((b - a)_{\ge 0},\; q / 2\bigr).$$ -/
theorem addCharMod_Ico_bound {q : ℕ} (hq : 1 ≤ q) {a b : ℤ} (hab : a ≤ b)
    {n : ℕ} (hn_pos : 0 < n) (hn_lt : n < q) :
    ‖∑ x ∈ Finset.Ico a b, addCharMod q (-(n : ℤ) * x)‖ ≤
      min (((b - a).toNat : ℕ) : ℝ) ((q : ℝ) / 2) := by
  let θ : ℝ := -((n : ℝ) / (q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hint_ne : -(n : ℤ) - round θ * (q : ℤ) ≠ 0 := by
    intro heq
    have h1 : (n : ℤ) = (-round θ) * (q : ℤ) := by linarith
    have hdvd : (q : ℤ) ∣ (n : ℤ) := ⟨-round θ, by linarith⟩
    have hle := Int.le_of_dvd (by exact_mod_cast hn_pos) hdvd
    omega
  have hnum_ge : (1 : ℝ) ≤ |((-(n : ℤ) - round θ * (q : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint_ne
  have hdist_ge : 1 / (q : ℝ) ≤ |θ - (round θ : ℝ)| := by
    have hdiff : θ - (round θ : ℝ) = ((-(n : ℤ) - round θ * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
      dsimp only [θ]
      push_cast
      field_simp [hq_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right hnum_ge hq_pos.le
  have hθ_nonint : θ - (round θ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdist_ge
    have hpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
    linarith
  have hinv_le : 1 / (2 * |θ - (round θ : ℝ)|) ≤ (q : ℝ) / 2 := by
    calc 1 / (2 * |θ - (round θ : ℝ)|)
        ≤ 1 / (2 * (1 / (q : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hdist_ge (by norm_num))
      _ = (q : ℝ) / 2 := by field_simp [hq_pos.ne']
  have hsum_eq :
      ∑ x ∈ Finset.Ico a b, addCharMod q (-(n : ℤ) * x) =
        ∑ x ∈ Finset.Ico a b, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [addCharMod, θ]
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  exact (linear_expSum_Ico_min_bound hab hθ_nonint).trans (min_le_min le_rfl hinv_le)

/-- **2D incomplete box modular character sum bound** via `abel_summation_box_norm_le`
and `addCharMod_Ico_bound`: for $a_1 < b_1$, $a_2 < b_2$, $1 \le q$, and $n, m < q$,
with $L_1 = b_1 - a_1$, $L_2 = b_2 - a_2$, and
$$M(n, m) =
  \bigl(\text{if } n = 0 \text{ then } L_1 \text{ else } \min(L_1, q/2)\bigr) \cdot
  \bigl(\text{if } m = 0 \text{ then } L_2 \text{ else } \min(L_2, q/2)\bigr),$$
the weighted incomplete box sum
$\sum_{x \in [a_1, b_1)} \sum_{y \in [a_2, b_2)} W(x, y) e_q(-nx - my)$
is bounded by the total variation of $W$ on the box times $M(n, m)$. -/
theorem addCharMod_box_incomplete_bound {q : ℕ} (hq : 1 ≤ q)
    {a₁ b₁ a₂ b₂ : ℤ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (W : ℤ × ℤ → ℂ) (n m : ℕ) (hn : n < q) (hm : m < q) :
    let L₁ : ℝ := (((b₁ - a₁).toNat : ℕ) : ℝ)
    let L₂ : ℝ := (((b₂ - a₂).toNat : ℕ) : ℝ)
    let B₁ : ℝ := if n = 0 then L₁ else min L₁ ((q : ℝ) / 2)
    let B₂ : ℝ := if m = 0 then L₂ else min L₂ ((q : ℝ) / 2)
    ‖∑ xy ∈ Finset.Ico a₁ b₁ ×ˢ Finset.Ico a₂ b₂,
        W xy * addCharMod q (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)‖ ≤
      ((‖W (b₁ - 1, b₂ - 1)‖ +
          ∑ k₁ ∈ Finset.Ico a₁ (b₁ - 1), ‖W (k₁ + 1, b₂ - 1) - W (k₁, b₂ - 1)‖) +
        ∑ k₂ ∈ Finset.Ico a₂ (b₂ - 1),
          (‖W (b₁ - 1, k₂ + 1) - W (b₁ - 1, k₂)‖ +
            ∑ k₁ ∈ Finset.Ico a₁ (b₁ - 1),
              ‖(W (k₁ + 1, k₂ + 1) - W (k₁ + 1, k₂)) -
                (W (k₁, k₂ + 1) - W (k₁, k₂))‖)) * (B₁ * B₂) := by
  intro L₁ L₂ B₁ B₂
  refine abel_summation_box_norm_le ha₁ ha₂ W
    (fun xy ↦ addCharMod q (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)) ?_
  intro k₁ hk₁ k₂ hk₂
  rw [Finset.mem_Icc] at hk₁ hk₂
  have hsplit :
      ∑ x ∈ Finset.Ico a₁ k₁, ∑ y ∈ Finset.Ico a₂ k₂,
          addCharMod q (-((n : ℤ) * x) - (m : ℤ) * y) =
        (∑ x ∈ Finset.Ico a₁ k₁, addCharMod q (-(n : ℤ) * x)) *
          (∑ y ∈ Finset.Ico a₂ k₂, addCharMod q (-(m : ℤ) * y)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [addCharMod]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, norm_mul]
  have hbound1d : ∀ (a k b : ℤ) (hak : a ≤ k) (hkb : k ≤ b) (c : ℕ) (hc : c < q),
      ‖∑ x ∈ Finset.Ico a k, addCharMod q (-(c : ℤ) * x)‖ ≤
        if c = 0 then (((b - a).toNat : ℕ) : ℝ)
        else min (((b - a).toNat : ℕ) : ℝ) ((q : ℝ) / 2) := by
    intro a k b hak hkb c hc
    have hk_le_b : (((k - a).toNat : ℕ) : ℝ) ≤ (((b - a).toNat : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k - a).toNat ≤ (b - a).toNat)
    split_ifs with hc0
    · subst hc0
      calc ‖∑ x ∈ Finset.Ico a k, addCharMod q (-(0 : ℤ) * x)‖
          ≤ ∑ x ∈ Finset.Ico a k, ‖addCharMod q (-(0 : ℤ) * x)‖ := norm_sum_le _ _
        _ = ∑ _x ∈ Finset.Ico a k, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [addCharMod]
            have hre : (2 * Real.pi * Complex.I * ((-(0 : ℤ) * x : ℤ) : ℂ) / (q : ℂ)).re = 0 := by
              simp
            rw [Complex.norm_exp, hre, Real.exp_zero]
        _ = (((k - a).toNat : ℕ) : ℝ) := by simp [Int.card_Ico]
        _ ≤ (((b - a).toNat : ℕ) : ℝ) := hk_le_b
    · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
      exact (addCharMod_Ico_bound hq hak hc_pos hc).trans (min_le_min hk_le_b le_rfl)
  have hb1 := hbound1d a₁ k₁ b₁ (by omega) hk₁.2 n hn
  have hb2 := hbound1d a₂ k₂ b₂ (by omega) hk₂.2 m hm
  have hB1_nn : 0 ≤ B₁ := by
    dsimp only [B₁, L₁]
    split_ifs <;> positivity
  have hB2_nn : 0 ≤ B₂ := by
    dsimp only [B₂, L₂]
    split_ifs <;> positivity
  exact mul_le_mul hb1 hb2 (norm_nonneg _) hB1_nn

end Papers.arxiv_1205_4416

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmedou Yahya ould Mohameden, Mohamed Vall
   Ould Moustapha, "An intertwining operator for the harmonic oscillator and the Dirac operator
   with application to the heat and wave kernels", arXiv:1209.5572 (v1),
   https://arxiv.org/abs/1209.5572. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5572.OscillatorHeat

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Repaired Uniqueness and Energy Class for the Harmonic Oscillator Heat Equation

This module formalizes the `L²`-energy uniqueness part of Theorem 4.2 of Mohameden and Moustapha
(`arXiv:1209.5572v1`) for the one-dimensional harmonic oscillator heat Cauchy problem `(HLᵃ)`,
and proves non-vacuity by showing that the repaired Mehler semigroup solution `mehlerHeatSol`
belongs to the energy-decay uniqueness class `HasHeatOscEnergyDecay`.

## Main declarations

* `Papers.arxiv_1209_5572.HasHeatOscEnergyDecay`: `L²`-energy regularity and decay class for
  solutions of `(HLᵃ)` (`hasHeatOscEnergyDecay_iff` characterization).
* `Papers.arxiv_1209_5572.theorem_4_2_repaired_unique`: uniqueness of `(HLᵃ)` solutions in
  `HasHeatOscEnergyDecay a` via `L²`-energy dissipation.
* `Papers.arxiv_1209_5572.mehlerHeatSol_hasHeatOscEnergyDecay`: non-vacuity showing that
  `mehlerHeatSol a u₀` satisfies `HasHeatOscEnergyDecay a` for `a > 0` and `u₀ ∈ C_c(ℝ)`.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - Theorem 4.2 (`(4.3)`–`(4.8)`): `HasHeatOscEnergyDecay`, `theorem_4_2_repaired_unique`,
    `mehlerHeatSol_hasHeatOscEnergyDecay`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Hyperbolic, Gaussian, and Kernel Bounds -/

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]

private lemma sinh_le_sinh_of_le {u v : ℝ} (huv : u ≤ v) : Real.sinh u ≤ Real.sinh v := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have h2 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma cosh_le_cosh_of_nonneg_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v := by
  have h1 := Real.cosh_sq_sub_sinh_sq u
  have h2 := Real.cosh_sq_sub_sinh_sq v
  have hs : Real.sinh u ≤ Real.sinh v := sinh_le_sinh_of_le huv
  have hs0 : 0 ≤ Real.sinh u := by
    rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
  nlinarith [Real.cosh_pos u, Real.cosh_pos v]

private lemma exp_poly_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (1 + x ^ 2) * Real.exp (-c * x ^ 2) ≤ (1 + 2 / c) * Real.exp (-(c / 2) * x ^ 2) := by
  have h1 : 1 ≤ Real.exp (c / 2 * x ^ 2) := Real.one_le_exp (by positivity)
  have hlin : c / 2 * x ^ 2 + 1 ≤ Real.exp (c / 2 * x ^ 2) := Real.add_one_le_exp _
  have hx2 : x ^ 2 ≤ 2 / c * Real.exp (c / 2 * x ^ 2) := by
    calc
      x ^ 2 = (2 / c) * (c / 2 * x ^ 2) := by field_simp [hc.ne']
      _ ≤ (2 / c) * Real.exp (c / 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    (1 + x ^ 2) * Real.exp (-c * x ^ 2)
        ≤ (1 + 2 / c) * Real.exp (c / 2 * x ^ 2) * Real.exp (-c * x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = (1 + 2 / c) * Real.exp (-(c / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_sq_of_bound_exp {f : ℝ → ℝ} {C c : ℝ} (hf : Continuous f)
    (hc : 0 < c) (hbd : ∀ x : ℝ, |f x| ≤ C * Real.exp (-c * x ^ 2)) :
    Integrable (fun x ↦ f x ^ 2) volume := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * c)).const_mul (C ^ 2)).mono'
    (hf.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f x)]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2).trans_eq ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring

private lemma integrable_mul_of_sq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    Integrable (fun x ↦ f x * g x) := by
  refine ((hf2.add hg2).div_const 2).mono' (hf.mul hg).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total 0 (f x * g x) with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f x - g x)]
  · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (f x + g x)]

private lemma integrable_sub_sq {f g : ℝ → ℝ} (hfg : Continuous (fun x ↦ f x - g x))
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    Integrable (fun x ↦ (f x - g x) ^ 2) := by
  refine ((hf2.const_mul 2).add (hg2.const_mul 2)).mono'
    (hfg.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (f x + g x)]

private lemma abs_integral_mul_le_of_supp {K u₀ : ℝ → ℝ} {R D : ℝ}
    (hsupp : ∀ x' : ℝ, R < |x'| → u₀ x' = 0)
    (hK_int : Integrable (fun x' ↦ K x' * u₀ x')) (hu₀_int : Integrable (fun x' ↦ |u₀ x'|))
    (_hD_nonneg : 0 ≤ D) (hK_bound : ∀ x' : ℝ, |x'| ≤ R → |K x'| ≤ D) :
    |∫ x' : ℝ, K x' * u₀ x'| ≤ D * ∫ x' : ℝ, |u₀ x'| := by
  calc
    |∫ x' : ℝ, K x' * u₀ x'| ≤ ∫ x' : ℝ, ‖K x' * u₀ x'‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x' ↦ K x' * u₀ x')
    _ ≤ ∫ x' : ℝ, D * |u₀ x'| := by
      refine integral_mono hK_int.norm (hu₀_int.const_mul D) fun x' ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx' : |x'| ≤ R
      · exact mul_le_mul_of_nonneg_right (hK_bound x' hx') (abs_nonneg _)
      · rw [hsupp x' (lt_of_not_ge hx'), abs_zero, mul_zero, mul_zero]
    _ = D * ∫ x' : ℝ, |u₀ x'| := integral_const_mul _ _

private lemma mehlerHeatKernel_le_exp_of_mem {a t₁ t₂ R r x x' : ℝ}
    (ha : 0 < a) (ht₁ : 0 < t₁) (hr₁ : t₁ ≤ r) (hr₂ : r ≤ t₂) (hx' : |x'| ≤ R) :
    mehlerHeatKernel a r x x' ≤
      Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t₁)) *
        Real.exp (a * R ^ 2 / (2 * Real.sinh (2 * a * t₁))) *
        Real.exp (-(a / (4 * Real.sinh (2 * a * t₂))) * x ^ 2) := by
  have hs₁ : 0 < Real.sinh (2 * a * t₁) := sinh_pos_of_pos (mul_pos (mul_pos two_pos ha) ht₁)
  have hr : 0 < r := lt_of_lt_of_le ht₁ hr₁
  have hsr : 0 < Real.sinh (2 * a * r) := sinh_pos_of_pos (mul_pos (mul_pos two_pos ha) hr)
  have hs₁r : Real.sinh (2 * a * t₁) ≤ Real.sinh (2 * a * r) := sinh_le_sinh_of_le (by nlinarith)
  have hsr₂ : Real.sinh (2 * a * r) ≤ Real.sinh (2 * a * t₂) := sinh_le_sinh_of_le (by nlinarith)
  have hs₂ : 0 < Real.sinh (2 * a * t₂) := lt_of_lt_of_le hs₁ (le_trans hs₁r hsr₂)
  have hpref : Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * r)) ≤
      Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t₁)) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr hs₁) (Real.sqrt_le_sqrt hs₁r)
  have hcosh : -(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * r) / Real.sinh (2 * a * r)) ≤
      -(a / 2) * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * r) := by
    have h1 : (a / 2) * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * r) ≤
        (a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * r) / Real.sinh (2 * a * r)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_cosh _)) hsr.le
    simpa only [neg_mul, neg_div] using neg_le_neg h1
  have hx'2 : x' ^ 2 ≤ R ^ 2 := by rw [← sq_abs x']; exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have hsq : x ^ 2 / 2 - R ^ 2 ≤ (x - x') ^ 2 := by nlinarith [sq_nonneg (x - 2 * x')]
  have hterm1 : -a * (x - x') ^ 2 / (2 * Real.sinh (2 * a * r)) ≤
      a * R ^ 2 / (2 * Real.sinh (2 * a * r)) - a / (4 * Real.sinh (2 * a * r)) * x ^ 2 := by
    have h := neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq ha.le)
      (by positivity : 0 ≤ 2 * Real.sinh (2 * a * r)))
    have heq1 : -(a * (x - x') ^ 2 / (2 * Real.sinh (2 * a * r))) =
        -a * (x - x') ^ 2 / (2 * Real.sinh (2 * a * r)) := by ring
    have heq2 : -(a * (x ^ 2 / 2 - R ^ 2) / (2 * Real.sinh (2 * a * r))) =
        a * R ^ 2 / (2 * Real.sinh (2 * a * r)) - a / (4 * Real.sinh (2 * a * r)) * x ^ 2 := by
      ring
    linarith
  have hmono1 : a * R ^ 2 / (2 * Real.sinh (2 * a * r)) ≤
      a * R ^ 2 / (2 * Real.sinh (2 * a * t₁)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hmono2 : a / (4 * Real.sinh (2 * a * t₂)) * x ^ 2 ≤
      a / (4 * Real.sinh (2 * a * r)) * x ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
      (sq_nonneg _)
  have hexp_arg : -(a / 2) * (x ^ 2 + x' ^ 2) *
        (Real.cosh (2 * a * r) / Real.sinh (2 * a * r)) + a * x * x' / Real.sinh (2 * a * r) ≤
      a * R ^ 2 / (2 * Real.sinh (2 * a * t₁)) + -(a / (4 * Real.sinh (2 * a * t₂))) * x ^ 2 := by
    have hid : -(a / 2) * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * r) +
        a * x * x' / Real.sinh (2 * a * r) = -a * (x - x') ^ 2 / (2 * Real.sinh (2 * a * r)) := by
      ring
    linarith
  rw [mehlerHeatKernel_def]
  calc
    Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * r)) *
        Real.exp (-(a / 2) * (x ^ 2 + x' ^ 2) *
          (Real.cosh (2 * a * r) / Real.sinh (2 * a * r)) + a * x * x' / Real.sinh (2 * a * r))
        ≤ Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t₁)) *
            Real.exp (a * R ^ 2 / (2 * Real.sinh (2 * a * t₁)) +
              -(a / (4 * Real.sinh (2 * a * t₂))) * x ^ 2) :=
          mul_le_mul hpref (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
    _ = Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t₁)) *
          Real.exp (a * R ^ 2 / (2 * Real.sinh (2 * a * t₁))) *
          Real.exp (-(a / (4 * Real.sinh (2 * a * t₂))) * x ^ 2) := by rw [Real.exp_add]; ring

private lemma integral_mehler_poly_bound {a r R A c P : ℝ} {u₀ : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hA : 0 ≤ A) (hc : 0 < c) (hP : 0 ≤ P)
    (hsupp : ∀ x' : ℝ, R < |x'| → u₀ x' = 0)
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀)
    (hu₀_abs_int : Integrable (fun x' ↦ |u₀ x'|))
    (hK_mem : ∀ x x' : ℝ, |x'| ≤ R → mehlerHeatKernel a r x x' ≤ A * Real.exp (-c * x ^ 2))
    {Q : ℝ → ℝ → ℝ} (hQ_cont : ∀ x, Continuous (Q x))
    (hQ_bd : ∀ x x' : ℝ, |x'| ≤ R → |Q x x'| ≤ P * (1 + x ^ 2)) (x : ℝ) :
    |∫ x' : ℝ, mehlerHeatKernel a r x x' * Q x x' * u₀ x'| ≤
      A * P * (1 + 2 / c) * Real.exp (-(c / 2) * x ^ 2) * ∫ x' : ℝ, |u₀ x'| := by
  have hK_cont : Continuous (fun x' ↦ mehlerHeatKernel a r x x' * Q x x') :=
    ((mehlerHeatKernel_continuous_xy ha hr).comp
      (continuous_const.prodMk continuous_id)).mul (hQ_cont x)
  have hK_int : Integrable (fun x' ↦ (mehlerHeatKernel a r x x' * Q x x') * u₀ x') volume :=
    (hK_cont.mul hu₀_cont).integrable_of_hasCompactSupport hu₀_supp.mul_left
  have hK_bd : ∀ x' : ℝ, |x'| ≤ R → |mehlerHeatKernel a r x x' * Q x x'| ≤
      A * P * (1 + 2 / c) * Real.exp (-(c / 2) * x ^ 2) := fun x' hx' ↦ by
    rw [abs_mul, abs_of_pos (mehlerHeatKernel_pos ha hr x x')]
    calc
      mehlerHeatKernel a r x x' * |Q x x'|
          ≤ (A * Real.exp (-c * x ^ 2)) * (P * (1 + x ^ 2)) :=
            mul_le_mul (hK_mem x x' hx') (hQ_bd x x' hx') (abs_nonneg _) (by positivity)
      _ = A * P * ((1 + x ^ 2) * Real.exp (-c * x ^ 2)) := by ring
      _ ≤ A * P * ((1 + 2 / c) * Real.exp (-(c / 2) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left (exp_poly_le hc x) (mul_nonneg hA hP)
      _ = A * P * (1 + 2 / c) * Real.exp (-(c / 2) * x ^ 2) := by ring
  exact abs_integral_mul_le_of_supp hsupp hK_int hu₀_abs_int (by positivity) hK_bd

private lemma mehlerHeatSol_near_zero_bound {a R M : ℝ} {u₀ : ℝ → ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀)
    (hsupp : ∀ x' : ℝ, R < |x'| → u₀ x' = 0) (hu₀_bound : ∀ y : ℝ, |u₀ y| ≤ M) :
    ∃ δ, 0 < δ ∧ ∃ B₀ : ℝ → ℝ, Integrable (fun x ↦ B₀ x ^ 2) volume ∧
      ∀ t ∈ Ioc 0 δ, ∀ x : ℝ, |mehlerHeatSol a u₀ t x| ≤ B₀ x := by
  have hu₀_abs_int : Integrable (fun x' : ℝ ↦ |u₀ x'|) volume :=
    hu₀_cont.abs.integrable_of_hasCompactSupport (hu₀_supp.comp_left abs_zero)
  let I₀ : ℝ := ∫ x' : ℝ, |u₀ x'|
  let δ : ℝ := 1 / (2 * a)
  let R₀' : ℝ := 2 * R + 2
  let c₀ : ℝ := a / (16 * Real.sinh 1)
  have hδ : 0 < δ := by positivity
  have hc₀ : 0 < c₀ := div_pos ha (mul_pos (by norm_num) (sinh_pos_of_pos one_pos))
  let C₁ : ℝ := M * Real.exp (1 / 2 + a * R₀' ^ 2 / 2)
  let C₂ : ℝ := Real.sqrt (a / (2 * Real.pi)) * (4 / a) * Real.sqrt (Real.sinh 1) * I₀
  let C₀ : ℝ := max (C₁ * Real.exp (c₀ * R₀' ^ 2)) C₂
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hC₀ : 0 ≤ C₀ := le_trans (by positivity) (le_max_right _ _)
  let B₀ : ℝ → ℝ := fun x ↦ C₀ * Real.exp (-c₀ * x ^ 2)
  refine ⟨δ, hδ, B₀, integrable_sq_of_bound_exp (by dsimp only [B₀]; fun_prop) hc₀
    fun x ↦ by dsimp only [B₀]; rw [abs_of_nonneg (mul_nonneg hC₀ (Real.exp_pos _).le)],
    fun t ht x ↦ ?_⟩
  by_cases hx : |x| ≤ R₀'
  · rw [mehlerHeatSol_eq_gaussian_shift ha ht.1 u₀ x]
    let s : ℝ := Real.sqrt ((1 - Real.exp (-4 * a * t)) / a)
    have hdom : Integrable (fun z : ℝ ↦ M * Real.exp (-z ^ 2)) volume := by
      simpa using (integrable_exp_neg_mul_sq one_pos).const_mul M
    have h_pt : ∀ z : ℝ, ‖Real.exp (-z ^ 2) *
        Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
        u₀ (Real.exp (2 * a * t) * (x + s * z))‖ ≤ M * Real.exp (-z ^ 2) := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
      exact ((mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
        (hu₀_bound _) (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have hint_g : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2) *
        Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
        u₀ (Real.exp (2 * a * t) * (x + s * z))) volume :=
      hdom.mono' (((Real.continuous_exp.comp (by fun_prop)).mul
        (Real.continuous_exp.comp (by fun_prop))).mul
        (hu₀_cont.comp (by fun_prop))).aestronglyMeasurable (Eventually.of_forall h_pt)
    have h_int_bd : |∫ z : ℝ, Real.exp (-z ^ 2) *
          Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
          u₀ (Real.exp (2 * a * t) * (x + s * z))| ≤ M * Real.sqrt Real.pi := by
      have hnorm : |∫ z : ℝ, Real.exp (-z ^ 2) *
            Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
            u₀ (Real.exp (2 * a * t) * (x + s * z))| ≤
          ∫ z : ℝ, ‖Real.exp (-z ^ 2) *
            Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
            u₀ (Real.exp (2 * a * t) * (x + s * z))‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun z : ℝ ↦ Real.exp (-z ^ 2) *
            Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
            u₀ (Real.exp (2 * a * t) * (x + s * z)))
      calc _ ≤ ∫ z : ℝ, M * Real.exp (-z ^ 2) :=
            hnorm.trans (integral_mono hint_g.norm hdom h_pt)
        _ = M * Real.sqrt Real.pi := by
            rw [integral_const_mul, show ∫ z : ℝ, Real.exp (-z ^ 2) = Real.sqrt Real.pi by
              simpa using integral_gaussian 1]
    have h_at : a * t ≤ 1 / 2 := by
      have hle := ht.2; dsimp only [δ] at hle
      exact (mul_le_mul_of_nonneg_left hle ha.le).trans_eq (by field_simp [ha.ne'])
    have hx2 : x ^ 2 ≤ R₀' ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h_out : Real.exp (a * t + a * x ^ 2 / 2) ≤ Real.exp (1 / 2 + a * R₀' ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h_abs : |(Real.sqrt Real.pi)⁻¹ * Real.exp (a * t + a * x ^ 2 / 2) *
          ∫ z : ℝ, Real.exp (-z ^ 2) *
            Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
            u₀ (Real.exp (2 * a * t) * (x + s * z))| ≤ C₁ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_pos _).le)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h_out (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        h_int_bd (abs_nonneg _) (by positivity)).trans_eq ?_
      dsimp only [C₁]
      rw [show (Real.sqrt Real.pi)⁻¹ * Real.exp (1 / 2 + a * R₀' ^ 2 / 2) *
            (M * Real.sqrt Real.pi) = ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) *
            (M * Real.exp (1 / 2 + a * R₀' ^ 2 / 2)) by ring, inv_mul_cancel₀ hpi, one_mul]
    have h_b₀ : C₁ ≤ B₀ x := by
      have h1 : 1 ≤ Real.exp (c₀ * R₀' ^ 2) * Real.exp (-c₀ * x ^ 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc C₁ ≤ (C₁ * Real.exp (c₀ * R₀' ^ 2)) * Real.exp (-c₀ * x ^ 2) :=
            (le_mul_of_one_le_right (by positivity) h1).trans_eq (by ring)
        _ ≤ B₀ x := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact h_abs.trans h_b₀
  · have hx_gt : R₀' < |x| := lt_of_not_ge hx
    let u : ℝ := Real.sinh (2 * a * t)
    have hu_pos : 0 < u := sinh_pos_of_pos (mul_pos (mul_pos two_pos ha) ht.1)
    have hu_le : u ≤ Real.sinh 1 := sinh_le_sinh_of_le <|
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq
        (by dsimp only [δ]; field_simp [ha.ne'])
    have hK_bd : ∀ x' : ℝ, |x'| ≤ R → |mehlerHeatKernel a t x x'| ≤
        Real.sqrt (a / (2 * Real.pi)) * (4 / a) * Real.sqrt (Real.sinh 1) *
          Real.exp (-c₀ * x ^ 2) := fun x' hx' ↦ by
      rw [abs_of_pos (mehlerHeatKernel_pos ha ht.1 x x'), mehlerHeatKernel_def]
      have hda : |x| - R ≤ |x - x'| := by linarith [abs_sub_abs_le_abs_sub x x']
      have h1_abs : 1 ≤ |x - x'| := by dsimp only [R₀'] at hx_gt; linarith
      have h2_abs : |x| / 2 ≤ |x - x'| := by dsimp only [R₀'] at hx_gt; linarith
      have h1_sq : 1 ≤ (x - x') ^ 2 := by
        rw [← sq_abs (x - x')]; nlinarith [pow_le_pow_left₀ zero_le_one h1_abs 2]
      have hx2_sq : x ^ 2 / 4 ≤ (x - x') ^ 2 := by
        rw [← sq_abs (x - x'), ← sq_abs x]; nlinarith [pow_le_pow_left₀ (by positivity) h2_abs 2]
      have h_comb : 1 / 2 + x ^ 2 / 8 ≤ (x - x') ^ 2 := by linarith
      have h_cosh : -(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / u) ≤
          -(a / 2) * (x ^ 2 + x' ^ 2) / u := by
        have h1 : (a / 2) * (x ^ 2 + x' ^ 2) / u ≤
            (a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / u) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) (one_le_cosh _)) hu_pos.le
        simpa only [neg_mul, neg_div] using neg_le_neg h1
      have h_exp_le : -(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / u) +
          a * x * x' / u ≤ -(a / (4 * u)) + -(a / (16 * u)) * x ^ 2 := by
        have h1 : -(a / 2) * (x ^ 2 + x' ^ 2) / u + a * x * x' / u =
            -a * (x - x') ^ 2 / (2 * u) := by ring
        have h2 := neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_comb ha.le)
          (by positivity : 0 ≤ 2 * u))
        have heq1 : -(a * (x - x') ^ 2 / (2 * u)) = -a * (x - x') ^ 2 / (2 * u) := by ring
        have heq2 : -(a * (1 / 2 + x ^ 2 / 8) / (2 * u)) =
            -(a / (4 * u)) + -(a / (16 * u)) * x ^ 2 := by ring
        linarith
      have h_exp1 : Real.exp (-(a / (4 * u))) ≤ 4 * u / a := by
        have hadd : a / (4 * u) ≤ Real.exp (a / (4 * u)) :=
          le_trans (by linarith) (Real.add_one_le_exp (a / (4 * u)))
        rw [Real.exp_neg]
        exact (inv_anti₀ (by positivity : 0 < a / (4 * u)) hadd).trans_eq
          (by field_simp [ha.ne', hu_pos.ne'])
      have h_exp2 : Real.exp (-(a / (16 * u)) * x ^ 2) ≤ Real.exp (-c₀ * x ^ 2) := by
        have h1 : c₀ ≤ a / (16 * u) :=
          div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
      have h_pref : Real.sqrt (a / (2 * Real.pi)) / Real.sqrt u * (4 * u / a) ≤
          Real.sqrt (a / (2 * Real.pi)) * (4 / a) * Real.sqrt (Real.sinh 1) := by
        have hr : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        have h_eq : Real.sqrt (a / (2 * Real.pi)) / Real.sqrt u * (4 * u / a) =
            Real.sqrt (a / (2 * Real.pi)) * (4 / a) * Real.sqrt u := by
          rw [show 4 * u / a = 4 * Real.sqrt u ^ 2 / a by rw [Real.sq_sqrt hu_pos.le]]
          field_simp [ha.ne', hr]
        rw [h_eq]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le) (by positivity)
      calc
        Real.sqrt (a / (2 * Real.pi)) / Real.sqrt u *
            Real.exp (-(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / u) +
              a * x * x' / u)
            ≤ Real.sqrt (a / (2 * Real.pi)) / Real.sqrt u *
                (Real.exp (-(a / (4 * u))) * Real.exp (-(a / (16 * u)) * x ^ 2)) := by
              rw [← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_le) (by positivity)
        _ ≤ Real.sqrt (a / (2 * Real.pi)) / Real.sqrt u * (4 * u / a) * Real.exp (-c₀ * x ^ 2) :=
            (mul_le_mul_of_nonneg_left
              (mul_le_mul h_exp1 h_exp2 (Real.exp_pos _).le (by positivity))
              (by positivity)).trans_eq (by ring)
        _ ≤ Real.sqrt (a / (2 * Real.pi)) * (4 / a) * Real.sqrt (Real.sinh 1) *
              Real.exp (-c₀ * x ^ 2) :=
            mul_le_mul_of_nonneg_right h_pref (Real.exp_pos _).le
    have hK_int : Integrable (fun x' ↦ mehlerHeatKernel a t x x' * u₀ x') volume :=
      (((mehlerHeatKernel_continuous_xy ha ht.1).comp
        (continuous_const.prodMk continuous_id)).mul hu₀_cont).integrable_of_hasCompactSupport
        hu₀_supp.mul_left
    rw [mehlerHeatSol_apply]
    calc
      |∫ x' : ℝ, mehlerHeatKernel a t x x' * u₀ x'| ≤ (Real.sqrt (a / (2 * Real.pi)) * (4 / a) *
          Real.sqrt (Real.sinh 1) * Real.exp (-c₀ * x ^ 2)) * I₀ :=
        abs_integral_mul_le_of_supp hsupp hK_int hu₀_abs_int (by positivity) hK_bd
      _ = C₂ * Real.exp (-c₀ * x ^ 2) := by dsimp only [C₂]; ring
      _ ≤ B₀ x := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ### 2. Energy Class and Repaired Uniqueness (Theorem 4.2) -/

/-- `L²`-energy regularity and decay class for solutions of the harmonic oscillator heat equation
`(HLᵃ)`: uniform `L²`-integrable domination near `t = 0⁺`, plus for every `t > 0`
differentiability in `t`, `C²ₓ`-regularity, `L²`-integrability of `u(t)`, `∂ₓ u(t)`, `∂ₓ² u(t)`,
and `a x u(t)`, and a local-in-time `L²`-integrable bound on `u` and `∂_t u`. -/
def HasHeatOscEnergyDecay (a : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∃ δ, 0 < δ ∧ ∃ B₀ : ℝ → ℝ, Integrable (fun x ↦ B₀ x ^ 2) ∧
    ∀ t ∈ Ioc 0 δ, ∀ x : ℝ, |u t x| ≤ B₀ x) ∧
  (∀ t, 0 < t →
    (∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ x : ℝ, HasDerivAt (u t) (deriv (u t) x) x) ∧
    (∀ x : ℝ, HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x) ∧
    Continuous (deriv (deriv (u t))) ∧
    Integrable (fun x ↦ u t x ^ 2) ∧
    Integrable (fun x ↦ deriv (u t) x ^ 2) ∧
    Integrable (fun x ↦ deriv (deriv (u t)) x ^ 2) ∧
    Integrable (fun x ↦ (a * x * u t x) ^ 2) ∧
    ∃ s ∈ 𝓝 t, ∃ B : ℝ → ℝ, Integrable (fun x ↦ B x ^ 2) ∧
      ∀ r ∈ s, ∀ x : ℝ, |u r x| ≤ B x ∧ |deriv (fun z ↦ u z x) r| ≤ B x)

/-- Characterization of `HasHeatOscEnergyDecay`. -/
@[simp]
theorem hasHeatOscEnergyDecay_iff (a : ℝ) (u : ℝ → ℝ → ℝ) :
    HasHeatOscEnergyDecay a u ↔
      (∃ δ, 0 < δ ∧ ∃ B₀ : ℝ → ℝ, Integrable (fun x ↦ B₀ x ^ 2) ∧
        ∀ t ∈ Ioc 0 δ, ∀ x : ℝ, |u t x| ≤ B₀ x) ∧
      (∀ t, 0 < t →
        (∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ x : ℝ, HasDerivAt (u t) (deriv (u t) x) x) ∧
        (∀ x : ℝ, HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x) ∧
        Continuous (deriv (deriv (u t))) ∧
        Integrable (fun x ↦ u t x ^ 2) ∧
        Integrable (fun x ↦ deriv (u t) x ^ 2) ∧
        Integrable (fun x ↦ deriv (deriv (u t)) x ^ 2) ∧
        Integrable (fun x ↦ (a * x * u t x) ^ 2) ∧
        ∃ s ∈ 𝓝 t, ∃ B : ℝ → ℝ, Integrable (fun x ↦ B x ^ 2) ∧
          ∀ r ∈ s, ∀ x : ℝ, |u r x| ≤ B x ∧ |deriv (fun z ↦ u z x) r| ≤ B x) := by
  rfl

/-- **Repaired Uniqueness (Theorem 4.2)**: Any two solutions `u₁, u₂` of `(HLᵃ)` with the same
initial datum `u₀` satisfying `HasHeatOscEnergyDecay a` agree for all `t > 0` and `x ∈ ℝ`
(proved via monotonicity of the `L²` energy `E(t) = ∫ (u₁(t, x) - u₂(t, x))² dx`). -/
theorem theorem_4_2_repaired_unique {a : ℝ} (_ha : 0 < a) {u₀ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsHeatOscSol a u₀ u₁) (hu₂ : IsHeatOscSol a u₀ u₂)
    (hd₁ : HasHeatOscEnergyDecay a u₁) (hd₂ : HasHeatOscEnergyDecay a u₂) :
    ∀ t > 0, ∀ x : ℝ, u₁ t x = u₂ t x := by
  rw [isHeatOscSol_iff] at hu₁ hu₂
  rw [hasHeatOscEnergyDecay_iff] at hd₁ hd₂
  let w : ℝ → ℝ → ℝ := fun t x ↦ u₁ t x - u₂ t x
  let E : ℝ → ℝ := fun t ↦ ∫ x : ℝ, w t x ^ 2
  have hw_cont : ∀ r, 0 < r → Continuous (w r) := fun r hr ↦
    continuous_iff_continuousAt.mpr fun x ↦
      ((hd₁.2 r hr).2.1 x).continuousAt.sub ((hd₂.2 r hr).2.1 x).continuousAt
  have hE_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt E (∫ x : ℝ, 2 * w t x * deriv (fun s ↦ w s x) t) t ∧ deriv E t ≤ 0 := by
    intro t ht
    rcases hd₁.2 t ht with ⟨h1_dt, h1_dx, h1_dxx, h1_cxx, h1_L2, h1_dxL2, h1_dxxL2, h1_axL2,
      s₁, hs₁_nhds, B₁, hB₁_int, hB₁_bd⟩
    rcases hd₂.2 t ht with ⟨h2_dt, h2_dx, h2_dxx, h2_cxx, h2_L2, h2_dxL2, h2_dxxL2, h2_axL2,
      s₂, hs₂_nhds, B₂, hB₂_int, hB₂_bd⟩
    have hw_hasDeriv : ∀ x : ℝ, HasDerivAt (w t) (deriv (w t) x) x := fun x ↦
      ((h1_dx x).sub (h2_dx x)).differentiableAt.hasDerivAt
    have hw'_eq : deriv (w t) = fun x ↦ deriv (u₁ t) x - deriv (u₂ t) x :=
      funext fun x ↦ ((h1_dx x).sub (h2_dx x)).deriv
    have hw'_cont : Continuous (deriv (w t)) := by
      rw [hw'_eq]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (h1_dxx x).continuousAt.sub (h2_dxx x).continuousAt
    have hw''_eq :
        deriv (deriv (w t)) = fun x ↦ deriv (deriv (u₁ t)) x - deriv (deriv (u₂ t)) x :=
      funext fun x ↦ by rw [hw'_eq]; exact ((h1_dxx x).sub (h2_dxx x)).deriv
    have hw'_hasDeriv : ∀ x : ℝ, HasDerivAt (deriv (w t)) (deriv (deriv (w t)) x) x := fun x ↦ by
      rw [hw''_eq, hw'_eq]; exact (h1_dxx x).sub (h2_dxx x)
    have hw''_cont : Continuous (deriv (deriv (w t))) := by rw [hw''_eq]; exact h1_cxx.sub h2_cxx
    have hw_L2 : Integrable (fun x ↦ w t x ^ 2) := integrable_sub_sq (hw_cont t ht) h1_L2 h2_L2
    have hw'_L2 : Integrable (fun x ↦ deriv (w t) x ^ 2) := by
      rw [hw'_eq]; exact integrable_sub_sq (by rw [← hw'_eq]; exact hw'_cont) h1_dxL2 h2_dxL2
    have hw''_L2 : Integrable (fun x ↦ deriv (deriv (w t)) x ^ 2) := by
      rw [hw''_eq]; exact integrable_sub_sq (by rw [← hw''_eq]; exact hw''_cont) h1_dxxL2 h2_dxxL2
    have haxw_L2 : Integrable (fun x ↦ (a * x * w t x) ^ 2) := by
      have heq : (fun x ↦ (a * x * w t x) ^ 2) =
          fun x ↦ (a * x * u₁ t x - a * x * u₂ t x) ^ 2 := by ext x; dsimp only [w]; ring
      have hc0 : Continuous (fun x : ℝ ↦ a * x * w t x) :=
        (continuous_const.mul continuous_id).mul (hw_cont t ht)
      rw [heq]
      exact integrable_sub_sq (hc0.congr fun x ↦ by dsimp only [w]; ring) h1_axL2 h2_axL2
    have hw_pde : ∀ x : ℝ,
        deriv (fun z ↦ w z x) t = deriv (deriv (w t)) x - a ^ 2 * x ^ 2 * w t x := fun x ↦ by
      have hsub : HasDerivAt (fun z ↦ w z x)
          (deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t) t :=
        (h1_dt x).hasDerivAt.sub (h2_dt x).hasDerivAt
      rw [hsub.deriv, hu₁.2.1 t ht x, hu₂.2.1 t ht x, harmonicOscOpReal_apply,
        harmonicOscOpReal_apply, hw''_eq]
      dsimp only [w]; ring
    have hF'_meas :
        AEStronglyMeasurable (fun x ↦ 2 * w t x * deriv (fun z ↦ w z x) t) volume := by
      simp_rw [hw_pde]
      exact ((continuous_const.mul (hw_cont t ht)).mul
        (hw''_cont.sub ((continuous_const.mul (continuous_pow 2)).mul
          (hw_cont t ht)))).aestronglyMeasurable
    let s := s₁ ∩ s₂ ∩ Ioi 0
    have hs_nhds : s ∈ 𝓝 t := inter_mem (inter_mem hs₁_nhds hs₂_nhds) (isOpen_Ioi.mem_nhds ht)
    have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x ↦ w r x ^ 2) volume :=
      Eventually.mono (isOpen_Ioi.mem_nhds ht) fun r hr ↦
        ((hw_cont r hr).pow 2).aestronglyMeasurable
    have hbound_int : Integrable (fun x ↦ 4 * B₁ x ^ 2 + 4 * B₂ x ^ 2) volume :=
      (hB₁_int.const_mul 4).add (hB₂_int.const_mul 4)
    have hbound : ∀ᵐ x ∂volume, ∀ r ∈ s,
        ‖2 * w r x * deriv (fun z ↦ w z x) r‖ ≤ 4 * B₁ x ^ 2 + 4 * B₂ x ^ 2 := by
      refine Eventually.of_forall fun x r hr ↦ ?_
      have h1r := hB₁_bd r hr.1.1 x
      have h2r := hB₂_bd r hr.1.2 x
      have hw_bd : |w r x| ≤ B₁ x + B₂ x := (abs_sub _ _).trans (add_le_add h1r.1 h2r.1)
      have hdw_bd : |deriv (fun z ↦ w z x) r| ≤ B₁ x + B₂ x := by
        have hsub : HasDerivAt (fun z ↦ w z x)
            (deriv (fun s ↦ u₁ s x) r - deriv (fun s ↦ u₂ s x) r) r :=
          ((hd₁.2 r hr.2).1 x).hasDerivAt.sub ((hd₂.2 r hr.2).1 x).hasDerivAt
        rw [hsub.deriv]; exact (abs_sub _ _).trans (add_le_add h1r.2 h2r.2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      have hmul : 2 * |w r x| * |deriv (fun z ↦ w z x) r| ≤ 2 * (B₁ x + B₂ x) * (B₁ x + B₂ x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw_bd two_pos.le) hdw_bd (abs_nonneg _)
          (mul_nonneg two_pos.le ((abs_nonneg _).trans hw_bd))
      nlinarith [sq_nonneg (B₁ x - B₂ x)]
    have hdiff : ∀ᵐ x ∂volume, ∀ r ∈ s,
        HasDerivAt (fun z ↦ w z x ^ 2) (2 * w r x * deriv (fun z ↦ w z x) r) r := by
      refine Eventually.of_forall fun x r hr ↦ ?_
      have hsub : HasDerivAt (fun z ↦ w z x)
          (deriv (fun s ↦ u₁ s x) r - deriv (fun s ↦ u₂ s x) r) r :=
        ((hd₁.2 r hr.2).1 x).hasDerivAt.sub ((hd₂.2 r hr.2).1 x).hasDerivAt
      refine (hsub.pow 2).congr_deriv ?_
      rw [hsub.deriv]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hE_hasDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hw_L2
      hF'_meas hbound hbound_int hdiff).2
    refine ⟨hE_hasDeriv, ?_⟩
    have hibp : ∫ x : ℝ, w t x * deriv (deriv (w t)) x =
        - ∫ x : ℝ, deriv (w t) x * deriv (w t) x :=
      integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun x _ ↦ hw_hasDeriv x) (fun x _ ↦ hw'_hasDeriv x)
        (integrable_mul_of_sq (hw_cont t ht) hw''_cont hw_L2 hw''_L2)
        (hw'_L2.congr (Eventually.of_forall fun x ↦ by simp [sq]))
        (integrable_mul_of_sq (hw_cont t ht) hw'_cont hw_L2 hw'_L2)
    have heq_int : (fun x : ℝ ↦ 2 * w t x * deriv (fun z ↦ w z x) t) =
        fun x : ℝ ↦ 2 * (w t x * deriv (deriv (w t)) x - (a * x * w t x) ^ 2) := by
      ext x; rw [hw_pde x]; ring
    rw [hE_hasDeriv.deriv, heq_int, integral_const_mul,
      integral_sub (integrable_mul_of_sq (hw_cont t ht) hw''_cont hw_L2 hw''_L2) haxw_L2, hibp]
    simp_rw [← sq]
    linarith [integral_nonneg (μ := volume) fun x : ℝ ↦ sq_nonneg (deriv (w t) x),
      integral_nonneg (μ := volume) fun x : ℝ ↦ sq_nonneg (a * x * w t x)]
  have hE_diffOn : DifferentiableOn ℝ E (Ioi 0) :=
    fun t ht ↦ (hE_deriv t ht).1.differentiableAt.differentiableWithinAt
  have hE_anti : AntitoneOn E (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) hE_diffOn.continuousOn
      (by rw [interior_Ioi]; exact hE_diffOn)
      (by rw [interior_Ioi]; exact fun t ht ↦ (hE_deriv t ht).2)
  rcases hd₁.1 with ⟨δ₁, hδ₁, B₀₁, hB₀₁_int, hB₀₁_bd⟩
  rcases hd₂.1 with ⟨δ₂, hδ₂, B₀₂, hB₀₂_int, hB₀₂_bd⟩
  have hE_tend : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have h_dc := tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ 2 * B₀₁ x ^ 2 + 2 * B₀₂ x ^ 2)
      (Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0) fun s hs ↦
        ((hw_cont s hs).pow 2).aestronglyMeasurable)
      (Eventually.mono (Ioc_mem_nhdsGT (lt_min hδ₁ hδ₂)) fun s hs ↦
        Eventually.of_forall fun x ↦ by
          have h1 := hB₀₁_bd s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ x
          have h2 := hB₀₂_bd s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ x
          have hw_bd : |w s x| ≤ B₀₁ x + B₀₂ x := (abs_sub _ _).trans (add_le_add h1 h2)
          dsimp only [Pi.pow_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsq : w s x ^ 2 ≤ (B₀₁ x + B₀₂ x) ^ 2 := by
            rw [← sq_abs (w s x)]; exact pow_le_pow_left₀ (abs_nonneg _) hw_bd 2
          nlinarith [sq_nonneg (B₀₁ x - B₀₂ x)])
      ((hB₀₁_int.const_mul 2).add (hB₀₂_int.const_mul 2))
      (Eventually.of_forall fun x ↦ by
        simpa [w, Pi.pow_apply] using ((hu₁.2.2 x).sub (hu₂.2.2 x)).pow 2)
    rw [integral_zero] at h_dc; simpa only [Pi.pow_apply] using h_dc
  intro t ht x
  have h_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), E t ≤ E s :=
    Eventually.mono (Ioc_mem_nhdsGT ht) fun s hs ↦ hE_anti hs.1 ht hs.2
  have hE_zero : E t = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hE_tend h_ev)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have h_wL2 : Integrable (fun y ↦ w t y ^ 2) volume :=
    integrable_sub_sq (hw_cont t ht) (hd₁.2 t ht).2.2.2.2.1 (hd₂.2 t ht).2.2.2.2.1
  by_contra hne
  have hpos := integral_pos_of_integrable_nonneg_ne_zero ((hw_cont t ht).pow 2) h_wL2
    (fun _ ↦ sq_nonneg _) (x := x) (pow_ne_zero 2 (sub_ne_zero.mpr hne))
  exact hpos.ne' hE_zero

/-! ### 3. Non-Vacuity: `mehlerHeatSol` Satisfies `HasHeatOscEnergyDecay` -/

/-- Non-vacuity of `HasHeatOscEnergyDecay`: for `a > 0` and any continuous compactly supported
initial datum `u₀ : ℝ → ℝ`, the repaired Mehler semigroup solution `mehlerHeatSol a u₀` belongs
to the `L²`-energy uniqueness class `HasHeatOscEnergyDecay a`. -/
theorem mehlerHeatSol_hasHeatOscEnergyDecay {a : ℝ} (ha : 0 < a) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) :
    HasHeatOscEnergyDecay a (mehlerHeatSol a u₀) := by
  rw [hasHeatOscEnergyDecay_iff]
  obtain ⟨R₀, hR₀⟩ := hu₀_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hsupp : ∀ x' : ℝ, R < |x'| → u₀ x' = 0 := fun x' hx' ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hb := hR₀ hmem; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
    linarith [le_max_left R₀ 0]
  obtain ⟨M₀, hM₀⟩ := hu₀_supp.isCompact.exists_bound_of_continuousOn hu₀_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hu₀_bound : ∀ y : ℝ, |u₀ y| ≤ M := fun y ↦ by
    by_cases hy : y ∈ tsupport u₀
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hy, hM_nonneg]
  have hu₀_abs_int : Integrable (fun x' : ℝ ↦ |u₀ x'|) volume :=
    hu₀_cont.abs.integrable_of_hasCompactSupport (hu₀_supp.comp_left abs_zero)
  let I₀ : ℝ := ∫ x' : ℝ, |u₀ x'|
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨mehlerHeatSol_near_zero_bound ha hR_nonneg hM_nonneg hu₀_cont hu₀_supp hsupp hu₀_bound,
    fun t ht ↦ ?_⟩
  have hu_cont : ∀ r, 0 < r → Continuous (mehlerHeatSol a u₀ r) := fun r hr ↦
    continuous_iff_continuousAt.mpr fun x ↦
      (mehlerHeatSol_hasDerivAt_x ha hr hu₀_cont hu₀_supp x).differentiableAt.continuousAt
  have hudx_cont : Continuous (deriv (mehlerHeatSol a u₀ t)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (mehlerHeatSol_hasDerivAt_deriv_x ha ht hu₀_cont hu₀_supp x).differentiableAt.continuousAt
  let s₁ := Real.sinh (a * t)
  let s₂ := Real.sinh (3 * a * t)
  let c₂ := Real.cosh (3 * a * t)
  have hs₁ : 0 < s₁ := sinh_pos_of_pos (mul_pos ha ht)
  have hs₂ : 0 < s₂ := sinh_pos_of_pos (mul_pos (mul_pos (by norm_num) ha) ht)
  let c : ℝ := a / (4 * s₂)
  have hc : 0 < c := div_pos ha (mul_pos (by norm_num) hs₂)
  let A : ℝ := Real.sqrt (a / (2 * Real.pi)) / Real.sqrt s₁ * Real.exp (a * R ^ 2 / (2 * s₁))
  have hA : 0 ≤ A := by positivity
  have hK_mem : ∀ r ∈ Icc (t / 2) (3 * t / 2), ∀ x x' : ℝ, |x'| ≤ R →
      mehlerHeatKernel a r x x' ≤ A * Real.exp (-c * x ^ 2) := fun r hr x x' hx' ↦ by
    simpa [show 2 * a * (t / 2) = a * t by ring, show 2 * a * (3 * t / 2) = 3 * a * t by ring]
      using mehlerHeatKernel_le_exp_of_mem ha (half_pos ht) hr.1 hr.2 hx'
  have ht_mem : t ∈ Icc (t / 2) (3 * t / 2) := ⟨by linarith, by linarith⟩
  have hu_mem : ∀ r ∈ Icc (t / 2) (3 * t / 2), ∀ x : ℝ,
      |mehlerHeatSol a u₀ r x| ≤ A * I₀ * Real.exp (-(c / 2) * x ^ 2) := fun r hr x ↦ by
    have hr_pos : 0 < r := by linarith [hr.1]
    have hK_int : Integrable (fun x' ↦ mehlerHeatKernel a r x x' * u₀ x') volume :=
      (((mehlerHeatKernel_continuous_xy ha hr_pos).comp
        (continuous_const.prodMk continuous_id)).mul hu₀_cont).integrable_of_hasCompactSupport
        hu₀_supp.mul_left
    have h1 := abs_integral_mul_le_of_supp hsupp hK_int hu₀_abs_int
      (mul_nonneg hA (Real.exp_pos _).le) fun x' hx' ↦ by
      rw [abs_of_pos (mehlerHeatKernel_pos ha hr_pos x x')]; exact hK_mem r hr x x' hx'
    have h2 : Real.exp (-c * x ^ 2) ≤ Real.exp (-(c / 2) * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    rw [mehlerHeatSol_apply]
    exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hA hI₀_nonneg))
  have h_L2 : Integrable (fun x ↦ mehlerHeatSol a u₀ t x ^ 2) volume :=
    integrable_sq_of_bound_exp (hu_cont t ht) (half_pos hc) (hu_mem t ht_mem)
  have h_axL2 : Integrable (fun x ↦ (a * x * mehlerHeatSol a u₀ t x) ^ 2) volume := by
    refine integrable_sq_of_bound_exp (C := A * a * (1 + 2 / c) * I₀)
      ((continuous_const.mul continuous_id).mul (hu_cont t ht)) (half_pos hc) fun x ↦ ?_
    have heq : a * x * mehlerHeatSol a u₀ t x =
        ∫ x' : ℝ, mehlerHeatKernel a t x x' * (a * x) * u₀ x' := by
      rw [mehlerHeatSol_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x' ↦ by ring)
    rw [heq]
    exact (integral_mehler_poly_bound ha ht hA hc ha.le hsupp hu₀_cont hu₀_supp
      hu₀_abs_int (hK_mem t ht_mem) (Q := fun x _ ↦ a * x) (fun _ ↦ continuous_const)
      (fun x _ _ ↦ by
        rw [abs_mul, abs_of_pos ha]
        exact mul_le_mul_of_nonneg_left
          (by rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]) ha.le) x).trans_eq
      (by dsimp only [I₀]; ring)
  have hst : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (mul_pos (mul_pos two_pos ha) ht)
  have hct : 0 < Real.cosh (2 * a * t) := Real.cosh_pos _
  let α : ℝ := a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t))
  let P₁ : ℝ := α + a * R / Real.sinh (2 * a * t)
  have hα : 0 ≤ α := by positivity
  have hP₁ : 0 ≤ P₁ := by positivity
  have h_dxL2 : Integrable (fun x ↦ deriv (mehlerHeatSol a u₀ t) x ^ 2) volume := by
    refine integrable_sq_of_bound_exp (C := A * P₁ * (1 + 2 / c) * I₀)
      hudx_cont (half_pos hc) fun x ↦ ?_
    rw [(mehlerHeatSol_hasDerivAt_x ha ht hu₀_cont hu₀_supp x).deriv]
    have heq : (∫ x' : ℝ, deriv (fun z ↦ mehlerHeatKernel a t z x') x * u₀ x') =
        ∫ x' : ℝ, mehlerHeatKernel a t x x' *
          (-α * x + a * x' / Real.sinh (2 * a * t)) * u₀ x' :=
      integral_congr_ae (Eventually.of_forall fun x' ↦ by
        dsimp only; rw [(mehlerHeatKernel_hasDerivAt_x ha ht x x').deriv]; dsimp only [α]; ring)
    rw [heq]
    have hbd := integral_mehler_poly_bound ha ht hA hc hP₁ hsupp hu₀_cont hu₀_supp hu₀_abs_int
      (hK_mem t ht_mem) (Q := fun x x' ↦ -α * x + a * x' / Real.sinh (2 * a * t))
      (fun _ ↦ by fun_prop) (fun x x' hx' ↦ by
        have htri := abs_add_le (-α * x) (a * x' / Real.sinh (2 * a * t))
        have h1 : |-α * x| ≤ α * (1 + x ^ 2) := by
          rw [abs_mul, abs_neg, abs_of_nonneg hα]
          exact mul_le_mul_of_nonneg_left (by rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]) hα
        have h2 : |a * x' / Real.sinh (2 * a * t)| ≤
            a * R / Real.sinh (2 * a * t) * (1 + x ^ 2) := by
          rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hst]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' ha.le) hst.le).trans
            (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg x]))
        dsimp only [P₁]; linarith) x
    exact hbd.trans_eq (by dsimp only [I₀]; ring)
  let P₂ : ℝ := 2 * α ^ 2 + 2 * (a * R / Real.sinh (2 * a * t)) ^ 2 + α
  have hP₂ : 0 ≤ P₂ := by positivity
  have h_dxxL2 : Integrable (fun x ↦ deriv (deriv (mehlerHeatSol a u₀ t)) x ^ 2) volume := by
    refine integrable_sq_of_bound_exp (C := A * P₂ * (1 + 2 / c) * I₀)
      (mehlerHeatSol_continuous_deriv_deriv_x ha ht hu₀_cont hu₀_supp) (half_pos hc) fun x ↦ ?_
    rw [(mehlerHeatSol_hasDerivAt_deriv_x ha ht hu₀_cont hu₀_supp x).deriv]
    have heq : (∫ x' : ℝ, deriv (deriv fun z ↦ mehlerHeatKernel a t z x') x * u₀ x') =
        ∫ x' : ℝ, mehlerHeatKernel a t x x' *
          ((-α * x + a * x' / Real.sinh (2 * a * t)) ^ 2 - α) * u₀ x' :=
      integral_congr_ae (Eventually.of_forall fun x' ↦ by
        dsimp only
        rw [(mehlerHeatKernel_hasDerivAt_deriv_x ha ht x x').deriv]; dsimp only [α]; ring)
    rw [heq]
    have hbd := integral_mehler_poly_bound ha ht hA hc hP₂ hsupp hu₀_cont hu₀_supp hu₀_abs_int
      (hK_mem t ht_mem) (Q := fun x x' ↦ (-α * x + a * x' / Real.sinh (2 * a * t)) ^ 2 - α)
      (fun _ ↦ by fun_prop) (fun x x' hx' ↦ by
        set β := a * x' / Real.sinh (2 * a * t)
        have htri := abs_sub ((-α * x + β) ^ 2) α
        have hsq1 : |(-α * x + β) ^ 2| = (-α * x + β) ^ 2 := abs_of_nonneg (sq_nonneg _)
        have hsq2 : (-α * x + β) ^ 2 ≤ 2 * α ^ 2 * x ^ 2 + 2 * β ^ 2 := by
          nlinarith [sq_nonneg (α * x + β)]
        have hβ2 : β ^ 2 ≤ (a * R / Real.sinh (2 * a * t)) ^ 2 := by
          rw [← sq_abs β, ← sq_abs (a * R / Real.sinh (2 * a * t))]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          dsimp only [β]
          simp_rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hst, abs_of_nonneg hR_nonneg]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' ha.le) hst.le
        have hα_abs : |α| = α := abs_of_nonneg hα
        dsimp only [P₂]
        nlinarith [sq_nonneg α, sq_nonneg (a * R / Real.sinh (2 * a * t)), sq_nonneg x]) x
    exact hbd.trans_eq (by dsimp only [I₀]; ring)
  have hc₂ : 0 < c₂ := Real.cosh_pos _
  let P_t : ℝ := a * c₂ / s₁ + a ^ 2 * (1 + R ^ 2) / s₁ ^ 2 + 2 * a ^ 2 * R * c₂ / s₁ ^ 2
  have hP_t : 0 ≤ P_t := by positivity
  let C_B : ℝ := max (A * I₀) (A * P_t * (1 + 2 / c) * I₀)
  have hC_B : 0 ≤ C_B := le_trans (mul_nonneg hA hI₀_nonneg) (le_max_left _ _)
  let B : ℝ → ℝ := fun x ↦ C_B * Real.exp (-(c / 2) * x ^ 2)
  have hB_int : Integrable (fun x ↦ B x ^ 2) volume :=
    integrable_sq_of_bound_exp (by dsimp only [B]; fun_prop) (half_pos hc) fun x ↦ by
      dsimp only [B]; rw [abs_of_nonneg (mul_nonneg hC_B (Real.exp_pos _).le)]
  refine ⟨fun x ↦ (mehlerHeatSol_hasDerivAt_t ha ht hu₀_cont hu₀_supp x).differentiableAt,
    fun x ↦ (mehlerHeatSol_hasDerivAt_x ha ht hu₀_cont hu₀_supp x).differentiableAt.hasDerivAt,
    fun x ↦
      (mehlerHeatSol_hasDerivAt_deriv_x ha ht hu₀_cont hu₀_supp x).differentiableAt.hasDerivAt,
    mehlerHeatSol_continuous_deriv_deriv_x ha ht hu₀_cont hu₀_supp,
    h_L2, h_dxL2, h_dxxL2, h_axL2,
    Icc (t / 2) (3 * t / 2), Icc_mem_nhds (by linarith) (by linarith), B, hB_int,
    fun r hr x ↦ ?_⟩
  have hr_pos : 0 < r := by linarith [hr.1]
  refine ⟨(hu_mem r hr x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), ?_⟩
  rw [(mehlerHeatSol_hasDerivAt_t ha hr_pos hu₀_cont hu₀_supp x).deriv]
  let Q_t : ℝ → ℝ → ℝ := fun x x' ↦
    -a * Real.cosh (2 * a * r) / Real.sinh (2 * a * r) +
      a ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * r) ^ 2 -
      2 * a ^ 2 * x * x' * Real.cosh (2 * a * r) / Real.sinh (2 * a * r) ^ 2
  have heq : (∫ x' : ℝ, deriv (fun s ↦ mehlerHeatKernel a s x x') r * u₀ x') =
      ∫ x' : ℝ, mehlerHeatKernel a r x x' * Q_t x x' * u₀ x' :=
    integral_congr_ae (Eventually.of_forall fun x' ↦ by
      dsimp only; rw [(mehlerHeatKernel_hasDerivAt_t ha hr_pos x x').deriv])
  rw [heq]
  have hbd := integral_mehler_poly_bound ha hr_pos hA hc hP_t hsupp hu₀_cont hu₀_supp hu₀_abs_int
    (hK_mem r hr) (Q := Q_t) (fun _ ↦ by dsimp only [Q_t]; fun_prop) (fun x x' hx' ↦ by
      have hsr : s₁ ≤ Real.sinh (2 * a * r) := sinh_le_sinh_of_le (by nlinarith [hr.1])
      have hcr : Real.cosh (2 * a * r) ≤ c₂ :=
        cosh_le_cosh_of_nonneg_le (by positivity) (by nlinarith [hr.2])
      have hsr_pos : 0 < Real.sinh (2 * a * r) := lt_of_lt_of_le hs₁ hsr
      have hcr_pos : 0 < Real.cosh (2 * a * r) := Real.cosh_pos _
      have hx'2 : x' ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs x']; exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
      have hx_le : |x| ≤ 1 + x ^ 2 := by rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]
      have h_t1 : |-a * Real.cosh (2 * a * r) / Real.sinh (2 * a * r)| ≤ a * c₂ / s₁ := by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos hcr_pos, abs_of_pos hsr_pos]
        gcongr
      have h_t2 : |a ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * r) ^ 2| ≤
          a ^ 2 * (1 + R ^ 2) / s₁ ^ 2 * (1 + x ^ 2) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity),
          abs_of_pos (sq_pos_of_pos hsr_pos)]
        have hnum : a ^ 2 * (x ^ 2 + x' ^ 2) ≤ a ^ 2 * (1 + R ^ 2) * (1 + x ^ 2) :=
          (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x, sq_nonneg R])
            (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm
        exact (by gcongr : a ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * r) ^ 2 ≤
          a ^ 2 * (1 + R ^ 2) * (1 + x ^ 2) / s₁ ^ 2).trans_eq (by ring)
      have h_t3 : |2 * a ^ 2 * x * x' * Real.cosh (2 * a * r) / Real.sinh (2 * a * r) ^ 2| ≤
          2 * a ^ 2 * R * c₂ / s₁ ^ 2 * (1 + x ^ 2) := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_pos hcr_pos, abs_of_pos (sq_pos_of_pos hsr_pos)]
        have hnum : 2 * a ^ 2 * |x| * |x'| * Real.cosh (2 * a * r) ≤
            2 * a ^ 2 * R * c₂ * (1 + x ^ 2) :=
          (by gcongr : 2 * a ^ 2 * |x| * |x'| * Real.cosh (2 * a * r) ≤
            2 * a ^ 2 * (1 + x ^ 2) * R * c₂).trans_eq (by ring)
        exact (by gcongr : 2 * a ^ 2 * |x| * |x'| * Real.cosh (2 * a * r) /
          Real.sinh (2 * a * r) ^ 2 ≤
          2 * a ^ 2 * R * c₂ * (1 + x ^ 2) / s₁ ^ 2).trans_eq (by ring)
      have ht1' : a * c₂ / s₁ ≤ a * c₂ / s₁ * (1 + x ^ 2) :=
        le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg x])
      have htri : |Q_t x x'| ≤ |-a * Real.cosh (2 * a * r) / Real.sinh (2 * a * r)| +
          |a ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * r) ^ 2| +
          |2 * a ^ 2 * x * x' * Real.cosh (2 * a * r) / Real.sinh (2 * a * r) ^ 2| := by
        dsimp only [Q_t]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      dsimp only [P_t]; linarith) x
  exact (hbd.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end Papers.arxiv_1209_5572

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

public import Papers.arxiv_1209_5572.MehlerKernel

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Harmonic Oscillator Heat Semigroup, Intertwining Formula, and Repaired Existence

This module formalizes the intertwining heat-semigroup derivation (Theorem 4.1 `(4.1)`) and the
repaired existence of the Mehler semigroup solution for the harmonic oscillator heat Cauchy
problem `(HLᵃ)` (Theorem 4.2, `(4.3)` and `(4.5)`–`(4.8)`) of Mohameden and Moustapha
(`arXiv:1209.5572v1`), on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1209_5572.mehlerHeatSol`: the Mehler heat semigroup integral
  `∫ x', K_a(t, x, x') * u₀(x') dx'`, with `_def` and `_apply` API lemmas.
* `Papers.arxiv_1209_5572.theorem_4_1_heat`: Theorem 4.1 `(4.1)` and `(4.5)`–`(4.8)` deriving
  `mehlerHeatSol a u₀ t x` from `T⁻¹ {e^{tD} (T u₀)}`.
* `Papers.arxiv_1209_5572.mehlerHeatSol_hasDerivAt_t`,
  `Papers.arxiv_1209_5572.mehlerHeatSol_hasDerivAt_x`,
  `Papers.arxiv_1209_5572.mehlerHeatSol_hasDerivAt_deriv_x`,
  `Papers.arxiv_1209_5572.mehlerHeatSol_continuous_deriv_deriv_x`,
  `Papers.arxiv_1209_5572.mehlerHeatSol_eq_gaussian_shift`: regularity, derivatives, and
  Gaussian shift representation of `mehlerHeatSol`.
* `Papers.arxiv_1209_5572.theorem_4_2_repaired_exists`: repaired existence (Theorem 4.2),
  showing `mehlerHeatSol a u₀` solves `(HLᵃ)` for `a > 0` and `u₀ ∈ C_c(ℝ)`.
* `Papers.arxiv_1209_5572.theorem_4_1_heat_solves`: combines `theorem_4_1_heat` and
  `theorem_4_2_repaired_exists` to show the intertwined heat evolution solves `(HLᵃ)`.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - Theorem 4.1 (`(4.1)`): `theorem_4_1_heat`, `theorem_4_1_heat_solves`.
  - Theorem 4.2 (`(4.3)`, `(4.5)`–`(4.8)`): `mehlerHeatSol`, `theorem_4_2_repaired_exists`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Mehler Heat Semigroup Solution and Theorem 4.1 -/

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- The Mehler heat semigroup candidate solution `(1.3)` / `(4.3)` for `(HLᵃ)`:
`mehlerHeatSol a u₀ t x = ∫ x', K_a(t, x, x') * u₀(x') dx'`. -/
def mehlerHeatSol (a : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ x' : ℝ, mehlerHeatKernel a t x x' * u₀ x'

/-- Defining equation for `mehlerHeatSol`. -/
theorem mehlerHeatSol_def (a : ℝ) (u₀ : ℝ → ℝ) :
    mehlerHeatSol a u₀ = fun t x ↦ ∫ x' : ℝ, mehlerHeatKernel a t x x' * u₀ x' := by
  rfl

/-- Evaluation lemma for `mehlerHeatSol`. -/
@[simp]
theorem mehlerHeatSol_apply (a : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    mehlerHeatSol a u₀ t x = ∫ x' : ℝ, mehlerHeatKernel a t x x' * u₀ x' := by
  rfl

/-- **Theorem 4.1 (`(4.1)`) & `(4.5)`–`(4.8)`**: For `a > 0`, `t > 0`, and continuous compactly
supported `u₀ : ℝ → ℝ`, the intertwining heat evolution `T⁻¹ {e^{tD} (T u₀)}` equals the
Mehler heat semigroup integral `mehlerHeatSol a u₀ t x`. -/
theorem theorem_4_1_heat {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) (x : ℝ) :
    (mehlerHeatSol a u₀ t x : ℂ) =
      intertwiningTInv a
        (fun X ↦ intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (t + X))
        (fun X ↦ intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (t + X)) x := by
  let g : ℝ → ℂ := fun y ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * (u₀ y : ℂ)
  let β : ℝ := (1 - Real.exp (-4 * a * t)) / (4 * a)
  have hβ_pos : 0 < β := div_pos
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos ha ht]))) (by positivity)
  let lhs : ℝ → ℂ := fun ξ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
    (if ξ = 0 then 0
     else Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
       (if 0 < ξ then
          intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (t + (-Real.log |ξ| / (2 * a)))
        else
          intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (t + (-Real.log |ξ| / (2 * a)))))
  let rhs : ℝ → ℂ := fun ξ ↦ Complex.exp ((-a * t : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
      Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2) *
      fourierPaper g (ξ * Real.exp (-2 * a * t)))
  have hpt : ∀ ξ : ℝ, ξ ≠ 0 → lhs ξ = rhs ξ := by
    intro ξ hξ_ne
    dsimp only [lhs, rhs]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ_ne]
    set X : ℝ := -Real.log |ξ| / (2 * a)
    have hexp_2X : Real.exp (-2 * a * X) = |ξ| := by
      rw [show -2 * a * X = Real.log |ξ| by dsimp only [X]; field_simp [ha.ne'],
        Real.exp_log (abs_pos.mpr hξ_ne)]
    have hexp_4X : Real.exp (-4 * a * (t + X)) = Real.exp (-4 * a * t) * ξ ^ 2 := by
      rw [show -4 * a * (t + X) = -4 * a * t + ((-2 * a * X) + (-2 * a * X)) by ring,
        Real.exp_add, Real.exp_add, hexp_2X, ← sq, sq_abs]
    have hexp_2tX : Real.exp (-2 * a * (t + X)) = |ξ| * Real.exp (-2 * a * t) := by
      rw [show -2 * a * (t + X) = -2 * a * X + -2 * a * t by ring, Real.exp_add, hexp_2X]
    have harg_eq : Real.exp (-4 * a * (t + X)) / (4 * a) - a * (t + X) =
        Real.exp (-4 * a * t) * ξ ^ 2 / (4 * a) - a * t + Real.log |ξ| / 2 := by
      rw [hexp_4X]; dsimp only [X]; field_simp [ha.ne']; ring
    have hbranch : (if 0 < ξ then
          intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (t + X)
        else
          intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (t + X)) =
        Complex.exp ((Real.exp (-4 * a * t) * ξ ^ 2 / (4 * a) - a * t +
            Real.log |ξ| / 2 : ℝ) : ℂ) *
          fourierPaper g (ξ * Real.exp (-2 * a * t)) := by
      split_ifs with hpos
      · rw [intertwiningT_apply, harg_eq, hexp_2tX, abs_of_pos hpos, one_mul]
      · have hneg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hξ_ne
        rw [intertwiningT_apply, harg_eq, hexp_2tX, abs_of_neg hneg]
        simp [g]
    have hexp_comb :
        Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
          Complex.exp ((Real.exp (-4 * a * t) * ξ ^ 2 / (4 * a) - a * t +
            Real.log |ξ| / 2 : ℝ) : ℂ) =
        Complex.exp ((-a * t : ℝ) : ℂ) * Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
      have hreal : -(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2) +
          (Real.exp (-4 * a * t) * ξ ^ 2 / (4 * a) - a * t + Real.log |ξ| / 2) =
          -a * t + (-β * ξ ^ 2) := by
        dsimp only [β]; field_simp [ha.ne']; ring
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_add, hreal]
      congr 1
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    have hcm : ∀ A B C D : ℂ, A * (B * (C * D)) = (B * C) * (A * D) := fun _ _ _ _ ↦ by ring
    rw [hbranch, hcm, hexp_comb]; ring
  have hae_integrand : ∀ᵐ ξ : ℝ ∂volume, lhs ξ = rhs ξ := by
    rw [ae_iff]
    refine measure_mono_null (fun ξ hξ ↦ ?_) (measure_singleton 0)
    rw [mem_singleton_iff]
    by_contra hξ_ne
    exact hξ (hpt ξ hξ_ne)
  let F : ℝ → ℝ → ℂ := fun ξ x' ↦
    (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
      Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) *
      (Complex.exp (-(Complex.I * (x' : ℂ) * ((ξ * Real.exp (-2 * a * t) : ℝ) : ℂ))) * g x')
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry F) := by
      dsimp only [Function.uncurry, F, g]; fun_prop
    have hu_int : Integrable (fun y : ℝ ↦ |u₀ y|) volume :=
      hu₀_cont.abs.integrable_of_hasCompactSupport (hu₀_supp.comp_left abs_zero)
    refine ((integrable_exp_neg_mul_sq hβ_pos).mul_prod hu_int).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.uncurry, F, g]
    have h1 : ‖Complex.exp (Complex.I * (z.1 : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h2 : ‖Complex.exp (-((β : ℝ) : ℂ) * (z.1 : ℂ) ^ 2)‖ = Real.exp (-β * z.1 ^ 2) := by
      rw [show -((β : ℝ) : ℂ) * (z.1 : ℂ) ^ 2 = ((-β * z.1 ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
    have h3 : ‖Complex.exp
        (-(Complex.I * (z.2 : ℂ) * ((z.1 * Real.exp (-2 * a * t) : ℝ) : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (z.2 : ℂ) * ((z.1 * Real.exp (-2 * a * t) : ℝ) : ℂ)) =
          Complex.I * ((-z.2 * (z.1 * Real.exp (-2 * a * t)) : ℝ) : ℂ) by
          simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring,
        Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
    have h4 : ‖Complex.exp (-(a * z.2 ^ 2 / 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity)
    simp only [norm_mul, h1, h2, h3, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h4) (Real.exp_pos _).le
  have hRHS_eq :
      intertwiningTInv a
        (fun X ↦ intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (t + X))
        (fun X ↦ intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (t + X)) x =
      (Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp ((-a * t : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) *
        ∫ x' : ℝ, g x' * ∫ ξ : ℝ,
          Complex.exp (Complex.I * ((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) * (ξ : ℂ)) *
            Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
    rw [intertwiningTInv_apply, fourierInvPaper_apply]
    rw [show (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (if ξ = 0 then 0 else Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
          (if 0 < ξ then
            intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (t + (-Real.log |ξ| / (2 * a)))
          else
            intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (t + (-Real.log |ξ| / (2 * a)))))) =
        lhs from rfl, integral_congr_ae hae_integrand]
    dsimp only [rhs]
    rw [integral_const_mul]
    have hrew_int : (fun ξ : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2) *
          fourierPaper g (ξ * Real.exp (-2 * a * t))) =
        fun ξ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x' : ℝ, F ξ x' := by
      funext ξ
      rw [fourierPaper_apply,
        mul_left_comm (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ),
        ← integral_const_mul]
    rw [hrew_int, integral_const_mul, integral_integral_swap hF_int]
    have hswap_inner : (∫ x' : ℝ, ∫ ξ : ℝ, F ξ x') = ∫ x' : ℝ, g x' * ∫ ξ : ℝ,
        Complex.exp (Complex.I * ((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) * (ξ : ℂ)) *
          Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [F]
      have hexp_arg : Complex.I * (ξ : ℂ) * (x : ℂ) +
          -(Complex.I * (x' : ℂ) * ((ξ * Real.exp (-2 * a * t) : ℝ) : ℂ)) =
          Complex.I * ((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) * (ξ : ℂ) := by push_cast; ring
      rw [mul_assoc, mul_left_comm (Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2)),
        ← mul_assoc (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))), ← Complex.exp_add, hexp_arg]
      ring
    rw [hswap_inner]; ring
  rw [hRHS_eq]
  have hgauss : ∀ x' : ℝ,
      (∫ ξ : ℝ, Complex.exp
          (Complex.I * ((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) * (ξ : ℂ)) *
        Complex.exp (-((β : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) =
      ((Real.pi : ℂ) / (β : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) ^ 2 / (4 * (β : ℂ))) :=
    fun x' ↦ fourierIntegral_gaussian (b := (β : ℂ)) (by simpa using hβ_pos)
      ((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ)
  simp_rw [hgauss]
  have hpiβ : ((Real.pi : ℂ) / (β : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos hβ_pos).le, ← Real.sqrt_eq_rpow]
  have hd_pos : 0 < Real.exp (2 * a * t) - Real.exp (-2 * a * t) := by
    linarith [Real.exp_lt_exp.mpr (by linarith [mul_pos ha ht] : -2 * a * t < 2 * a * t)]
  have hexp_a2 : Real.exp (2 * a * t) = Real.exp (a * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_inv2 : Real.exp (-2 * a * t) = (Real.exp (a * t) ^ 2)⁻¹ := by
    rw [show -2 * a * t = -(2 * a * t) by ring, Real.exp_neg, hexp_a2]
  have hexp_inva : Real.exp (-a * t) = (Real.exp (a * t))⁻¹ := by
    rw [show -a * t = -(a * t) by ring, Real.exp_neg]
  have hexp_4at : Real.exp (-4 * a * t) = (Real.exp (a * t) ^ 4)⁻¹ := by
    rw [show -4 * a * t = -(2 * a * t + 2 * a * t) by ring, Real.exp_neg, Real.exp_add,
      hexp_a2]; ring
  have hpref_real :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a * t) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt (Real.pi / β) =
      Real.sqrt (a / Real.pi) *
        (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) ^ (-(1 / 2 : ℝ)) := by
    have hdiv_eq : Real.pi / β = 4 * a * Real.pi * Real.exp (2 * a * t) /
        (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) := by
      dsimp only [β]
      rw [hexp_4at, hexp_inv2, hexp_a2]
      have he : Real.exp (a * t) ≠ 0 := (Real.exp_pos _).ne'
      have h1 : 1 < Real.exp (a * t) := Real.one_lt_exp_iff.mpr (mul_pos ha ht)
      have hd2 : Real.exp (a * t) ^ 2 - (Real.exp (a * t) ^ 2)⁻¹ ≠ 0 := by
        have h2 : 1 < Real.exp (a * t) ^ 2 := one_lt_pow₀ h1 (by norm_num)
        linarith [inv_lt_one_of_one_lt₀ h2]
      have h4ne : 1 - (Real.exp (a * t) ^ 4)⁻¹ ≠ 0 := by
        linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by norm_num) : 1 < Real.exp (a * t) ^ 4)]
      field_simp [ha.ne', he, hd2, h4ne]
    have hsqrt_num : Real.sqrt (4 * a * Real.pi * Real.exp (a * t) ^ 2) =
        2 * Real.sqrt a * Real.sqrt Real.pi * Real.exp (a * t) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le,
        show 4 * a * Real.pi = 2 ^ 2 * (a * Real.pi) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul ha.le]
      ring
    rw [hdiv_eq, Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity : 0 ≤ 4 * a * Real.pi * Real.exp (2 * a * t)),
      hexp_a2, hsqrt_num, Real.sqrt_div ha.le, Real.sqrt_mul zero_le_two, hexp_inva]
    have h1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have he1 : Real.exp (a * t) ≠ 0 := (Real.exp_pos _).ne'
    have h3 : Real.sqrt (Real.exp (a * t) ^ 2 - Real.exp (-2 * a * t)) ≠ 0 := by
      rw [← hexp_a2]; exact (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [h1, h2, he1, h3]
    rw [Real.sq_sqrt zero_le_two]
  rw [← integral_const_mul]
  have hpoint : (fun x' : ℝ ↦
      Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp ((-a * t : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (g x' * (((Real.pi : ℂ) / (β : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) ^ 2 / (4 * (β : ℂ)))))) =
      fun x' : ℝ ↦ ((mehlerHeatKernel a t x x' * u₀ x' : ℝ) : ℂ) := by
    funext x'
    rw [hpiβ]
    dsimp only [g]
    have hexp_real : a * x ^ 2 / 2 + -(a * x' ^ 2 / 2) -
          (x - x' * Real.exp (-2 * a * t)) ^ 2 / (4 * β) =
        -(a * (Real.exp (a * t) * x - Real.exp (-a * t) * x') ^ 2 /
          (Real.exp (2 * a * t) - Real.exp (-2 * a * t))) + a / 2 * (x ^ 2 - x' ^ 2) := by
      dsimp only [β]
      rw [hexp_inv2, hexp_4at, hexp_a2, hexp_inva]
      have he : Real.exp (a * t) ≠ 0 := (Real.exp_pos _).ne'
      have h1 : 1 < Real.exp (a * t) := Real.one_lt_exp_iff.mpr (mul_pos ha ht)
      have hd1 : 1 - (Real.exp (a * t) ^ 4)⁻¹ ≠ 0 := by
        linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by norm_num) : 1 < Real.exp (a * t) ^ 4)]
      have hd2 : Real.exp (a * t) ^ 2 - (Real.exp (a * t) ^ 2)⁻¹ ≠ 0 := by
        linarith [(one_lt_pow₀ h1 (by norm_num) : 1 < Real.exp (a * t) ^ 2),
          (inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by norm_num) : 1 < Real.exp (a * t) ^ 2))]
      field_simp [ha.ne', he, hd1, hd2]; ring
    have hexp_c : Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) *
          Complex.exp (-(a * x' ^ 2 / 2 : ℝ) : ℂ) *
          Complex.exp (-((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) ^ 2 / (4 * (β : ℂ))) =
        (Real.exp (-(a * (Real.exp (a * t) * x - Real.exp (-a * t) * x') ^ 2 /
          (Real.exp (2 * a * t) - Real.exp (-2 * a * t))) + a / 2 * (x ^ 2 - x' ^ 2)) : ℝ) := by
      rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_exp, ← hexp_real]
      congr 1
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    calc
      Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          Complex.exp ((-a * t : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          (Complex.exp (-(a * x' ^ 2 / 2 : ℝ) : ℂ) * (u₀ x' : ℂ) *
            (((Real.sqrt (Real.pi / β) : ℝ) : ℂ) *
              Complex.exp (-((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) ^ 2 / (4 * (β : ℂ)))))
          = (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a * t) *
                (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / β) : ℝ) : ℂ) *
              (Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) *
                Complex.exp (-(a * x' ^ 2 / 2 : ℝ) : ℂ) *
                Complex.exp (-((x - x' * Real.exp (-2 * a * t) : ℝ) : ℂ) ^ 2 /
                  (4 * (β : ℂ)))) * (u₀ x' : ℂ) := by push_cast; ring
      _ = ((mehlerHeatKernel a t x x' * u₀ x' : ℝ) : ℂ) := by
            rw [hpref_real, hexp_c, mehlerHeatKernel_eq_repaired_44 ha ht x x']
            simp only [Complex.ofReal_mul]
  rw [hpoint, mehlerHeatSol_apply]
  exact (integral_ofReal (𝕜 := ℂ) (f := fun x' ↦ mehlerHeatKernel a t x x' * u₀ x')).symm

/-! ### 2. Derivatives, Gaussian Shift, and Repaired Existence (Theorem 4.2) -/

/-- Time derivative of `mehlerHeatSol a u₀` for `a > 0`, `t > 0`, and `u₀ ∈ C_c(ℝ)`. -/
theorem mehlerHeatSol_hasDerivAt_t {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) (x : ℝ) :
    HasDerivAt (fun s ↦ mehlerHeatSol a u₀ s x)
      (∫ x' : ℝ, deriv (fun s ↦ mehlerHeatKernel a s x x') t * u₀ x') t := by
  simp_rw [mehlerHeatSol_apply]
  have hS : Continuous (fun p : ℝ × ℝ ↦ Real.sinh (2 * a * p.1)) :=
    Real.continuous_sinh.comp (by fun_prop)
  have hC : Continuous (fun p : ℝ × ℝ ↦ Real.cosh (2 * a * p.1)) :=
    Real.continuous_cosh.comp (by fun_prop)
  have hS_ne : ∀ p ∈ Icc (t / 2) (3 * t / 2) ×ˢ tsupport u₀,
      Real.sinh (2 * a * p.1) ≠ 0 := fun p hp ↦
    (sinh_pos_of_pos (mul_pos (by positivity) (by linarith [hp.1.1]))).ne'
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ mehlerHeatKernel a p.1 x p.2)
      (Icc (t / 2) (3 * t / 2) ×ˢ tsupport u₀) :=
    (mehlerHeatKernel_continuousOn_t_x' ha ht x).mono (prod_mono Subset.rfl (subset_univ _))
  let F' : ℝ → ℝ → ℝ := fun s x' ↦ mehlerHeatKernel a s x x' *
    (-a * Real.cosh (2 * a * s) / Real.sinh (2 * a * s) +
      a ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * s) ^ 2 -
      2 * a ^ 2 * x * x' * Real.cosh (2 * a * s) / Real.sinh (2 * a * s) ^ 2)
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Icc (t / 2) (3 * t / 2) ×ˢ tsupport u₀) := by
    refine hF_cont.mul ((ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_))
    · exact ContinuousOn.div ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ -a).continuousOn.mul
        hC.continuousOn) hS.continuousOn hS_ne
    · exact ContinuousOn.div (by fun_prop) (hS.pow 2).continuousOn fun p hp ↦
        pow_ne_zero 2 (hS_ne p hp)
    · exact ContinuousOn.div ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        2 * a ^ 2 * x * p.2).continuousOn.mul hC.continuousOn) (hS.pow 2).continuousOn
        fun p hp ↦ pow_ne_zero 2 (hS_ne p hp)
  have hderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ mehlerHeatKernel a z x p.2) p.1)
        (Icc (t / 2) (3 * t / 2) ×ˢ tsupport u₀) :=
    hF'_cont.congr fun p hp ↦
      (mehlerHeatKernel_hasDerivAt_t ha (by linarith [hp.1.1]) x p.2).deriv
  have hI : Icc (t - t / 2) (t + t / 2) = Icc (t / 2) (3 * t / 2) := by congr 1 <;> ring
  refine hasDerivAt_integral_compactSupport
    (F := fun s x' ↦ mehlerHeatKernel a s x x')
    (F' := fun s x' ↦ deriv (fun z ↦ mehlerHeatKernel a z x x') s)
    (r := t / 2) (by positivity) hu₀_cont hu₀_supp
    (by rw [hI]; exact hF_cont) (by rw [hI]; exact hderiv_cont) fun s hs x' ↦ ?_
  have hs_pos : 0 < s := by linarith [hs.1]
  rw [(mehlerHeatKernel_hasDerivAt_t ha hs_pos x x').deriv]
  exact mehlerHeatKernel_hasDerivAt_t ha hs_pos x x'

/-- First spatial derivative of `mehlerHeatSol a u₀` for `a > 0`, `t > 0`, `u₀ ∈ C_c(ℝ)`. -/
theorem mehlerHeatSol_hasDerivAt_x {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) (y : ℝ) :
    HasDerivAt (mehlerHeatSol a u₀ t)
      (∫ x' : ℝ, deriv (fun z ↦ mehlerHeatKernel a t z x') y * u₀ x') y := by
  have heq : mehlerHeatSol a u₀ t = fun z ↦ ∫ x' : ℝ, mehlerHeatKernel a t z x' * u₀ x' :=
    funext fun z ↦ mehlerHeatSol_apply a u₀ t z
  rw [heq]
  refine hasDerivAt_integral_compactSupport
    (F := fun z x' ↦ mehlerHeatKernel a t z x')
    (F' := fun z x' ↦ deriv (fun w ↦ mehlerHeatKernel a t w x') z)
    one_pos hu₀_cont hu₀_supp (mehlerHeatKernel_continuous_xy ha ht).continuousOn
    (mehlerHeatKernel_deriv_x_continuous ha ht).continuousOn fun s _ x' ↦ ?_
  rw [(mehlerHeatKernel_hasDerivAt_x ha ht s x').deriv]
  exact mehlerHeatKernel_hasDerivAt_x ha ht s x'

/-- Second spatial derivative of `mehlerHeatSol a u₀` for `a > 0`, `t > 0`, `u₀ ∈ C_c(ℝ)`. -/
theorem mehlerHeatSol_hasDerivAt_deriv_x {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) (x : ℝ) :
    HasDerivAt (deriv (mehlerHeatSol a u₀ t))
      (∫ x' : ℝ, deriv (deriv fun z ↦ mehlerHeatKernel a t z x') x * u₀ x') x := by
  have heq : deriv (mehlerHeatSol a u₀ t) =
      fun y ↦ ∫ x' : ℝ, deriv (fun z ↦ mehlerHeatKernel a t z x') y * u₀ x' :=
    funext fun y ↦ (mehlerHeatSol_hasDerivAt_x ha ht hu₀_cont hu₀_supp y).deriv
  rw [heq]
  refine hasDerivAt_integral_compactSupport
    (F := fun z x' ↦ deriv (fun w ↦ mehlerHeatKernel a t w x') z)
    (F' := fun z x' ↦ deriv (deriv fun w ↦ mehlerHeatKernel a t w x') z)
    one_pos hu₀_cont hu₀_supp (mehlerHeatKernel_deriv_x_continuous ha ht).continuousOn
    (mehlerHeatKernel_deriv_deriv_x_continuous ha ht).continuousOn fun s _ x' ↦ ?_
  rw [(mehlerHeatKernel_hasDerivAt_deriv_x ha ht s x').deriv]
  exact mehlerHeatKernel_hasDerivAt_deriv_x ha ht s x'

/-- Continuity of the second spatial derivative of `mehlerHeatSol a u₀` for `a > 0`, `t > 0`. -/
theorem mehlerHeatSol_continuous_deriv_deriv_x {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) :
    Continuous (deriv (deriv (mehlerHeatSol a u₀ t))) := by
  have heq : deriv (deriv (mehlerHeatSol a u₀ t)) =
      fun x ↦ ∫ x' : ℝ, deriv (deriv fun z ↦ mehlerHeatKernel a t z x') x * u₀ x' :=
    funext fun x ↦ (mehlerHeatSol_hasDerivAt_deriv_x ha ht hu₀_cont hu₀_supp x).deriv
  rw [heq]
  exact continuous_integral_compactSupport hu₀_cont hu₀_supp
    (mehlerHeatKernel_deriv_deriv_x_continuous ha ht)

/-- Gaussian-shift representation of `mehlerHeatSol a u₀ t x` (`(4.8)`) for `a > 0`, `t > 0`. -/
theorem mehlerHeatSol_eq_gaussian_shift {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (u₀ : ℝ → ℝ) (x : ℝ) :
    let s := Real.sqrt ((1 - Real.exp (-4 * a * t)) / a)
    mehlerHeatSol a u₀ t x =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (a * t + a * x ^ 2 / 2) *
        ∫ z : ℝ, Real.exp (-z ^ 2) *
          Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
          u₀ (Real.exp (2 * a * t) * (x + s * z)) := by
  intro s
  have h1m_pos : 0 < 1 - Real.exp (-4 * a * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos ha ht]))
  have hscale : 0 < Real.exp (2 * a * t) * s :=
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (div_pos h1m_pos ha))
  let f : ℝ → ℝ := fun x' ↦ mehlerHeatKernel a t x x' * u₀ x'
  have hsub : (∫ z : ℝ, f (Real.exp (2 * a * t) * (x + s * z))) =
      (Real.exp (2 * a * t) * s)⁻¹ * ∫ x' : ℝ, f x' := by
    have h1 : (fun z : ℝ ↦ f (Real.exp (2 * a * t) * (x + s * z))) =
        fun z : ℝ ↦ f ((Real.exp (2 * a * t) * s) * z + Real.exp (2 * a * t) * x) := by
      ext z; congr 1; ring
    rw [h1, Measure.integral_comp_mul_left (fun w ↦ f (w + Real.exp (2 * a * t) * x))
      (Real.exp (2 * a * t) * s), abs_of_pos (inv_pos.mpr hscale), smul_eq_mul,
      integral_add_right_eq_self]
  have hsol : mehlerHeatSol a u₀ t x =
      (Real.exp (2 * a * t) * s) * ∫ z : ℝ, f (Real.exp (2 * a * t) * (x + s * z)) := by
    rw [mehlerHeatSol_apply, hsub, ← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul]
  have hd_pos : 0 < Real.exp (2 * a * t) - Real.exp (-2 * a * t) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [mul_pos ha ht]))
  have hexp_a2 : Real.exp (2 * a * t) = Real.exp (a * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hd_fac : Real.exp (2 * a * t) - Real.exp (-2 * a * t) =
      Real.exp (a * t) ^ 2 * (1 - Real.exp (-4 * a * t)) := by
    rw [show Real.exp (-2 * a * t) = Real.exp (2 * a * t) * Real.exp (-4 * a * t) by
      rw [← Real.exp_add]; congr 1; ring, hexp_a2]; ring
  have hpref : (Real.exp (2 * a * t) * s) *
      (Real.sqrt (a / Real.pi) * (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (a / 2 * x ^ 2)) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (a * t + a * x ^ 2 / 2) := by
    rw [Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow, hd_fac,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_div ha.le,
      show s = Real.sqrt (1 - Real.exp (-4 * a * t)) / Real.sqrt a from
        Real.sqrt_div h1m_pos.le a,
      hexp_a2, show Real.exp (a * t + a * x ^ 2 / 2) =
        Real.exp (a * t) * Real.exp (a / 2 * x ^ 2) by rw [← Real.exp_add]; congr 1; ring]
    have h1 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3 : Real.sqrt (1 - Real.exp (-4 * a * t)) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
    have h4 : Real.exp (a * t) ≠ 0 := (Real.exp_pos _).ne'
    have h3' : ∀ {y : ℝ}, y = -4 * a * t → Real.sqrt (1 - Real.exp y) ≠ 0 := fun hy ↦ hy ▸ h3
    field_simp [h1, h2, h3, h4]; rw [div_self (h3' (by ring))]
  have hrew : (fun z : ℝ ↦ f (Real.exp (2 * a * t) * (x + s * z))) = fun z : ℝ ↦
      (Real.sqrt (a / Real.pi) * (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (a / 2 * x ^ 2)) *
        (Real.exp (-z ^ 2) * Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2) *
          u₀ (Real.exp (2 * a * t) * (x + s * z))) := by
    ext z; dsimp only [f]
    rw [mehlerHeatKernel_eq_repaired_44 ha ht x (Real.exp (2 * a * t) * (x + s * z))]
    have hlin : Real.exp (a * t) * x -
        Real.exp (-a * t) * (Real.exp (2 * a * t) * (x + s * z)) =
        -(Real.exp (a * t) * s * z) := by
      rw [← mul_assoc, show Real.exp (-a * t) * Real.exp (2 * a * t) = Real.exp (a * t) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    have hgauss : a * (Real.exp (a * t) * x -
          Real.exp (-a * t) * (Real.exp (2 * a * t) * (x + s * z))) ^ 2 /
          (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) = z ^ 2 := by
      rw [hlin, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (div_pos h1m_pos ha).le, hd_fac]
      have h1m' : ∀ {y : ℝ}, y = -4 * a * t → 1 - Real.exp y ≠ 0 := fun hy ↦ hy ▸ h1m_pos.ne'
      field_simp [ha.ne', (Real.exp_pos (a * t)).ne', h1m_pos.ne']
      rw [mul_div_cancel_left₀ _ (h1m' (by ring))]
    rw [show Real.exp (-(a * (Real.exp (a * t) * x -
          Real.exp (-a * t) * (Real.exp (2 * a * t) * (x + s * z))) ^ 2 /
          (Real.exp (2 * a * t) - Real.exp (-2 * a * t))) +
          a / 2 * (x ^ 2 - (Real.exp (2 * a * t) * (x + s * z)) ^ 2)) =
        Real.exp (a / 2 * x ^ 2) *
          (Real.exp (-z ^ 2) * Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s * z)) ^ 2)) by
      rw [hgauss, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    ring
  rw [hsol, hrew, integral_const_mul, ← mul_assoc, hpref]

/-- **Repaired Existence (Theorem 4.2)**: For `a > 0` and any continuous compactly supported
initial datum `u₀ : ℝ → ℝ`, the Mehler semigroup solution `mehlerHeatSol a u₀` solves the
harmonic oscillator heat Cauchy problem `(HLᵃ)`. -/
theorem theorem_4_2_repaired_exists {a : ℝ} (ha : 0 < a) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) :
    IsHeatOscSol a u₀ (mehlerHeatSol a u₀) := by
  rw [isHeatOscSol_iff]; refine ⟨?_, ?_, ?_⟩
  · intro t ht x
    exact ⟨(mehlerHeatSol_hasDerivAt_t ha ht hu₀_cont hu₀_supp x).differentiableAt,
      (mehlerHeatSol_hasDerivAt_x ha ht hu₀_cont hu₀_supp x).differentiableAt,
      (mehlerHeatSol_hasDerivAt_deriv_x ha ht hu₀_cont hu₀_supp x).differentiableAt⟩
  · intro t ht x
    rw [(mehlerHeatSol_hasDerivAt_t ha ht hu₀_cont hu₀_supp x).deriv, harmonicOscOpReal_apply,
      (mehlerHeatSol_hasDerivAt_deriv_x ha ht hu₀_cont hu₀_supp x).deriv, mehlerHeatSol_apply,
      ← integral_const_mul]
    have hint1 : Integrable
        (fun x' ↦ deriv (deriv fun z ↦ mehlerHeatKernel a t z x') x * u₀ x') volume :=
      (((mehlerHeatKernel_deriv_deriv_x_continuous ha ht).comp
        (continuous_const.prodMk continuous_id)).mul
        hu₀_cont).integrable_of_hasCompactSupport hu₀_supp.mul_left
    have hint2 : Integrable
        (fun x' ↦ a ^ 2 * x ^ 2 * (mehlerHeatKernel a t x x' * u₀ x')) volume :=
      ((continuous_const.mul (((mehlerHeatKernel_continuous_xy ha ht).comp
        (continuous_const.prodMk continuous_id)).mul
        hu₀_cont)).integrable_of_hasCompactSupport hu₀_supp.mul_left.mul_left)
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    dsimp only; rw [mehlerHeatKernel_pde ha ht x x', harmonicOscOpReal_apply]; ring
  · intro x
    let s : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - Real.exp (-4 * a * t)) / a)
    have hshift : ∀ᶠ t in 𝓝[>] (0 : ℝ), mehlerHeatSol a u₀ t x =
        (Real.sqrt Real.pi)⁻¹ * Real.exp (a * t + a * x ^ 2 / 2) *
          ∫ z : ℝ, Real.exp (-z ^ 2) *
            Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s t * z)) ^ 2) *
            u₀ (Real.exp (2 * a * t) * (x + s t * z)) :=
      Eventually.mono self_mem_nhdsWithin fun t ht ↦ mehlerHeatSol_eq_gaussian_shift ha ht u₀ x
    refine Tendsto.congr' (EventuallyEq.symm hshift) ?_
    obtain ⟨M, hM⟩ := hu₀_supp.isCompact.exists_bound_of_continuousOn hu₀_cont.continuousOn
    have hu₀_bound : ∀ y : ℝ, |u₀ y| ≤ max M 0 := fun y ↦ by
      by_cases hy : y ∈ tsupport u₀
      · exact (hM y hy).trans (le_max_left _ _)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have houter : Tendsto
        (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (a * t + a * x ^ 2 / 2))
        (𝓝[>] 0) (𝓝 ((Real.sqrt Real.pi)⁻¹ * Real.exp (a * x ^ 2 / 2))) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        (Real.sqrt Real.pi)⁻¹ * Real.exp (a * t + a * x ^ 2 / 2)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hs_tend : Tendsto s (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous s := by dsimp only [s]; fun_prop
      simpa [s] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hinner : Tendsto (fun t : ℝ ↦ ∫ z : ℝ, Real.exp (-z ^ 2) *
          Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s t * z)) ^ 2) *
          u₀ (Real.exp (2 * a * t) * (x + s t * z)))
        (𝓝[>] 0) (𝓝 (∫ z : ℝ, Real.exp (-z ^ 2) * Real.exp (-a * x ^ 2 / 2) * u₀ x)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z : ℝ ↦ max M 0 * Real.exp (-z ^ 2)) ?_ ?_
        ((integrable_exp_neg_mul_sq one_pos).const_mul (max M 0) |>.congr
          (Eventually.of_forall fun z ↦ by simp)) ?_
      · exact Eventually.of_forall fun t ↦ (((Real.continuous_exp.comp (by fun_prop)).mul
          (Real.continuous_exp.comp (by fun_prop))).mul
          (hu₀_cont.comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun z ↦ ?_
        have h1 : Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s t * z)) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _)]
        calc
          Real.exp (-z ^ 2) *
              Real.exp (-(a / 2) * (Real.exp (2 * a * t) * (x + s t * z)) ^ 2) *
              |u₀ (Real.exp (2 * a * t) * (x + s t * z))|
              ≤ Real.exp (-z ^ 2) * 1 * max M 0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
                  (hu₀_bound _) (abs_nonneg _) (by positivity)
          _ = max M 0 * Real.exp (-z ^ 2) := by ring
      · refine Eventually.of_forall fun z ↦ ?_
        have he2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * a * t)) (𝓝[>] 0) (𝓝 1) := by
          simpa using ((by fun_prop : Continuous fun t : ℝ ↦
            Real.exp (2 * a * t)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        have harg : Tendsto (fun t : ℝ ↦ Real.exp (2 * a * t) * (x + s t * z))
            (𝓝[>] 0) (𝓝 x) := by
          simpa using he2.mul (tendsto_const_nhds.add (hs_tend.mul tendsto_const_nhds))
        have hg0 : Tendsto (fun t : ℝ ↦ (fun y : ℝ ↦ Real.exp (-(a / 2) * y ^ 2))
              (Real.exp (2 * a * t) * (x + s t * z)))
            (𝓝[>] 0) (𝓝 (Real.exp (-(a / 2) * x ^ 2))) :=
          (by fun_prop : Continuous fun y : ℝ ↦
            Real.exp (-(a / 2) * y ^ 2)).continuousAt.tendsto.comp harg
        have hg : Tendsto (fun t : ℝ ↦ Real.exp (-(a / 2) *
              (Real.exp (2 * a * t) * (x + s t * z)) ^ 2))
            (𝓝[>] 0) (𝓝 (Real.exp (-a * x ^ 2 / 2))) := by
          simpa [show -(a / 2) * x ^ 2 = -a * x ^ 2 / 2 by ring] using hg0
        exact (tendsto_const_nhds.mul hg).mul (hu₀_cont.continuousAt.tendsto.comp harg)
    have hprod := houter.mul hinner
    have heval : (Real.sqrt Real.pi)⁻¹ * Real.exp (a * x ^ 2 / 2) *
        ∫ z : ℝ, Real.exp (-z ^ 2) * Real.exp (-a * x ^ 2 / 2) * u₀ x = u₀ x := by
      simp_rw [mul_assoc, integral_mul_const]
      rw [show ∫ z : ℝ, Real.exp (-z ^ 2) = Real.sqrt Real.pi by simpa using integral_gaussian 1]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hexp : Real.exp (a * x ^ 2 / 2) * Real.exp (-a * x ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show a * x ^ 2 / 2 + -a * x ^ 2 / 2 = 0 by ring, Real.exp_zero]
      calc
        (Real.sqrt Real.pi)⁻¹ * (Real.exp (a * x ^ 2 / 2) *
            (Real.sqrt Real.pi * (Real.exp (-a * x ^ 2 / 2) * u₀ x)))
            = ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) *
                (Real.exp (a * x ^ 2 / 2) * Real.exp (-a * x ^ 2 / 2)) * u₀ x := by ring
        _ = u₀ x := by rw [inv_mul_cancel₀ hpi, hexp, one_mul, one_mul]
    rwa [heval] at hprod

/-- **Intertwining Heat Solution (Theorem 4.1 & Theorem 4.2)**: For `a > 0` and any continuous
compactly supported initial datum `u₀ : ℝ → ℝ`, the real part of the intertwined Dirac heat
evolution `(t, x) ↦ (T⁻¹ {e^{tD} (T u₀)})(x)` solves the harmonic oscillator heat Cauchy problem
`(HLᵃ)`. -/
theorem theorem_4_1_heat_solves {a : ℝ} (ha : 0 < a) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀) :
    IsHeatOscSol a u₀ (fun t x ↦
      (intertwiningTInv a
        (fun X ↦ intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (t + X))
        (fun X ↦ intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (t + X)) x).re) := by
  have heq : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      (intertwiningTInv a
        (fun X ↦ intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (t + X))
        (fun X ↦ intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (t + X)) x).re =
        mehlerHeatSol a u₀ t x := fun {t} ht x ↦ by
    rw [← theorem_4_1_heat ha ht hu₀_cont hu₀_supp x, Complex.ofReal_re]
  obtain ⟨hdiff, hpde, htend⟩ :=
    (isHeatOscSol_iff a u₀ _).mp (theorem_4_2_repaired_exists ha hu₀_cont hu₀_supp)
  have h_ev : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ, (fun s : ℝ ↦
      (intertwiningTInv a
        (fun X ↦ intertwiningT a 1 (fun y ↦ (u₀ y : ℂ)) (s + X))
        (fun X ↦ intertwiningT a (-1) (fun y ↦ (u₀ y : ℂ)) (s + X)) x).re) =ᶠ[𝓝 t]
      fun s ↦ mehlerHeatSol a u₀ s x := fun {_} ht x ↦
    Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s hs ↦ heq hs x
  have h_fun : ∀ {t : ℝ}, 0 < t → (fun y : ℝ ↦
      (intertwiningTInv a
        (fun X ↦ intertwiningT a 1 (fun y' ↦ (u₀ y' : ℂ)) (t + X))
        (fun X ↦ intertwiningT a (-1) (fun y' ↦ (u₀ y' : ℂ)) (t + X)) y).re) =
      fun y ↦ mehlerHeatSol a u₀ t y := fun {_} ht ↦ funext fun y ↦ heq ht y
  refine (isHeatOscSol_iff a u₀ _).mpr ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨(hdiff t ht x).1.congr_of_eventuallyEq (h_ev ht x), ?_, ?_⟩
    · rw [h_fun ht]; exact (hdiff t ht x).2.1
    · rw [h_fun ht]; exact (hdiff t ht x).2.2
  · rw [(h_ev ht x).deriv_eq, h_fun ht, hpde t ht x]
  · refine (htend x).congr' ?_
    exact Eventually.mono self_mem_nhdsWithin fun t ht ↦ (heq ht x).symm

end Papers.arxiv_1209_5572

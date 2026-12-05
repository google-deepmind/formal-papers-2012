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

public import Papers.arxiv_1209_5572.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Section 1–2 Preliminaries, `𝒮_a(ℝ)`, and the Harmonic-Oscillator Intertwining Operator

This module formalizes Sections 1 and 2 of Mohameden and Moustapha (`arXiv:1209.5572v1`):

1. **Fourier and complementary error function preliminaries `(1.7)–(1.10)`**:
   scaling of `fourierPaper`, Gaussian evaluation of `fourierInvPaper` and `fourierPaper`,
   Fourier inversion on `ℝ → ℂ` and `SchwartzMap ℝ ℂ`, and the Tricomi confluent hypergeometric
   identities `Erfc(z) = (1/2) z exp(-z²) U(1, 3/2, z²) = (1/2) exp(-z²) U(1/2, 1/2, z²)`.
2. **Structure and non-vacuity of `𝒮_a(ℝ)`**:
   existence of non-zero elements in `IsSchwartzSa a`, realization of the Gaussian-weighted
   function `x ↦ exp(-a x² / 2) φ(x)` as a Schwartz function `𝓢(ℝ, ℂ)`, and invariance of
   `IsSchwartzSa a` under `harmonicOscOp a`.
3. **Intertwining theorem (Lemma 2.2 and Proposition 2.3)**:
   the conjugation identity `(2.4)`, Fourier-space first-order reduction `(2.5)` and `(2.7)`,
   Lemma 2.2 `(2.2)`, Proposition 2.3 `(2.10)` (`T Lᵃ = D T`) on both `𝒮_a(ℝ)` and `𝒮(ℝ)`,
   and left inversion `T⁻¹ (T₁ φ, T_{-1} φ) = φ`.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - `(1.7)`–`(1.10)`: `fourierPaper_comp_mul`, `fourierInvPaper_gaussian`,
    `fourierPaper_gaussian`, `erfcPaper_eq_tricomiU_one_three_halves`,
    `erfcPaper_eq_tricomiU_half_half`.
  - `𝒮_a(ℝ)` (`main.tex:83`): `isSchwartzSa_nonempty`, `IsSchwartzSa.toSchwartzWeight`,
    `IsSchwartzSa.harmonicOscOp`.
  - `(2.4)`, `(2.5)`, `(2.7)`: `harmonicOscOp_exp_mul`, `fourierPaper_conjugated_osc`,
    `fourier_euler_conjugation`.
  - Lemma 2.2 (`main.tex:110–130`): `lemma_2_2`.
  - Proposition 2.3 (`main.tex:131–138`): `proposition_2_3_sa`, `proposition_2_3_schwartz`,
    `intertwiningTInv_intertwiningT_sa`, `intertwiningTInv_intertwiningT_schwartz`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Section 1 Preliminaries `(1.7)–(1.10)` -/

/-- Scaling property `(1.7)` of the unitary Fourier transform:
`(ℱ f)(α ξ) = α⁻¹ (ℱ (x ↦ f(x / α)))(ξ)` for `α > 0`. -/
theorem fourierPaper_comp_mul (f : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    fourierPaper f (α * ξ) = (α : ℂ)⁻¹ * fourierPaper (fun x ↦ f (x / α)) ξ := by
  rw [fourierPaper_apply, fourierPaper_apply]
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (-(Complex.I * (y : ℂ) * (ξ : ℂ))) * f (y / α)
  have hL :
      (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * ((α * ξ : ℝ) : ℂ))) * f x) =
        ∫ x : ℝ, g (α * x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [mul_div_cancel_left₀ x hα.ne']
    push_cast
    ring_nf
  rw [hL, Measure.integral_comp_mul_left g α, abs_of_pos (inv_pos.mpr hα),
    Complex.real_smul, Complex.ofReal_inv]
  ring

/-- Gaussian inverse Fourier transform `(1.8)`:
`ℱ⁻¹[exp(-s ξ²)](x) = (2s)^{-1/2} exp(-x² / (4s))` for `s > 0`. -/
theorem fourierInvPaper_gaussian {s : ℝ} (hs : 0 < s) (x : ℝ) :
    fourierInvPaper (fun ξ ↦ Complex.exp (-(s * ξ ^ 2 : ℝ) : ℂ)) x =
      ((Real.sqrt (2 * s))⁻¹ : ℂ) * Complex.exp (-(x ^ 2 / (4 * s) : ℝ) : ℂ) := by
  rw [fourierInvPaper_apply]
  have hG := fourierIntegral_gaussian (b := (s : ℂ)) (by simpa using hs) (x : ℂ)
  have hint :
      (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Complex.exp (-(s * ξ ^ 2 : ℝ) : ℂ)) =
        ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          Complex.exp (-(s : ℂ) * (ξ : ℂ) ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    push_cast
    ring_nf
  rw [hint, hG]
  have hpi_s : ((Real.pi : ℂ) / (s : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / s) : ℂ) := by
    rw [← Complex.ofReal_div,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos hs).le, Real.sqrt_eq_rpow]
  have hcoeff : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (Real.sqrt (Real.pi / s) : ℂ) =
      ((Real.sqrt (2 * s))⁻¹ : ℂ) := by
    norm_cast
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul two_pos.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs0 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hpi, hs0, h2]
  rw [hpi_s, ← mul_assoc, hcoeff]
  congr 2
  push_cast
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hs']

/-- Gaussian Fourier transform:
`ℱ[exp(-s x²)](ξ) = (2s)^{-1/2} exp(-ξ² / (4s))` for `s > 0`. -/
theorem fourierPaper_gaussian {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    fourierPaper (fun x ↦ Complex.exp (-(s * x ^ 2 : ℝ) : ℂ)) ξ =
      ((Real.sqrt (2 * s))⁻¹ : ℂ) * Complex.exp (-(ξ ^ 2 / (4 * s) : ℝ) : ℂ) := by
  have h := fourierInvPaper_gaussian hs (-ξ)
  rw [fourierInvPaper_eq_fourierPaper_neg, neg_neg] at h
  simpa only [neg_sq] using h

private lemma integrable_mathlib_fourier_of_fourierPaper {f : ℝ → ℂ}
    (hf : Integrable (fourierPaper f)) : Integrable (𝓕 f) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hcomp : Integrable (fun η : ℝ ↦ fourierPaper f (2 * Real.pi * η)) :=
    hf.comp_mul_left' h2pi
  have heq : 𝓕 f = fun η : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
      fourierPaper f (2 * Real.pi * η) := by
    ext η
    rw [fourierPaper_eq_mathlib_fourier, mul_div_cancel_left₀ η h2pi, ← mul_assoc]
    have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) *
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) = 1 := by
      have h0 : Real.sqrt (2 * Real.pi) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
      exact_mod_cast mul_inv_cancel₀ h0
    rw [hsqrt, one_mul]
  rw [heq]
  exact hcomp.const_mul _

/-- Fourier inversion for `fourierInvPaper (fourierPaper f)` on continuous `L¹` functions with
integrable `fourierPaper f`. -/
theorem fourierInvPaper_fourierPaper_eq {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (h'f : Integrable (fourierPaper f)) :
    fourierInvPaper (fourierPaper f) = f := by
  have hFf : Integrable (𝓕 f) := integrable_mathlib_fourier_of_fourierPaper h'f
  have hinv := hc.fourierInv_fourier_eq hf hFf
  ext x
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have heq1 : fourierInvPaper (fourierPaper f) x =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
          (𝓕 f) (ξ / (2 * Real.pi)) := by
    rw [fourierInvPaper_apply]
    simp_rw [fourierPaper_eq_mathlib_fourier, mul_left_comm (Complex.exp _),
      MeasureTheory.integral_const_mul, ← mul_assoc]
    congr 2
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt h2pi_pos.le]
  let H : ℝ → ℂ := fun η ↦
    Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) * (x : ℂ)) * (𝓕 f) η
  have hsub : (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (𝓕 f) (ξ / (2 * Real.pi))) =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ η : ℝ, H η := by
    have hL : (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
          (𝓕 f) (ξ / (2 * Real.pi))) =
        ∫ ξ : ℝ, H ((2 * Real.pi)⁻¹ * ξ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [H]
      rw [inv_mul_eq_div, mul_div_cancel₀ ξ h2pi_pos.ne']
    rw [hL, Measure.integral_comp_mul_left H (2 * Real.pi)⁻¹,
      inv_inv, abs_of_pos h2pi_pos, Complex.real_smul]
  have hFInv : (∫ η : ℝ, H η) = (𝓕⁻ (𝓕 f)) x := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [H]
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [heq1, hsub, hFInv, ← mul_assoc,
    show ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 from by
      exact_mod_cast inv_mul_cancel₀ h2pi_pos.ne',
    one_mul]
  exact congrFun hinv x

private lemma fourierPaper_fourierInvPaper_eq_comm (f : ℝ → ℂ) :
    fourierPaper (fourierInvPaper f) = fourierInvPaper (fourierPaper f) := by
  ext x
  rw [fourierPaper_apply, fourierInvPaper_apply]
  congr 1
  calc (∫ y : ℝ, Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))) * fourierInvPaper f y)
      = ∫ y : ℝ, Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))) * fourierPaper f (-y) := by
        simp_rw [fourierInvPaper_eq_fourierPaper_neg]
    _ = ∫ y : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * fourierPaper f y := by
        rw [← integral_neg_eq_self]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- Fourier inversion for `fourierPaper (fourierInvPaper f)` on continuous `L¹` functions with
integrable `fourierPaper f`. -/
theorem fourierPaper_fourierInvPaper_eq {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (h'f : Integrable (fourierPaper f)) :
    fourierPaper (fourierInvPaper f) = f := by
  rw [fourierPaper_fourierInvPaper_eq_comm]
  exact fourierInvPaper_fourierPaper_eq hc hf h'f

/-- `fourierPaper f` is integrable whenever `f : SchwartzMap ℝ ℂ`. -/
theorem fourierPaper_schwartz_integrable (f : SchwartzMap ℝ ℂ) : Integrable (fourierPaper f) := by
  have hF : Integrable (𝓕 (f : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hcomp : Integrable (fun ξ : ℝ ↦ (𝓕 (f : ℝ → ℂ)) ((2 * Real.pi)⁻¹ * ξ)) :=
    hF.comp_mul_left' (inv_ne_zero h2pi)
  refine (hcomp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourierPaper_eq_mathlib_fourier, div_eq_inv_mul]

/-- `fourierInvPaper f` is integrable whenever `f : SchwartzMap ℝ ℂ`. -/
theorem fourierInvPaper_schwartz_integrable (f : SchwartzMap ℝ ℂ) :
    Integrable (fourierInvPaper f) := by
  have heq : fourierInvPaper f = fun x : ℝ ↦ fourierPaper f (-x) :=
    funext (fourierInvPaper_eq_fourierPaper_neg f)
  rw [heq]
  exact (fourierPaper_schwartz_integrable f).comp_neg

/-- Fourier inversion `fourierInvPaper (fourierPaper f) = f` on Schwartz functions. -/
theorem fourierInvPaper_fourierPaper_schwartz (f : SchwartzMap ℝ ℂ) :
    fourierInvPaper (fourierPaper f) = f :=
  fourierInvPaper_fourierPaper_eq f.continuous f.integrable (fourierPaper_schwartz_integrable f)

/-- Fourier inversion `fourierPaper (fourierInvPaper f) = f` on Schwartz functions. -/
theorem fourierPaper_fourierInvPaper_schwartz (f : SchwartzMap ℝ ℂ) :
    fourierPaper (fourierInvPaper f) = f :=
  fourierPaper_fourierInvPaper_eq f.continuous f.integrable (fourierPaper_schwartz_integrable f)

/-- First identity in `(1.10)`:
`Erfc(z) = (1/2) z exp(-z²) U(1, 3/2, z²)` for `z > 0`. -/
theorem erfcPaper_eq_tricomiU_one_three_halves {z : ℝ} (hz : 0 < z) :
    (erfcPaper z : ℂ) = (1 / 2 : ℂ) * (z : ℂ) * Complex.exp (-(z ^ 2 : ℝ) : ℂ) *
      Complex.tricomiU 1 (3 / 2 : ℂ) ((z ^ 2 : ℝ) : ℂ) := by
  have hz2 : 0 < ((z ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact sq_pos_of_pos hz
  rw [Complex.tricomiU_eq_kummerU (by norm_num) (3 / 2 : ℂ) hz2, Complex.kummerU_def,
    Complex.Gamma_one, inv_one, one_mul]
  have hreal_int :
      (∫ t in Ioi (0 : ℝ), Complex.exp (-((z ^ 2 : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((1 : ℂ) - 1) *
          (1 + (t : ℂ)) ^ ((3 / 2 : ℂ) - 1 - 1)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    calc (∫ t in Ioi (0 : ℝ), Complex.exp (-((z ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
            (t : ℂ) ^ ((1 : ℂ) - 1) * (1 + (t : ℂ)) ^ ((3 / 2 : ℂ) - 1 - 1))
        = ∫ t in Ioi (0 : ℝ),
            ((Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have h1t : 0 < 1 + t := by linarith
          rw [show (1 : ℂ) - 1 = 0 by ring, Complex.cpow_zero, mul_one,
            show (3 / 2 : ℂ) - 1 - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_one, ← Complex.ofReal_add,
            ← Complex.ofReal_cpow h1t.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      _ = ((∫ t in Ioi (0 : ℝ),
            Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := integral_ofReal
  rw [hreal_int]
  have hreal : erfcPaper z = (1 / 2 : ℝ) * z * Real.exp (-z ^ 2) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) := by
    rw [erfcPaper_apply]
    let φ : ℝ → ℝ := fun t ↦ z * Real.sqrt (1 + t)
    have him : φ '' Ioi 0 = Ioi z := by
      ext s
      simp only [mem_image, mem_Ioi, φ]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hsq : 1 < Real.sqrt (1 + t) := Real.lt_sqrt_of_sq_lt (by linarith)
        nlinarith
      · intro hs
        refine ⟨(s / z) ^ 2 - 1, ?_, ?_⟩
        · have h1 : 1 < s / z := (one_lt_div hz).mpr hs
          nlinarith
        · rw [add_sub_cancel, Real.sqrt_sq (div_pos (hz.trans hs) hz).le,
            mul_div_cancel₀ s hz.ne']
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivWithinAt φ (z / (2 * Real.sqrt (1 + t))) (Ioi 0) t := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [mem_Ioi.mp ht]
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      have hd2 := ((Real.hasDerivAt_sqrt h1t).comp t hd1).const_mul z
      refine hd2.hasDerivWithinAt.congr_deriv ?_
      ring
    have hinj : InjOn φ (Ioi 0) := by
      intro t₁ ht₁ t₂ ht₂ h
      have hsq : Real.sqrt (1 + t₁) = Real.sqrt (1 + t₂) := mul_left_cancel₀ hz.ne' h
      have h12 : 1 + t₁ = 1 + t₂ := (Real.sqrt_inj (by linarith [mem_Ioi.mp ht₁])
        (by linarith [mem_Ioi.mp ht₂])).mp hsq
      linarith
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1t : 0 < 1 + t := by linarith
    have hpos : 0 ≤ z / (2 * Real.sqrt (1 + t)) := by positivity
    rw [smul_eq_mul, abs_of_nonneg hpos,
      show φ t ^ 2 = z ^ 2 * (1 + t) by
        dsimp only [φ]; rw [mul_pow, Real.sq_sqrt h1t.le],
      Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
    have hring : -(z ^ 2 * (1 + t)) = -z ^ 2 + -z ^ 2 * t := by ring
    rw [hring, Real.exp_add]
    ring
  have hc := congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow] using hc

private lemma erfcPaper_integral_half_half {z : ℝ} (hz : 0 < z) :
    erfcPaper z = (1 / (2 * Real.sqrt Real.pi)) * Real.exp (-z ^ 2) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-z ^ 2 * t) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹ := by
  let F : ℝ → ℝ → ℝ := fun w t ↦
    Real.exp (-w ^ 2 * (1 + t)) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹
  let G : ℝ → ℝ := fun w ↦ ∫ t in Ioi (0 : ℝ), F w t
  let F' : ℝ → ℝ → ℝ := fun w t ↦
    -2 * w * Real.exp (-w ^ 2 * (1 + t)) * t ^ (-(1 / 2 : ℝ))
  have hF_meas : ∀ w : ℝ, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
    intro w
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')).mul ?_
    exact (continuousOn_id.const_add 1).inv₀ fun t ht ↦ by dsimp; linarith [mem_Ioi.mp ht]
  have hF'_meas : ∀ w : ℝ, AEStronglyMeasurable (F' w) (volume.restrict (Ioi 0)) := by
    intro w
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((Real.continuous_exp.comp (by fun_prop)).const_mul _).continuousOn.mul
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')
  have hF_int : ∀ {w : ℝ}, 0 < w → IntegrableOn (F w) (Ioi 0) := by
    intro w hw
    have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(w ^ 2 * t)))
        (Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num) (sq_pos_of_pos hw)
    refine (hint0.const_mul (Real.exp (-w ^ 2))).mono' (hF_meas w) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h1t : 1 ≤ 1 + t := by linarith
    have hinv : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hring : -w ^ 2 * (1 + t) = -w ^ 2 + -(w ^ 2 * t) := by ring
    calc F w t = Real.exp (-w ^ 2) * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(w ^ 2 * t))) *
            (1 + t)⁻¹ := by
          dsimp only [F]
          rw [hring, Real.exp_add, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
          ring
      _ ≤ Real.exp (-w ^ 2) * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(w ^ 2 * t))) * 1 := by
          gcongr
      _ = Real.exp (-w ^ 2) * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(w ^ 2 * t))) := mul_one _
  have hG_deriv : ∀ w : ℝ, 0 < w →
      HasDerivAt G (-2 * Real.sqrt Real.pi * Real.exp (-w ^ 2)) w := by
    intro w hw
    let s : Set ℝ := Ioo (w / 2) (3 * w / 2)
    have hs : s ∈ 𝓝 w := Ioo_mem_nhds (by linarith) (by linarith)
    let bound : ℝ → ℝ := fun t ↦
      3 * w * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((w / 2) ^ 2 * t)))
    have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num)
        (sq_pos_of_pos (half_pos hw))).const_mul (3 * w)
    have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ u ∈ s, ‖F' u t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u hu
      have hu1 : w / 2 < u := hu.1
      have hu2 : u < 3 * w / 2 := hu.2
      have hu_pos : 0 < u := lt_trans (half_pos hw) hu1
      have hexp_le : Real.exp (-u ^ 2 * (1 + t)) ≤ Real.exp (-((w / 2) ^ 2 * t)) := by
        apply Real.exp_le_exp.mpr
        have hsq : (w / 2) ^ 2 ≤ u ^ 2 := by nlinarith
        nlinarith
      rw [Real.norm_eq_abs]
      dsimp only [F', bound]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hu_pos,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos ht _),
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
      calc 2 * u * Real.exp (-u ^ 2 * (1 + t)) * t ^ (-(1 / 2 : ℝ))
          = (2 * u) * (Real.exp (-u ^ 2 * (1 + t)) * t ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (3 * w) * (Real.exp (-((w / 2) ^ 2 * t)) * t ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hexp_le (by positivity))
              (by positivity) (by positivity)
        _ = 3 * w * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-((w / 2) ^ 2 * t))) := by ring
    have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ u ∈ s, HasDerivAt (F · t) (F' u t) u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u _
      have hd1 : HasDerivAt (fun r : ℝ ↦ -r ^ 2 * (1 + t)) (-2 * u * (1 + t)) u := by
        have hsq := (hasDerivAt_pow 2 u).neg.mul_const (1 + t)
        refine hsq.congr_deriv ?_
        ring
      have hd2 := ((hd1.exp).mul_const (t ^ (-(1 / 2 : ℝ)))).mul_const (1 + t)⁻¹
      refine hd2.congr_deriv ?_
      have h1t : 1 + t ≠ 0 := by linarith
      dsimp only [F']
      field_simp [h1t]
    have hpair := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Filter.Eventually.of_forall hF_meas) (hF_int hw) (hF'_meas w)
      h_bound hbound_int h_diff
    refine hpair.2.congr_deriv ?_
    let φ : ℝ → ℝ := fun u ↦ u ^ 2
    have him : φ '' Ioi 0 = Ioi 0 := by
      ext t
      simp only [mem_image, mem_Ioi, φ]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos hu
      · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
    have hderiv_φ : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * u) (Ioi 0) u :=
      fun u _ ↦ ((hasDerivAt_pow 2 u).congr_deriv (by ring)).hasDerivWithinAt
    have hinj_φ : InjOn φ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
      dsimp only [φ] at h
      nlinarith [mem_Ioi.mp hu₁, mem_Ioi.mp hu₂,
        mul_self_eq_mul_self_iff.mp (by simpa [sq] using h)]
    have hgauss := integral_gaussian_Ioi (w ^ 2)
    have hsub : (∫ t in Ioi (0 : ℝ), Real.exp (-w ^ 2 * t) * t ^ (-(1 / 2 : ℝ))) =
        Real.sqrt Real.pi / w := by
      rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_φ hinj_φ]
      have heq_u : (∫ u in Ioi (0 : ℝ),
            |2 * u| • (Real.exp (-w ^ 2 * φ u) * (φ u) ^ (-(1 / 2 : ℝ)))) =
          2 * ∫ u in Ioi (0 : ℝ), Real.exp (-w ^ 2 * u ^ 2) := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        dsimp only [φ]
        rw [smul_eq_mul, abs_of_pos (by positivity), Real.rpow_neg (sq_nonneg u),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]
        field_simp [hu.ne']
      rw [heq_u, hgauss, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hw.le]
      ring
    have hpull : (∫ t in Ioi (0 : ℝ), F' w t) = (-2 * w * Real.exp (-w ^ 2)) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-w ^ 2 * t) * t ^ (-(1 / 2 : ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F']
      rw [show -w ^ 2 * (1 + t) = -w ^ 2 + -w ^ 2 * t by ring, Real.exp_add]
      ring
    rw [hpull, hsub]
    field_simp [hw.ne']
  have hG_top : Tendsto G atTop (𝓝 0) := by
    let C : ℝ := ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) (Ioi 0) := by
      simpa using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1)
        (by norm_num) one_pos
    have hupper : ∀ᶠ w : ℝ in atTop, G w ≤ Real.exp (-w ^ 2) * C := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
      have hC_eq : Real.exp (-w ^ 2) * C =
          ∫ t in Ioi (0 : ℝ), Real.exp (-w ^ 2) * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) := by
        rw [MeasureTheory.integral_const_mul]
      rw [hC_eq]
      refine setIntegral_mono_on (hF_int (by linarith)) (hint1.const_mul _) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ ?_
      have hinv : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hw2 : 1 ≤ w ^ 2 := by nlinarith
      have hexp : Real.exp (-w ^ 2 * (1 + t)) ≤ Real.exp (-w ^ 2) * Real.exp (-t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc F w t = Real.exp (-w ^ 2 * (1 + t)) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹ := rfl
        _ ≤ Real.exp (-w ^ 2 * (1 + t)) * t ^ (-(1 / 2 : ℝ)) * 1 := by gcongr
        _ = Real.exp (-w ^ 2 * (1 + t)) * t ^ ((1 / 2 : ℝ) - 1) := by
            rw [mul_one, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
        _ ≤ (Real.exp (-w ^ 2) * Real.exp (-t)) * t ^ ((1 / 2 : ℝ) - 1) := by gcongr
        _ = Real.exp (-w ^ 2) * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) := by ring
    have hlower : ∀ᶠ w : ℝ in atTop, 0 ≤ G w := by
      filter_upwards with w
      exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        dsimp only [F]; positivity
    have hexp_lim : Tendsto (fun w : ℝ ↦ Real.exp (-w ^ 2) * C) atTop (𝓝 0) := by
      have h1 : Tendsto (fun w : ℝ ↦ -w ^ 2) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim hlower hupper
  have hderiv_ici : ∀ w ∈ Ici z, HasDerivAt G (-2 * Real.sqrt Real.pi * Real.exp (-w ^ 2)) w :=
    fun w hw ↦ hG_deriv w (hz.trans_le (mem_Ici.mp hw))
  have hint_deriv : IntegrableOn (fun w : ℝ ↦ -2 * Real.sqrt Real.pi * Real.exp (-w ^ 2))
      (Ioi z) := by
    have hgi : Integrable (fun w : ℝ ↦ Real.exp (-w ^ 2)) := by
      simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
    exact hgi.integrableOn.const_mul (-2 * Real.sqrt Real.pi)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_ici hint_deriv hG_top
  rw [MeasureTheory.integral_const_mul, ← erfcPaper_apply] at hftc
  have hG_z : G z = 2 * Real.sqrt Real.pi * erfcPaper z := by linarith
  have hG_z' : Real.exp (-z ^ 2) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-z ^ 2 * t) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹) = G z := by
    dsimp only [G, F]
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show -z ^ 2 * (1 + t) = -z ^ 2 + -z ^ 2 * t by ring, Real.exp_add]
    ring
  rw [mul_assoc, hG_z', hG_z]
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi0]

/-- Second identity in `(1.10)`:
`Erfc(z) = (1/2) exp(-z²) U(1/2, 1/2, z²)` for `z > 0`. -/
theorem erfcPaper_eq_tricomiU_half_half {z : ℝ} (hz : 0 < z) :
    (erfcPaper z : ℂ) = (1 / 2 : ℂ) * Complex.exp (-(z ^ 2 : ℝ) : ℂ) *
      Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) ((z ^ 2 : ℝ) : ℂ) := by
  have hz2 : 0 < ((z ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact sq_pos_of_pos hz
  rw [Complex.tricomiU_eq_kummerU (by norm_num) (1 / 2 : ℂ) hz2, Complex.kummerU_def,
    Complex.Gamma_one_half_eq]
  have hreal_int :
      (∫ t in Ioi (0 : ℝ), Complex.exp (-((z ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
          (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 + (t : ℂ)) ^ ((1 / 2 : ℂ) - (1 / 2 : ℂ) - 1)) =
        ((∫ t in Ioi (0 : ℝ),
          Real.exp (-z ^ 2 * t) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹ : ℝ) : ℂ) := by
    calc (∫ t in Ioi (0 : ℝ), Complex.exp (-((z ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
            (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 + (t : ℂ)) ^ ((1 / 2 : ℂ) - (1 / 2 : ℂ) - 1))
        = ∫ t in Ioi (0 : ℝ),
            ((Real.exp (-z ^ 2 * t) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹ : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
            show (1 / 2 : ℂ) - (1 / 2 : ℂ) - 1 = (-1 : ℂ) by ring,
            Complex.cpow_neg_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
            ← Complex.ofReal_inv, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_neg,
            ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul]
      _ = ((∫ t in Ioi (0 : ℝ),
            Real.exp (-z ^ 2 * t) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹ : ℝ) : ℂ) := integral_ofReal
  rw [hreal_int]
  have hreal : erfcPaper z = (1 / 2 : ℝ) * Real.exp (-z ^ 2) *
      ((Real.sqrt Real.pi)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-z ^ 2 * t) * t ^ (-(1 / 2 : ℝ)) * (1 + t)⁻¹) := by
    rw [erfcPaper_integral_half_half hz]
    ring
  have hc := congrArg Complex.ofReal hreal
  rw [Real.sqrt_eq_rpow] at hc
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_cpow Real.pi_pos.le] using hc

/-! ### 2. Structure and Non-vacuity of `𝒮_a(ℝ)` -/

private def gaussianWeightSchwartz {a : ℝ} (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  SchwartzMap.gaussian (V := ℝ) (b := ((a / 2 : ℝ) : ℂ)) (by simpa using half_pos ha)

private lemma gaussianWeightSchwartz_apply {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussianWeightSchwartz ha x = Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) := by
  dsimp only [gaussianWeightSchwartz]
  rw [SchwartzMap.gaussian_apply]
  congr 1
  simp only [Real.norm_eq_abs]
  norm_cast
  rw [sq_abs]
  ring

/-- Non-vacuity of `IsSchwartzSa`: for every `a : ℝ`, there exists `φ ∈ 𝒮_a(ℝ)` with
`φ 0 ≠ 0`. -/
theorem isSchwartzSa_nonempty {a : ℝ} : ∃ φ : ℝ → ℂ, IsSchwartzSa a φ ∧ φ 0 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : ℝ → ℂ := fun ξ ↦ (b ξ : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hg_supp : HasCompactSupport g := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let G : SchwartzMap ℝ ℂ := hg_supp.toSchwartzMap hg_smooth
  let ψ : ℝ → ℂ := fourierInvPaper g
  let φ : ℝ → ℂ := fun x ↦ Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) * ψ x
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hψ_eq : ψ = fun x : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      (𝓕⁻ (G : SchwartzMap ℝ ℂ)) (x / (2 * Real.pi)) := by
    ext x
    change fourierInvPaper (G : ℝ → ℂ) x = _
    rw [fourierInvPaper_eq_mathlib_fourierInv, SchwartzMap.fourierInv_coe]
  have hψ_cont : Continuous ψ := by
    rw [hψ_eq]
    exact continuous_const.mul ((𝓕⁻ G).continuous.comp (continuous_id.div_const _))
  have hψ_int : Integrable ψ := by
    rw [hψ_eq]
    have hcomp : Integrable (fun x : ℝ ↦ (𝓕⁻ G) ((2 * Real.pi)⁻¹ * x)) :=
      (𝓕⁻ G).integrable.comp_mul_left' (inv_ne_zero h2pi_pos.ne')
    refine (hcomp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [div_eq_inv_mul]
  have hFψ : fourierPaper (fun x ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) = g := by
    have hw : (fun x ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) = ψ := by
      ext x
      dsimp only [φ]
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hw]
    exact fourierPaper_fourierInvPaper_schwartz G
  refine ⟨φ, (isSchwartzSa_iff a φ).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hwt : Continuous (fun x : ℝ ↦ Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_id.pow 2)).div_const 2))
    exact hwt.mul hψ_cont
  · refine hψ_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [φ]
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · rw [hFψ]; exact hg_smooth
  · rw [hFψ]; exact hg_supp
  · dsimp only [φ, ψ]
    rw [zero_pow two_ne_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      fourierInvPaper_apply]
    have hexp0 : (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ)) * g ξ) =
        ((∫ ξ : ℝ, b ξ : ℝ) : ℂ) := by
      calc (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ)) * g ξ)
          = ∫ ξ : ℝ, ((b ξ : ℝ) : ℂ) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            simp [g]
        _ = ((∫ ξ : ℝ, b ξ : ℝ) : ℂ) := integral_ofReal
    rw [hexp0]
    have hint_b : Integrable (b : ℝ → ℝ) := b.continuous.integrable_of_hasCompactSupport
      b.hasCompactSupport
    have hge2 : (2 : ℝ) ≤ ∫ ξ : ℝ, b ξ := by
      let ind : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1)
      have hind_int : Integrable ind :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc
      have hle : ind ≤ b := fun ξ ↦ by
        dsimp only [ind]
        by_cases hξ : ξ ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem hξ, b.one_of_mem_closedBall]
          simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le, b] using hξ
        · rw [indicator_of_notMem hξ]
          exact b.nonneg
      have hint_ind : ∫ ξ : ℝ, ind ξ = 2 := by
        dsimp only [ind]
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
      calc (2 : ℝ) = ∫ ξ : ℝ, ind ξ := hint_ind.symm
        _ ≤ ∫ ξ : ℝ, b ξ := integral_mono hind_int hint_b hle
    have hsqrt0 : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2pi_pos).ne')
    have hb0 : ((∫ ξ : ℝ, b ξ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    exact mul_ne_zero hsqrt0 hb0

/-- Any `φ ∈ 𝒮_a(ℝ)` has Gaussian-weighted function `x ↦ exp(-a x² / 2) φ(x)` belonging to
`SchwartzMap ℝ ℂ`, with compactly supported Fourier transform. -/
theorem IsSchwartzSa.toSchwartzWeight {a : ℝ} {φ : ℝ → ℂ} (hφ : IsSchwartzSa a φ) :
    ∃ ψ : SchwartzMap ℝ ℂ,
      (∀ x, ψ x = Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) ∧
      HasCompactSupport (fourierPaper ψ) := by
  obtain ⟨hcont, hint, hF_smooth, hF_supp⟩ := (isSchwartzSa_iff a φ).mp hφ
  let w : ℝ → ℂ := fun x ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x
  have hw_cont : Continuous w := by
    dsimp only [w]
    fun_prop
  have hF_int : Integrable (fourierPaper w) :=
    hF_smooth.continuous.integrable_of_hasCompactSupport hF_supp
  have hinv := fourierInvPaper_fourierPaper_eq hw_cont hint hF_int
  let F : SchwartzMap ℝ ℂ := hF_supp.toSchwartzMap hF_smooth
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ x / (2 * Real.pi)
      invFun := fun x ↦ 2 * Real.pi * x
      left_inv := fun x ↦ mul_div_cancel₀ x h2pi_pos.ne'
      right_inv := fun x ↦ mul_div_cancel_left₀ x h2pi_pos.ne'
      map_add' := fun x y ↦ add_div x y (2 * Real.pi)
      map_smul' := fun c x ↦ by simp [smul_eq_mul, mul_div_assoc]
      continuous_toFun := continuous_id.div_const _
      continuous_invFun := continuous_const.mul continuous_id }
  let ψ : SchwartzMap ℝ ℂ :=
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕⁻ F)
  have hcoe : (ψ : ℝ → ℂ) = w := by
    ext x
    have he : e x = x / (2 * Real.pi) := rfl
    have hψx : ψ x = fourierInvPaper F x := by
      dsimp only [ψ]
      rw [smul_apply, smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, he, fourierInvPaper_eq_mathlib_fourierInv,
        SchwartzMap.fourierInv_coe]
    rw [hψx]
    change fourierInvPaper (fourierPaper w) x = w x
    rw [hinv]
  refine ⟨ψ, fun x ↦ congrFun hcoe x, ?_⟩
  rw [hcoe]
  exact hF_supp

/-! ### 3. Section 2: Lemma 2.2, Proposition 2.3, and Left Inversion -/

/-- Conjugation identity `(2.4)`:
`exp(-a x² / 2) Lᵃ (exp(a y² / 2) ψ(y))(x) = ψ''(x) + 2 a x ψ'(x) + a ψ(x)` for `ψ` twice
continuously differentiable at `x`. -/
theorem harmonicOscOp_exp_mul (a : ℝ) {ψ : ℝ → ℂ} {x : ℝ} (hψ : ContDiffAt ℝ 2 ψ x) :
    Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) *
        harmonicOscOp a (fun y ↦ Complex.exp ((a * y ^ 2 / 2 : ℝ) : ℂ) * ψ y) x =
      deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x := by
  let E : ℝ → ℂ := fun y ↦ Complex.exp ((a * y ^ 2 / 2 : ℝ) : ℂ)
  have hE_deriv : ∀ y : ℝ, HasDerivAt E (((a * y : ℝ) : ℂ) * E y) y := by
    intro y
    have hpoly : HasDerivAt (fun r : ℝ ↦ a * r ^ 2 / 2) (a * y) y := by
      have h1 := ((hasDerivAt_pow 2 y).const_mul a).div_const 2
      refine h1.congr_deriv ?_
      ring
    have hd := hpoly.ofReal_comp.cexp
    refine hd.congr_deriv ?_
    dsimp only [E]
    ring
  obtain ⟨u, hu_mem, hu_cd⟩ := hψ.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_mem
  have hball_cd : ContDiffOn ℝ (1 + 1) ψ (Metric.ball x r) := hu_cd.mono hr_sub
  have hball_open : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  have hdiff_on : DifferentiableOn ℝ ψ (Metric.ball x r) :=
    (contDiffOn_succ_iff_deriv_of_isOpen hball_open).mp hball_cd |>.1
  have hd_cd : ContDiffOn ℝ (0 + 1) (deriv ψ) (Metric.ball x r) :=
    (contDiffOn_succ_iff_deriv_of_isOpen hball_open).mp hball_cd |>.2.2
  have hd_diff : DifferentiableAt ℝ (deriv ψ) x :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hball_open).mp hd_cd).1.differentiableAt
      (Metric.ball_mem_nhds x hr_pos)
  have h_ev : deriv (fun y ↦ E y * ψ y) =ᶠ[𝓝 x]
      fun y ↦ E y * (((a * y : ℝ) : ℂ) * ψ y + deriv ψ y) := by
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
    have hψy : DifferentiableAt ℝ ψ y :=
      hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
    have hmul := (hE_deriv y).mul hψy.hasDerivAt
    have hmul_deriv : deriv (fun z ↦ E z * ψ z) y =
        ((a * y : ℝ) : ℂ) * E y * ψ y + E y * deriv ψ y := hmul.deriv
    rw [hmul_deriv]
    ring
  have hderiv_ψ : HasDerivAt ψ (deriv ψ x) x :=
    (hdiff_on.differentiableAt (Metric.ball_mem_nhds x hr_pos)).hasDerivAt
  have hderiv_dψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := hd_diff.hasDerivAt
  have hderiv_lin : HasDerivAt (fun y : ℝ ↦ ((a * y : ℝ) : ℂ)) (a : ℂ) x := by
    have hd := ((hasDerivAt_id x).const_mul a).ofReal_comp
    refine hd.congr_deriv ?_
    simp
  have hderiv_rhs : HasDerivAt (fun y ↦ E y * (((a * y : ℝ) : ℂ) * ψ y + deriv ψ y))
      (((a * x : ℝ) : ℂ) * E x * (((a * x : ℝ) : ℂ) * ψ x + deriv ψ x) +
        E x * ((a : ℂ) * ψ x + ((a * x : ℝ) : ℂ) * deriv ψ x + deriv (deriv ψ) x)) x :=
    (hE_deriv x).mul (((hderiv_lin.mul hderiv_ψ).add hderiv_dψ))
  have hd2 : deriv (deriv (fun y ↦ E y * ψ y)) x =
      E x * (deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x +
        ((a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x + (a : ℂ) * ψ x) := by
    rw [h_ev.deriv_eq, hderiv_rhs.deriv]
    push_cast
    ring
  rw [harmonicOscOp_apply]
  change Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) *
      (deriv (deriv (fun y ↦ E y * ψ y)) x - ((a ^ 2 * x ^ 2 : ℝ) : ℂ) * (E x * ψ x)) = _
  rw [hd2]
  have hcancel : Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * E x = 1 := by
    dsimp only [E]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) *
        (E x * (deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x +
            ((a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x + (a : ℂ) * ψ x) -
          ((a ^ 2 * x ^ 2 : ℝ) : ℂ) * (E x * ψ x))
      = (Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * E x) *
          (deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x) := by ring
    _ = deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x := by
        rw [hcancel, one_mul]

private def oscConjSchwartz (a : ℝ) (ψ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  let dψ : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℝ ℂ ψ
  let d2ψ : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℝ ℂ dψ
  let xdψ : SchwartzMap ℝ ℂ := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) dψ
  d2ψ + (2 * a : ℂ) • xdψ + (a : ℂ) • ψ

private lemma oscConjSchwartz_apply (a : ℝ) (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    oscConjSchwartz a ψ x =
      deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x := by
  dsimp only [oscConjSchwartz]
  rw [add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    SchwartzMap.derivCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul]
  change deriv (deriv ψ) x + (2 * a : ℂ) * ((x : ℂ) * deriv ψ x) + (a : ℂ) * ψ x = _
  ring

private lemma fourierPaper_deriv_schwartz (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    fourierPaper (deriv ψ) ξ = (Complex.I * (ξ : ℂ)) * fourierPaper ψ ξ := by
  have hd_int : Integrable (deriv (ψ : ℝ → ℂ)) := (SchwartzMap.derivCLM ℝ ℂ ψ).integrable
  rw [fourierPaper_eq_mathlib_fourier, Real.fourier_deriv ψ.integrable ψ.differentiable hd_int,
    fourierPaper_eq_mathlib_fourier]
  dsimp only
  rw [smul_eq_mul]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [h2pi]

private lemma hasDerivAt_fourierPaper_schwartz (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    HasDerivAt (fourierPaper ψ)
      (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ) ξ := by
  let xψ : SchwartzMap ℝ ℂ := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) ψ
  have hxψ_coe : (xψ : ℝ → ℂ) = fun x : ℝ ↦ (x : ℂ) * ψ x := by
    ext x
    dsimp only [xψ]
    rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul]
  have hxψ_int : Integrable (fun x : ℝ ↦ x • (ψ : ℝ → ℂ) x) := by
    refine xψ.integrable.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hxψ_coe, Complex.real_smul]
  have hF_deriv := Real.hasDerivAt_fourier ψ.integrable hxψ_int (ξ / (2 * Real.pi))
  have hscale : HasDerivAt (fun η : ℝ ↦ η / (2 * Real.pi)) (2 * Real.pi)⁻¹ ξ := by
    simpa using (hasDerivAt_id ξ).div_const (2 * Real.pi)
  have hcomp := (HasDerivAt.scomp ξ hF_deriv hscale).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply]
    exact fourierPaper_eq_mathlib_fourier ψ η
  · have hint_smul : (𝓕 (fun x : ℝ ↦ (-2 * Real.pi * Complex.I * (x : ℂ)) • ψ x))
          (ξ / (2 * Real.pi)) =
        (-2 * Real.pi * Complex.I : ℂ) *
          (𝓕 (fun x : ℝ ↦ (x : ℂ) * ψ x)) (ξ / (2 * Real.pi)) := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]
      ring
    rw [Complex.real_smul, hint_smul, fourierPaper_eq_mathlib_fourier]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [h2pi]

private lemma deriv_fourierPaper_schwartz (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    deriv (fourierPaper ψ) ξ = -Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ :=
  (hasDerivAt_fourierPaper_schwartz ψ ξ).deriv

private lemma differentiableAt_fourierPaper_schwartz (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    DifferentiableAt ℝ (fourierPaper ψ) ξ :=
  (hasDerivAt_fourierPaper_schwartz ψ ξ).differentiableAt

private lemma integrable_cexp_fourier_mul {g : ℝ → ℂ} (hg : Integrable g) (hg_cont : Continuous g)
    (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * g x) := by
  refine hg.norm.mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp (by fun_prop)).mul hg_cont).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Complex.I * (x : ℂ) * (ξ : ℂ))).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]

/-- Fourier-space conjugation identity `(2.5)` for `ψ : SchwartzMap ℝ ℂ`:
`ℱ[ψ'' + 2 a x ψ' + a ψ](ξ) = -(ξ² + a) (ℱ ψ)(ξ) - 2 a ξ (ℱ ψ)'(ξ)`. -/
theorem fourierPaper_conjugated_osc (a : ℝ) (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    fourierPaper (fun x ↦ deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x) ξ =
      -((ξ ^ 2 + a : ℝ) : ℂ) * fourierPaper ψ ξ -
        ((2 * a * ξ : ℝ) : ℂ) * deriv (fourierPaper ψ) ξ := by
  let dψ : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℝ ℂ ψ
  let d2ψ : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℝ ℂ dψ
  let xdψ : SchwartzMap ℝ ℂ := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) dψ
  let χ : SchwartzMap ℝ ℂ := oscConjSchwartz a ψ
  have hχ_coe : (χ : ℝ → ℂ) =
      fun x ↦ deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x :=
    funext (oscConjSchwartz_apply a ψ)
  rw [← hχ_coe]
  have hlin1 : fourierPaper χ ξ =
      fourierPaper d2ψ ξ + (2 * a : ℂ) * fourierPaper xdψ ξ + (a : ℂ) * fourierPaper ψ ξ := by
    simp only [fourierPaper_apply]
    have h1 := integrable_cexp_fourier_mul d2ψ.integrable d2ψ.continuous ξ
    have h2 := integrable_cexp_fourier_mul ((2 * a : ℂ) • xdψ).integrable
      ((2 * a : ℂ) • xdψ).continuous ξ
    have h3 := integrable_cexp_fourier_mul ((a : ℂ) • ψ).integrable ((a : ℂ) • ψ).continuous ξ
    have h12 : Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) *
          (d2ψ x + ((2 * a : ℂ) • xdψ) x)) := by
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      ring
    have hadd1 : (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * χ x) =
        (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) *
            (d2ψ x + ((2 * a : ℂ) • xdψ) x)) +
          (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * ((a : ℂ) • ψ) x) := by
      rw [← integral_add h12 h3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [χ, oscConjSchwartz, d2ψ, dψ, xdψ]
      rw [add_apply, add_apply]
      ring
    have hadd2 : (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) *
            (d2ψ x + ((2 * a : ℂ) • xdψ) x)) =
        (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * d2ψ x) +
          (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * ((2 * a : ℂ) • xdψ) x) := by
      rw [← integral_add h1 h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    have hsm1 : (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) *
          ((2 * a : ℂ) • xdψ) x) =
        (2 * a : ℂ) * ∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * xdψ x := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_apply, smul_eq_mul]
      ring
    have hsm2 : (∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * ((a : ℂ) • ψ) x) =
        (a : ℂ) * ∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * ψ x := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_apply, smul_eq_mul]
      ring
    rw [hadd1, hadd2, hsm1, hsm2]
    ring
  have hd2_F : fourierPaper d2ψ ξ = -((ξ ^ 2 : ℝ) : ℂ) * fourierPaper ψ ξ := by
    have h1 : (d2ψ : ℝ → ℂ) = deriv (dψ : ℝ → ℂ) := rfl
    have h2 : (dψ : ℝ → ℂ) = deriv (ψ : ℝ → ℂ) := rfl
    rw [h1, fourierPaper_deriv_schwartz dψ ξ, h2, fourierPaper_deriv_schwartz ψ ξ]
    push_cast
    calc Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ) * fourierPaper ψ ξ)
        = (Complex.I * Complex.I) * (ξ : ℂ) ^ 2 * fourierPaper ψ ξ := by ring
      _ = -((ξ : ℂ) ^ 2) * fourierPaper ψ ξ := by rw [Complex.I_mul_I]; ring
  have hxd_F : fourierPaper xdψ ξ = -fourierPaper ψ ξ - (ξ : ℂ) * deriv (fourierPaper ψ) ξ := by
    have hxd_coe : (xdψ : ℝ → ℂ) = fun x : ℝ ↦ (x : ℂ) * (dψ : ℝ → ℂ) x := by
      ext x
      dsimp only [xdψ]
      rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul]
    rw [hxd_coe]
    have hderiv_dψ := deriv_fourierPaper_schwartz dψ ξ
    have hmul : Complex.I * deriv (fourierPaper dψ) ξ =
        fourierPaper (fun x ↦ (x : ℂ) * dψ x) ξ := by
      rw [hderiv_dψ, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [← hmul]
    have hdψ_fn : fourierPaper dψ = fun η : ℝ ↦ (Complex.I * (η : ℂ)) * fourierPaper ψ η := by
      ext η
      have h2 : (dψ : ℝ → ℂ) = deriv (ψ : ℝ → ℂ) := rfl
      rw [h2, fourierPaper_deriv_schwartz ψ η]
    rw [hdψ_fn]
    have hlin : HasDerivAt (fun η : ℝ ↦ Complex.I * (η : ℂ)) Complex.I ξ := by
      simpa using (hasDerivAt_id ξ).ofReal_comp.const_mul Complex.I
    have hprod := hlin.mul (hasDerivAt_fourierPaper_schwartz ψ ξ)
    have hprod_deriv : deriv (fun η : ℝ ↦ Complex.I * (η : ℂ) * fourierPaper ψ η) ξ =
        Complex.I * fourierPaper ψ ξ +
          Complex.I * (ξ : ℂ) * (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ) :=
      hprod.deriv
    rw [hprod_deriv, (hasDerivAt_fourierPaper_schwartz ψ ξ).deriv]
    calc Complex.I * (Complex.I * fourierPaper ψ ξ +
            Complex.I * (ξ : ℂ) * (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ))
        = (Complex.I * Complex.I) * fourierPaper ψ ξ -
            (ξ : ℂ) * (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          have : Complex.I * (Complex.I * (ξ : ℂ)) = -(ξ : ℂ) := by
            rw [← mul_assoc, Complex.I_mul_I]; ring
          rw [this]; ring
      _ = -fourierPaper ψ ξ - (ξ : ℂ) *
            (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ) := by
          rw [Complex.I_mul_I]; ring
  rw [hlin1, hd2_F, hxd_F]
  push_cast
  ring

private lemma hasDerivAt_eulerWeight (a : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (fun η : ℝ ↦ Complex.exp ((η ^ 2 / (4 * a) + Real.log |η| / 2 : ℝ) : ℂ))
      (((ξ / (2 * a) + (2 * ξ)⁻¹ : ℝ) : ℂ) *
        Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ)) ξ := by
  have h1 : HasDerivAt (fun η : ℝ ↦ η ^ 2 / (4 * a)) (ξ / (2 * a)) ξ := by
    have hd := (hasDerivAt_pow 2 ξ).div_const (4 * a)
    refine hd.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun η : ℝ ↦ Real.log |η| / 2) (2 * ξ)⁻¹ ξ := by
    have hlog : HasDerivAt (fun η : ℝ ↦ Real.log |η|) ξ⁻¹ ξ := by
      refine (Real.hasDerivAt_log hξ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ ?_)
      exact Real.log_abs η
    refine (hlog.div_const 2).congr_deriv ?_
    ring
  have hd := (h1.add h2).ofReal_comp.cexp
  refine hd.congr_deriv ?_
  rw [Pi.add_apply, mul_comm]

/-- Fourier Euler-factor conjugation `(2.7)`:
for `a > 0`, `ψ : SchwartzMap ℝ ℂ`, `ξ ≠ 0`,
`exp(ξ² / (4a) + log|ξ|/2) ℱ[ψ'' + 2axψ' + aψ](ξ) = -2aξ d/dξ (exp(ξ²/(4a) + log|ξ|/2) ℱψ(ξ))`.
-/
theorem fourier_euler_conjugation {a : ℝ} (ha : 0 < a) (ψ : SchwartzMap ℝ ℂ) {ξ : ℝ}
    (hξ : ξ ≠ 0) :
    Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
        fourierPaper (fun x ↦ deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x)
          ξ =
      -((2 * a * ξ : ℝ) : ℂ) *
        deriv (fun η ↦ Complex.exp ((η ^ 2 / (4 * a) + Real.log |η| / 2 : ℝ) : ℂ) *
          fourierPaper ψ η) ξ := by
  rw [fourierPaper_conjugated_osc a ψ ξ]
  have hprod := (hasDerivAt_eulerWeight a hξ).mul (hasDerivAt_fourierPaper_schwartz ψ ξ)
  have hderiv_eq :
      deriv (fun η : ℝ ↦ Complex.exp ((η ^ 2 / (4 * a) + Real.log |η| / 2 : ℝ) : ℂ) *
          fourierPaper ψ η) ξ =
        ((ξ / (2 * a) + (2 * ξ)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
            fourierPaper ψ ξ +
          Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
            (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ) :=
    hprod.deriv
  rw [hderiv_eq, (hasDerivAt_fourierPaper_schwartz ψ ξ).deriv]
  have h2a_alg : -((2 * a * ξ : ℝ) : ℂ) * ((ξ / (2 * a) + (2 * ξ)⁻¹ : ℝ) : ℂ) =
      -((ξ ^ 2 + a : ℝ) : ℂ) := by
    push_cast
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hξ0 : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    field_simp [ha0, hξ0]
  calc Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
        (-((ξ ^ 2 + a : ℝ) : ℂ) * fourierPaper ψ ξ -
          ((2 * a * ξ : ℝ) : ℂ) * (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ))
      = Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
          (-((2 * a * ξ : ℝ) : ℂ) * ((ξ / (2 * a) + (2 * ξ)⁻¹ : ℝ) : ℂ) * fourierPaper ψ ξ -
            ((2 * a * ξ : ℝ) : ℂ) * (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ)) := by
          rw [h2a_alg]
    _ = -((2 * a * ξ : ℝ) : ℂ) *
          (((ξ / (2 * a) + (2 * ξ)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
            fourierPaper ψ ξ +
          Complex.exp ((ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
            (-Complex.I * fourierPaper (fun x ↦ (x : ℂ) * ψ x) ξ)) := by ring

/-- Invariance of `𝒮_a(ℝ)` under `harmonicOscOp a` for `a > 0`. -/
theorem IsSchwartzSa.harmonicOscOp {a : ℝ} (_ha : 0 < a) {φ : ℝ → ℂ} (hφ : IsSchwartzSa a φ) :
    IsSchwartzSa a (_root_.Papers.arxiv_1209_5572.harmonicOscOp a φ) := by
  obtain ⟨ψ, hψ_eq, hψ_supp⟩ := hφ.toSchwartzWeight
  have hφ_eq : φ = fun y ↦ Complex.exp ((a * y ^ 2 / 2 : ℝ) : ℂ) * ψ y := by
    ext y
    rw [hψ_eq y, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  let χ : SchwartzMap ℝ ℂ := oscConjSchwartz a ψ
  have hχ_coe : (χ : ℝ → ℂ) =
      fun x ↦ deriv (deriv ψ) x + (2 * a * x : ℂ) * deriv ψ x + (a : ℂ) * ψ x :=
    funext (oscConjSchwartz_apply a ψ)
  have hw_eq : (fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) *
        _root_.Papers.arxiv_1209_5572.harmonicOscOp a φ x) = (χ : ℝ → ℂ) := by
    ext x
    rw [hφ_eq, harmonicOscOp_exp_mul a ((ψ.smooth 2).contDiffAt), hχ_coe]
  have hL_eq : _root_.Papers.arxiv_1209_5572.harmonicOscOp a φ =
      fun x : ℝ ↦ Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) * χ x := by
    ext x
    rw [← hw_eq, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hFψ_smooth : ContDiff ℝ ∞ (fourierPaper ψ) := by
    have heq : fourierPaper ψ = fun ξ : ℝ ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 ψ) (ξ / (2 * Real.pi)) := by
      ext ξ
      rw [fourierPaper_eq_mathlib_fourier, SchwartzMap.fourier_coe]
    rw [heq]
    exact contDiff_const.mul ((𝓕 ψ).smooth'.comp (contDiff_id.div_const _))
  have hFχ_eq : fourierPaper χ = fun ξ : ℝ ↦
      -((ξ ^ 2 + a : ℝ) : ℂ) * fourierPaper ψ ξ -
        ((2 * a * ξ : ℝ) : ℂ) * deriv (fourierPaper ψ) ξ := by
    ext ξ
    rw [hχ_coe, fourierPaper_conjugated_osc a ψ ξ]
  refine (isSchwartzSa_iff a (_root_.Papers.arxiv_1209_5572.harmonicOscOp a φ)).mpr
    ⟨?_, ?_, ?_, ?_⟩
  · rw [hL_eq]
    have hwt : Continuous (fun x : ℝ ↦ Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_id.pow 2)).div_const 2))
    exact hwt.mul χ.continuous
  · rw [hw_eq]
    exact χ.integrable
  · rw [hw_eq, hFχ_eq]
    have hpoly1 : ContDiff ℝ ∞ (fun ξ : ℝ ↦ -((ξ ^ 2 + a : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).add contDiff_const)).neg
    have hpoly2 : ContDiff ℝ ∞ (fun ξ : ℝ ↦ ((2 * a * ξ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact (hpoly1.mul hFψ_smooth).sub (hpoly2.mul hFψ_smooth.deriv')
  · rw [hw_eq, hFχ_eq]
    exact (hψ_supp.mul_left).sub ((hψ_supp.deriv).mul_left)

/-- **Lemma 2.2** `(2.2)` (`main.tex:110–130`):
for `a > 0` and `φ ∈ 𝒮_a(ℝ)`,
`Lᵃ φ(x) = exp(a x² / 2) ℱ⁻¹[exp(-ξ²/(4a) - log|ξ|/2) (-2aξ ∂_ξ)(exp(ξ²/(4a) + log|ξ|/2)
ℱ[e^{-ay²/2} φ](ξ))](x)`. -/
theorem lemma_2_2 {a : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} (hφ : IsSchwartzSa a φ) (x : ℝ) :
    harmonicOscOp a φ x = Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) *
      fourierInvPaper (fun ξ : ℝ ↦
        Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
          (-((2 * a * ξ : ℝ) : ℂ) * deriv (fun η : ℝ ↦
            Complex.exp ((η ^ 2 / (4 * a) + Real.log |η| / 2 : ℝ) : ℂ) *
              fourierPaper (fun y ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) η) ξ)) x := by
  obtain ⟨ψ, hψ_eq, _⟩ := hφ.toSchwartzWeight
  have hφ_eq : φ = fun y ↦ Complex.exp ((a * y ^ 2 / 2 : ℝ) : ℂ) * ψ y := by
    ext y
    rw [hψ_eq y, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  let χ : SchwartzMap ℝ ℂ := oscConjSchwartz a ψ
  have hχ_coe : (χ : ℝ → ℂ) =
      fun y ↦ deriv (deriv ψ) y + (2 * a * y : ℂ) * deriv ψ y + (a : ℂ) * ψ y :=
    funext (oscConjSchwartz_apply a ψ)
  have hconj : Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * harmonicOscOp a φ x = χ x := by
    rw [hφ_eq, harmonicOscOp_exp_mul a ((ψ.smooth 2).contDiffAt), hχ_coe]
  have hinv : χ x = fourierInvPaper (fourierPaper χ) x :=
    congrFun (fourierInvPaper_fourierPaper_schwartz χ).symm x
  have hψ_fn : (fun y : ℝ ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) = (ψ : ℝ → ℂ) :=
    funext fun y ↦ (hψ_eq y).symm
  have hae_ne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
  have hae : (fun ξ : ℝ ↦ Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
        (-((2 * a * ξ : ℝ) : ℂ) * deriv (fun η : ℝ ↦
          Complex.exp ((η ^ 2 / (4 * a) + Real.log |η| / 2 : ℝ) : ℂ) *
            fourierPaper (fun y ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) η) ξ)) =ᵐ[volume]
      fourierPaper χ := by
    filter_upwards [hae_ne] with ξ hξ
    rw [hψ_fn, ← fourier_euler_conjugation ha ψ hξ, ← hχ_coe, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  have hF_eq : fourierInvPaper (fourierPaper χ) x =
      fourierInvPaper (fun ξ : ℝ ↦
        Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
          (-((2 * a * ξ : ℝ) : ℂ) * deriv (fun η : ℝ ↦
            Complex.exp ((η ^ 2 / (4 * a) + Real.log |η| / 2 : ℝ) : ℂ) *
              fourierPaper (fun y ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) η) ξ)) x := by
    rw [fourierInvPaper_apply, fourierInvPaper_apply]
    congr 1
    refine integral_congr_ae (hae.symm.mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢
    rw [hξ]
  calc harmonicOscOp a φ x
      = Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) *
          (Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * harmonicOscOp a φ x) := by
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) * χ x := by rw [hconj]
    _ = _ := by rw [hinv, hF_eq]

private lemma intertwining_eq_of_schwartzWeight {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : |σ| = 1)
    {φ : ℝ → ℂ} (ψ : SchwartzMap ℝ ℂ)
    (hψ_eq : ∀ y : ℝ, ψ y = Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) :
    intertwiningT a σ (harmonicOscOp a φ) = diracOp (intertwiningT a σ φ) := by
  have hφ_eq : φ = fun y ↦ Complex.exp ((a * y ^ 2 / 2 : ℝ) : ℂ) * ψ y := by
    ext y
    rw [hψ_eq y, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hσ_sq : σ ^ 2 = 1 := by
    rw [← sq_abs, hσ, one_pow]
  have hσ_ne : σ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hσ
    norm_num at hσ
  have hbranch_exp : ∀ X : ℝ,
      (σ * Real.exp (-2 * a * X)) ^ 2 / (4 * a) +
        Real.log |σ * Real.exp (-2 * a * X)| / 2 =
      Real.exp (-4 * a * X) / (4 * a) - a * X := by
    intro X
    rw [mul_pow, hσ_sq, one_mul, ← Real.exp_nat_mul, abs_mul, hσ, one_mul,
      abs_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  have hwL : (fun y : ℝ ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * harmonicOscOp a φ y) =
      fun y ↦ deriv (deriv ψ) y + (2 * a * y : ℂ) * deriv ψ y + (a : ℂ) * ψ y := by
    ext y
    rw [hφ_eq, harmonicOscOp_exp_mul a ((ψ.smooth 2).contDiffAt)]
  have hwφ : (fun y : ℝ ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) = (ψ : ℝ → ℂ) :=
    funext fun y ↦ (hψ_eq y).symm
  ext X
  let ξ : ℝ := σ * Real.exp (-2 * a * X)
  have hξ_ne : ξ ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos _).ne'
  let G : ℝ → ℂ := fun η ↦
    Complex.exp ((η ^ 2 / (4 * a) + Real.log |η| / 2 : ℝ) : ℂ) * fourierPaper ψ η
  have hT_eq : intertwiningT a σ φ = fun Y : ℝ ↦ G (σ * Real.exp (-2 * a * Y)) := by
    ext Y
    rw [intertwiningT_apply, hwφ, ← hbranch_exp Y]
  have hG_diff : DifferentiableAt ℝ G ξ :=
    (hasDerivAt_eulerWeight a hξ_ne).differentiableAt.mul
      (differentiableAt_fourierPaper_schwartz ψ ξ)
  have hξ_deriv : HasDerivAt (fun Y : ℝ ↦ σ * Real.exp (-2 * a * Y)) (-2 * a * ξ) X := by
    have hd := ((hasDerivAt_id X).const_mul (-2 * a)).exp.const_mul σ
    refine hd.congr_deriv ?_
    dsimp only [ξ]
    simp only [id_eq]
    ring
  have hchain := (HasDerivAt.scomp X hG_diff.hasDerivAt hξ_deriv).deriv
  rw [intertwiningT_apply, hwL, ← hbranch_exp X,
    fourier_euler_conjugation ha ψ hξ_ne, diracOp_apply, hT_eq]
  change -((2 * a * ξ : ℝ) : ℂ) * deriv G ξ = deriv (G ∘ fun Y : ℝ ↦ σ * Real.exp (-2 * a * Y)) X
  rw [hchain, Complex.real_smul]
  push_cast
  ring

/-- **Proposition 2.3 (on `𝒮_a(ℝ)`)** `(2.10)` (`main.tex:131–138`):
for `a > 0` and `|σ| = 1`, `intertwiningT a σ` intertwines `harmonicOscOp a` and `diracOp` on
`IsSchwartzSa a`. -/
theorem proposition_2_3_sa {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : |σ| = 1) :
    IsIntertwiningOperator (intertwiningT a σ) (harmonicOscOp a) diracOp
      {φ | IsSchwartzSa a φ} := by
  rw [isIntertwiningOperator_iff]
  intro φ hφ
  obtain ⟨ψ, hψ_eq, _⟩ := hφ.toSchwartzWeight
  exact intertwining_eq_of_schwartzWeight ha hσ ψ hψ_eq

/-- **Proposition 2.3 (on `𝒮(ℝ)`)** `(2.10)` (`main.tex:131–138`):
for `a > 0` and `|σ| = 1`, `intertwiningT a σ` intertwines `harmonicOscOp a` and `diracOp` on
Schwartz functions `SchwartzMap ℝ ℂ`. -/
theorem proposition_2_3_schwartz {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : |σ| = 1) :
    IsIntertwiningOperator (intertwiningT a σ) (harmonicOscOp a) diracOp
      {φ | ∃ f : SchwartzMap ℝ ℂ, φ = (f : ℝ → ℂ)} := by
  rw [isIntertwiningOperator_iff]
  rintro φ ⟨f, rfl⟩
  let ψ : SchwartzMap ℝ ℂ :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (gaussianWeightSchwartz ha) f
  refine intertwining_eq_of_schwartzWeight ha hσ ψ fun y ↦ ?_
  dsimp only [ψ]
  rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
    gaussianWeightSchwartz_apply ha y]

private lemma intertwiningTInv_intertwiningT_of_schwartzWeight {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (ψ : SchwartzMap ℝ ℂ)
    (hψ_eq : ∀ y : ℝ, ψ y = Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) (x : ℝ) :
    intertwiningTInv a (intertwiningT a 1 φ) (intertwiningT a (-1) φ) x = φ x := by
  have hwφ : (fun y : ℝ ↦ Complex.exp (-(a * y ^ 2 / 2 : ℝ) : ℂ) * φ y) = (ψ : ℝ → ℂ) :=
    funext fun y ↦ (hψ_eq y).symm
  have hae_ne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
  have hae : (fun ξ : ℝ ↦
        if ξ = 0 then 0
        else Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
          (if 0 < ξ then intertwiningT a 1 φ (-Real.log |ξ| / (2 * a))
           else intertwiningT a (-1) φ (-Real.log |ξ| / (2 * a)))) =ᵐ[volume]
      fourierPaper ψ := by
    filter_upwards [hae_ne] with ξ hξ
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
    set X : ℝ := -Real.log |ξ| / (2 * a)
    have hlog_exp : Real.exp (-2 * a * X) = |ξ| := by
      have hexp : -2 * a * X = Real.log |ξ| := by
        dsimp only [X]
        field_simp [ha.ne']
      rw [hexp, Real.exp_log (abs_pos.mpr hξ)]
    have hexp4 : Real.exp (-4 * a * X) / (4 * a) - a * X =
        ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 := by
      rw [show -4 * a * X = -2 * a * X + -2 * a * X by ring, Real.exp_add, hlog_exp, ← sq,
        sq_abs]
      dsimp only [X]
      field_simp [ha.ne']
      ring
    by_cases hpos : 0 < ξ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, intertwiningT_apply, hwφ, one_mul,
        hlog_exp, hexp4, abs_of_pos hpos, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul]
    · have hneg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hξ
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos, intertwiningT_apply, hwφ, hlog_exp,
        hexp4, abs_of_neg hneg, show (-1 : ℝ) * (-ξ) = ξ by ring, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [intertwiningTInv_apply]
  have hF_int : fourierInvPaper (fun ξ : ℝ ↦
        if ξ = 0 then 0
        else Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
          (if 0 < ξ then intertwiningT a 1 φ (-Real.log |ξ| / (2 * a))
           else intertwiningT a (-1) φ (-Real.log |ξ| / (2 * a)))) x =
      fourierInvPaper (fourierPaper ψ) x := by
    rw [fourierInvPaper_apply, fourierInvPaper_apply]
    congr 1
    refine integral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢
    rw [hξ]
  rw [hF_int, congrFun (fourierInvPaper_fourierPaper_schwartz ψ) x, hψ_eq x, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Left inversion of the intertwining operator on `𝒮_a(ℝ)`:
`T⁻¹ (T₁ φ, T_{-1} φ)(x) = φ(x)` for `a > 0` and `φ ∈ 𝒮_a(ℝ)`. -/
theorem intertwiningTInv_intertwiningT_sa {a : ℝ} (ha : 0 < a) {φ : ℝ → ℂ}
    (hφ : IsSchwartzSa a φ) (x : ℝ) :
    intertwiningTInv a (intertwiningT a 1 φ) (intertwiningT a (-1) φ) x = φ x := by
  obtain ⟨ψ, hψ_eq, _⟩ := hφ.toSchwartzWeight
  exact intertwiningTInv_intertwiningT_of_schwartzWeight ha ψ hψ_eq x

/-- Left inversion of the intertwining operator on `𝒮(ℝ)`:
`T⁻¹ (T₁ f, T_{-1} f)(x) = f(x)` for `a > 0` and `f : SchwartzMap ℝ ℂ`. -/
theorem intertwiningTInv_intertwiningT_schwartz {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    intertwiningTInv a (intertwiningT a 1 f) (intertwiningT a (-1) f) x = f x := by
  let ψ : SchwartzMap ℝ ℂ :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (gaussianWeightSchwartz ha) f
  refine intertwiningTInv_intertwiningT_of_schwartzWeight ha ψ (fun y ↦ ?_) x
  dsimp only [ψ]
  rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
    gaussianWeightSchwartz_apply ha y]

end Papers.arxiv_1209_5572

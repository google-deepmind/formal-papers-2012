module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "Two New Zeta Constants:
   Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function",
   arXiv:1207.1126v1, https://arxiv.org/abs/1207.1126v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Abel–Plana Integral Representation of the Riemann Zeta Function

This module formalizes the Abel–Plana integral representation of the Riemann zeta function from
Section 1.1.5 of Stephen Crowley's preprint *Two New Zeta Constants: Fractal String, Continued
Fraction, and Hypergeometric Aspects of the Riemann Zeta Function* (`arXiv:1207.1126v1`):
$$\zeta(t) = \frac{1}{2} + \frac{1}{t - 1} +
  2 \int_0^\infty \frac{\sin(t \arctan s)\,(1 + s^2)^{-t/2}}{e^{2\pi s} - 1}\,ds
  \qquad (t \ne 1),$$
together with its specialization at $t = 0$ giving $\zeta(0) = -\frac{1}{2}$ and a Lean
counterexample witnessing the typographical $s$-for-$t$ substitution in the preprint's displayed
integrand.

## Main declarations

* `Papers.arxiv_1207_1126.abelPlanaIntegrand`, `Papers.arxiv_1207_1126.abelPlanaIntegrand_def`,
  `Papers.arxiv_1207_1126.abelPlanaIntegrand_zero`,
  `Papers.arxiv_1207_1126.abelPlanaIntegrand_ofReal`:
  the Abel–Plana integrand and its algebraic specializations.
* `Papers.arxiv_1207_1126.abelPlanaIntegrand_integrableOn`,
  `Papers.arxiv_1207_1126.abel_plana_differentiable`:
  uniform exponential domination on compact balls and entire differentiability in `t : ℂ`.
* `Papers.arxiv_1207_1126.riemannZeta_eq_abelPlana`,
  `Papers.arxiv_1207_1126.riemannZeta_zero_abelPlana`:
  analytic continuation of the Abel–Plana identity to all `t ≠ 1` and specialization at `t = 0`.
* `Papers.arxiv_1207_1126.abelPlana_s_for_t_integral_pos`,
  `Papers.arxiv_1207_1126.riemannZeta_zero_ne_abelPlana_s_for_t`: strict positivity of the printed
  `s`-for-`t` integral and resulting inequality against `ζ(0) = -1 / 2`.

## Source correspondence

* `TwoNewZetaConstants.tex`, Section 1.1.5, Eq (28):
  `abelPlanaIntegrand`, `riemannZeta_eq_abelPlana`, `riemannZeta_zero_abelPlana`,
  `abelPlana_s_for_t_integral_pos`, `riemannZeta_zero_ne_abelPlana_s_for_t`.

## Formalization notes

* In Section 1.1.5, Eq (28), the displayed Abel–Plana integrand writes `s` in place of `t`,
  printing `\sin(s \arctan(s)) (1 + s^2)^{-s/2}` instead of `\sin(t \arctan(s)) (1 + s^2)^{-t/2}`.
  Because the `s`-for-`t` integral on `(0, ∞)` is strictly positive
  (`abelPlana_s_for_t_integral_pos`), the literal printed expression differs from `ζ(0) = -1 / 2`
  (`riemannZeta_zero_ne_abelPlana_s_for_t`).
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Filter MeasureTheory Set
open scoped Topology

/-- The Abel–Plana integrand for the Riemann zeta function:
`Complex.sin (t * Real.arctan s) * (1 + s ^ 2) ^ (-t / 2) / (Real.exp (2 * Real.pi * s) - 1)`. -/
noncomputable def abelPlanaIntegrand (t : ℂ) (s : ℝ) : ℂ :=
  Complex.sin (t * (Real.arctan s : ℂ)) * (1 + (s : ℂ) ^ 2) ^ (-t / 2) /
    ((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ)

/-- Definitional unfolding of `abelPlanaIntegrand`. -/
theorem abelPlanaIntegrand_def (t : ℂ) (s : ℝ) :
    abelPlanaIntegrand t s =
      Complex.sin (t * (Real.arctan s : ℂ)) * (1 + (s : ℂ) ^ 2) ^ (-t / 2) /
        ((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ) :=
  rfl

/-- At `t = 0`, `abelPlanaIntegrand 0 s = 0`. -/
@[simp, grind =]
theorem abelPlanaIntegrand_zero (s : ℝ) : abelPlanaIntegrand 0 s = 0 := by
  simp [abelPlanaIntegrand_def]

/-- Real specialization of `abelPlanaIntegrand`. -/
theorem abelPlanaIntegrand_ofReal (t s : ℝ) :
    abelPlanaIntegrand (t : ℂ) s =
      ((Real.sin (t * Real.arctan s) * (1 + s ^ 2) ^ (-t / 2) /
        (Real.exp (2 * Real.pi * s) - 1) : ℝ) : ℂ) := by
  rw [abelPlanaIntegrand_def]
  have h1 : (1 + (s : ℂ) ^ 2) ^ (-(t : ℂ) / 2) =
      (((1 + s ^ 2) ^ (-t / 2) : ℝ) : ℂ) := by
    rw [show (1 + (s : ℂ) ^ 2) = (((1 + s ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      show -(t : ℂ) / 2 = (((-t / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, h1]
  push_cast
  rfl

/-! ### Elementary Exponential, Trigonometric, and Gamma Laplace Lemmas -/

private lemma two_mul_le_exp_sub_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    2 * y ≤ Real.exp y - Real.exp (-y) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
  have hf_cont : Continuous f := by fun_prop
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (Real.exp u + Real.exp (-u) - 2) u := fun u ↦ by
    have h1 := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have h3 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
      (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
    rw [(hf_deriv u).deriv]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hid : Real.exp u + Real.exp (-u) - 2 = (Real.exp u - 1) ^ 2 / Real.exp u := by
      rw [Real.exp_neg]
      field_simp [hexp_pos.ne']
      ring
    rw [hid]
    positivity
  have hle : f 0 ≤ f y := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at hle
  linarith

private lemma abel_plana_exp_sub_one_bound {s : ℝ} (hs : 0 < s) :
    (Real.exp (2 * Real.pi * s) - 1)⁻¹ ≤ Real.exp (-(Real.pi * s)) / (2 * Real.pi * s) := by
  have hpi_s : 0 ≤ Real.pi * s := by positivity
  have hsinh := two_mul_le_exp_sub_exp_neg hpi_s
  have hprod : 2 * Real.pi * s * Real.exp (Real.pi * s) ≤ Real.exp (2 * Real.pi * s) - 1 := by
    have heq : Real.exp (2 * Real.pi * s) - 1 =
        Real.exp (Real.pi * s) * (Real.exp (Real.pi * s) - Real.exp (-(Real.pi * s))) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1
      · congr 1; ring
      · rw [add_neg_cancel, Real.exp_zero]
    rw [heq, mul_comm (2 * Real.pi * s)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith
  have hden_pos : 0 < 2 * Real.pi * s * Real.exp (Real.pi * s) := by positivity
  have hinv := inv_anti₀ hden_pos hprod
  refine hinv.trans_eq ?_
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos _).ne', (by positivity : 2 * Real.pi * s ≠ 0)]

private lemma norm_complex_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have hcos : Complex.cos w = (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2 :=
    rfl
  rw [hcos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, mul_zero, Complex.neg_im,
      Complex.I_im, mul_one, zero_sub, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / ‖(2 : ℂ)‖ := norm_div _ _
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        rw [Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by gcongr
    _ = Real.exp |w.im| := by ring

private lemma norm_complex_sin_le_mul_exp (w : ℂ) :
    ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp |w.im| := by
  let f : ℝ → ℂ := fun t ↦ Complex.sin ((t : ℂ) * w)
  let f' : ℝ → ℂ := fun t ↦ Complex.cos ((t : ℂ) * w) * w
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have hcomp : HasDerivAt (fun z : ℂ ↦ Complex.sin (z * w)) (Complex.cos ((t : ℂ) * w) * w)
        (t : ℂ) := by
      have hmul : HasDerivAt (fun z : ℂ ↦ z * w) (1 * w) (t : ℂ) :=
        (hasDerivAt_id (t : ℂ)).mul_const w
      simpa [Function.comp_def, one_mul] using
        (Complex.hasDerivAt_sin ((t : ℂ) * w)).comp (t : ℂ) hmul
    exact hcomp.comp_ofReal
  have hf'_cont : Continuous f' := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hf_deriv t) (hf'_cont.intervalIntegrable 0 1)
  have hsin : Complex.sin w = ∫ t in (0 : ℝ)..1, f' t := by
    rw [hftc]
    simp [f]
  rw [hsin]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ ‖w‖ * Real.exp |w.im| := fun t ht ↦ by
    dsimp [f']
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    refine (norm_complex_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    have him : ((t : ℂ) * w).im = t * w.im := by simp
    rw [him, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg w.im) ht.2
  calc ‖∫ t in (0 : ℝ)..1, f' t‖
      ≤ (‖w‖ * Real.exp |w.im|) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hbd t (Set.Ioc_subset_Icc_self ht))
    _ = ‖w‖ * Real.exp |w.im| := by norm_num

private lemma abel_plana_poly_exp_bound (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s ^ 2) ^ N * Real.exp (-Real.pi * s) ≤
      (((2 * N).factorial : ℝ) / (Real.pi / 2) ^ (2 * N) * Real.exp (Real.pi / 2)) *
        Real.exp (-(Real.pi / 2) * s) := by
  have h1s : 1 + s ^ 2 ≤ (1 + s) ^ 2 := by nlinarith
  have hpow1 : (1 + s ^ 2) ^ N ≤ (1 + s) ^ (2 * N) := by
    calc (1 + s ^ 2) ^ N ≤ ((1 + s) ^ 2) ^ N := by gcongr
      _ = (1 + s) ^ (2 * N) := by rw [← pow_mul, mul_comm]
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hu : 0 ≤ (Real.pi / 2) * (1 + s) := by positivity
  have htay := Real.pow_div_factorial_le_exp ((Real.pi / 2) * (1 + s)) hu (2 * N)
  have hfac : (1 + s) ^ (2 * N) ≤
      ((2 * N).factorial : ℝ) / (Real.pi / 2) ^ (2 * N) *
        Real.exp ((Real.pi / 2) * (1 + s)) := by
    rw [mul_pow] at htay
    have hpos_fac : (0 : ℝ) < ((2 * N).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (2 * N))
    have h1 : (Real.pi / 2) ^ (2 * N) * (1 + s) ^ (2 * N) ≤
        Real.exp ((Real.pi / 2) * (1 + s)) * ((2 * N).factorial : ℝ) :=
      (div_le_iff₀ hpos_fac).mp htay
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpi2 (2 * N))]
    linarith
  have hexp_split : Real.exp ((Real.pi / 2) * (1 + s)) * Real.exp (-Real.pi * s) =
      Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (1 + s ^ 2) ^ N * Real.exp (-Real.pi * s)
      ≤ (1 + s) ^ (2 * N) * Real.exp (-Real.pi * s) := by
        exact mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
    _ ≤ (((2 * N).factorial : ℝ) / (Real.pi / 2) ^ (2 * N) *
          Real.exp ((Real.pi / 2) * (1 + s))) * Real.exp (-Real.pi * s) := by
        exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = (((2 * N).factorial : ℝ) / (Real.pi / 2) ^ (2 * N) * Real.exp (Real.pi / 2)) *
          Real.exp (-(Real.pi / 2) * s) := by
        rw [mul_assoc, hexp_split]; ring

/-! ### Complex Gamma Laplace Transform and Real Abel–Plana Identity -/

private lemma integral_rpow_mul_cexp_neg_mul_Ioi {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((t : ℂ) - 1) * Complex.exp (-w * (u : ℂ)) =
      w ^ (-(t : ℂ)) * (Real.Gamma t : ℂ) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      simp only [zero_mul, sub_zero, zero_add, hab, one_mul]
      exact hy
    · nlinarith
  let F : ℂ → ℝ → ℂ := fun z u ↦ (u : ℂ) ^ ((t : ℂ) - 1) * Complex.exp (-z * (u : ℂ))
  let f : ℂ → ℂ := fun z ↦ ∫ u in Ioi (0 : ℝ), F z u
  let g : ℂ → ℂ := fun z ↦ z ^ (-(t : ℂ)) * (Real.Gamma t : ℂ)
  have hF_int : ∀ z ∈ U, IntegrableOn (F z) (Ioi (0 : ℝ)) := fun z hz ↦ by
    have hz_pos : 0 < z.re := hz
    have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ht hz_pos
    have hmeas : AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ ((t : ℂ) - 1)) u :=
        ((continuousAt_cpow_const (Or.inl (by simpa using hu))).comp
          Complex.continuous_ofReal.continuousAt)
      have hexp : ContinuousAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) u := by fun_prop
      exact (hcp.mul hexp).continuousWithinAt
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
  have hf_diff : DifferentiableOn ℂ f U := fun z₀ (hz₀ : 0 < z₀.re) ↦ by
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀
    let bound : ℝ → ℝ := fun u ↦ u ^ t * Real.exp (-(r * u))
    have hbound : IntegrableOn bound (Ioi (0 : ℝ)) := by
      simpa [bound] using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := t + 1)
        (by linarith) hr
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := by
      filter_upwards [hU_open.mem_nhds hz₀] with z hz
      exact (hF_int z hz).aestronglyMeasurable
    let F' : ℂ → ℝ → ℂ :=
      fun z u ↦ -(u : ℂ) * ((u : ℂ) ^ ((t : ℂ) - 1) * Complex.exp (-z * (u : ℂ)))
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ ((t : ℂ) - 1)) u :=
        ((continuousAt_cpow_const (Or.inl (by simpa using hu))).comp
          Complex.continuous_ofReal.continuousAt)
      have hrest : ContinuousAt (fun x : ℝ ↦ -(x : ℂ)) u := by fun_prop
      have hexp : ContinuousAt (fun x : ℝ ↦ Complex.exp (-z₀ * (x : ℂ))) u := by fun_prop
      exact (hrest.mul (hcp.mul hexp)).continuousWithinAt
    have h_bound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
        ∀ z ∈ Metric.ball z₀ r, ‖F' z u‖ ≤ bound u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
      have hdist : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have hre : r ≤ z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa using Complex.abs_re_le_norm (z - z₀)
        have h2 := (abs_le.mp h1).1
        have hr_def : r = z₀.re / 2 := rfl
        linarith
      dsimp [F', bound]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu,
        norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
      have hpow : u * u ^ (t - 1) = u ^ t := by
        calc u * u ^ (t - 1) = u ^ (1 : ℝ) * u ^ (t - 1) := by rw [Real.rpow_one]
          _ = u ^ (1 + (t - 1)) := (Real.rpow_add hu 1 (t - 1)).symm
          _ = u ^ t := by congr 1; ring
      rw [← mul_assoc, hpow]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hre hu.le)))
        (Real.rpow_nonneg hu.le _)
    have h_diff : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
        ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · u) (F' z u) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ z _
      have hexp : HasDerivAt (fun w' : ℂ ↦ Complex.exp (-w' * (u : ℂ)))
          (-(u : ℂ) * Complex.exp (-z * (u : ℂ))) z := by
        have hlin : HasDerivAt (fun w' : ℂ ↦ -w' * (u : ℂ)) (-(u : ℂ)) z := by
          simpa using ((hasDerivAt_id z).neg.mul_const (u : ℂ))
        simpa [Function.comp_def, mul_comm] using
          (Complex.hasDerivAt_exp (-z * (u : ℂ))).comp z hlin
      simpa [F, F', mul_left_comm, mul_assoc] using hexp.const_mul ((u : ℂ) ^ ((t : ℂ) - 1))
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hr) hF_meas (hF_int z₀ hz₀) hF'_meas h_bound hbound h_diff).2
    exact hderiv.differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := fun z₀ (hz₀ : 0 < z₀.re) ↦ by
    have hdc : HasDerivAt (fun z : ℂ ↦ z ^ (-(t : ℂ))) _ z₀ :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl hz₀)).hasDerivAt
    exact (hdc.differentiableAt.mul_const (Real.Gamma t : ℂ)).differentiableWithinAt
  have hf_ana : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
  have hg_ana : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, 0 < r → f (r : ℂ) = g (r : ℂ) := fun r hr ↦ by
    have hint_r : f (r : ℂ) =
        ((∫ u in Ioi (0 : ℝ), u ^ (t - 1) * Real.exp (-(r * u)) : ℝ) : ℂ) := by
      dsimp [f, F]
      have hpt : EqOn (fun u : ℝ ↦ (u : ℂ) ^ ((t : ℂ) - 1) * Complex.exp (-(r : ℂ) * (u : ℂ)))
          (fun u : ℝ ↦ ((u ^ (t - 1) * Real.exp (-(r * u)) : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
        fun u (hu : 0 < u) ↦ by
          dsimp only
          rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow hu.le,
            show -(r : ℂ) * (u : ℂ) = ((-(r * u) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_complex_ofReal]
    rw [hint_r, Real.integral_rpow_mul_exp_neg_mul_Ioi ht hr]
    dsimp [g]
    rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
      show (-(t : ℂ)) = ((-t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le, ← Complex.ofReal_mul]
  let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    · refine Eventually.of_forall fun n ↦ ?_
      simp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro S hS
    have hEv : ∀ᶠ n in atTop, seq n ∈ S := hseq_tend hS
    obtain ⟨n, hn⟩ := hEv.exists
    refine ⟨seq n, hn, hreal _ (by positivity)⟩
  exact hf_ana.eqOn_of_preconnected_of_frequently_eq hg_ana hU_conv.isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hfreq hw

private lemma cpow_one_add_mul_I_neg (t s : ℝ) :
    ((1 : ℂ) + (s : ℂ) * Complex.I) ^ (-(t : ℂ)) =
      (((1 + s ^ 2) ^ (-t / 2) : ℝ) : ℂ) *
        Complex.exp (-(t * Real.arctan s : ℝ) * Complex.I) := by
  let w : ℂ := 1 + (s : ℂ) * Complex.I
  have hw_re : 0 < w.re := by simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hnorm : ‖w‖ = Real.sqrt (1 + s ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [w, pow_two]
  have harg : Complex.arg w = Real.arctan s := by
    rw [Complex.arg_of_re_nonneg hw_re.le, hnorm, Real.arctan_eq_arcsin]
    simp [w]
  have hlog : Complex.log w = (Real.log (Real.sqrt (1 + s ^ 2)) : ℂ) +
      (Real.arctan s : ℂ) * Complex.I := by
    rw [Complex.log, hnorm, harg]
  rw [Complex.cpow_def_of_ne_zero hw_ne, hlog, add_mul, Complex.exp_add]
  have hsq_pos : 0 < 1 + s ^ 2 := by positivity
  have h1 : Complex.exp ((Real.log (Real.sqrt (1 + s ^ 2)) : ℂ) * (-(t : ℂ))) =
      (((1 + s ^ 2) ^ (-t / 2) : ℝ) : ℂ) := by
    rw [show (Real.log (Real.sqrt (1 + s ^ 2)) : ℂ) * (-(t : ℂ)) =
        (((Real.log (Real.sqrt (1 + s ^ 2)) * (-t)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (Real.sqrt_pos.mpr hsq_pos),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hsq_pos.le]
    congr 2
    ring
  have h2 : Complex.exp ((Real.arctan s : ℂ) * Complex.I * (-(t : ℂ))) =
      Complex.exp (-(t * Real.arctan s : ℝ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [h1, h2]

private lemma sin_arctan_mul_rpow_eq_integral {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Real.sin (t * Real.arctan s) * (1 + s ^ 2) ^ (-t / 2) =
      (Real.Gamma t)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (t - 1) * Real.exp (-u) * Real.sin (s * u) := by
  let w : ℂ := 1 + (s : ℂ) * Complex.I
  have hw_re : 0 < w.re := by simp [w]
  have hI := congrArg Complex.im (integral_rpow_mul_cexp_neg_mul_Ioi ht hw_re)
  have hint_im : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((t : ℂ) - 1) * Complex.exp (-w * (u : ℂ)))
      (Ioi (0 : ℝ)) := by
    have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ht (r := (1 : ℝ)) one_pos
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ ↦ (u : ℂ) ^ ((t : ℂ) - 1) * Complex.exp (-w * (u : ℂ)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ ((t : ℂ) - 1)) u :=
        ((continuousAt_cpow_const (Or.inl (by simpa using hu))).comp
          Complex.continuous_ofReal.continuousAt)
      have hexp : ContinuousAt (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ))) u := by fun_prop
      exact (hcp.mul hexp).continuousWithinAt
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
    simp [w, neg_mul]
  rw [← RCLike.im_to_complex, ← integral_im hint_im] at hI
  have hlhs : (∫ u in Ioi (0 : ℝ),
      RCLike.im ((u : ℂ) ^ ((t : ℂ) - 1) * Complex.exp (-w * (u : ℂ)))) =
      -(∫ u in Ioi (0 : ℝ), u ^ (t - 1) * Real.exp (-u) * Real.sin (s * u)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hcp : (u : ℂ) ^ ((t : ℂ) - 1) = ((u ^ (t - 1) : ℝ) : ℂ) := by
      rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hu.le]
    have him1 : (-w * (u : ℂ)).re = -u := by simp [w]
    have him2 : (-w * (u : ℂ)).im = -(s * u) := by simp [w]
    rw [RCLike.im_to_complex, hcp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_im, him1, him2, Real.sin_neg]
    ring
  have hrhs : (w ^ (-(t : ℂ)) * (Real.Gamma t : ℂ)).im =
      -(Real.Gamma t * (Real.sin (t * Real.arctan s) * (1 + s ^ 2) ^ (-t / 2))) := by
    rw [show w = 1 + (s : ℂ) * Complex.I from rfl, cpow_one_add_mul_I_neg, mul_assoc, mul_comm
        (Complex.exp _), ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_im]
    simp [Real.sin_neg]
    ring
  rw [hlhs, hrhs] at hI
  have hGamma_pos : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
  rw [neg_div] at hI ⊢
  field_simp [hGamma_pos.ne']
  linarith

private lemma integral_exp_neg_mul_sin_mul {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * Real.sin (u * s) = u / (u ^ 2 + a ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(x * (a / u))) * Real.sin x
  have hcov := integral_comp_mul_left_Ioi g 0 hu
  rw [mul_zero] at hcov
  have heq : (∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * Real.sin (u * s)) =
      ∫ s in Ioi (0 : ℝ), g (u * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp [g]
    have hexp : -(u * s * (a / u)) = -a * s := by field_simp [hu.ne']
    rw [hexp]
  rw [heq, hcov, smul_eq_mul, TauCeti.integral_Ioi_exp_neg_mul_mul_sin (div_pos ha hu)]
  field_simp [hu.ne']

private lemma integral_sin_div_exp_two_pi_sub_one {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ), Real.sin (s * u) / (Real.exp (2 * Real.pi * s) - 1) =
      (u / 2) * Real.binetKernel u := by
  let F : ℕ → ℝ → ℝ := fun n s ↦ Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) * s)) * Real.sin (u * s)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) := fun n ↦ by
    have ha : (0 : ℝ) < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ)) one_pos ha
    have hmeas : AEStronglyMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
      have hc : Continuous (F n) := by fun_prop
      exact hc.continuousOn.aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), sub_self, Real.rpow_zero, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hF_norm : ∀ n : ℕ,
      ∫ s in Ioi (0 : ℝ), ‖F n s‖ ≤ u / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2 := fun n ↦ by
    have ha : (0 : ℝ) < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    have hdom_int : IntegrableOn
        (fun s : ℝ ↦ u * (s ^ (2 - 1 : ℝ) * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) * s))))
        (Ioi (0 : ℝ)) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (by norm_num) ha).const_mul u
    have hint_val : ∫ s in Ioi (0 : ℝ),
        u * (s ^ (2 - 1 : ℝ) * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) * s))) =
        u / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2 := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) ha,
        Real.Gamma_two, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div, inv_pow, div_eq_mul_inv]
    rw [← hint_val]
    refine setIntegral_mono_on (hF_int n).norm hdom_int measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hsin : |Real.sin (u * s)| ≤ u * s := by
      simpa [abs_of_pos (mul_pos hu hs)] using Real.abs_sin_le_abs (x := u * s)
    calc Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) * s)) * |Real.sin (u * s)|
        ≤ Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) * s)) * (u * s) := by
          exact mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le
      _ = u * (s * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) * s))) := by ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖F n s‖ := by
    have hzeta : Summable fun n : ℕ ↦ u / (2 * Real.pi) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have h0 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ)) ^ 2 :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact ((summable_nat_add_iff 1).mpr h0).mul_left _ |>.congr fun n ↦ by push_cast; rfl
    refine hzeta.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine (hF_norm n).trans_eq ?_
    rw [mul_pow, one_div]
    field_simp [Real.pi_ne_zero]
  have hpoint : ∀ s : ℝ, 0 < s →
      (∑' n : ℕ, F n s) = Real.sin (s * u) / (Real.exp (2 * Real.pi * s) - 1) := fun s hs ↦ by
    have hpi_s : 0 < 2 * Real.pi * s := mul_pos (mul_pos two_pos Real.pi_pos) hs
    have hr_norm : ‖Real.exp (-(2 * Real.pi * s))‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpi_s)
    have hgeom := (hasSum_geometric_of_norm_lt_one hr_norm).mul_left
      (Real.exp (-(2 * Real.pi * s)) * Real.sin (u * s))
    have hfun : (fun n : ℕ ↦
        (Real.exp (-(2 * Real.pi * s)) * Real.sin (u * s)) *
          Real.exp (-(2 * Real.pi * s)) ^ n) = fun n ↦ F n s := by
      funext n
      dsimp [F]
      rw [← Real.exp_nat_mul, mul_assoc, mul_comm (Real.sin _), ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfun] at hgeom
    rw [hgeom.tsum_eq]
    have hden1 : 1 - Real.exp (-(2 * Real.pi * s)) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpi_s))).ne'
    have hden2 : Real.exp (2 * Real.pi * s) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpi_s)).ne'
    have hexp_mul : Real.exp (-(2 * Real.pi * s)) * Real.exp (2 * Real.pi * s) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show Real.sin (s * u) = Real.sin (u * s) by rw [mul_comm],
      ← div_eq_mul_inv, div_eq_div_iff hden1 hden2]
    calc Real.exp (-(2 * Real.pi * s)) * Real.sin (u * s) * (Real.exp (2 * Real.pi * s) - 1)
        = (Real.exp (-(2 * Real.pi * s)) * Real.exp (2 * Real.pi * s)) * Real.sin (u * s) -
            Real.exp (-(2 * Real.pi * s)) * Real.sin (u * s) := by ring
      _ = 1 * Real.sin (u * s) - Real.exp (-(2 * Real.pi * s)) * Real.sin (u * s) := by
          rw [hexp_mul]
      _ = Real.sin (u * s) * (1 - Real.exp (-(2 * Real.pi * s))) := by ring
  have hterm : ∀ n : ℕ,
      ∫ s in Ioi (0 : ℝ), F n s = u / (u ^ 2 + (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) := fun n ↦ by
    have ha : (0 : ℝ) < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    simpa [F, neg_mul] using integral_exp_neg_mul_sin_mul ha hu
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ))) hF_int hF_sum
  have hbinet := (Real.hasSum_binetKernel hu).mul_left (u / 2)
  have hbinet' : HasSum (fun n : ℕ ↦ ∫ s in Ioi (0 : ℝ), F n s) ((u / 2) * Real.binetKernel u) := by
    refine hbinet.congr_fun fun n ↦ ?_
    rw [hterm n]
    push_cast
    ring
  have heq_int : (∫ s in Ioi (0 : ℝ), Real.sin (s * u) / (Real.exp (2 * Real.pi * s) - 1)) =
      ∫ s in Ioi (0 : ℝ), ∑' n : ℕ, F n s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (hpoint s hs).symm
  rw [heq_int]
  exact hswap.unique hbinet'

private lemma abel_plana_prod_integrable {t : ℝ} (ht : 0 < t) :
    Integrable
      (Function.uncurry fun s u : ℝ ↦
        u ^ (t - 1) * Real.exp (-u) * Real.sin (s * u) / (Real.exp (2 * Real.pi * s) - 1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hs_int : IntegrableOn (fun s : ℝ ↦ (1 / (2 * Real.pi)) * Real.exp (-(Real.pi * s)))
      (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 0).congr_fun
      (fun s _ ↦ by simp [neg_mul]) measurableSet_Ioi |>.const_mul (1 / (2 * Real.pi))
  have hu_int : IntegrableOn (fun u : ℝ ↦ u ^ t * Real.exp (-u)) (Ioi (0 : ℝ)) := by
    simpa using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := t + 1) (by linarith) one_pos
  have hprod : Integrable
      (fun p : ℝ × ℝ ↦ ((1 / (2 * Real.pi)) * Real.exp (-(Real.pi * p.1))) *
        (p.2 ^ t * Real.exp (-p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hs_int.mul_prod hu_int
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun s u : ℝ ↦
        u ^ (t - 1) * Real.exp (-u) * Real.sin (s * u) / (Real.exp (2 * Real.pi * s) - 1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  refine hprod.mono' hmeas ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [hae] with ⟨s, u⟩ ⟨hs, hu⟩
  have hs_pos : 0 < s := hs
  have hu_pos : 0 < u := hu
  have hexp_pos : 0 < Real.exp (2 * Real.pi * s) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), abs_of_pos (Real.exp_pos _),
    abs_of_pos hexp_pos]
  have hsin : |Real.sin (s * u)| ≤ s * u := by
    simpa [abs_of_pos (mul_pos hs_pos hu_pos)] using Real.abs_sin_le_abs (x := s * u)
  have hden := abel_plana_exp_sub_one_bound hs_pos
  have hpow : u ^ (t - 1) * u = u ^ t := by
    calc u ^ (t - 1) * u = u ^ (t - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (t - 1 + 1) := (Real.rpow_add hu_pos (t - 1) 1).symm
      _ = u ^ t := by congr 1; ring
  calc u ^ (t - 1) * Real.exp (-u) * |Real.sin (s * u)| / (Real.exp (2 * Real.pi * s) - 1)
      = (u ^ (t - 1) * Real.exp (-u) * |Real.sin (s * u)|) * (Real.exp (2 * Real.pi * s) - 1)⁻¹ :=
        div_eq_mul_inv _ _
    _ ≤ (u ^ (t - 1) * Real.exp (-u) * (s * u)) *
          (Real.exp (-(Real.pi * s)) / (2 * Real.pi * s)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsin (by positivity)) hden (by positivity)
          (by positivity)
    _ = (1 / (2 * Real.pi) * Real.exp (-(Real.pi * s))) * (u ^ t * Real.exp (-u)) := by
        rw [← hpow]
        field_simp [hs_pos.ne', Real.pi_ne_zero]

private lemma integrableOn_rpow_mul_exp_neg_div_exp_sub_one {t : ℝ} (ht : 1 < t) :
    IntegrableOn (fun u : ℝ ↦ u ^ (t - 1) / (Real.exp u - 1)) (Ioi (0 : ℝ)) := by
  have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := t - 1) (by linarith)
    (r := (1 / 2 : ℝ)) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (t - 1) / (Real.exp u - 1))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hexp_pos : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hsinh := two_mul_le_exp_sub_exp_neg (y := u / 2) (by linarith)
  have hlow : u * Real.exp (u / 2) ≤ Real.exp u - 1 := by
    have heq : Real.exp u - 1 = Real.exp (u / 2) * (Real.exp (u / 2) - Real.exp (-(u / 2))) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1
      · congr 1; ring
      · rw [add_neg_cancel, Real.exp_zero]
    rw [heq, mul_comm u]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith
  have hinv : (Real.exp u - 1)⁻¹ ≤ Real.exp (-(1 / 2 * u)) / u := by
    have h1 : (Real.exp u - 1)⁻¹ ≤ (u * Real.exp (u / 2))⁻¹ := inv_anti₀ (by positivity) hlow
    refine h1.trans_eq ?_
    rw [show -(1 / 2 * u) = -(u / 2) by ring, Real.exp_neg]
    field_simp [hu.ne', (Real.exp_pos _).ne']
  have hpow : u ^ (t - 1) / u = u ^ (t - 1 - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hu]
    congr 1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hu.le _) hexp_pos.le),
    div_eq_mul_inv]
  calc u ^ (t - 1) * (Real.exp u - 1)⁻¹
      ≤ u ^ (t - 1) * (Real.exp (-(1 / 2 * u)) / u) := by
        exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hu.le _)
    _ = u ^ (t - 1 - 1) * Real.exp (-(1 / 2 * u)) := by
        rw [← hpow]; ring

private lemma integral_rpow_mul_exp_neg_div_exp_sub_one {t : ℝ} (ht : 1 < t) :
    ∫ u in Ioi (0 : ℝ), u ^ (t - 1) / (Real.exp u - 1) =
      Real.Gamma t * (riemannZeta (t : ℂ)).re := by
  let F : ℕ → ℝ → ℝ := fun n u ↦ u ^ (t - 1) * Real.exp (-(((n : ℝ) + 1) * u))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) := fun n ↦ by
    simpa [F] using
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := t) (by linarith) (r := (n : ℝ) + 1)
        (by positivity)
  have hF_val : ∀ n : ℕ,
      ∫ u in Ioi (0 : ℝ), F n u = Real.Gamma t * ((n : ℝ) + 1) ^ (-t) := fun n ↦ by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := t) (r := (n : ℝ) + 1)
      (by linarith) (by positivity)
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm] at h
    simpa [F] using h
  have hF_norm : ∀ n : ℕ,
      ∫ u in Ioi (0 : ℝ), ‖F n u‖ = Real.Gamma t * ((n : ℝ) + 1) ^ (-t) := fun n ↦ by
    rw [← hF_val n]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp [F]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)]
  have hF_sum : Summable fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖F n u‖ := by
    simp_rw [hF_norm]
    have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ t)⁻¹ := by
      simpa [one_div] using Real.summable_one_div_nat_rpow.mpr ht
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine (h1.mul_left (Real.Gamma t)).congr fun n ↦ ?_
    push_cast
    rw [Real.rpow_neg (by positivity)]
  have hpoint : ∀ u : ℝ, 0 < u →
      (∑' n : ℕ, F n u) = u ^ (t - 1) / (Real.exp u - 1) := fun u hu ↦ by
    have hr_norm : ‖Real.exp (-u)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom := (hasSum_geometric_of_norm_lt_one hr_norm).mul_left (u ^ (t - 1) * Real.exp (-u))
    have hfun : (fun n : ℕ ↦ (u ^ (t - 1) * Real.exp (-u)) * Real.exp (-u) ^ n) =
        fun n ↦ F n u := by
      funext n
      dsimp [F]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfun] at hgeom
    rw [hgeom.tsum_eq]
    have hden1 : 1 - Real.exp (-u) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have hden2 : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    have hexp_mul : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← div_eq_mul_inv, div_eq_div_iff hden1 hden2]
    calc u ^ (t - 1) * Real.exp (-u) * (Real.exp u - 1)
        = u ^ (t - 1) * (Real.exp (-u) * Real.exp u) - u ^ (t - 1) * Real.exp (-u) := by ring
      _ = u ^ (t - 1) * 1 - u ^ (t - 1) * Real.exp (-u) := by rw [hexp_mul]
      _ = u ^ (t - 1) * (1 - Real.exp (-u)) := by ring
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ))) hF_int hF_sum
  have hzeta_re : (riemannZeta (t : ℂ)).re = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-t) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa : 1 < (t : ℂ).re)]
    have hsumC : Summable fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (t : ℂ) := by
      have h0 := Complex.summable_one_div_nat_cpow.mpr (by simpa : 1 < (t : ℂ).re)
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
    have hre := (Complex.reCLM.hasSum hsumC.hasSum).tsum_eq
    rw [← Complex.reCLM_apply, ← hre]
    simp only [Complex.reCLM_apply]
    refine tsum_congr fun n ↦ ?_
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), one_div, ← Complex.ofReal_inv,
      Complex.ofReal_re, ← Real.rpow_neg (by positivity)]
  have htsum_eq : (∑' n : ℕ, ∫ u in Ioi (0 : ℝ), F n u) =
      Real.Gamma t * (riemannZeta (t : ℂ)).re := by
    simp_rw [hF_val]
    rw [tsum_mul_left, hzeta_re]
  have heq_int : (∫ u in Ioi (0 : ℝ), u ^ (t - 1) / (Real.exp u - 1)) =
      ∫ u in Ioi (0 : ℝ), ∑' n : ℕ, F n u :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (hpoint u hu).symm
  rw [heq_int, hswap.tsum_eq.symm, htsum_eq]

private lemma abel_plana_real_of_one_lt {t : ℝ} (ht : 1 < t) :
    (riemannZeta (t : ℂ)).re =
      1 / 2 + 1 / (t - 1) +
        2 * ∫ s in Ioi (0 : ℝ),
          Real.sin (t * Real.arctan s) * (1 + s ^ 2) ^ (-t / 2) /
            (Real.exp (2 * Real.pi * s) - 1) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  have hGamma_pos : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht0
  have hprod := abel_plana_prod_integrable ht0
  have hinner : (∫ s in Ioi (0 : ℝ),
      Real.sin (t * Real.arctan s) * (1 + s ^ 2) ^ (-t / 2) / (Real.exp (2 * Real.pi * s) - 1)) =
      (Real.Gamma t)⁻¹ * ∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
        u ^ (t - 1) * Real.exp (-u) * Real.sin (s * u) / (Real.exp (2 * Real.pi * s) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [sin_arctan_mul_rpow_eq_integral ht0 s, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [mul_comm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hinner, integral_integral_swap hprod]
  have houter : (∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
      u ^ (t - 1) * Real.exp (-u) * Real.sin (s * u) / (Real.exp (2 * Real.pi * s) - 1)) =
      ∫ u in Ioi (0 : ℝ),
        u ^ (t - 1) * Real.exp (-u) * ((u / 2) * Real.binetKernel u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [← integral_sin_div_exp_two_pi_sub_one hu, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    ring
  rw [houter]
  have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (t - 1) / (Real.exp u - 1)) (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_div_exp_sub_one ht
  have hint2 : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * (u ^ (t - 1) * Real.exp (-u)))
      (Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ht0 one_pos).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi |>.const_mul (1 / 2)
  have hint3 : IntegrableOn (fun u : ℝ ↦ u ^ (t - 1 - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ht1 one_pos).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi
  have hid : EqOn (fun u : ℝ ↦ u ^ (t - 1) * Real.exp (-u) * ((u / 2) * Real.binetKernel u))
      (fun u : ℝ ↦ (1 / 2 : ℝ) * (u ^ (t - 1) / (Real.exp u - 1) -
        (1 / 2 : ℝ) * (u ^ (t - 1) * Real.exp (-u)) - u ^ (t - 1 - 1) * Real.exp (-u)))
      (Ioi (0 : ℝ)) := fun u (hu : 0 < u) ↦ by
    have hexp_sub : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    have hexp_mul : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpow : u ^ (t - 1) * u⁻¹ = u ^ (t - 1 - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu]
      congr 1
    dsimp only
    rw [Real.binetKernel_def]
    have hfrac : Real.exp (-u) * (Real.exp u - 1)⁻¹ = (Real.exp u - 1)⁻¹ - Real.exp (-u) := by
      field_simp [hexp_sub]
      linear_combination hexp_mul
    calc u ^ (t - 1) * Real.exp (-u) * ((u / 2) *
          ((1 / 2 - 1 / u + 1 / (Real.exp u - 1)) / u))
        = (1 / 2 : ℝ) * (u ^ (t - 1) * (Real.exp (-u) * (Real.exp u - 1)⁻¹) +
            1 / 2 * (u ^ (t - 1) * Real.exp (-u)) - u ^ (t - 1) * u⁻¹ * Real.exp (-u)) := by
          field_simp [hu.ne']
          ring
      _ = (1 / 2 : ℝ) * (u ^ (t - 1) / (Real.exp u - 1) -
            (1 / 2 : ℝ) * (u ^ (t - 1) * Real.exp (-u)) - u ^ (t - 1 - 1) * Real.exp (-u)) := by
          rw [hfrac, hpow]
          rw [div_eq_mul_inv]
          ring
  have hint12 : IntegrableOn
      (fun u : ℝ ↦ u ^ (t - 1) / (Real.exp u - 1) - (1 / 2 : ℝ) * (u ^ (t - 1) * Real.exp (-u)))
      (Ioi (0 : ℝ)) := hint1.sub hint2
  rw [setIntegral_congr_fun measurableSet_Ioi hid, integral_const_mul,
    integral_sub hint12 hint3, integral_sub hint1 hint2,
    integral_rpow_mul_exp_neg_div_exp_sub_one ht, integral_const_mul]
  have hG1 : ∫ u in Ioi (0 : ℝ), u ^ (t - 1) * Real.exp (-u) = Real.Gamma t := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ht0 one_pos
    simpa using h
  have hG2 : ∫ u in Ioi (0 : ℝ), u ^ (t - 1 - 1) * Real.exp (-u) = Real.Gamma (t - 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ht1 one_pos
    simpa using h
  have hGrec : Real.Gamma t = (t - 1) * Real.Gamma (t - 1) := by
    have h := Real.Gamma_add_one ht1.ne'
    simpa [sub_add_cancel] using h
  rw [hG1, hG2, hGrec]
  have hG1_ne : Real.Gamma (t - 1) ≠ 0 := (Real.Gamma_pos_of_pos ht1).ne'
  field_simp [ht1.ne', hGamma_pos.ne', hG1_ne]
  ring

/-! ### Uniform Exponential Domination and Analytic Continuation -/

private noncomputable def abelPlanaIntegrandDeriv (t : ℂ) (s : ℝ) : ℂ :=
  ((Real.arctan s : ℂ) * Complex.cos (t * (Real.arctan s : ℂ)) -
      ((Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * Complex.sin (t * (Real.arctan s : ℂ))) *
    (1 + (s : ℂ) ^ 2) ^ (-t / 2) / ((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ)

private lemma abel_plana_ball_bounds (z₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball z₀ 1, ∀ s : ℝ, 0 < s →
      ‖abelPlanaIntegrand z s‖ ≤ C * Real.exp (-(Real.pi / 2) * s) ∧
      ‖abelPlanaIntegrandDeriv z s‖ ≤ C * Real.exp (-(Real.pi / 2) * s) := by
  let R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (R / 2)
  let K0 : ℝ := ((2 * (N + 1)).factorial : ℝ) / (Real.pi / 2) ^ (2 * (N + 1)) *
    Real.exp (Real.pi / 2)
  let C : ℝ := ((R + 1 + R / 2) * Real.exp (R * (Real.pi / 2)) / (2 * Real.pi)) * K0
  refine ⟨C, by positivity, fun z hz s hs ↦ ?_⟩
  have hdist : ‖z - z₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
  have hz_norm : ‖z‖ ≤ R := by
    calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + 1 := by linarith
  have hre_bd : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz_norm
  have him_bd : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz_norm
  have hsq_ge : 1 ≤ 1 + s ^ 2 := by nlinarith
  have hsq_pos : 0 < 1 + s ^ 2 := by positivity
  have hcpow_bd : ‖(1 + (s : ℂ) ^ 2) ^ (-z / 2)‖ ≤ (1 + s ^ 2) ^ N := by
    have hcast : 1 + (s : ℂ) ^ 2 = (((1 + s ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hsq_pos]
    have hre_le : (-z / 2).re ≤ (N : ℝ) := by
      simp only [Complex.div_ofNat, Complex.neg_re]
      linarith [(abs_le.mp hre_bd).1]
    calc (1 + s ^ 2) ^ ((-z / 2).re)
        ≤ (1 + s ^ 2) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hsq_ge hre_le
      _ = (1 + s ^ 2) ^ N := Real.rpow_natCast _ _
  have harctan_pos : 0 < Real.arctan s := Real.arctan_pos.mpr hs
  have harctan_le_s : Real.arctan s ≤ s := (Real.arctan_lt_self hs).le
  have harctan_lt_pi2 : Real.arctan s < Real.pi / 2 := Real.arctan_lt_pi_div_two s
  have hsin_bd : ‖Complex.sin (z * (Real.arctan s : ℂ))‖ ≤
      R * s * Real.exp (R * (Real.pi / 2)) := by
    have h1 := norm_complex_sin_le_mul_exp (z * (Real.arctan s : ℂ))
    have hwnorm : ‖z * (Real.arctan s : ℂ)‖ ≤ R * s := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos harctan_pos]
      exact mul_le_mul hz_norm harctan_le_s harctan_pos.le hR_pos.le
    have hwim : |(z * (Real.arctan s : ℂ)).im| ≤ R * (Real.pi / 2) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      rw [abs_mul, abs_of_pos harctan_pos]
      exact mul_le_mul him_bd harctan_lt_pi2.le harctan_pos.le hR_pos.le
    exact h1.trans (mul_le_mul hwnorm (Real.exp_le_exp.mpr hwim) (Real.exp_pos _).le
      (by positivity))
  have hcos_bd : ‖Complex.cos (z * (Real.arctan s : ℂ))‖ ≤ Real.exp (R * (Real.pi / 2)) := by
    refine (norm_complex_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [abs_mul, abs_of_pos harctan_pos]
    exact mul_le_mul him_bd harctan_lt_pi2.le harctan_pos.le hR_pos.le
  have hexp_bd : ‖((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ)‖⁻¹ ≤
      Real.exp (-Real.pi * s) / (2 * Real.pi * s) := by
    have hpos : 0 < Real.exp (2 * Real.pi * s) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    simpa [neg_mul] using abel_plana_exp_sub_one_bound hs
  have hpoly := abel_plana_poly_exp_bound (N + 1) hs.le
  have hpowN : (1 + s ^ 2) ^ N ≤ (1 + s ^ 2) ^ (N + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hsq_pos.le N) hsq_ge
  constructor
  · rw [abelPlanaIntegrand_def, norm_div, norm_mul, div_eq_mul_inv]
    calc ‖Complex.sin (z * (Real.arctan s : ℂ))‖ * ‖(1 + (s : ℂ) ^ 2) ^ (-z / 2)‖ *
          ‖((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ)‖⁻¹
        ≤ (R * s * Real.exp (R * (Real.pi / 2))) * (1 + s ^ 2) ^ N *
            (Real.exp (-Real.pi * s) / (2 * Real.pi * s)) := by
          gcongr
      _ = (R * Real.exp (R * (Real.pi / 2)) / (2 * Real.pi)) *
            ((1 + s ^ 2) ^ N * Real.exp (-Real.pi * s)) := by
          field_simp [hs.ne', Real.pi_ne_zero]
      _ ≤ ((R + 1 + R / 2) * Real.exp (R * (Real.pi / 2)) / (2 * Real.pi)) *
            ((1 + s ^ 2) ^ (N + 1) * Real.exp (-Real.pi * s)) := by
          gcongr
          linarith
      _ ≤ C * Real.exp (-(Real.pi / 2) * s) := by
          dsimp [C, K0]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  · have hlog_bd : |Real.log (1 + s ^ 2)| ≤ 1 + s ^ 2 := by
      rw [abs_of_nonneg (Real.log_nonneg hsq_ge)]
      have h := Real.log_le_sub_one_of_pos hsq_pos
      linarith
    have hcoeff_bd : ‖(Real.arctan s : ℂ) * Complex.cos (z * (Real.arctan s : ℂ)) -
        ((Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * Complex.sin (z * (Real.arctan s : ℂ))‖ ≤
        (1 + R / 2) * s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) := by
      have h1 : ‖(Real.arctan s : ℂ) * Complex.cos (z * (Real.arctan s : ℂ))‖ ≤
          s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos harctan_pos]
        calc Real.arctan s * ‖Complex.cos (z * (Real.arctan s : ℂ))‖
            ≤ s * Real.exp (R * (Real.pi / 2)) := mul_le_mul harctan_le_s hcos_bd
              (norm_nonneg _) hs.le
          _ ≤ s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) :=
              le_mul_of_one_le_right (by positivity) hsq_ge
      have h2 : ‖((Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) *
            Complex.sin (z * (Real.arctan s : ℂ))‖ ≤
          (R / 2) * s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
        calc |Real.log (1 + s ^ 2)| / 2 * ‖Complex.sin (z * (Real.arctan s : ℂ))‖
            ≤ ((1 + s ^ 2) / 2) * (R * s * Real.exp (R * (Real.pi / 2))) := by
              gcongr
          _ = (R / 2) * s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) := by ring
      calc ‖(Real.arctan s : ℂ) * Complex.cos (z * (Real.arctan s : ℂ)) -
              ((Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * Complex.sin (z * (Real.arctan s : ℂ))‖
          ≤ ‖(Real.arctan s : ℂ) * Complex.cos (z * (Real.arctan s : ℂ))‖ +
              ‖((Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * Complex.sin (z * (Real.arctan s : ℂ))‖ :=
            norm_sub_le _ _
        _ ≤ s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) +
              (R / 2) * s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) := add_le_add h1 h2
        _ = (1 + R / 2) * s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2) := by ring
    rw [abelPlanaIntegrandDeriv, norm_div, norm_mul, div_eq_mul_inv]
    calc ‖(Real.arctan s : ℂ) * Complex.cos (z * (Real.arctan s : ℂ)) -
            ((Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * Complex.sin (z * (Real.arctan s : ℂ))‖ *
            ‖(1 + (s : ℂ) ^ 2) ^ (-z / 2)‖ *
            ‖((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ)‖⁻¹
        ≤ ((1 + R / 2) * s * Real.exp (R * (Real.pi / 2)) * (1 + s ^ 2)) * (1 + s ^ 2) ^ N *
            (Real.exp (-Real.pi * s) / (2 * Real.pi * s)) := by
          gcongr
      _ = ((1 + R / 2) * Real.exp (R * (Real.pi / 2)) / (2 * Real.pi)) *
            ((1 + s ^ 2) ^ (N + 1) * Real.exp (-Real.pi * s)) := by
          field_simp [hs.ne', Real.pi_ne_zero]
          ring
      _ ≤ ((R + 1 + R / 2) * Real.exp (R * (Real.pi / 2)) / (2 * Real.pi)) *
            ((1 + s ^ 2) ^ (N + 1) * Real.exp (-Real.pi * s)) := by
          gcongr
          linarith
      _ ≤ C * Real.exp (-(Real.pi / 2) * s) := by
          dsimp [C, K0]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hpoly (by positivity)

private lemma abelPlanaIntegrand_aestronglyMeasurable (z : ℂ) :
    AEStronglyMeasurable (abelPlanaIntegrand z) (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  have h1 : ContinuousAt (fun x : ℝ ↦ Complex.sin (z * (Real.arctan x : ℂ))) s :=
    (Complex.continuous_sin.continuousAt).comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        Real.continuous_arctan.continuousAt))
  have hsq : (1 + (s : ℂ) ^ 2) ∈ Complex.slitPlane :=
    Or.inl (by
      rw [show (1 + (s : ℂ) ^ 2) = (((1 + s ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.ofReal_re]
      positivity)
  have h2 : ContinuousAt (fun x : ℝ ↦ (1 + (x : ℂ) ^ 2) ^ (-z / 2)) s := by
    have hg : ContinuousAt (fun x : ℝ ↦ (1 + (x : ℂ) ^ 2)) s := by fun_prop
    exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-z / 2)) (continuousAt_cpow_const hsq) hg
  have h3 : ContinuousAt (fun x : ℝ ↦ ((Real.exp (2 * Real.pi * x) - 1 : ℝ) : ℂ)) s := by
    fun_prop
  have hden : ((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  exact ((h1.mul h2).div h3 hden).continuousWithinAt

private lemma abelPlanaIntegrandDeriv_aestronglyMeasurable (z : ℂ) :
    AEStronglyMeasurable (abelPlanaIntegrandDeriv z) (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  have harc : ContinuousAt Real.arctan s := Real.continuous_arctan.continuousAt
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x ^ 2) / 2) s :=
    ((Real.continuousAt_log (by positivity)).comp (by fun_prop)).div_const 2
  have hsin : ContinuousAt (fun x : ℝ ↦ Complex.sin (z * (Real.arctan x : ℂ))) s :=
    Complex.continuous_sin.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp harc))
  have hcos : ContinuousAt (fun x : ℝ ↦ Complex.cos (z * (Real.arctan x : ℂ))) s :=
    Complex.continuous_cos.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp harc))
  have hsq : (1 + (s : ℂ) ^ 2) ∈ Complex.slitPlane :=
    Or.inl (by
      rw [show (1 + (s : ℂ) ^ 2) = (((1 + s ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.ofReal_re]
      positivity)
  have hcp : ContinuousAt (fun x : ℝ ↦ (1 + (x : ℂ) ^ 2) ^ (-z / 2)) s :=
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-z / 2)) (continuousAt_cpow_const hsq)
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 + (x : ℂ) ^ 2) s)
  have hden_c : ContinuousAt (fun x : ℝ ↦ ((Real.exp (2 * Real.pi * x) - 1 : ℝ) : ℂ)) s := by
    fun_prop
  have hden : ((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have hnum1 : ContinuousAt
      (fun x : ℝ ↦ (Real.arctan x : ℂ) * Complex.cos (z * (Real.arctan x : ℂ))) s :=
    (Complex.continuous_ofReal.continuousAt.comp harc).mul hcos
  have hnum2 : ContinuousAt
      (fun x : ℝ ↦ ((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) *
        Complex.sin (z * (Real.arctan x : ℂ))) s :=
    (Complex.continuous_ofReal.continuousAt.comp hlog).mul hsin
  exact (((hnum1.sub hnum2).mul hcp).div hden_c hden).continuousWithinAt

/-- For every complex parameter `t : ℂ`, `abelPlanaIntegrand t` is integrable on `(0, ∞)`. -/
theorem abelPlanaIntegrand_integrableOn (t : ℂ) :
    IntegrableOn (abelPlanaIntegrand t) (Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := abel_plana_ball_bounds t
  have hdom : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-(Real.pi / 2) * s)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(Real.pi / 2)) (by linarith [Real.pi_pos]) 0).const_mul C
  refine hdom.mono' (abelPlanaIntegrand_aestronglyMeasurable t) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact (hbd t (Metric.mem_ball_self zero_lt_one) s hs).1

/-- The improper integral `t ↦ ∫ s in Ioi 0, abelPlanaIntegrand t s` is entire (`Differentiable ℂ`).
-/
theorem abel_plana_differentiable :
    Differentiable ℂ fun t : ℂ ↦ ∫ s in Ioi (0 : ℝ), abelPlanaIntegrand t s := by
  intro z₀
  obtain ⟨C, _, hbd⟩ := abel_plana_ball_bounds z₀
  have hbound_int : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-(Real.pi / 2) * s)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(Real.pi / 2)) (by linarith [Real.pi_pos]) 0).const_mul C
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (abelPlanaIntegrand z) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall abelPlanaIntegrand_aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ Metric.ball z₀ 1,
      ‖abelPlanaIntegrandDeriv z s‖ ≤ C * Real.exp (-(Real.pi / 2) * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) z hz
    exact (hbd z hz s hs).2
  have h_diff : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (abelPlanaIntegrand · s) (abelPlanaIntegrandDeriv z s) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) z _
    have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin (w * (Real.arctan s : ℂ)))
        ((Real.arctan s : ℂ) * Complex.cos (z * (Real.arctan s : ℂ))) z := by
      have hmul : HasDerivAt (fun w : ℂ ↦ w * (Real.arctan s : ℂ)) (Real.arctan s : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (Real.arctan s : ℂ)
      simpa [Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_sin (z * (Real.arctan s : ℂ))).comp z hmul
    have hsq_pos : 0 < 1 + s ^ 2 := by positivity
    have hsq_ne : (1 + (s : ℂ) ^ 2) ≠ 0 := by
      rw [show 1 + (s : ℂ) ^ 2 = (((1 + s ^ 2 : ℝ) : ℂ)) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    have hlog_sq : Complex.log (1 + (s : ℂ) ^ 2) = (Real.log (1 + s ^ 2) : ℂ) := by
      rw [show 1 + (s : ℂ) ^ 2 = (((1 + s ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_log hsq_pos.le]
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 + (s : ℂ) ^ 2) ^ (-w / 2))
        (-((Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * (1 + (s : ℂ) ^ 2) ^ (-z / 2)) z := by
      have hcp : (fun w : ℂ ↦ (1 + (s : ℂ) ^ 2) ^ (-w / 2)) =
          fun w : ℂ ↦ Complex.exp (((-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ)) * w) := by
        funext w
        rw [Complex.cpow_def_of_ne_zero hsq_ne, hlog_sq]
        congr 1
        push_cast
        ring
      have hlin : HasDerivAt (fun w : ℂ ↦ (-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * w)
          (-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ)
      have hexp_deriv : HasDerivAt
          (fun w : ℂ ↦ Complex.exp ((-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * w))
          ((-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp ((-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * z)) z := by
        simpa [Function.comp_def, mul_comm] using
          (Complex.hasDerivAt_exp ((-(Real.log (1 + s ^ 2) / 2 : ℝ) : ℂ) * z)).comp z hlin
      rw [hcp]
      refine hexp_deriv.congr_deriv ?_
      rw [congrFun hcp z]
    have hprod := (hsin.mul hpow).div_const ((Real.exp (2 * Real.pi * s) - 1 : ℝ) : ℂ)
    refine hprod.congr_deriv ?_
    dsimp [abelPlanaIntegrandDeriv]
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas (abelPlanaIntegrand_integrableOn z₀)
    (abelPlanaIntegrandDeriv_aestronglyMeasurable z₀) h_bound hbound_int h_diff).2
  exact hd.differentiableAt

/-- **Abel–Plana integral representation of `ζ(t)`** (Section 1.1.5, Eq (28)): for every
`t : ℂ` with `t ≠ 1`, `ζ(t)` equals
`1 / 2 + 1 / (t - 1) + 2 * ∫ s in Ioi 0, sin (t * arctan s) * (1 + s^2)^(-t/2) / (exp (2πs) - 1)`.
-/
theorem riemannZeta_eq_abelPlana {t : ℂ} (ht : t ≠ 1) :
    riemannZeta t =
      1 / 2 + 1 / (t - 1) + 2 * ∫ s in Ioi (0 : ℝ), abelPlanaIntegrand t s := by
  let U : Set ℂ := ({1} : Set ℂ)ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton
  have hU_pre : IsPreconnected U := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
      rw [← Module.finrank_eq_rank]
      norm_num
    exact (isPathConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isConnected.isPreconnected
  let rhs : ℂ → ℂ := fun z ↦
    1 / 2 + 1 / (z - 1) + 2 * ∫ s in Ioi (0 : ℝ), abelPlanaIntegrand z s
  have hrhs_diff : DifferentiableOn ℂ rhs U := fun z (hz : z ≠ 1) ↦ by
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) + 1 / (w - 1)) z := by
      refine (differentiableAt_const _).add ((differentiableAt_const _).div ?_ (sub_ne_zero.mpr hz))
      exact (differentiableAt_id).sub_const 1
    have h2 : DifferentiableAt ℂ
        (fun w : ℂ ↦ 2 * ∫ s in Ioi (0 : ℝ), abelPlanaIntegrand w s) z :=
      (abel_plana_differentiable z).const_mul 2
    exact (h1.add h2).differentiableWithinAt
  have hrhs_ana : AnalyticOnNhd ℂ rhs U := hrhs_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, 1 < r → riemannZeta (r : ℂ) = rhs (r : ℂ) := fun r hr ↦ by
    have hre_eq := abel_plana_real_of_one_lt hr
    have hint_real :
        (∫ s in Ioi (0 : ℝ), abelPlanaIntegrand (r : ℂ) s) =
          ((∫ s in Ioi (0 : ℝ),
            Real.sin (r * Real.arctan s) * (1 + s ^ 2) ^ (-r / 2) /
              (Real.exp (2 * Real.pi * s) - 1) : ℝ) : ℂ) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ abelPlanaIntegrand_ofReal r s,
        integral_complex_ofReal]
    have hzeta_real : riemannZeta (r : ℂ) = (((riemannZeta (r : ℂ)).re : ℝ) : ℂ) := by
      have him : (riemannZeta (r : ℂ)).im = 0 := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa : 1 < (r : ℂ).re)]
        have hsumC : Summable fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (r : ℂ) := by
          have h0 := Complex.summable_one_div_nat_cpow.mpr (by simpa : 1 < (r : ℂ).re)
          simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
        have him_sum := (Complex.imCLM.hasSum hsumC.hasSum).tsum_eq
        rw [← Complex.imCLM_apply, ← him_sum]
        simp only [Complex.imCLM_apply]
        have hzero : ∀ n : ℕ, (1 / ((n : ℂ) + 1) ^ (r : ℂ)).im = 0 := fun n ↦ by
          rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (by positivity), one_div, ← Complex.ofReal_inv,
            Complex.ofReal_im]
        simp only [hzero, tsum_zero]
      exact Complex.ext rfl (by simpa using him)
    dsimp [rhs]
    rw [hzeta_real, hre_eq, hint_real]
    push_cast
    rfl
  let seq : ℕ → ℂ := fun n ↦ ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (2 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    · refine Eventually.of_forall fun n ↦ ?_
      simp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta z = rhs z := by
    rw [Filter.frequently_iff]
    intro S hS
    have hEv : ∀ᶠ n in atTop, seq n ∈ S := hseq_tend hS
    obtain ⟨n, hn⟩ := hEv.exists
    refine ⟨seq n, hn, hreal _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
  exact analyticOn_riemannZeta.eqOn_of_preconnected_of_frequently_eq hrhs_ana hU_pre
    (show (2 : ℂ) ∈ U by norm_num [U]) hfreq ht

/-- Specialization of `riemannZeta_eq_abelPlana` at `t = 0`:
`ζ(0) = 1 / 2 + 1 / (0 - 1) + 2 * ∫ s in Ioi 0, abelPlanaIntegrand 0 s = -1 / 2`. -/
theorem riemannZeta_zero_abelPlana :
    riemannZeta 0 =
      1 / 2 + 1 / ((0 : ℂ) - 1) + 2 * ∫ s in Ioi (0 : ℝ), abelPlanaIntegrand 0 s :=
  riemannZeta_eq_abelPlana zero_ne_one

/-! ### Counterexample to the Literal `s`-for-`t` Integrand at `t = 0` -/

private lemma abelPlana_s_for_t_integrableOn :
    IntegrableOn
      (fun s : ℝ ↦ Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2) /
        (Real.exp (2 * Real.pi * s) - 1))
      (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-Real.pi * s)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 0).congr_fun
      (fun s _ ↦ by simp) measurableSet_Ioi |>.const_mul (1 / 4)
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2) /
        (Real.exp (2 * Real.pi * s) - 1))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hexp_pos : 0 < Real.exp (2 * Real.pi * s) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hsq_ge : 1 ≤ 1 + s ^ 2 := by nlinarith
  have hpow_le : (1 + s ^ 2) ^ (-s / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hsq_ge (by linarith)
  have hsin_le : |Real.sin (s * Real.arctan s)| ≤ s * (Real.pi / 2) := by
    have h1 := Real.abs_sin_le_abs (x := s * Real.arctan s)
    have h2 : |s * Real.arctan s| = s * Real.arctan s :=
      abs_of_pos (mul_pos hs (Real.arctan_pos.mpr hs))
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two s).le hs.le)
  have hden := abel_plana_exp_sub_one_bound hs
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_pos hexp_pos, div_eq_mul_inv]
  calc |Real.sin (s * Real.arctan s)| * (1 + s ^ 2) ^ (-s / 2) *
        (Real.exp (2 * Real.pi * s) - 1)⁻¹
      ≤ (s * (Real.pi / 2)) * 1 * (Real.exp (-(Real.pi * s)) / (2 * Real.pi * s)) := by
        exact mul_le_mul (mul_le_mul hsin_le hpow_le (Real.rpow_nonneg (by positivity) _)
          (by positivity)) hden (by positivity) (by positivity)
    _ = (1 / 4 : ℝ) * Real.exp (-Real.pi * s) := by
        field_simp [hs.ne', Real.pi_ne_zero]
        ring

private lemma arctan_ge_half_mul_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s / 2 ≤ Real.arctan s := by
  let f : ℝ → ℝ := fun u ↦ Real.arctan u - u / 2
  have hf_cont : Continuous f := by fun_prop
  have hf_deriv : ∀ u : ℝ, HasDerivAt f ((1 + u ^ 2)⁻¹ - 1 / 2) u := fun u ↦ by
    have h1 := Real.hasDerivAt_arctan u
    have h2 : HasDerivAt (fun v : ℝ ↦ v / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id u).div_const (2 : ℝ)
    exact (h1.sub h2).congr_deriv (by rw [one_div])
  have hf_mono : MonotoneOn f (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont.continuousOn
      (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hf_deriv u).deriv, sub_nonneg, one_div]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [hu.1, hu.2]
  have h0 : f 0 ≤ f s := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
  dsimp [f] at h0
  rw [Real.arctan_zero] at h0
  linarith

/-- Strict positivity of the printed `s`-for-`t` integral in Section 1.1.5, Eq (28):
`0 < ∫ s in Ioi 0, sin (s * arctan s) * (1 + s^2)^(-s/2) / (exp (2πs) - 1)`. -/
theorem abelPlana_s_for_t_integral_pos :
    0 < ∫ s in Ioi (0 : ℝ),
      Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2) / (Real.exp (2 * Real.pi * s) - 1) := by
  let f : ℝ → ℝ := fun s ↦
    Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2) / (Real.exp (2 * Real.pi * s) - 1)
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) := abelPlana_s_for_t_integrableOn
  have hf_Ioc : IntegrableOn f (Ioc (0 : ℝ) 2) := hf_int.mono_set fun _ hx ↦ hx.1
  have hf_Ioi2 : IntegrableOn f (Ioi (2 : ℝ)) := hf_int.mono_set fun _ hx ↦ zero_lt_two.trans hx
  have hsplit : ∫ s in Ioi (0 : ℝ), f s =
      (∫ s in Ioc (0 : ℝ) 2, f s) + ∫ s in Ioi (2 : ℝ), f s := by
    have hU : Ioc (0 : ℝ) 2 ∪ Ioi (2 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_two
    have hd : Disjoint (Ioc (0 : ℝ) 2) (Ioi (2 : ℝ)) := Ioc_disjoint_Ioi le_rfl
    rw [← hU, setIntegral_union hd measurableSet_Ioi hf_Ioc hf_Ioi2]
  have hf_pos_Ioc : ∀ s ∈ Ioc (0 : ℝ) 2, 0 ≤ f s := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have harg_pos : 0 < s * Real.arctan s := mul_pos hs0 (Real.arctan_pos.mpr hs0)
    have harg_lt : s * Real.arctan s < Real.pi := by
      calc s * Real.arctan s ≤ 2 * Real.arctan s :=
            mul_le_mul_of_nonneg_right hs.2 (Real.arctan_pos.mpr hs0).le
        _ < 2 * (Real.pi / 2) := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two s) zero_lt_two
        _ = Real.pi := by ring
    have hsin : 0 < Real.sin (s * Real.arctan s) := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
    have hexp : 0 < Real.exp (2 * Real.pi * s) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    dsimp [f]
    positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hf_sub_lb : ∀ s ∈ Ioc (1 / 4 : ℝ) (1 / 2), 1 / (2560 * Real.pi) ≤ f s := fun s hs ↦ by
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hs1 : s ≤ 1 := by linarith [hs.2]
    have harc_ge : s / 2 ≤ Real.arctan s := arctan_ge_half_mul_of_mem_Icc hs0 hs1
    have harg_ge : 1 / 32 ≤ s * Real.arctan s := by nlinarith [hs.1]
    have harg_le : s * Real.arctan s ≤ Real.pi / 2 := by
      have h1 : Real.arctan s < Real.pi / 2 := Real.arctan_lt_pi_div_two s
      nlinarith [hs.2, hpi_pos]
    have hsin_ge : 1 / (16 * Real.pi) ≤ Real.sin (s * Real.arctan s) := by
      have hj := Real.mul_le_sin (by linarith : 0 ≤ s * Real.arctan s) harg_le
      calc 1 / (16 * Real.pi) = (2 / Real.pi) * (1 / 32) := by ring
        _ ≤ (2 / Real.pi) * (s * Real.arctan s) := by gcongr
        _ ≤ Real.sin (s * Real.arctan s) := hj
    have hpow_ge : 1 / 2 ≤ (1 + s ^ 2) ^ (-s / 2) := by
      have hsq_le : 1 + s ^ 2 ≤ 2 := by nlinarith [hs.1, hs.2]
      have hpow1 : (2 : ℝ) ^ (-s / 2) ≤ (1 + s ^ 2) ^ (-s / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
      have hpow2 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-s / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2])
      norm_num at hpow2
      linarith
    have hexp_le : Real.exp (2 * Real.pi * s) - 1 ≤ 80 := by
      have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
      have hexp_arg : 2 * Real.pi * s ≤ 4 := by nlinarith [hs.2, hpi_pos]
      have h1 : Real.exp (2 * Real.pi * s) ≤ Real.exp 4 := Real.exp_le_exp.mpr hexp_arg
      have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h3 : (Real.exp 1) ^ 4 < 3 ^ 4 := by
        gcongr; exact Real.exp_one_lt_three
      norm_num at h3
      linarith
    have hexp_pos : 0 < Real.exp (2 * Real.pi * s) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos two_pos hpi_pos) (by linarith [hs.1])))
    have hnum_ge : (1 / (16 * Real.pi)) * (1 / 2) ≤
        Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2) :=
      mul_le_mul hsin_ge hpow_ge (by norm_num)
        (le_trans (div_nonneg zero_le_one (mul_pos (by norm_num) hpi_pos).le) hsin_ge)
    have hnum_nonneg : 0 ≤ Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2) :=
      mul_nonneg
        (le_trans (div_nonneg zero_le_one (mul_pos (by norm_num : (0 : ℝ) < 16) hpi_pos).le)
          hsin_ge)
        (Real.rpow_nonneg (by positivity) _)
    calc 1 / (2560 * Real.pi) = ((1 / (16 * Real.pi)) * (1 / 2)) / 80 := by ring
      _ ≤ (Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2)) /
            (Real.exp (2 * Real.pi * s) - 1) :=
          div_le_div₀ hnum_nonneg hnum_ge hexp_pos hexp_le
  have hIoc_ge : 1 / (10240 * Real.pi) ≤ ∫ s in Ioc (0 : ℝ) 2, f s := by
    have hsub_set : Ioc (1 / 4 : ℝ) (1 / 2) ⊆ Ioc (0 : ℝ) 2 := fun s hs ↦ ⟨by linarith [hs.1],
      by linarith [hs.2]⟩
    have hconst : (1 / (10240 * Real.pi) : ℝ) =
        ∫ _ in Ioc (1 / 4 : ℝ) (1 / 2), 1 / (2560 * Real.pi) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      ring
    have h1 : ∫ _ in Ioc (1 / 4 : ℝ) (1 / 2), (1 / (2560 * Real.pi) : ℝ) ≤
        ∫ s in Ioc (1 / 4 : ℝ) (1 / 2), f s :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hf_Ioc.mono_set hsub_set)
        measurableSet_Ioc hf_sub_lb
    have h2 : ∫ s in Ioc (1 / 4 : ℝ) (1 / 2), f s ≤ ∫ s in Ioc (0 : ℝ) 2, f s :=
      setIntegral_mono_set hf_Ioc (ae_restrict_of_forall_mem measurableSet_Ioc hf_pos_Ioc)
        (Eventually.of_forall hsub_set)
    linarith
  have hIoi_abs : |∫ s in Ioi (2 : ℝ), f s| < 1 / (59604 * Real.pi) := by
    have hdom2 : IntegrableOn (fun s : ℝ ↦ 2 * Real.exp (-(2 * Real.pi * s))) (Ioi (2 : ℝ)) :=
      ((integrableOn_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith [Real.pi_pos]) 2).mono_set
        (Ioi_subset_Ioi le_rfl)).congr_fun (fun s _ ↦ by simp [neg_mul]) measurableSet_Ioi
        |>.const_mul 2
    have hnorm_le : ‖∫ s in Ioi (2 : ℝ), f s‖ ≤
        ∫ s in Ioi (2 : ℝ), 2 * Real.exp (-(2 * Real.pi * s)) := by
      refine (norm_integral_le_integral_norm f).trans ?_
      refine setIntegral_mono_on hf_Ioi2.norm hdom2 measurableSet_Ioi fun s (hs : 2 < s) ↦ ?_
      have hexp_large : 4 ≤ Real.exp (2 * Real.pi * s) := by
        have hpi : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d2
        have hexp_arg : 12 ≤ 2 * Real.pi * s := by nlinarith
        have h1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * s) := Real.exp_le_exp.mpr hexp_arg
        have h2 : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := by
          gcongr; exact Real.exp_one_gt_two.le
        have h3 : (Real.exp 1) ^ 12 = Real.exp 12 := by
          rw [← Real.exp_nat_mul, mul_one]; norm_num
        linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
      have hexp_half : Real.exp (2 * Real.pi * s) / 2 ≤ Real.exp (2 * Real.pi * s) - 1 := by
        linarith
      have hden_inv : (Real.exp (2 * Real.pi * s) - 1)⁻¹ ≤ 2 * Real.exp (-(2 * Real.pi * s)) := by
        have hinv := inv_anti₀ (by linarith : 0 < Real.exp (2 * Real.pi * s) / 2) hexp_half
        refine hinv.trans_eq ?_
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos _).ne']
      have hpow_le : (1 + s ^ 2) ^ (-s / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
      dsimp [f]
      rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_pos (by linarith : 0 < Real.exp (2 * Real.pi * s) - 1), div_eq_mul_inv]
      calc |Real.sin (s * Real.arctan s)| * (1 + s ^ 2) ^ (-s / 2) *
            (Real.exp (2 * Real.pi * s) - 1)⁻¹
          ≤ 1 * 1 * (2 * Real.exp (-(2 * Real.pi * s))) := by
            exact mul_le_mul (mul_le_mul (Real.abs_sin_le_one _) hpow_le
              (Real.rpow_nonneg (by positivity) _) zero_le_one) hden_inv
              (inv_nonneg.mpr (by linarith : 0 ≤ Real.exp (2 * Real.pi * s) - 1))
              (by norm_num)
        _ = 2 * Real.exp (-(2 * Real.pi * s)) := by ring
    have hint2_val : ∫ s in Ioi (2 : ℝ), 2 * Real.exp (-(2 * Real.pi * s)) =
        Real.exp (-4 * Real.pi) / Real.pi := by
      have h := integral_exp_mul_Ioi (a := -(2 * Real.pi)) (by linarith [Real.pi_pos]) 2
      have hrew : (∫ s in Ioi (2 : ℝ), 2 * Real.exp (-(2 * Real.pi * s))) =
          2 * ∫ s in Ioi (2 : ℝ), Real.exp (-(2 * Real.pi) * s) := by
        rw [integral_const_mul]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring_nf
      rw [hrew, h]
      have hexp_eq : Real.exp (-(2 * Real.pi) * 2) = Real.exp (-4 * Real.pi) := by
        congr 1; ring
      rw [hexp_eq]
      field_simp [Real.pi_ne_zero]
    have hexp4pi : (59604 : ℝ) < Real.exp (4 * Real.pi) := by
      have hpi : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d2
      have harg : (12 : ℝ) < 4 * Real.pi := by linarith
      have h1 : Real.exp 12 < Real.exp (4 * Real.pi) := Real.exp_lt_exp.mpr harg
      have h2 : (5 / 2 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := by
        gcongr
        exact lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : (Real.exp 1) ^ 12 = Real.exp 12 := by
        rw [← Real.exp_nat_mul, mul_one]; norm_num
      have h4 : (59604 : ℝ) < (5 / 2 : ℝ) ^ 12 := by norm_num
      linarith
    have hlt_pi : Real.exp (-4 * Real.pi) / Real.pi < 1 / (59604 * Real.pi) := by
      rw [show (-4 * Real.pi : ℝ) = -(4 * Real.pi) by ring, Real.exp_neg, div_eq_mul_inv,
        one_div, mul_inv (59604 : ℝ) Real.pi]
      exact mul_lt_mul_of_pos_right (inv_strictAnti₀ (by norm_num) hexp4pi)
        (inv_pos.mpr Real.pi_pos)
    rw [Real.norm_eq_abs] at hnorm_le
    linarith
  have hbound_lo := (abs_lt.mp hIoi_abs).1
  have hmargin : 1 / (59604 * Real.pi) < 1 / (10240 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith [Real.pi_pos])
  dsimp [f] at hsplit hIoc_ge hbound_lo
  linarith

/-- Counterexample to the literal `s`-for-`t` integrand in Section 1.1.5, Eq (28):
`ζ(0) = -1 / 2 ≠ 1 / 2 + 1 / (0 - 1) + 2 * ∫_0^∞ sin(s arctan s)(1+s^2)^{-s/2}/(e^{2πs}-1) ds`.
-/
theorem riemannZeta_zero_ne_abelPlana_s_for_t :
    riemannZeta 0 ≠
      1 / 2 + 1 / ((0 : ℂ) - 1) +
        2 * ((∫ s in Ioi (0 : ℝ),
          Real.sin (s * Real.arctan s) * (1 + s ^ 2) ^ (-s / 2) /
            (Real.exp (2 * Real.pi * s) - 1) : ℝ) : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  rw [riemannZeta_zero, show (1 / 2 + 1 / ((0 : ℂ) - 1) : ℂ) = (-1 / 2 : ℂ) by norm_num] at hre
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat, Complex.one_re,
    Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  have hpos := abelPlana_s_for_t_integral_pos
  linarith

end Papers.arxiv_1207_1126

end

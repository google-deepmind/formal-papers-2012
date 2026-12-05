module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Yen, R. E. Taam, Ken H. C. Yeh, K. C.
   Chang (compiled TeX: K. C. Jea), "Self-gravitational force calculation of infinitesimally thin
   gaseous disks", arXiv:1210.1912 (v1), https://arxiv.org/abs/1210.1912, DOI:
   https://doi.org/10.1016/j.jcp.2012.08.003. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Polar Trapezoidal Quadrature Error Asymptotics

Integrability, sharp two-sided error bounds, positivity, and first-order asymptotic convergence rate
for trapezoidal quadrature of $\ln(1 - \cos\theta)$ over $[-\theta_k, \theta_k]$ with
$\theta_k = 2^{-k}$, under standard Lean axioms.

## Main declarations

* `polarSingularStep`, `polarSingularTrapError`, `intervalIntegrable_log_one_sub_cos`,
  `abs_integral_log_one_sub_cos_sub_trapezoidalRule_bounds`, `polarSingularTrapError_pos`,
  `tendsto_polarSingularTrapError_div_step`, `tendsto_logb_polarSingularTrapError_ratio`.

## Source correspondence

* `manuscriptR2T2.tex` (`arXiv:1210.1912v1`, Section 6,
  `\label{tblSingular}`, lines 1316–1328): `polarSingularStep`, `polarSingularTrapError`,
  `abs_integral_log_one_sub_cos_sub_trapezoidalRule_bounds`, `polarSingularTrapError_pos`,
  `tendsto_polarSingularTrapError_div_step`, `tendsto_logb_polarSingularTrapError_ratio`.

## Formalization notes

* Section 6 (line 1321): displayed formula omits a closing parenthesis in
  $\frac{1}{2}(\ln(1-\cos(\theta_k)) + \ln(1-\cos(-\theta_k))\,2(\theta_k)$, interpreted
  consistently with Table `\label{tblSingular}` as `intervalIntegral.trapezoidalRule`.
-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_1210_1912

/-! ### Singular Polar Trapezoidal Quadrature Error $E_k$ and First-Order Asymptotics -/

/-- Dyadic angular half-step $\theta_k = 1 / 2^k$ for the singular polar quadrature test. -/
noncomputable def polarSingularStep (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ k
theorem polarSingularStep_def : polarSingularStep = fun k : ℕ ↦ 1 / (2 : ℝ) ^ k := by rfl
@[simp, grind =] theorem polarSingularStep_apply (k : ℕ) :
    polarSingularStep k = 1 / (2 : ℝ) ^ k := by rfl

/-- Trapezoidal quadrature error $E_k$ of $\ln(1 - \cos\theta)$ over $[-\theta_k, \theta_k]$. -/
noncomputable def polarSingularTrapError (k : ℕ) : ℝ :=
  |(∫ θ in -polarSingularStep k..polarSingularStep k, Real.log (1 - Real.cos θ)) -
    intervalIntegral.trapezoidalRule (fun θ ↦ Real.log (1 - Real.cos θ))
      (-polarSingularStep k) (polarSingularStep k)|
theorem polarSingularTrapError_def : polarSingularTrapError = fun k : ℕ ↦
    |(∫ θ in -polarSingularStep k..polarSingularStep k, Real.log (1 - Real.cos θ)) -
      intervalIntegral.trapezoidalRule (fun θ ↦ Real.log (1 - Real.cos θ))
        (-polarSingularStep k) (polarSingularStep k)| := by rfl
@[simp, grind =] theorem polarSingularTrapError_apply (k : ℕ) :
    polarSingularTrapError k =
      |(∫ θ in -polarSingularStep k..polarSingularStep k, Real.log (1 - Real.cos θ)) -
        intervalIntegral.trapezoidalRule (fun θ ↦ Real.log (1 - Real.cos θ))
          (-polarSingularStep k) (polarSingularStep k)| := by rfl

private lemma one_sub_cos_eq_sq_sinc {θ : ℝ} (hθ : θ ≠ 0) :
    1 - Real.cos θ = (θ ^ 2 / 2) * Real.sinc (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  have hsin : Real.sin (θ / 2) = (θ / 2) * Real.sinc (θ / 2) := by
    have h2 : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
    rw [Real.sinc_of_ne_zero h2]; field_simp
  rw [hcos, Real.cos_two_mul]
  have hsq := Real.cos_sq_add_sin_sq (θ / 2)
  have h1 : 1 - (2 * Real.cos (θ / 2) ^ 2 - 1) = 2 * Real.sin (θ / 2) ^ 2 := by linarith
  rw [h1, hsin]; ring

private lemma sinc_half_pos_of_abs_le_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    0 < Real.sinc (θ / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; linarith
  have hle := Real.sinc_le_sinc_of_abs_le (x := θ / 2) (y := Real.pi / 2)
    (by rwa [abs_of_pos (half_pos hpi)]) (by rw [abs_of_pos (half_pos hpi)]; linarith)
  rw [Real.sinc_pi_div_two] at hle
  exact lt_of_lt_of_le (by positivity) hle

private lemma log_one_sub_cos_decomp {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    Real.log (1 - Real.cos θ) =
      -Real.log 2 + 2 * Real.log θ + 2 * Real.log (Real.sinc (θ / 2)) := by
  have hsinc : 0 < Real.sinc (θ / 2) := sinc_half_pos_of_abs_le_pi (by rwa [abs_of_pos hθ0])
  rw [one_sub_cos_eq_sq_sinc hθ0.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) two_ne_zero,
    Real.log_pow, Real.log_pow]; push_cast; ring

private lemma neg_one_lt_log_sinc_half {h : ℝ} (hh : 0 < h) (hpi : h ≤ Real.pi) :
    -1 < Real.log (Real.sinc (h / 2)) := by
  have hjordan : 2 / Real.pi ≤ Real.sin (h / 2) / (h / 2) := by
    have hm := Real.mul_le_sin (half_pos hh).le (by linarith : h / 2 ≤ Real.pi / 2)
    exact (le_div_iff₀ (half_pos hh)).mpr hm
  have hexp : Real.exp (-1) < 2 / Real.pi := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hinv : Real.exp (-1) < (1 : ℝ) / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) he2
    have hpi4 : (1 : ℝ) / 2 < 2 / Real.pi := by
      rw [div_lt_div_iff₀ zero_lt_two Real.pi_pos]; linarith [Real.pi_lt_four]
    exact hinv.trans hpi4
  rw [Real.sinc_of_ne_zero (half_pos hh).ne']
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (hexp.trans_le hjordan)

private lemma intervalIntegrable_log_one_sub_cos_zero_right {h : ℝ}
    (hh : 0 < h) (hpi : h ≤ Real.pi) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (1 - Real.cos θ)) volume 0 h := by
  have hcont_sinc : ContinuousOn (fun θ : ℝ ↦ 2 * Real.log (Real.sinc (θ / 2))) (uIcc 0 h) := by
    rw [uIcc_of_le hh.le]
    refine continuousOn_const.mul (ContinuousOn.log
      (Real.continuous_sinc.comp (continuous_id.div_const 2)).continuousOn fun θ hθ ↦ ?_)
    exact (sinc_half_pos_of_abs_le_pi (by rw [abs_of_nonneg hθ.1]; exact hθ.2.trans hpi)).ne'
  have hsum : IntervalIntegrable
      (fun θ : ℝ ↦ -Real.log 2 + 2 * Real.log θ + 2 * Real.log (Real.sinc (θ / 2)))
      volume 0 h :=
    (intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.const_mul 2)).add
      hcont_sinc.intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le] at hsum ⊢
  exact hsum.congr_fun (fun θ hθ ↦ (log_one_sub_cos_decomp hθ.1 (hθ.2.trans hpi)).symm)
    measurableSet_Ioc

/-- Integrability of $\ln(1 - \cos\theta)$ on $[-h, h]$ for every $0 < h \le \pi$. -/
theorem intervalIntegrable_log_one_sub_cos {h : ℝ} (hh : 0 < h) (hpi : h ≤ Real.pi) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (1 - Real.cos θ)) volume (-h) h := by
  have hpos := intervalIntegrable_log_one_sub_cos_zero_right hh hpi
  have hneg : IntervalIntegrable (fun θ : ℝ ↦ Real.log (1 - Real.cos θ)) volume (-h) 0 := by
    have hc := (hpos.comp_mul_left (c := -1)).symm
    rw [show (0 : ℝ) / -1 = 0 by norm_num, show h / -1 = -h by ring] at hc
    simpa only [neg_one_mul, Real.cos_neg] using hc
  exact hneg.trans hpos

private lemma integral_log_from_zero_aux {h : ℝ} (hh : 0 < h) :
    ∫ θ in (0 : ℝ)..h, Real.log θ = h * Real.log h - h := by
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) h,
      HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log θ) θ := by
    intro θ hθ
    have h1 := ((hasDerivAt_id' θ).mul (Real.hasDerivAt_log hθ.1.ne')).sub (hasDerivAt_id' θ)
    refine h1.congr_deriv ?_
    rw [one_mul, mul_inv_cancel₀ hθ.1.ne', add_sub_cancel_right]
  have hlim_mul : Tendsto (fun t : ℝ ↦ t * Real.log t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ 2 * Real.sqrt t) :=
        continuous_const.mul Real.continuous_sqrt
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t (ht0 : 0 < t) (ht1 : t < 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0,
      abs_of_nonpos (Real.log_nonpos ht0.le ht1.le), mul_neg]
    have hy_pos : 0 < Real.sqrt t⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr ht0)
    have hlog_sq : Real.log t = -(2 * Real.log (Real.sqrt t⁻¹)) := by
      have hsq : (Real.sqrt t⁻¹) ^ 2 = t⁻¹ := Real.sq_sqrt (inv_pos.mpr ht0).le
      have h2 : 2 * Real.log (Real.sqrt t⁻¹) = Real.log ((Real.sqrt t⁻¹) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [h2, hsq, Real.log_inv, neg_neg]
    have hle_y : Real.log (Real.sqrt t⁻¹) ≤ Real.sqrt t⁻¹ := by
      linarith [Real.add_one_le_exp (Real.log (Real.sqrt t⁻¹)), Real.exp_log hy_pos]
    have hmul_sqrt : t * Real.sqrt t⁻¹ = Real.sqrt t := by
      nth_rw 1 [← Real.sqrt_sq ht0.le]
      rw [← Real.sqrt_mul (sq_nonneg t), sq, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
    calc -(t * Real.log t) = 2 * (t * Real.log (Real.sqrt t⁻¹)) := by rw [hlog_sq]; ring
      _ ≤ 2 * (t * Real.sqrt t⁻¹) := by nlinarith
      _ = 2 * Real.sqrt t := by rw [hmul_sqrt]
  have ha : Tendsto (fun t : ℝ ↦ t * Real.log t - t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hlim_mul.sub continuousAt_id.continuousWithinAt
  have hb : Tendsto (fun t : ℝ ↦ t * Real.log t - t) (nhdsWithin h (Iio h))
      (nhds (h * Real.log h - h)) :=
    ((continuousAt_id.mul (Real.continuousAt_log hh.ne')).sub continuousAt_id).continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hh hderiv
    intervalIntegral.intervalIntegrable_log' ha hb).trans (sub_zero _)

/-- Sharp two-sided bounds on the trapezoidal quadrature error of $\ln(1 - \cos\theta)$ over
$[-h, h]$ ($0 < h \le \pi$):
$4h(1 + \ln(\frac{\sin(h/2)}{h/2})) \le
|\int_{-h}^h \ln(1 - \cos\theta)\,d\theta - T_h| \le 4h$. -/
theorem abs_integral_log_one_sub_cos_sub_trapezoidalRule_bounds {h : ℝ}
    (hh : 0 < h) (hpi : h ≤ Real.pi) :
    4 * h * (1 + Real.log (Real.sin (h / 2) / (h / 2))) ≤
      |(∫ θ in -h..h, Real.log (1 - Real.cos θ)) -
        intervalIntegral.trapezoidalRule (fun θ ↦ Real.log (1 - Real.cos θ)) (-h) h| ∧
    |(∫ θ in -h..h, Real.log (1 - Real.cos θ)) -
        intervalIntegral.trapezoidalRule (fun θ ↦ Real.log (1 - Real.cos θ)) (-h) h| ≤ 4 * h := by
  let f : ℝ → ℝ := fun θ ↦ Real.log (1 - Real.cos θ)
  have hpos := intervalIntegrable_log_one_sub_cos_zero_right hh hpi
  have hneg : IntervalIntegrable f volume (-h) 0 := by
    have hc := (hpos.comp_mul_left (c := -1)).symm
    rw [show (0 : ℝ) / -1 = 0 by norm_num, show h / -1 = -h by ring] at hc
    simpa only [f, neg_one_mul, Real.cos_neg] using hc
  have heven_int : ∫ θ in -h..h, f θ = 2 * ∫ θ in (0 : ℝ)..h, f θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg hpos]
    have hcomp : ∫ θ in -h..(0 : ℝ), f θ = ∫ θ in (0 : ℝ)..h, f θ := by
      have h1 : (∫ θ in -h..(0 : ℝ), f (-θ)) = ∫ θ in -(0 : ℝ)..-(-h), f θ :=
        intervalIntegral.integral_comp_neg (a := -h) (b := 0) (f := f)
      simp only [f, Real.cos_neg, neg_zero, neg_neg] at h1; exact h1
    linarith
  have hcont_sinc : ContinuousOn (fun θ : ℝ ↦ Real.log (Real.sinc (θ / 2))) (Icc 0 h) :=
    ContinuousOn.log (Real.continuous_sinc.comp (continuous_id.div_const 2)).continuousOn
      fun θ hθ ↦ (sinc_half_pos_of_abs_le_pi (by rw [abs_of_nonneg hθ.1]; exact hθ.2.trans hpi)).ne'
  have hsinc_ii : IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.sinc (θ / 2))) volume 0 h :=
    (by rwa [uIcc_of_le hh.le] : ContinuousOn _ (uIcc 0 h)).intervalIntegrable
  have hhalf_int : ∫ θ in (0 : ℝ)..h, f θ =
      -h * Real.log 2 + 2 * (h * Real.log h - h) +
        2 * ∫ θ in (0 : ℝ)..h, Real.log (Real.sinc (θ / 2)) := by
    have hcongr : ∫ θ in (0 : ℝ)..h, f θ =
        ∫ θ in (0 : ℝ)..h,
          ((-Real.log 2 + 2 * Real.log θ) + 2 * Real.log (Real.sinc (θ / 2))) := by
      rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ by
        rw [show f θ = Real.log (1 - Real.cos θ) from rfl,
          log_one_sub_cos_decomp hθ.1 (hθ.2.trans hpi)]
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ -Real.log 2 + 2 * Real.log θ) volume 0 h :=
      intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.const_mul 2)
    rw [hcongr, intervalIntegral.integral_add hi1 (hsinc_ii.const_mul 2),
      intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_log'.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_log_from_zero_aux hh, smul_eq_mul]
    ring
  have htrap : intervalIntegral.trapezoidalRule f (-h) h =
      2 * h * (-Real.log 2 + 2 * Real.log h + 2 * Real.log (Real.sinc (h / 2))) := by
    rw [intervalIntegral.trapezoidalRule_def]
    simp only [f, Real.cos_neg, log_one_sub_cos_decomp hh hpi]; ring
  have hdiff : (∫ θ in -h..h, f θ) - intervalIntegral.trapezoidalRule f (-h) h =
      -4 * h + 4 * ((∫ θ in (0 : ℝ)..h, Real.log (Real.sinc (θ / 2))) -
        h * Real.log (Real.sinc (h / 2))) := by
    rw [heven_int, hhalf_int, htrap]; ring
  have hsinc_h_pos : 0 < Real.sinc (h / 2) :=
    sinc_half_pos_of_abs_le_pi (by rwa [abs_of_pos hh])
  have hsinc_bounds : ∀ θ ∈ Ioc (0 : ℝ) h,
      Real.log (Real.sinc (h / 2)) ≤ Real.log (Real.sinc (θ / 2)) ∧
      Real.log (Real.sinc (θ / 2)) ≤ 0 := by
    rintro θ ⟨hθ0, hθh⟩
    have hsθ_pos : 0 < Real.sinc (θ / 2) :=
      sinc_half_pos_of_abs_le_pi (by rw [abs_of_pos hθ0]; exact hθh.trans hpi)
    have hmono : Real.sinc (h / 2) ≤ Real.sinc (θ / 2) :=
      Real.sinc_le_sinc_of_abs_le
        (by rw [abs_of_pos (half_pos hθ0), abs_of_pos (half_pos hh)]; linarith)
        (by rw [abs_of_pos (half_pos hh)]; linarith)
    exact ⟨Real.log_le_log hsinc_h_pos hmono, Real.log_nonpos hsθ_pos.le (Real.sinc_le_one _)⟩
  have hint_lo : h * Real.log (Real.sinc (h / 2)) ≤
      ∫ θ in (0 : ℝ)..h, Real.log (Real.sinc (θ / 2)) := by
    rw [intervalIntegral.integral_of_le hh.le]
    have hc : ∫ _ in Ioc (0 : ℝ) h, Real.log (Real.sinc (h / 2)) =
        h * Real.log (Real.sinc (h / 2)) := by
      rw [← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    rw [← hc]
    exact setIntegral_mono_on (intervalIntegrable_const.1) hsinc_ii.1 measurableSet_Ioc
      fun θ hθ ↦ (hsinc_bounds θ hθ).1
  have hint_hi : ∫ θ in (0 : ℝ)..h, Real.log (Real.sinc (θ / 2)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hh.le]
    exact (setIntegral_mono_on hsinc_ii.1 integrableOn_zero measurableSet_Ioc
      fun θ hθ ↦ (hsinc_bounds θ hθ).2).trans_eq
      (integral_zero (μ := volume.restrict (Ioc (0 : ℝ) h)) (G := ℝ))
  have hlog_gt : -1 < Real.log (Real.sinc (h / 2)) := neg_one_lt_log_sinc_half hh hpi
  have hmul_lt : -h < h * Real.log (Real.sinc (h / 2)) := by nlinarith
  have hsinc_eq : Real.sinc (h / 2) = Real.sin (h / 2) / (h / 2) :=
    Real.sinc_of_ne_zero (half_pos hh).ne'
  rw [show |(∫ θ in -h..h, Real.log (1 - Real.cos θ)) -
      intervalIntegral.trapezoidalRule (fun θ ↦ Real.log (1 - Real.cos θ)) (-h) h| =
      |(∫ θ in -h..h, f θ) - intervalIntegral.trapezoidalRule f (-h) h| from rfl,
    hdiff, ← hsinc_eq]
  exact ⟨by linarith [le_abs_self (-4 * h + 4 * ((∫ θ in (0 : ℝ)..h,
      Real.log (Real.sinc (θ / 2))) - h * Real.log (Real.sinc (h / 2)))),
      neg_le_abs (-4 * h + 4 * ((∫ θ in (0 : ℝ)..h,
      Real.log (Real.sinc (θ / 2))) - h * Real.log (Real.sinc (h / 2))))],
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma polarSingularStep_pos (k : ℕ) : 0 < polarSingularStep k := by
  rw [polarSingularStep_apply]; positivity

private lemma polarSingularStep_le_pi (k : ℕ) : polarSingularStep k ≤ Real.pi := by
  rw [polarSingularStep_apply]
  have h1 : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  linarith [Real.pi_gt_three]

/-- Strict positivity $E_k > 0$ of the singular polar trapezoidal error for every
$k \in \mathbb{N}$. -/
theorem polarSingularTrapError_pos (k : ℕ) : 0 < polarSingularTrapError k := by
  set h : ℝ := polarSingularStep k
  have hh : 0 < h := polarSingularStep_pos k
  have hpi : h ≤ Real.pi := polarSingularStep_le_pi k
  have hlo := (abs_integral_log_one_sub_cos_sub_trapezoidalRule_bounds hh hpi).1
  rw [← polarSingularTrapError_apply] at hlo
  have hlog_gt := neg_one_lt_log_sinc_half hh hpi
  rw [Real.sinc_of_ne_zero (half_pos hh).ne'] at hlog_gt
  exact lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) hlo

/-- Exact asymptotic constant $\lim_{k \to \infty} E_k / \theta_k = 4$. -/
theorem tendsto_polarSingularTrapError_div_step :
    Tendsto (fun k : ℕ ↦ polarSingularTrapError k / polarSingularStep k) atTop (nhds 4) := by
  have hstep0 : Tendsto polarSingularStep atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    exact hp.congr fun k ↦ by rw [polarSingularStep_apply, one_div_pow]
  have hsinc1 : Tendsto
      (fun k : ℕ ↦ Real.sin (polarSingularStep k / 2) / (polarSingularStep k / 2))
      atTop (nhds 1) := by
    have hhalf : Tendsto (fun k : ℕ ↦ polarSingularStep k / 2) atTop (nhds 0) := by
      simpa only [zero_div] using hstep0.div_const (2 : ℝ)
    have hc : Tendsto (fun k : ℕ ↦ Real.sinc (polarSingularStep k / 2)) atTop (nhds 1) := by
      have ht := Real.continuous_sinc.continuousAt.tendsto.comp hhalf
      rw [Real.sinc_zero] at ht
      exact ht.congr fun _ ↦ rfl
    exact hc.congr fun k ↦ Real.sinc_of_ne_zero (half_pos (polarSingularStep_pos k)).ne'
  have hlo_lim : Tendsto
      (fun k : ℕ ↦ 4 * (1 + Real.log (Real.sin (polarSingularStep k / 2) /
        (polarSingularStep k / 2))))
      atTop (nhds 4) := by
    have hlog0 : Tendsto
        (fun k : ℕ ↦ Real.log (Real.sin (polarSingularStep k / 2) / (polarSingularStep k / 2)))
        atTop (nhds 0) := by
      have ht := (Real.continuousAt_log one_ne_zero).tendsto.comp hsinc1
      rw [Real.log_one] at ht
      exact ht.congr fun _ ↦ rfl
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hlog0).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds (fun k ↦ ?_)
    (fun k ↦ ?_)
  · have hb := (abs_integral_log_one_sub_cos_sub_trapezoidalRule_bounds
      (polarSingularStep_pos k) (polarSingularStep_le_pi k)).1
    rw [← polarSingularTrapError_apply] at hb
    exact (le_div_iff₀ (polarSingularStep_pos k)).mpr (by linarith)
  · have hb := (abs_integral_log_one_sub_cos_sub_trapezoidalRule_bounds
      (polarSingularStep_pos k) (polarSingularStep_le_pi k)).2
    rw [← polarSingularTrapError_apply] at hb
    exact (div_le_iff₀ (polarSingularStep_pos k)).mpr (by linarith)

/-- Exact first-order asymptotic convergence rate
$\lim_{k \to \infty} \log_2(E_{k-1} / E_k) = 1$ of the singular polar trapezoidal error. -/
theorem tendsto_logb_polarSingularTrapError_ratio :
    Tendsto (fun k : ℕ ↦ Real.logb 2 (polarSingularTrapError (k - 1) / polarSingularTrapError k))
      atTop (nhds 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hlim := tendsto_polarSingularTrapError_div_step
  have hlim1 : Tendsto (fun k : ℕ ↦ polarSingularTrapError (k + 1) / polarSingularStep (k + 1))
      atTop (nhds 4) := (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
  have hrat : Tendsto (fun k : ℕ ↦ polarSingularTrapError k / polarSingularTrapError (k + 1))
      atTop (nhds 2) := by
    have hq := (hlim.div hlim1 (by norm_num : (4 : ℝ) ≠ 0)).const_mul 2
    rw [div_self (by norm_num : (4 : ℝ) ≠ 0), mul_one] at hq
    refine hq.congr fun k ↦ ?_
    have hs0 : polarSingularStep k ≠ 0 := (polarSingularStep_pos k).ne'
    have hs1 : polarSingularStep (k + 1) ≠ 0 := (polarSingularStep_pos (k + 1)).ne'
    have he1 : polarSingularTrapError (k + 1) ≠ 0 := (polarSingularTrapError_pos (k + 1)).ne'
    have hstep_rat : polarSingularStep k = 2 * polarSingularStep (k + 1) := by
      rw [polarSingularStep_apply, polarSingularStep_apply, pow_succ]; field_simp
    dsimp only [Pi.div_apply]
    field_simp; rw [hstep_rat]; ring
  have hlog2 : Tendsto (fun x : ℝ ↦ Real.log x / Real.log 2) (nhds 2) (nhds 1) := by
    have h := (Real.continuousAt_log (two_ne_zero : (2 : ℝ) ≠ 0)).tendsto.div_const (Real.log 2)
    rwa [div_self (Real.log_pos one_lt_two).ne'] at h
  refine (hlog2.comp hrat).congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.add_sub_cancel, Real.log_div_log]

end Papers.arxiv_1210_1912

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorsten Prustel, Martin
   Meier-Schellersheim, "Note on an integral expression for the average lifetime of the bound
   state in 2D", arXiv:1210.1265 (v1), https://arxiv.org/abs/1210.1265. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1210_1265.Integrability

import PaperLib.Analysis.CompletelyMonotone.StieltjesBoundary
import PaperLib.Analysis.CylinderFunction.Hankel
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexRatio
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Complex.UpperLogContinuity

/-!
# Section 2 (Part 2): Master Stieltjes Identity, Substitution, and Small-`x` Divergence

This module formalizes Eqs. `(2.5)`–`(2.6)` of Thorsten Prüstel and Martin
Meier-Schellersheim, *"Note on an integral expression for the average lifetime of the bound state
in 2D"*, `arXiv:1210.1265v1`, proving the master Stieltjes representation via slit-plane
holomorphicity, Pick positivity, and Stieltjes–Perron boundary density recovery, the `ξ = φ^2`
substitution identity Eq. `(2.6)`, and the `x → 0⁺` divergence of both sides.

## Main declarations

* `Papers.arxiv_1210_1265.masterStieltjesLHS_eq_pos_div`: positive rational fraction
  form of `masterStieltjesLHS h kd t` for `h > 0`, `kd > 0`, `t > 0`.
* `Papers.arxiv_1210_1265.integrableOn_masterStieltjesRHS_integrand`,
  `Papers.arxiv_1210_1265.masterStieltjesLHS_eq_RHS`: Eq. `(2.5)`.
* `Papers.arxiv_1210_1265.integrableOn_masterStieltjesSubstRHS_integrand`,
  `Papers.arxiv_1210_1265.masterStieltjesRHS_eq_subst`: Eq. `(2.6)` under `ξ = φ^2`.

## Source correspondence

* `Integral_Pruestel.tex` (`arXiv:1210.1265v1`):
  * Eq. `(2.5)` (`\label{master}`, L167–169): `integrableOn_masterStieltjesRHS_integrand`,
    `masterStieltjesLHS_eq_RHS`.
  * Eq. `(2.6)` (L172–173): `integrableOn_masterStieltjesSubstRHS_integrand`,
    `masterStieltjesRHS_eq_subst`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_1265

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### Complex branch-cut, denominator nonvanishing, and endpoint limits -/

private lemma cpow_half_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ ((1 / 2 : ℝ) : ℂ)).re := by
  rw [show ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) by push_cast; norm_num, Complex.cpow_inv_two_re]
  refine Real.sqrt_pos.mpr (div_pos ?_ zero_lt_two)
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · linarith [norm_nonneg z]
  · have hlt : |z.re| < ‖z‖ := by
      have hsq : |z.re| ^ 2 < ‖z‖ ^ 2 := by
        rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_pos_of_ne_zero him]
      nlinarith [norm_nonneg z, abs_nonneg z.re]
    linarith [neg_abs_le z.re]

private lemma cpow_half_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (z ^ ((1 / 2 : ℝ) : ℂ)).im := by
  rw [show ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) by push_cast; norm_num,
    Complex.cpow_inv_two_im_eq_sqrt hz.le]
  refine Real.sqrt_pos.mpr (div_pos ?_ zero_lt_two)
  have hlt : |z.re| < ‖z‖ := by
    have hsq : |z.re| ^ 2 < ‖z‖ ^ 2 := by
      rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_pos_of_pos hz]
    nlinarith [norm_nonneg z, abs_nonneg z.re]
  linarith [le_abs_self z.re]

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = z := by
  rw [show ((1 / 2 : ℝ) : ℂ) = ((OfNat.ofNat 2 : ℂ)⁻¹) by push_cast; norm_num]
  exact Complex.cpow_ofNat_inv_pow z 2

private lemma cpow_half_ofReal_neg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (-(ξ : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = Complex.I * (Real.sqrt ξ : ℂ) := by
  rw [show ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) by push_cast; norm_num]
  apply Complex.ext
  · rw [Complex.cpow_inv_two_re]
    simp [abs_of_nonneg hξ]
  · rw [Complex.cpow_inv_two_im_eq_sqrt (by simp)]
    simp [abs_of_nonneg hξ]

private lemma complex_besselJ_zero_ofReal {r : ℝ} (hr : 0 < r) :
    Complex.besselJ 0 (r : ℂ) = (Real.besselJ 0 r : ℂ) := by
  simpa using (Real.ofReal_besselJ_of_pos 0 hr).symm

private lemma complex_besselJ_one_ofReal {r : ℝ} (hr : 0 < r) :
    Complex.besselJ 1 (r : ℂ) = (Real.besselJ 1 r : ℂ) := by
  simpa using (Real.ofReal_besselJ_of_pos 1 hr).symm

private lemma complex_besselY_zero_ofReal {r : ℝ} (hr : 0 < r) :
    Complex.besselY 0 (r : ℂ) = (Real.besselY 0 r : ℂ) := by
  simpa using (Real.ofReal_besselY_of_pos 0 hr).symm

private lemma complex_besselY_one_ofReal {r : ℝ} (hr : 0 < r) :
    Complex.besselY 1 (r : ℂ) = (Real.besselY 1 r : ℂ) := by
  simpa using (Real.ofReal_besselY_of_pos 1 hr).symm

private lemma master_denom_ne_zero {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    (z + (kd : ℂ)) * Complex.besselK 1 (z ^ ((1 / 2 : ℝ) : ℂ)) +
        (h : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) * Complex.besselK 0 (z ^ ((1 / 2 : ℝ) : ℂ)) ≠ 0 := by
  set w : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
  have hw_re : 0 < w.re := cpow_half_re_pos hz
  have hK1_ne : Complex.besselK 1 w ≠ 0 := Complex.besselK_ne_zero 1 hw_re
  rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
  · set zc : ℂ := starRingEnd ℂ z
    set wc : ℂ := zc ^ ((1 / 2 : ℝ) : ℂ)
    have hzc_mem : zc ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [zc, him_neg.ne]))
    have hwc_re : 0 < wc.re := cpow_half_re_pos hzc_mem
    have hwc_im : 0 < wc.im := cpow_half_im_pos (by simp [zc, him_neg])
    have hw_conj : starRingEnd ℂ w = wc := by
      have harg : zc.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hzc_mem
      have hc := Complex.cpow_conj zc ((1 / 2 : ℝ) : ℂ) harg
      have hhalf : starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [hhalf] at hc
      have hzz : starRingEnd ℂ zc = z := by simp [zc]
      rw [hzz] at hc
      exact hc.symm
    have hK1c_ne : Complex.besselK 1 wc ≠ 0 := Complex.besselK_ne_zero 1 hwc_re
    have hpick_c : 0 < (wc * Complex.besselK 0 wc / Complex.besselK 1 wc).im := by
      simpa using Complex.im_mul_besselK_div_besselK_add_one_pos 0 hwc_re hwc_im
    have hQc_im :
        0 < (zc + (kd : ℂ) + (h : ℂ) * (wc * Complex.besselK 0 wc / Complex.besselK 1 wc)).im := by
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero, zc, Complex.conj_im]
      nlinarith
    have hQc_ne :
        zc + (kd : ℂ) + (h : ℂ) * (wc * Complex.besselK 0 wc / Complex.besselK 1 wc) ≠ 0 :=
      fun h0 ↦ by rw [h0, Complex.zero_im] at hQc_im; exact lt_irrefl 0 hQc_im
    have hDc_ne : (zc + (kd : ℂ)) * Complex.besselK 1 wc +
        (h : ℂ) * wc * Complex.besselK 0 wc ≠ 0 := by
      intro h0
      apply hQc_ne
      calc zc + (kd : ℂ) + (h : ℂ) * (wc * Complex.besselK 0 wc / Complex.besselK 1 wc)
          = ((zc + (kd : ℂ)) * Complex.besselK 1 wc +
              (h : ℂ) * wc * Complex.besselK 0 wc) / Complex.besselK 1 wc := by
            field_simp [hK1c_ne]
        _ = 0 := by rw [h0, zero_div]
    intro h0
    apply hDc_ne
    have hc := congrArg (starRingEnd ℂ) h0
    simp only [map_add, map_mul, Complex.conj_ofReal, map_zero] at hc
    rw [hw_conj, ← Complex.besselK_conj, ← Complex.besselK_conj, hw_conj] at hc
    exact hc
  · have hre_pos : 0 < z.re := by
      rcases Complex.mem_slitPlane_iff.mp hz with h1 | h2
      · exact h1
      · exact False.elim (h2 him_zero)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him_zero
    have hw_eq : w = (Real.sqrt z.re : ℂ) := by
      dsimp [w]
      conv_lhs => rw [hz_eq, ← Complex.ofReal_cpow hre_pos.le, ← Real.sqrt_eq_rpow]
    have hreal :
        (z + (kd : ℂ)) * Complex.besselK 1 w + (h : ℂ) * w * Complex.besselK 0 w =
          (((z.re + kd) * Real.besselK 1 (Real.sqrt z.re) +
              h * Real.sqrt z.re * Real.besselK 0 (Real.sqrt z.re) : ℝ) : ℂ) := by
      conv_lhs => rw [hz_eq, hw_eq, Complex.besselK_ofReal, Complex.besselK_ofReal]
      push_cast; ring
    rw [hreal, Complex.ofReal_ne_zero]
    have hs : 0 < Real.sqrt z.re := Real.sqrt_pos.mpr hre_pos
    have hK1 := Real.besselK_pos 1 hs
    have hK0 := Real.besselK_pos 0 hs
    positivity
  · have hw_im : 0 < w.im := cpow_half_im_pos him_pos
    have hpick : 0 < (w * Complex.besselK 0 w / Complex.besselK 1 w).im := by
      simpa using Complex.im_mul_besselK_div_besselK_add_one_pos 0 hw_re hw_im
    have hQ_im :
        0 < (z + (kd : ℂ) + (h : ℂ) * (w * Complex.besselK 0 w / Complex.besselK 1 w)).im := by
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero]
      nlinarith
    have hQ_ne : z + (kd : ℂ) + (h : ℂ) * (w * Complex.besselK 0 w / Complex.besselK 1 w) ≠ 0 :=
      fun h0 ↦ by rw [h0, Complex.zero_im] at hQ_im; exact lt_irrefl 0 hQ_im
    intro h0
    apply hQ_ne
    calc z + (kd : ℂ) + (h : ℂ) * (w * Complex.besselK 0 w / Complex.besselK 1 w)
        = ((z + (kd : ℂ)) * Complex.besselK 1 w +
            (h : ℂ) * w * Complex.besselK 0 w) / Complex.besselK 1 w := by
          field_simp [hK1_ne]
      _ = 0 := by rw [h0, zero_div]

/-- Algebraic combined fraction for `masterStieltjesLHS`, proving nonnegativity and the upper
bound `masterStieltjesLHS h kd t ≤ h / kd * (1 / t)` for `h > 0`, `kd > 0`, `t > 0`. -/
lemma masterStieltjesLHS_eq_pos_div {h kd t : ℝ} (hh : 0 < h) (hkd : 0 < kd) (ht : 0 < t) :
    masterStieltjesLHS h kd t =
      h * (t * Real.besselK 1 (Real.sqrt t) + h * Real.sqrt t * Real.besselK 0 (Real.sqrt t)) /
        (kd * t * ((t + kd) * Real.besselK 1 (Real.sqrt t) +
          h * Real.sqrt t * Real.besselK 0 (Real.sqrt t))) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hK1 := Real.besselK_pos 1 hs
  have hK0 := Real.besselK_pos 0 hs
  have hden_ne : (t + kd) * Real.besselK 1 (Real.sqrt t) +
      h * Real.sqrt t * Real.besselK 0 (Real.sqrt t) ≠ 0 := by positivity
  rw [masterStieltjesLHS_apply]
  field_simp [hkd.ne', ht.ne', hden_ne]
  ring

private lemma masterStieltjesLHS_nonneg_and_le {h kd t : ℝ} (hh : 0 < h) (hkd : 0 < kd)
    (ht : 0 < t) :
    0 ≤ masterStieltjesLHS h kd t ∧ masterStieltjesLHS h kd t ≤ h / kd * (1 / t) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hK1 := Real.besselK_pos 1 hs
  have hK0 := Real.besselK_pos 0 hs
  constructor
  · rw [masterStieltjesLHS_eq_pos_div hh hkd ht]
    positivity
  · rw [masterStieltjesLHS_apply]
    have hsub : 0 ≤ h * Real.besselK 1 (Real.sqrt t) /
        (t * ((t + kd) * Real.besselK 1 (Real.sqrt t) +
          h * Real.sqrt t * Real.besselK 0 (Real.sqrt t))) := by positivity
    linarith

lemma tendsto_mul_besselK_zero_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ r * Real.besselK 0 r) (𝓝[>] 0) (𝓝 0) := by
  have hadd := PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero
  have hlin : Tendsto (fun r : ℝ ↦ r * (Real.besselK 0 r + Real.log (r / 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul hadd
  have hlog : Tendsto (fun r : ℝ ↦ r * Real.log (r / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hhalf : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_id : Continuous fun r : ℝ ↦ r).div_const 2).tendsto 0
            |>.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ hr ↦ half_pos hr⟩
    simpa using ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hhalf).const_mul 2
      |>.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ by
        dsimp only [Function.comp_apply]; rw [Real.rpow_one]; ring)
  simpa using (hlin.sub hlog).congr' (Eventually.of_forall fun r ↦ by ring)

lemma tendsto_mul_besselK_one_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ r * Real.besselK 1 r) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 - r * Real.besselK 1 r) (𝓝[>] 0) (𝓝 0) := by
    have hdom : Tendsto (fun r : ℝ ↦ 2 * r ^ 2 * Real.log (1 / r) + r ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have hl : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.log r) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_two |>.congr'
          (eventually_nhdsWithin_of_forall fun r _ ↦ by rw [Real.rpow_two]; ring)
      have hl' : Tendsto (fun r : ℝ ↦ 2 * r ^ 2 * Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
        have hneg2 : Tendsto (fun r : ℝ ↦ (-2 : ℝ) * (r ^ 2 * Real.log r)) (𝓝[>] 0) (𝓝 0) := by
          simpa using hl.const_mul (-2)
        refine hneg2.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ ?_)
        dsimp only
        rw [one_div, Real.log_inv]
        ring
      have hr3 : Tendsto (fun r : ℝ ↦ r ^ 3) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hl'.add hr3
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hb := PaperLib.Real.one_sub_mul_besselK_one_bounds hr.1 hr.2
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_mul_masterStieltjesLHS_nhdsGT_zero {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    Tendsto (fun t : ℝ ↦ t * masterStieltjesLHS h kd t) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht⟩
  have hrK1 := tendsto_mul_besselK_one_nhdsGT_zero.comp hsqrt
  have hrK0 := tendsto_mul_besselK_zero_nhdsGT_zero.comp hsqrt
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hsqrt.mono_right nhdsWithin_le_nhds
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun t : ℝ ↦
      h * (t * (Real.sqrt t * Real.besselK 1 (Real.sqrt t)) +
        h * Real.sqrt t * (Real.sqrt t * Real.besselK 0 (Real.sqrt t)))) (𝓝[>] 0) (𝓝 0) := by
    have hm1 := ht0.mul hrK1
    have hm2 := (hsqrt0.const_mul h).mul hrK0
    simpa using (hm1.add hm2).const_mul h
  have hden : Tendsto (fun t : ℝ ↦
      kd * ((t + kd) * (Real.sqrt t * Real.besselK 1 (Real.sqrt t)) +
        h * Real.sqrt t * (Real.sqrt t * Real.besselK 0 (Real.sqrt t))))
      (𝓝[>] 0) (𝓝 (kd ^ 2)) := by
    have hm1 := (ht0.add (tendsto_const_nhds (x := kd))).mul hrK1
    have hm2 := (hsqrt0.const_mul h).mul hrK0
    have hsum := (hm1.add hm2).const_mul kd
    have hval : kd * ((0 + kd) * 1 + h * 0 * 0) = kd ^ 2 := by ring
    rwa [hval] at hsum
  have hq := hnum.div hden (pow_ne_zero 2 hkd.ne')
  rw [zero_div] at hq
  refine hq.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [masterStieltjesLHS_eq_pos_div hh hkd ht]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hK1 := Real.besselK_pos 1 hs
  have hK0 := Real.besselK_pos 0 hs
  have hden_ne : (t + kd) * Real.besselK 1 (Real.sqrt t) +
      h * Real.sqrt t * Real.besselK 0 (Real.sqrt t) ≠ 0 := by positivity
  have hden2_ne : (t + kd) * (Real.sqrt t * Real.besselK 1 (Real.sqrt t)) +
      h * Real.sqrt t * (Real.sqrt t * Real.besselK 0 (Real.sqrt t)) ≠ 0 := by positivity
  field_simp [ht.ne', hs.ne', hkd.ne', hden_ne, hden2_ne]

private lemma tendsto_masterStieltjesLHS_atTop_nhds_zero {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    Tendsto (masterStieltjesLHS h kd) atTop (𝓝 0) := by
  have hdom : Tendsto (fun t : ℝ ↦ h / kd * (1 / t)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_const_nhds (x := h / kd)).mul tendsto_inv_atTop_zero
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    exact (masterStieltjesLHS_nonneg_and_le hh hkd ht).1
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    exact (masterStieltjesLHS_nonneg_and_le hh hkd ht).2

/-! ### Eq. (2.5): Master Stieltjes representation -/

private lemma masterStieltjes_stieltjes_main {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    let ψ : ℝ → ℝ := fun ξ ↦
      (2 / π ^ 2 * h ^ 2) *
        (1 / (ξ * (tildeAlpha h kd (Real.sqrt ξ) ^ 2 + tildeBeta h kd (Real.sqrt ξ) ^ 2)))
    (∀ x : ℝ, 0 < x → IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (x + ξ)) (Ioi 0)) ∧
      (∀ x : ℝ, 0 < x → masterStieltjesLHS h kd x = ∫ ξ in Ioi (0 : ℝ), ψ ξ / (x + ξ)) := by
  intro ψ
  let F : ℂ → ℂ := fun z ↦
    (h / kd : ℂ) / z -
      (h : ℂ) * Complex.besselK 1 (z ^ ((1 / 2 : ℝ) : ℂ)) /
        (z * ((z + (kd : ℂ)) * Complex.besselK 1 (z ^ ((1 / 2 : ℝ) : ℂ)) +
          (h : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) * Complex.besselK 0 (z ^ ((1 / 2 : ℝ) : ℂ))))
  have hF : AnalyticOnNhd ℂ F Complex.slitPlane := by
    intro z hz
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hre : 0 < (z ^ ((1 / 2 : ℝ) : ℂ)).re := cpow_half_re_pos hz
    have hpow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ ((1 / 2 : ℝ) : ℂ)) z :=
      AnalyticAt.cpow analyticAt_id analyticAt_const hz
    have hK1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.besselK 1 (w ^ ((1 / 2 : ℝ) : ℂ))) z :=
      (Complex.analyticAt_besselK 1 hre).comp (f := fun w : ℂ ↦ w ^ ((1 / 2 : ℝ) : ℂ)) hpow
    have hK0 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.besselK 0 (w ^ ((1 / 2 : ℝ) : ℂ))) z :=
      (Complex.analyticAt_besselK 0 hre).comp (f := fun w : ℂ ↦ w ^ ((1 / 2 : ℝ) : ℂ)) hpow
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (h / kd : ℂ) / w) z :=
      analyticAt_const.div analyticAt_id hz_ne
    have hnum : AnalyticAt ℂ (fun w : ℂ ↦
        (h : ℂ) * Complex.besselK 1 (w ^ ((1 / 2 : ℝ) : ℂ))) z :=
      analyticAt_const.mul hK1
    have hden : AnalyticAt ℂ (fun w : ℂ ↦
        w * ((w + (kd : ℂ)) * Complex.besselK 1 (w ^ ((1 / 2 : ℝ) : ℂ)) +
          (h : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) * Complex.besselK 0 (w ^ ((1 / 2 : ℝ) : ℂ)))) z :=
      analyticAt_id.mul (((analyticAt_id.add analyticAt_const).mul hK1).add
        ((analyticAt_const.mul hpow).mul hK0))
    exact h1.sub (hnum.div hden (mul_ne_zero hz_ne (master_denom_ne_zero hh hkd hz)))
  have hFf : ∀ t : ℝ, 0 < t → F (t : ℂ) = masterStieltjesLHS h kd t := by
    intro t ht
    have hsq : (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt t : ℂ) := by
      rw [← Complex.ofReal_cpow ht.le, Real.sqrt_eq_rpow]
    dsimp [F]
    rw [masterStieltjesLHS_apply, hsq, Complex.besselK_ofReal, Complex.besselK_ofReal]
    push_cast
    ring
  have hpick : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (z * F z).im := by
    intro z (hz : 0 < z.im)
    have hzs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
    set w : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
    have hw_re : 0 < w.re := cpow_half_re_pos hzs
    have hw_im : 0 < w.im := cpow_half_im_pos hz
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hzs
    have hK1_ne : Complex.besselK 1 w ≠ 0 := Complex.besselK_ne_zero 1 hw_re
    have hD_ne := master_denom_ne_zero hh hkd hzs
    set Q : ℂ := z + (kd : ℂ) + (h : ℂ) * (w * Complex.besselK 0 w / Complex.besselK 1 w)
    have hpick0 : 0 < (w * Complex.besselK 0 w / Complex.besselK 1 w).im := by
      simpa using Complex.im_mul_besselK_div_besselK_add_one_pos 0 hw_re hw_im
    have hQ_im : 0 < Q.im := by
      dsimp [Q]
      simp only [Complex.ofReal_im, add_zero, Complex.mul_im,
        Complex.ofReal_re, zero_mul]
      nlinarith
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hQ_im; exact lt_irrefl 0 hQ_im
    have hrew : z * F z = (h / kd : ℂ) - (h : ℂ) / Q := by
      dsimp [F, Q]
      change z * ((h / kd : ℂ) / z - (h : ℂ) * Complex.besselK 1 w /
          (z * ((z + (kd : ℂ)) * Complex.besselK 1 w + (h : ℂ) * w * Complex.besselK 0 w))) = _
      have hQ_eq : z + (kd : ℂ) + (h : ℂ) * (w * Complex.besselK 0 w / Complex.besselK 1 w) =
          ((z + (kd : ℂ)) * Complex.besselK 1 w +
            (h : ℂ) * w * Complex.besselK 0 w) / Complex.besselK 1 w := by
        field_simp [hK1_ne]
      rw [hQ_eq]
      field_simp [hz_ne, hD_ne, hK1_ne]
    rw [hrew, Complex.sub_im]
    have h1 : ((h / kd : ℂ)).im = 0 := by simp
    have h2 : ((h : ℂ) / Q).im = -(h * Q.im) / Complex.normSq Q := by
      rw [Complex.div_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
      ring
    rw [h1, h2, zero_sub, neg_div, neg_neg]
    have hnsq : 0 < Complex.normSq Q := Complex.normSq_pos.mpr hQ_ne
    exact div_nonneg (mul_nonneg hh.le hQ_im.le) hnsq.le
  have hψ_cont : ContinuousOn ψ (Ioi 0) := by
    have ha : ContinuousOn (fun ξ : ℝ ↦ tildeAlpha h kd (Real.sqrt ξ)) (Ioi 0) :=
      (contDiffOn_tildeAlpha h kd).continuousOn.comp Real.continuous_sqrt.continuousOn
        fun _ hξ ↦ Real.sqrt_pos.mpr hξ
    have hb : ContinuousOn (fun ξ : ℝ ↦ tildeBeta h kd (Real.sqrt ξ)) (Ioi 0) :=
      (contDiffOn_tildeBeta h kd).continuousOn.comp Real.continuous_sqrt.continuousOn
        fun _ hξ ↦ Real.sqrt_pos.mpr hξ
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_id.mul ((ha.pow 2).add (hb.pow 2))) fun ξ (hξ : 0 < ξ) ↦ ?_)
    exact mul_ne_zero hξ.ne' (tildeAlpha_sq_add_tildeBeta_sq_ne_zero hh kd (Real.sqrt_pos.mpr hξ))
  have hψ_nn : ∀ ξ : ℝ, 0 < ξ → 0 ≤ ψ ξ := fun ξ hξ ↦ by
    have hpos := tildeAlpha_sq_add_tildeBeta_sq_pos hh kd (Real.sqrt_pos.mpr hξ)
    dsimp [ψ]
    positivity
  let g : ℂ → ℂ := fun z ↦ -Complex.I * z ^ ((1 / 2 : ℝ) : ℂ)
  let D_H : ℂ → ℂ := fun u ↦
    (u ^ 2 - (kd : ℂ)) * Complex.hankelH2 1 u + (h : ℂ) * u * Complex.hankelH2 0 u
  let H : ℂ → ℂ := fun z ↦
    (h / kd : ℂ) / z + (h : ℂ) * Complex.hankelH2 1 (g z) / (z * D_H (g z))
  let W : Set ℂ := {u ∈ Complex.slitPlane | D_H u ≠ 0}
  have hDH_cont : ContinuousOn D_H Complex.slitPlane :=
    (((continuousOn_id.pow 2).sub continuousOn_const).mul
      (Complex.analyticOnNhd_hankelH2 1).continuousOn).add
      ((continuousOn_const.mul continuousOn_id).mul
        (Complex.analyticOnNhd_hankelH2 0).continuousOn)
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro u₀ ⟨hu₀_s, hu₀_ne⟩
    have hc : ContinuousAt D_H u₀ :=
      hDH_cont.continuousAt (Complex.isOpen_slitPlane.mem_nhds hu₀_s)
    exact Metric.mem_nhds_iff.mp
      (Filter.Eventually.and (Complex.isOpen_slitPlane.mem_nhds hu₀_s) (hc.eventually_ne hu₀_ne))
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im} :=
    continuousOn_const.mul (TauCeti.continuousOn_cpow_const_im_nonneg (by norm_num))
  let U : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0 ∧ g z ∈ W}
  have hH_cont : ContinuousOn H U := by
    have hgU : ContinuousOn g U := hg_cont.mono fun _ hz ↦ hz.1
    have hH1 : ContinuousOn (fun z : ℂ ↦ Complex.hankelH2 1 (g z)) U :=
      (Complex.analyticOnNhd_hankelH2 1).continuousOn.comp hgU fun _ hz ↦ hz.2.2.1
    have hD : ContinuousOn (fun z : ℂ ↦ D_H (g z)) U :=
      hDH_cont.comp hgU fun _ hz ↦ hz.2.2.1
    have hH_left : ContinuousOn (fun z : ℂ ↦ (h / kd : ℂ) / z) U :=
      continuousOn_const.div continuousOn_id fun _ hz ↦ hz.2.1
    have hH_right : ContinuousOn (fun z : ℂ ↦
        (h : ℂ) * Complex.hankelH2 1 (g z) / (z * D_H (g z))) U :=
      (continuousOn_const.mul hH1).div (continuousOn_id.mul hD)
        (fun _ hz ↦ mul_ne_zero hz.2.1 hz.2.2.2)
    exact hH_left.add hH_right
  have hF_eq_H : ∀ z : ℂ, 0 < z.im → F z = H z := by
    intro z hz
    have hzs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hzs
    set w : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
    have hw_re : 0 < w.re := cpow_half_re_pos hzs
    have hw_im : 0 < w.im := cpow_half_im_pos hz
    have hK0 := Complex.besselK_eq_neg_pi_div_two_mul_I_mul_hankelH2 0 hw_re hw_im
    have hK1 := Complex.besselK_eq_neg_pi_div_two_mul_I_mul_hankelH2 1 hw_re hw_im
    have hexp0 : Complex.exp (-Complex.I * Real.pi * 0 / 2) = 1 := by simp
    have hexp1 : Complex.exp (-Complex.I * Real.pi * 1 / 2) = -Complex.I := by
      rw [show -Complex.I * Real.pi * 1 / 2 = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp only [Complex.ofReal_zero] at hK0
    simp only [Complex.ofReal_one] at hK1
    rw [hexp0, mul_one] at hK0
    rw [hexp1] at hK1
    have hK1' : Complex.besselK 1 w = -(Real.pi / 2 : ℂ) * Complex.hankelH2 1 (g z) := by
      dsimp [g]; rw [hK1]; ring_nf; rw [Complex.I_sq]; ring
    have hK0' : Complex.besselK 0 w = -(Real.pi * Complex.I / 2) * Complex.hankelH2 0 (g z) := by
      dsimp [g]; exact hK0
    have hw_eq : w = Complex.I * g z := by
      dsimp [g]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hz_eq : z = -(g z) ^ 2 := by
      dsimp [g]; rw [mul_pow, neg_sq, Complex.I_sq, cpow_half_sq]; ring
    have hD_rel : (z + (kd : ℂ)) * Complex.besselK 1 w + (h : ℂ) * w * Complex.besselK 0 w =
        (Real.pi / 2 : ℂ) * D_H (g z) := by
      rw [hK1', hK0']
      conv_lhs => arg 1; arg 1; rw [hz_eq]
      conv_lhs => arg 2; arg 1; arg 2; rw [hw_eq]
      dsimp [D_H]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hpi_ne : (Real.pi / 2 : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hDH_ne : D_H (g z) ≠ 0 := by
      intro h0
      apply master_denom_ne_zero hh hkd hzs
      change (z + (kd : ℂ)) * Complex.besselK 1 w + (h : ℂ) * w * Complex.besselK 0 w = 0
      rw [hD_rel, h0, mul_zero]
    dsimp [F, H]
    change (h / kd : ℂ) / z - (h : ℂ) * Complex.besselK 1 w /
        (z * ((z + (kd : ℂ)) * Complex.besselK 1 w + (h : ℂ) * w * Complex.besselK 0 w)) = _
    rw [hD_rel, hK1']
    field_simp [hz_ne, hDH_ne, hpi_ne]
    ring
  have hg_neg : ∀ {ξ : ℝ}, 0 < ξ →
      g (-(ξ : ℂ)) = (Real.sqrt ξ : ℂ) ∧
        D_H (g (-(ξ : ℂ))) =
          ((tildeAlpha h kd (Real.sqrt ξ) : ℝ) : ℂ) -
            Complex.I * ((tildeBeta h kd (Real.sqrt ξ) : ℝ) : ℂ) ∧
        g (-(ξ : ℂ)) ∈ W := by
    intro ξ hξ
    have hg0 : g (-(ξ : ℂ)) = (Real.sqrt ξ : ℂ) := by
      dsimp [g]
      rw [cpow_half_ofReal_neg hξ.le, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have hsx : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
    have hD_val : D_H (g (-(ξ : ℂ))) =
        ((tildeAlpha h kd (Real.sqrt ξ) : ℝ) : ℂ) -
          Complex.I * ((tildeBeta h kd (Real.sqrt ξ) : ℝ) : ℂ) := by
      rw [hg0]
      dsimp [D_H]
      rw [Complex.hankelH2_eq 1 (Complex.ofReal_ne_zero.mpr hsx.ne'),
        Complex.hankelH2_eq 0 (Complex.ofReal_ne_zero.mpr hsx.ne'),
        complex_besselJ_one_ofReal hsx, complex_besselY_one_ofReal hsx,
        complex_besselJ_zero_ofReal hsx, complex_besselY_zero_ofReal hsx,
        tildeAlpha_apply, tildeBeta_apply]
      have hsq : ((Real.sqrt ξ : ℂ)) ^ 2 = (ξ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hξ.le]
      rw [hsq, Real.sq_sqrt hξ.le]
      push_cast
      ring
    have hD_ne : D_H (g (-(ξ : ℂ))) ≠ 0 := by
      rw [hD_val]
      intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, mul_zero, zero_sub, zero_add, neg_eq_zero,
        Complex.zero_im] at him
      have hpos := tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hsx
      rw [hre, him] at hpos
      nlinarith
    refine ⟨hg0, hD_val, ?_⟩
    rw [hg0]
    exact ⟨Complex.ofReal_mem_slitPlane.mpr hsx, by rw [← hg0]; exact hD_ne⟩
  have hH_neg_im : ∀ {ξ : ℝ}, 0 < ξ → (H (-(ξ : ℂ))).im = -Real.pi * ψ ξ := by
    intro ξ hξ
    have hsx : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
    obtain ⟨hg0, hD_val, _⟩ := hg_neg hξ
    dsimp [H]
    rw [hD_val, hg0, Complex.hankelH2_eq 1 (Complex.ofReal_ne_zero.mpr hsx.ne'),
      complex_besselJ_one_ofReal hsx, complex_besselY_one_ofReal hsx]
    set A : ℝ := tildeAlpha h kd (Real.sqrt ξ)
    set B : ℝ := tildeBeta h kd (Real.sqrt ξ)
    set J1 : ℝ := Real.besselJ 1 (Real.sqrt ξ)
    set Y1 : ℝ := Real.besselY 1 (Real.sqrt ξ)
    have h1_im : ((h / kd : ℂ) / -(ξ : ℂ)).im = 0 := by
      rw [show (h / kd : ℂ) / -(ξ : ℂ) = (((-(h / kd / ξ)) : ℝ) : ℂ) by push_cast; ring]
      simp
    have hden_re : (-(ξ : ℂ) * ((A : ℂ) - Complex.I * (B : ℂ))).re = -(ξ * A) := by simp
    have hden_im : (-(ξ : ℂ) * ((A : ℂ) - Complex.I * (B : ℂ))).im = ξ * B := by simp
    have hnsq : Complex.normSq (-(ξ : ℂ) * ((A : ℂ) - Complex.I * (B : ℂ))) =
        ξ ^ 2 * (A ^ 2 + B ^ 2) := by
      rw [Complex.normSq_apply, hden_re, hden_im]; ring
    rw [h1_im, zero_add, Complex.div_im, hden_re, hden_im, hnsq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.mul_im, Complex.sub_im, one_mul,
      zero_sub, add_zero]
    have hwron : Real.besselJ 0 (Real.sqrt ξ) * Y1 - J1 * Real.besselY 0 (Real.sqrt ξ) =
        -2 / (Real.pi * Real.sqrt ξ) := by
      simpa [J1, Y1] using Real.besselJ_mul_besselY_sub 0 hsx
    have hcross : J1 * B - Y1 * A = 2 * h / Real.pi := by
      have hid : J1 * B - Y1 * A =
          -(h * Real.sqrt ξ *
            (Real.besselJ 0 (Real.sqrt ξ) * Y1 - J1 * Real.besselY 0 (Real.sqrt ξ))) := by
        dsimp [A, B, J1, Y1]
        rw [tildeAlpha_apply, tildeBeta_apply]
        ring
      rw [hid, hwron]
      field_simp [Real.pi_ne_zero, hsx.ne']
    have hnum_eq : -(h * Y1) * -(ξ * A) / (ξ ^ 2 * (A ^ 2 + B ^ 2)) -
        h * J1 * (ξ * B) / (ξ ^ 2 * (A ^ 2 + B ^ 2)) =
        -(h * ξ * (J1 * B - Y1 * A)) / (ξ ^ 2 * (A ^ 2 + B ^ 2)) := by ring
    rw [zero_add, show h * -Y1 * -(ξ * A) = -(h * Y1) * -(ξ * A) by ring, hnum_eq, hcross]
    have hsq_pos : 0 < A ^ 2 + B ^ 2 := tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hsx
    dsimp [ψ]
    change -(h * ξ * (2 * h / Real.pi)) / (ξ ^ 2 * (A ^ 2 + B ^ 2)) =
      -Real.pi * (2 / Real.pi ^ 2 * h ^ 2 * (1 / (ξ * (A ^ 2 + B ^ 2))))
    field_simp [Real.pi_ne_zero, hξ.ne', hsq_pos.ne']
  have hbdy_pt : ∀ ξ : ℝ, 0 < ξ →
      Tendsto (fun η : ℝ ↦ (F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).im) (𝓝[>] 0)
        (𝓝 (-Real.pi * ψ ξ)) := by
    intro ξ hξ
    have hnhds : U ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] (-(ξ : ℂ)) := by
      refine nhdsWithin_mono _ (fun _ h ↦ h) ?_
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      have hopen_pre := (hg_cont (-(ξ : ℂ)) (by simp)).preimage_mem_nhdsWithin
        (hW_open.mem_nhds (hg_neg hξ).2.2)
      obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hopen_pre
      have hne0 : ({z : ℂ | z ≠ 0}) ∈ 𝓝 (-(ξ : ℂ)) :=
        isOpen_ne.mem_nhds (by simp [hξ.ne'])
      exact ⟨V ∩ {z : ℂ | z ≠ 0}, Filter.inter_mem hV hne0, fun z hz ↦
        ⟨hz.2, hz.1.2, hVW ⟨hz.1.1, hz.2⟩⟩⟩
    have hmemU : -(ξ : ℂ) ∈ U := ⟨by simp, by simp [hξ.ne'], (hg_neg hξ).2.2⟩
    have hcont_at : ContinuousWithinAt H {z : ℂ | 0 ≤ z.im} (-(ξ : ℂ)) :=
      (hH_cont (-(ξ : ℂ)) hmemU).mono_of_mem_nhdsWithin hnhds
    have hpath : Tendsto (fun η : ℝ ↦ -(ξ : ℂ) + (η : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] (-(ξ : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun η : ℝ ↦ -(ξ : ℂ) + (η : ℂ) * Complex.I := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by simp [hη.le]
    have hlim_H := (Complex.continuous_im.tendsto (H (-(ξ : ℂ)))).comp
      (hcont_at.tendsto.comp hpath)
    rw [hH_neg_im hξ] at hlim_H
    exact hlim_H.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by
      dsimp only [Function.comp_apply]
      rw [hF_eq_H _ (by simpa using hη)])
  have hbdy_bd : ∀ a b : ℝ, 0 < a → a < b → ∃ M η₀ : ℝ, 0 < η₀ ∧
      ∀ ξ ∈ Icc a b, ∀ η ∈ Ioo 0 η₀, ‖F (-(ξ : ℂ) + (η : ℂ) * Complex.I)‖ ≤ M := by
    intro a b ha hab
    have hloc : ∀ ξ : ℝ, ∃ δ : ℝ, 0 < δ ∧
        (ξ ∈ Icc a b → ∀ z : ℂ, 0 ≤ z.im → dist z (-(ξ : ℂ)) < δ → z ≠ 0 ∧ g z ∈ W) := by
      intro ξ
      by_cases hξ : ξ ∈ Icc a b
      · have hpre := (hg_cont (-(ξ : ℂ)) (by simp)).preimage_mem_nhdsWithin
          (hW_open.mem_nhds (hg_neg (ha.trans_le hξ.1)).2.2)
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
        refine ⟨min δ₁ (a / 2), lt_min hδ₁ (half_pos ha), fun _ z hz1 hz2 ↦ ?_⟩
        refine ⟨fun hz0 ↦ ?_, hball ⟨hz2.trans_le (min_le_left _ _), hz1⟩⟩
        have hda : dist (0 : ℂ) (-(ξ : ℂ)) = ξ := by simp [abs_of_pos (ha.trans_le hξ.1)]
        rw [hz0, hda] at hz2
        have hlt := hz2.trans_le (min_le_right _ _)
        linarith [hξ.1]
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hξ⟩
    choose δ hδ_pos hδ_mem using hloc
    have hcov : Icc a b ⊆ ⋃ ξ ∈ Icc a b, Metric.ball ξ (δ ξ / 2) :=
      fun ξ hξ ↦ mem_iUnion₂.mpr ⟨ξ, hξ, Metric.mem_ball_self (half_pos (hδ_pos ξ))⟩
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun ξ _ ↦ Metric.isOpen_ball) hcov
    let s : Finset ℝ := ht_fin.toFinset
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov ⟨le_rfl, hab.le⟩) with ⟨ξ, hξ, _⟩
      exact ⟨ξ, ht_fin.mem_toFinset.mpr hξ⟩
    set η₀ : ℝ := min 1 ((s.inf' hs_ne fun ξ ↦ δ ξ / 2))
    have hη₀ : 0 < η₀ := by
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro ξ _
      exact half_pos (hδ_pos ξ)
    let rect : ℝ × ℝ → ℂ := fun p ↦ -(p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    let K : Set ℂ := rect '' (Icc a b ×ˢ Icc 0 η₀)
    have hrect_cont : Continuous rect := by fun_prop
    have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hrect_cont
    have hK_sub : K ⊆ U := by
      rintro z ⟨⟨ξ, η⟩, ⟨hξ, (hη0 : 0 ≤ η), (hη1 : η ≤ η₀)⟩, rfl⟩
      rcases mem_iUnion₂.mp (ht_cov hξ) with ⟨ξ₀, hξ₀t, hξ_ball⟩
      have hξ₀_mem : ξ₀ ∈ Icc a b := ht_sub hξ₀t
      have hξ₀s : ξ₀ ∈ s := ht_fin.mem_toFinset.mpr hξ₀t
      have hdist : dist (-(ξ : ℂ) + (η : ℂ) * Complex.I) (-(ξ₀ : ℂ)) < δ ξ₀ := by
        have hrew : (-(ξ : ℂ) + (η : ℂ) * Complex.I) - (-(ξ₀ : ℂ)) =
            ((ξ₀ - ξ : ℝ) : ℂ) + (η : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.dist_eq, hrew]
        calc ‖((ξ₀ - ξ : ℝ) : ℂ) + (η : ℂ) * Complex.I‖
            ≤ ‖((ξ₀ - ξ : ℝ) : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ξ - ξ₀| + η := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
          _ < δ ξ₀ / 2 + δ ξ₀ / 2 := by
              have h1 : |ξ - ξ₀| < δ ξ₀ / 2 := Metric.mem_ball.mp hξ_ball
              have h2 : η₀ ≤ δ ξ₀ / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hξ₀s)
              linarith
          _ = δ ξ₀ := add_halves _
      have hmem := hδ_mem ξ₀ hξ₀_mem (-(ξ : ℂ) + (η : ℂ) * Complex.I) (by simp [hη0]) hdist
      exact ⟨by dsimp [rect]; simp [hη0], hmem.1, hmem.2⟩
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
    refine ⟨M, η₀, hη₀, fun ξ hξ η hη ↦ ?_⟩
    rw [hF_eq_H _ (by simpa using hη.1)]
    exact hM _ ⟨⟨ξ, η⟩, ⟨hξ, hη.1.le, hη.2.le⟩, rfl⟩
  have hst := Real.representsStieltjes_withDensity_of_analyticOnNhd_slitPlane hF hFf hpick
    (fun t ht ↦ (masterStieltjesLHS_nonneg_and_le hh hkd ht).1)
    (tendsto_mul_masterStieltjesLHS_nhdsGT_zero hh hkd)
    (tendsto_masterStieltjesLHS_atTop_nhds_zero hh hkd) hψ_cont hψ_nn hbdy_pt hbdy_bd
  exact ⟨hst.2.1, hst.2.2⟩

/-- Integrability of the `ξ`-variable master Stieltjes integrand in Eq. `(2.5)`
for `h̃ > 0`, `κ̃_D > 0`, and `x > 0`. -/
theorem integrableOn_masterStieltjesRHS_integrand {h kd x : ℝ} (hh : 0 < h) (hkd : 0 < kd)
    (hx : 0 < x) :
    IntegrableOn (fun ξ : ℝ ↦
      (1 / (ξ * (ξ + x))) *
        (1 / (tildeAlpha h kd (Real.sqrt ξ) ^ 2 + tildeBeta h kd (Real.sqrt ξ) ^ 2)))
      (Ioi 0) := by
  have hi := (masterStieltjes_stieltjes_main hh hkd).1 x hx
  have hpf : 0 < 2 / π ^ 2 * h ^ 2 := by positivity
  refine (hi.const_mul (2 / π ^ 2 * h ^ 2)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  have hsum : x + ξ ≠ 0 := (add_pos hx hξ).ne'
  have hden : tildeAlpha h kd (Real.sqrt ξ) ^ 2 + tildeBeta h kd (Real.sqrt ξ) ^ 2 ≠ 0 :=
    tildeAlpha_sq_add_tildeBeta_sq_ne_zero hh kd (Real.sqrt_pos.mpr hξ)
  field_simp [hpf.ne', hξ.ne', hsum, hden]
  ring

/-- **Eq. (2.5)**: the master Stieltjes representation
`masterStieltjesLHS h kd x = masterStieltjesRHS h kd x` for all `h̃ > 0`, `κ̃_D > 0`,
and `x > 0`. -/
theorem masterStieltjesLHS_eq_RHS {h kd x : ℝ} (hh : 0 < h) (hkd : 0 < kd) (hx : 0 < x) :
    masterStieltjesLHS h kd x = masterStieltjesRHS h kd x := by
  rw [(masterStieltjes_stieltjes_main hh hkd).2 x hx, masterStieltjesRHS_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
  have hsum : ξ + x ≠ 0 := (add_pos hξ hx).ne'
  have hsum' : x + ξ ≠ 0 := (add_pos hx hξ).ne'
  have hden : tildeAlpha h kd (Real.sqrt ξ) ^ 2 + tildeBeta h kd (Real.sqrt ξ) ^ 2 ≠ 0 :=
    tildeAlpha_sq_add_tildeBeta_sq_ne_zero hh kd (Real.sqrt_pos.mpr hξ)
  field_simp [hξ.ne', hsum, hsum', hden]
  ring

/-! ### Eq. (2.6): Change of variable `ξ = φ^2` and `x → 0⁺` divergence -/

private lemma sq_image_Ioi : (fun φ : ℝ ↦ φ ^ 2) '' Ioi 0 = Ioi 0 := by
  ext ξ
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨φ, hφ, hsq⟩ ↦ hsq ▸ sq_pos_of_pos hφ, fun hξ ↦ ?_⟩
  exact ⟨Real.sqrt ξ, Real.sqrt_pos.mpr hξ, Real.sq_sqrt hξ.le⟩

private lemma sq_injOn_Ioi : InjOn (fun φ : ℝ ↦ φ ^ 2) (Ioi 0) := by
  intro φ₁ h₁ φ₂ h₂ hsq
  have h1 : 0 ≤ φ₁ := le_of_lt h₁
  have h2 : 0 ≤ φ₂ := le_of_lt h₂
  nlinarith

private lemma hasDerivWithinAt_sq_Ioi (φ : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * φ) (Ioi 0) φ :=
  ((hasDerivAt_pow 2 φ).congr_deriv (by simp)).hasDerivWithinAt

/-- Integrability of the `φ`-substituted Stieltjes integrand in Eq. `(2.6)` for `h̃ > 0`,
`κ̃_D > 0`, and `x > 0`. -/
theorem integrableOn_masterStieltjesSubstRHS_integrand {h kd x : ℝ} (hh : 0 < h) (hkd : 0 < kd)
    (hx : 0 < x) :
    IntegrableOn (fun φ : ℝ ↦
      (1 / (φ * (φ ^ 2 + x))) * (1 / (tildeAlpha h kd φ ^ 2 + tildeBeta h kd φ ^ 2)))
      (Ioi 0) := by
  have hi_ξ := integrableOn_masterStieltjesRHS_integrand hh hkd hx
  rw [← sq_image_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun φ _ ↦ hasDerivWithinAt_sq_Ioi φ) sq_injOn_Ioi] at hi_ξ
  have hi2 := hi_ξ.const_mul (1 / 2 : ℝ)
  refine hi2.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ (hφ : 0 < φ)
  rw [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two hφ), Real.sqrt_sq hφ.le]
  field_simp [hφ.ne']

/-- **Eq. (2.6)**: changing variable `ξ = φ^2` equates the `ξ`-variable and `φ`-variable
Stieltjes integrals `masterStieltjesRHS h kd x = masterStieltjesSubstRHS h kd x` for all
`h, kd, x : ℝ`. -/
theorem masterStieltjesRHS_eq_subst (h kd x : ℝ) :
    masterStieltjesRHS h kd x = masterStieltjesSubstRHS h kd x := by
  rw [masterStieltjesRHS_def, masterStieltjesSubstRHS_def]
  have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun φ _ ↦ hasDerivWithinAt_sq_Ioi φ) sq_injOn_Ioi
    (fun ξ : ℝ ↦ (1 / (ξ * (ξ + x))) *
      (1 / (tildeAlpha h kd (Real.sqrt ξ) ^ 2 + tildeBeta h kd (Real.sqrt ξ) ^ 2)))
  rw [sq_image_Ioi] at himg
  rw [himg]
  have heq : (∫ φ in Ioi (0 : ℝ), |(2 : ℝ) * φ| •
      ((1 / (φ ^ 2 * (φ ^ 2 + x))) *
        (1 / (tildeAlpha h kd (Real.sqrt (φ ^ 2)) ^ 2 +
          tildeBeta h kd (Real.sqrt (φ ^ 2)) ^ 2)))) =
      2 * ∫ φ in Ioi (0 : ℝ),
        (1 / (φ * (φ ^ 2 + x))) * (1 / (tildeAlpha h kd φ ^ 2 + tildeBeta h kd φ ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ (hφ : 0 < φ) ↦ ?_
    rw [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two hφ), Real.sqrt_sq hφ.le]
    field_simp [hφ.ne']
  rw [heq]
  ring

end Papers.arxiv_1210_1265

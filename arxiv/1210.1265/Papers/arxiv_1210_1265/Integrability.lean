module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorsten Prustel, Martin
   Meier-Schellersheim, "Note on an integral expression for the average lifetime of the bound
   state in 2D", arXiv:1210.1265 (v1), https://arxiv.org/abs/1210.1265. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1210_1265.Defs

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Near-Origin Hölder Bounds, Large-Argument Decay, and Integrability for `f(x)`

This module establishes the quantitative near-origin Hölder bound and large-argument power decay
of the radial bound-state integrand `f(x) = P(x, 1)^2 / x^2` from Thorsten Prüstel and Martin
Meier-Schellersheim, *"Note on an integral expression for the average lifetime of the bound state
in 2D"*, `arXiv:1210.1265v1`, proving convergence of both pieces of the regularized off-rate
integral Eq. `(1.2)` and divergence of the unregularized integral
Eq. `(2.4)`.

## Main declarations

* `Papers.arxiv_1210_1265.exists_abs_boundStateIntegrandF_sub_div_le_on_Ioc`: near-origin
  quantitative bound `|(f(x) - f(0)) / x| ≤ C * x * (1 + |log x|)^2` on `(0, 1]`.
* `Papers.arxiv_1210_1265.integrableOn_boundStateIntegrandF_sub_div_Ioo_zero_one`: convergence
  of `∫_0^1 ((f(x) - f(0)) / x) dx` in Eq. `(1.2)`.
* `Papers.arxiv_1210_1265.exists_tildeAlpha_sq_add_tildeBeta_sq_ge_rpow`,
  `exists_boundStateIntegrandF_le_div`: large-argument growth `α̃(x)^2 + β̃(x)^2 ≥ c * x^3` and
  decay `f(x) ≤ C / x^5` for `x ≥ 1`.
* `Papers.arxiv_1210_1265.integrableOn_boundStateIntegrandF_div_Ioi_one`: convergence of
  `∫_1^∞ (f(x) / x) dx` in Eq. `(1.2)`.
* `Papers.arxiv_1210_1265.not_integrableOn_boundStateIntegrandF_div_Ioi_zero`: divergence of the
  unregularized integral `∫_0^∞ (f(x) / x) dx` in Eq. `(2.4)`.

## Source correspondence

* `Integral_Pruestel.tex` (`arXiv:1210.1265v1`):
  * Eq. `(1.2)` (`\label{integralOffRate}`, L125–127):
    `integrableOn_boundStateIntegrandF_sub_div_Ioo_zero_one`,
    `integrableOn_boundStateIntegrandF_div_Ioi_one`.
  * Eqs. `(1.3)`–`(1.6)` (`\label{defF}`, L129–137):
    `exists_abs_boundStateIntegrandF_sub_div_le_on_Ioc`,
    `exists_tildeAlpha_sq_add_tildeBeta_sq_ge_rpow`,
    `exists_boundStateIntegrandF_le_div`.
  * Eq. `(2.4)` (`\label{divInt}`, L163–165):
    `not_integrableOn_boundStateIntegrandF_div_Ioi_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_1265

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

/-! ### Near-origin Weber expansion bounds and `(0, 1)` integrability -/

private lemma besselY_zero_eq_besselYInt {x : ℝ} (hx : 0 < x) :
    Real.besselY 0 x = Real.besselYInt 0 x := by
  have hc := Complex.besselY_intCast_ofReal 0 hx.le
  have hr := Real.ofReal_besselY_of_pos 0 hx
  simp only [Int.cast_zero, Complex.ofReal_zero] at hc hr
  exact Complex.ofReal_injective (hr.trans hc)

private lemma besselY_one_eq_besselYInt {x : ℝ} (hx : 0 < x) :
    Real.besselY 1 x = Real.besselYInt 1 x := by
  have hc := Complex.besselY_intCast_ofReal 1 hx.le
  have hr := Real.ofReal_besselY_of_pos 1 hx
  simp only [Int.cast_one, Complex.ofReal_one] at hc hr
  exact Complex.ofReal_injective (hr.trans hc)

private lemma abs_besselJ_zero_le_one (x : ℝ) : |Real.besselJ 0 x| ≤ 1 := by
  simpa using Real.abs_besselJ_int_le_one 0 x

private lemma abs_besselJ_one_le_half {x : ℝ} (hx : 0 < x) : |Real.besselJ 1 x| ≤ x / 2 := by
  have h := Real.abs_besselJ_le_div_Gamma (ν := 1) (by norm_num) hx
  have hG : Real.Gamma (1 + 1) = 1 := by norm_num [Real.Gamma_two]
  rw [Real.rpow_one, hG, div_one] at h
  exact h

private lemma exists_abs_mul_tildeAlpha_le_on_Ioc (h kd : ℝ) :
    ∃ C ≥ 0, ∀ x ∈ Ioc (0 : ℝ) 1, |x * tildeAlpha h kd x| ≤ C * x ^ 2 := by
  refine ⟨(|kd| + 1) / 2 + |h|, by positivity, fun x ⟨hx0, hx1⟩ ↦ ?_⟩
  have hJ1 := abs_besselJ_one_le_half hx0
  have hJ0 := abs_besselJ_zero_le_one x
  have hx2 : |x ^ 2 - kd| ≤ |kd| + 1 := by
    have h0 : 0 ≤ x ^ 2 := sq_nonneg x
    have h1 : x ^ 2 ≤ 1 := by nlinarith
    calc |x ^ 2 - kd| ≤ |x ^ 2| + |kd| := abs_sub _ _
      _ = x ^ 2 + |kd| := by rw [abs_of_nonneg h0]
      _ ≤ |kd| + 1 := by linarith
  rw [tildeAlpha_apply]
  have hrew : x * ((x ^ 2 - kd) * Real.besselJ 1 x + h * x * Real.besselJ 0 x) =
      x * (x ^ 2 - kd) * Real.besselJ 1 x + h * x ^ 2 * Real.besselJ 0 x := by ring
  rw [hrew]
  calc |x * (x ^ 2 - kd) * Real.besselJ 1 x + h * x ^ 2 * Real.besselJ 0 x|
      ≤ |x * (x ^ 2 - kd) * Real.besselJ 1 x| + |h * x ^ 2 * Real.besselJ 0 x| := abs_add_le _ _
    _ = x * |x ^ 2 - kd| * |Real.besselJ 1 x| + |h| * x ^ 2 * |Real.besselJ 0 x| := by
        simp only [abs_mul, abs_of_pos hx0, abs_pow]
    _ ≤ x * (|kd| + 1) * (x / 2) + |h| * x ^ 2 * 1 := by gcongr
    _ = ((|kd| + 1) / 2 + |h|) * x ^ 2 := by ring

private lemma exists_abs_mul_tildeBeta_sub_le_on_Ioc (h kd : ℝ) :
    ∃ C ≥ 0, ∀ x ∈ Ioc (0 : ℝ) 1,
      |x * tildeBeta h kd x - 2 * kd / π| ≤ C * x ^ 2 * (1 + |Real.log x|) := by
  have hcontS0 : ContinuousOn (Real.besselYSeriesNat 0) (Icc 0 1) :=
    (Real.continuous_besselYSeriesNat 0).continuousOn
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontS0
  have hd0 : HasDerivAt (Real.besselYSeriesNat 1) (deriv (Real.besselYSeriesNat 1) 0) 0 :=
    ((Real.contDiff_besselYSeriesNat 1).differentiable (by norm_num) 0).hasDerivAt
  have hcont_dslope : Continuous (dslope (Real.besselYSeriesNat 1) 0) := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact continuousAt_dslope_same.mpr hd0.differentiableAt
    · exact (continuousAt_dslope_of_ne hy).mpr (Real.continuous_besselYSeriesNat 1).continuousAt
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_dslope.continuousOn
  set Clog : ℝ := Real.log 2 + |Real.eulerMascheroniConstant|
  set A1 : ℝ := (|kd| + 1) * ((Clog + 1) / π + |M1| / π) + 2 / π
  set A0 : ℝ := |h| * (2 / π * (Clog + 1) + |M0| / π)
  refine ⟨A1 + A0, by positivity, fun x ⟨hx0, hx1⟩ ↦ ?_⟩
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
  have hL1 : 1 ≤ 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
  have hlog_half : |Real.log (x / 2) + Real.eulerMascheroniConstant| ≤
      (Clog + 1) * (1 + |Real.log x|) := by
    have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 :=
      Real.log_div hx0.ne' two_ne_zero
    have hpos2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc |Real.log (x / 2) + Real.eulerMascheroniConstant|
        = |Real.log x + (-Real.log 2 + Real.eulerMascheroniConstant)| := by rw [hl2]; ring_nf
      _ ≤ |Real.log x| + |-Real.log 2 + Real.eulerMascheroniConstant| := abs_add_le _ _
      _ ≤ |Real.log x| + (|-Real.log 2| + |Real.eulerMascheroniConstant|) := by
          gcongr; exact abs_add_le _ _
      _ = |Real.log x| + Clog := by rw [abs_neg, abs_of_nonneg hpos2]
      _ ≤ (Clog + 1) * (1 + |Real.log x|) := by
          have hC0 : 0 ≤ Clog := by positivity
          nlinarith [abs_nonneg (Real.log x)]
  have hS0 : |Real.besselYSeriesNat 0 x| ≤ |M0| :=
    (hM0 x hx_mem).trans (le_abs_self M0)
  have hS1 : |Real.besselYSeriesNat 1 x| ≤ |M1| * x := by
    have hd := (hM1 x hx_mem).trans (le_abs_self M1)
    rw [dslope_of_ne _ hx0.ne', slope_def_field, Real.besselYSeriesNat_at_zero 1, sub_zero,
      sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0] at hd
    exact hd
  have hsing1 : Real.besselYSingularNat 1 x = 2 / x := by
    rw [Real.besselYSingularNat_def]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, div_self one_ne_zero, one_mul, Nat.cast_zero, mul_zero, zero_sub, zpow_neg_one]
    field_simp [hx0.ne']
  have h2abs : |(2 : ℝ) / π| = 2 / π := abs_of_pos (by positivity)
  have h1abs : |(1 : ℝ) / π| = 1 / π := abs_of_pos (by positivity)
  have hY1_sub : |x * Real.besselY 1 x + 2 / π| ≤
      ((Clog + 1) / π + |M1| / π) * x ^ 2 * (1 + |Real.log x|) := by
    rw [besselY_one_eq_besselYInt hx0, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      Real.besselYInt_natCast_of_pos 1 hx0, Nat.cast_one, hsing1]
    have hrew : x * (2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ 1 x -
        1 / π * (2 / x) - 1 / π * Real.besselYSeriesNat 1 x) + 2 / π =
        2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) * (x * Real.besselJ 1 x) -
          1 / π * (x * Real.besselYSeriesNat 1 x) := by
      field_simp [hx0.ne', Real.pi_ne_zero]; ring
    rw [hrew]
    have hJ1 := abs_besselJ_one_le_half hx0
    have hxJ1 : |x * Real.besselJ 1 x| ≤ x ^ 2 / 2 := by
      rw [abs_mul, abs_of_pos hx0]; nlinarith
    have hxS1 : |x * Real.besselYSeriesNat 1 x| ≤ |M1| * x ^ 2 := by
      rw [abs_mul, abs_of_pos hx0]; nlinarith
    have hterm1 : |2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
        (x * Real.besselJ 1 x)| ≤ (Clog + 1) / π * x ^ 2 * (1 + |Real.log x|) := by
      rw [abs_mul, abs_mul, h2abs]
      calc 2 / π * |Real.log (x / 2) + Real.eulerMascheroniConstant| * |x * Real.besselJ 1 x|
          ≤ 2 / π * ((Clog + 1) * (1 + |Real.log x|)) * (x ^ 2 / 2) := by gcongr
        _ = (Clog + 1) / π * x ^ 2 * (1 + |Real.log x|) := by ring
    have hterm2 : |1 / π * (x * Real.besselYSeriesNat 1 x)| ≤
        |M1| / π * x ^ 2 * (1 + |Real.log x|) := by
      rw [abs_mul, h1abs]
      calc 1 / π * |x * Real.besselYSeriesNat 1 x|
          ≤ 1 / π * (|M1| * x ^ 2) := by gcongr
        _ ≤ 1 / π * (|M1| * x ^ 2) * (1 + |Real.log x|) :=
            le_mul_of_one_le_right (by positivity) hL1
        _ = |M1| / π * x ^ 2 * (1 + |Real.log x|) := by ring
    calc |2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) * (x * Real.besselJ 1 x) -
            1 / π * (x * Real.besselYSeriesNat 1 x)|
        ≤ |2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) * (x * Real.besselJ 1 x)| +
            |1 / π * (x * Real.besselYSeriesNat 1 x)| := abs_sub _ _
      _ ≤ (Clog + 1) / π * x ^ 2 * (1 + |Real.log x|) +
            |M1| / π * x ^ 2 * (1 + |Real.log x|) := add_le_add hterm1 hterm2
      _ = ((Clog + 1) / π + |M1| / π) * x ^ 2 * (1 + |Real.log x|) := by ring
  have hY0_bd : |Real.besselY 0 x| ≤ (2 / π * (Clog + 1) + |M0| / π) * (1 + |Real.log x|) := by
    rw [besselY_zero_eq_besselYInt hx0, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
      Real.besselYInt_natCast_of_pos 0 hx0, Nat.cast_zero, Real.besselYSingularNat_zero, mul_zero,
      sub_zero]
    have hJ0 := abs_besselJ_zero_le_one x
    have ht1 : |2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ 0 x| ≤
        2 / π * (Clog + 1) * (1 + |Real.log x|) := by
      rw [abs_mul, abs_mul, h2abs]
      calc 2 / π * |Real.log (x / 2) + Real.eulerMascheroniConstant| * |Real.besselJ 0 x|
          ≤ 2 / π * ((Clog + 1) * (1 + |Real.log x|)) * 1 := by gcongr
        _ = 2 / π * (Clog + 1) * (1 + |Real.log x|) := by ring
    have ht2 : |1 / π * Real.besselYSeriesNat 0 x| ≤ |M0| / π * (1 + |Real.log x|) := by
      rw [abs_mul, h1abs]
      calc 1 / π * |Real.besselYSeriesNat 0 x|
          ≤ 1 / π * |M0| := by gcongr
        _ ≤ 1 / π * |M0| * (1 + |Real.log x|) := le_mul_of_one_le_right (by positivity) hL1
        _ = |M0| / π * (1 + |Real.log x|) := by ring
    calc |2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ 0 x -
            1 / π * Real.besselYSeriesNat 0 x|
        ≤ |2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ 0 x| +
            |1 / π * Real.besselYSeriesNat 0 x| := abs_sub _ _
      _ ≤ 2 / π * (Clog + 1) * (1 + |Real.log x|) +
            |M0| / π * (1 + |Real.log x|) := add_le_add ht1 ht2
      _ = (2 / π * (Clog + 1) + |M0| / π) * (1 + |Real.log x|) := by ring
  have hdecomp : x * tildeBeta h kd x - 2 * kd / π =
      (x ^ 2 - kd) * (x * Real.besselY 1 x + 2 / π) - 2 / π * x ^ 2 +
        h * x ^ 2 * Real.besselY 0 x := by
    rw [tildeBeta_apply]; ring
  have hx2_kd : |x ^ 2 - kd| ≤ |kd| + 1 := by
    calc |x ^ 2 - kd| ≤ |x ^ 2| + |kd| := abs_sub _ _
      _ = x ^ 2 + |kd| := by rw [abs_of_nonneg (sq_nonneg x)]
      _ ≤ |kd| + 1 := by nlinarith
  have hp1 : |(x ^ 2 - kd) * (x * Real.besselY 1 x + 2 / π)| ≤
      (|kd| + 1) * ((Clog + 1) / π + |M1| / π) * x ^ 2 * (1 + |Real.log x|) := by
    rw [abs_mul]
    calc |x ^ 2 - kd| * |x * Real.besselY 1 x + 2 / π|
        ≤ (|kd| + 1) * (((Clog + 1) / π + |M1| / π) * x ^ 2 * (1 + |Real.log x|)) := by gcongr
      _ = (|kd| + 1) * ((Clog + 1) / π + |M1| / π) * x ^ 2 * (1 + |Real.log x|) := by ring
  have hp2 : |2 / π * x ^ 2| ≤ 2 / π * x ^ 2 * (1 + |Real.log x|) := by
    rw [abs_mul, h2abs, abs_of_nonneg (sq_nonneg x)]
    exact le_mul_of_one_le_right (by positivity) hL1
  have hp3 : |h * x ^ 2 * Real.besselY 0 x| ≤
      |h| * (2 / π * (Clog + 1) + |M0| / π) * x ^ 2 * (1 + |Real.log x|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
    calc |h| * x ^ 2 * |Real.besselY 0 x|
        ≤ |h| * x ^ 2 * ((2 / π * (Clog + 1) + |M0| / π) * (1 + |Real.log x|)) := by gcongr
      _ = |h| * (2 / π * (Clog + 1) + |M0| / π) * x ^ 2 * (1 + |Real.log x|) := by ring
  rw [hdecomp]
  calc |(x ^ 2 - kd) * (x * Real.besselY 1 x + 2 / π) - 2 / π * x ^ 2 +
          h * x ^ 2 * Real.besselY 0 x|
      ≤ |(x ^ 2 - kd) * (x * Real.besselY 1 x + 2 / π) - 2 / π * x ^ 2| +
          |h * x ^ 2 * Real.besselY 0 x| := abs_add_le _ _
    _ ≤ |(x ^ 2 - kd) * (x * Real.besselY 1 x + 2 / π)| + |2 / π * x ^ 2| +
          |h * x ^ 2 * Real.besselY 0 x| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|kd| + 1) * ((Clog + 1) / π + |M1| / π) * x ^ 2 * (1 + |Real.log x|) +
          2 / π * x ^ 2 * (1 + |Real.log x|) +
          |h| * (2 / π * (Clog + 1) + |M0| / π) * x ^ 2 * (1 + |Real.log x|) :=
        add_le_add (add_le_add hp1 hp2) hp3
    _ = (A1 + A0) * x ^ 2 * (1 + |Real.log x|) := by dsimp only [A1, A0]; ring

private lemma sqrt_mul_one_add_abs_log_le_three {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.sqrt x * (1 + |Real.log x|) ≤ 3 := by
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_le : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have habs_log : |Real.log x| = 2 * Real.log (1 / Real.sqrt x) := by
    rw [abs_of_nonpos hlog_nonpos, one_div, Real.log_inv, Real.log_sqrt hx0.le]
    ring
  have hinv_pos : 0 < 1 / Real.sqrt x := by positivity
  have hlog_le : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hinv_pos
  rw [habs_log]
  calc Real.sqrt x * (1 + 2 * Real.log (1 / Real.sqrt x))
      ≤ Real.sqrt x * (1 + 2 * (1 / Real.sqrt x - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hsx_pos.le
    _ = 2 - Real.sqrt x := by field_simp [hsx_pos.ne']; ring
    _ ≤ 3 := by linarith

/-- Quantitative near-origin Hölder bound on `(f(x) - f(0)) / x` over `(0, 1]`:
for `h̃ > 0` and `κ̃_D > 0`, `|(f(x) - f(0)) / x| ≤ C * x * (1 + |log x|)^2` on `(0, 1]`. -/
theorem exists_abs_boundStateIntegrandF_sub_div_le_on_Ioc {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    ∃ C ≥ 0, ∀ x ∈ Ioc (0 : ℝ) 1,
      |(boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x| ≤
        C * x * (1 + |Real.log x|) ^ 2 := by
  let D : ℝ → ℝ := fun x ↦
    if x = 0 then 4 * kd ^ 2 / π ^ 2
    else x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2)
  have hD_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < D x := by
    intro x hx
    dsimp only [D]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [↓reduceIte]; positivity
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
      have hxp : 0 < x := lt_of_le_of_ne hx.1 hx0.symm
      exact mul_pos (sq_pos_of_pos hxp) (tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hxp)
  have hD_cont : ContinuousOn D (Icc 0 1) := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [ContinuousWithinAt]
      have ht : Tendsto (fun y : ℝ ↦ y ^ 2 * (tildeAlpha h kd y ^ 2 + tildeBeta h kd y ^ 2))
          (𝓝[>] 0) (𝓝 (4 * kd ^ 2 / π ^ 2)) := by
        have ha := (tendsto_mul_tildeAlpha_nhdsGT_zero h kd).pow 2
        have hb := (tendsto_mul_tildeBeta_nhdsGT_zero h kd).pow 2
        have hsum := ha.add hb
        have hval : (0 : ℝ) ^ 2 + (2 * kd / π) ^ 2 = 4 * kd ^ 2 / π ^ 2 := by ring
        rw [hval] at hsum
        exact hsum.congr' (Eventually.of_forall fun y ↦ by dsimp only; ring)
      have hD0 : D 0 = 4 * kd ^ 2 / π ^ 2 := by simp [D]
      rw [hD0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      rw [Metric.tendsto_nhdsWithin_nhds] at ht
      obtain ⟨δ, hδ, hht⟩ := ht ε hε
      refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · simp [D, hε]
      · have hyp : y ∈ Ioi (0 : ℝ) := lt_of_le_of_ne hy.1 hy0.symm
        simpa [D, hy0] using hht hyp hyd
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 hx0.symm
      have hc : ContinuousAt (fun y : ℝ ↦ y ^ 2 * (tildeAlpha h kd y ^ 2 + tildeBeta h kd y ^ 2))
          x := by
        refine (continuousAt_id.pow 2).mul ?_
        exact (((contDiffOn_tildeAlpha h kd).continuousOn.continuousAt
            (Ioi_mem_nhds hxp)).pow 2).add
          (((contDiffOn_tildeBeta h kd).continuousOn.continuousAt (Ioi_mem_nhds hxp)).pow 2)
      have hev : D =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 * (tildeAlpha h kd y ^ 2 + tildeBeta h kd y ^ 2) := by
        filter_upwards [eventually_ne_nhds hx0] with y hy
        simp [D, hy]
      exact (hc.congr hev.symm).continuousWithinAt
  obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hD_cont
  set m : ℝ := D x_min
  have hm_pos : 0 < m := hD_pos x_min hx_min_mem
  obtain ⟨Ca, hCa, hbdA⟩ := exists_abs_mul_tildeAlpha_le_on_Ioc h kd
  obtain ⟨Cb, hCb, hbdB⟩ := exists_abs_mul_tildeBeta_sub_le_on_Ioc h kd
  set D0 : ℝ := 4 * kd ^ 2 / π ^ 2
  have hD0_pos : 0 < D0 := by dsimp [D0]; positivity
  set K : ℝ := Ca ^ 2 + Cb * (Cb + 4 * kd / π)
  refine ⟨(4 / π ^ 2 * h ^ 2) / (m * D0) * K, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hm_le : m ≤ x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) := by
    have := hx_min_le ⟨hx0.le, hx1⟩
    simpa [m, D, hx0.ne'] using this
  have hL : 1 ≤ 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
  have hL_sq : 1 ≤ (1 + |Real.log x|) ^ 2 := by nlinarith
  have hA_sq : (x * tildeAlpha h kd x) ^ 2 ≤ Ca ^ 2 * x ^ 4 * (1 + |Real.log x|) ^ 2 := by
    have h1 := hbdA x hx
    have h2 : |x * tildeAlpha h kd x| ^ 2 ≤ (Ca * x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have hpow : (Ca * x ^ 2) ^ 2 = Ca ^ 2 * x ^ 4 := by ring
    calc (x * tildeAlpha h kd x) ^ 2 ≤ Ca ^ 2 * x ^ 4 := h2.trans_eq hpow
      _ ≤ Ca ^ 2 * x ^ 4 * (1 + |Real.log x|) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hL_sq
  have hB_diff : |(x * tildeBeta h kd x) ^ 2 - D0| ≤
      Cb * (Cb + 4 * kd / π) * x ^ 2 * (1 + |Real.log x|) ^ 2 := by
    have h1 := hbdB x hx
    have hfac : (x * tildeBeta h kd x) ^ 2 - D0 =
        (x * tildeBeta h kd x - 2 * kd / π) *
          ((x * tildeBeta h kd x - 2 * kd / π) + 4 * kd / π) := by
      dsimp [D0]; ring
    rw [hfac, abs_mul]
    have h4kd_pos : 0 < 4 * kd / π := div_pos (mul_pos (by norm_num) hkd) Real.pi_pos
    have hsum : |(x * tildeBeta h kd x - 2 * kd / π) + 4 * kd / π| ≤
        Cb * x ^ 2 * (1 + |Real.log x|) + 4 * kd / π := by
      calc |(x * tildeBeta h kd x - 2 * kd / π) + 4 * kd / π|
          ≤ |x * tildeBeta h kd x - 2 * kd / π| + |4 * kd / π| := abs_add_le _ _
        _ = |x * tildeBeta h kd x - 2 * kd / π| + 4 * kd / π := by
            rw [abs_of_pos h4kd_pos]
        _ ≤ Cb * x ^ 2 * (1 + |Real.log x|) + 4 * kd / π := add_le_add_left h1 _
    have hx2_le1 : x ^ 2 ≤ 1 := by
      calc x ^ 2 = x * x := sq x
        _ ≤ 1 * 1 := mul_le_mul hx1 hx1 hx0.le zero_le_one
        _ = 1 := one_mul 1
    have hsum' : Cb * x ^ 2 * (1 + |Real.log x|) + 4 * kd / π ≤
        (Cb + 4 * kd / π) * (1 + |Real.log x|) := by
      have ht1 : Cb * x ^ 2 * (1 + |Real.log x|) ≤ Cb * (1 + |Real.log x|) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCb hx2_le1) (by positivity)
      have ht2 : 4 * kd / π ≤ (4 * kd / π) * (1 + |Real.log x|) :=
        le_mul_of_one_le_right h4kd_pos.le hL
      calc Cb * x ^ 2 * (1 + |Real.log x|) + 4 * kd / π
          ≤ Cb * (1 + |Real.log x|) + (4 * kd / π) * (1 + |Real.log x|) := add_le_add ht1 ht2
        _ = (Cb + 4 * kd / π) * (1 + |Real.log x|) := by ring
    calc |x * tildeBeta h kd x - 2 * kd / π| *
            |(x * tildeBeta h kd x - 2 * kd / π) + 4 * kd / π|
        ≤ (Cb * x ^ 2 * (1 + |Real.log x|)) * ((Cb + 4 * kd / π) * (1 + |Real.log x|)) :=
          mul_le_mul h1 (hsum.trans hsum') (abs_nonneg _)
            (mul_nonneg (mul_nonneg hCb (sq_nonneg x)) (by positivity))
      _ = Cb * (Cb + 4 * kd / π) * x ^ 2 * (1 + |Real.log x|) ^ 2 := by ring
  have hden_diff : |x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) - D0| ≤
      K * x ^ 2 * (1 + |Real.log x|) ^ 2 := by
    have hrew : x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) - D0 =
        (x * tildeAlpha h kd x) ^ 2 + ((x * tildeBeta h kd x) ^ 2 - D0) := by ring
    rw [hrew]
    have hx2_le1 : x ^ 2 ≤ 1 := by
      calc x ^ 2 = x * x := sq x
        _ ≤ 1 * 1 := mul_le_mul hx1 hx1 hx0.le zero_le_one
        _ = 1 := one_mul 1
    have hx4 : x ^ 4 ≤ x ^ 2 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le1 (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    have hA_sq' : (x * tildeAlpha h kd x) ^ 2 ≤ Ca ^ 2 * x ^ 2 * (1 + |Real.log x|) ^ 2 :=
      hA_sq.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx4 (sq_nonneg Ca)) (sq_nonneg _))
    calc |(x * tildeAlpha h kd x) ^ 2 + ((x * tildeBeta h kd x) ^ 2 - D0)|
        ≤ |(x * tildeAlpha h kd x) ^ 2| + |(x * tildeBeta h kd x) ^ 2 - D0| := abs_add_le _ _
      _ = (x * tildeAlpha h kd x) ^ 2 + |(x * tildeBeta h kd x) ^ 2 - D0| := by
          rw [abs_of_nonneg (sq_nonneg _)]
      _ ≤ Ca ^ 2 * x ^ 2 * (1 + |Real.log x|) ^ 2 +
            Cb * (Cb + 4 * kd / π) * x ^ 2 * (1 + |Real.log x|) ^ 2 := add_le_add hA_sq' hB_diff
      _ = K * x ^ 2 * (1 + |Real.log x|) ^ 2 := by dsimp [K]; ring
  set Dx : ℝ := x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2)
  have hDx_pos : 0 < Dx := lt_of_lt_of_le hm_pos hm_le
  have hf_sub : (boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x =
      -(4 / π ^ 2 * h ^ 2) * (Dx - D0) / (x * (Dx * D0)) := by
    rw [boundStateIntegrandF_eq_div hh kd hx0, boundStateZeroLimit_apply]
    have hD0_eq : 4 / π ^ 2 * h ^ 2 / D0 = h ^ 2 / kd ^ 2 := by
      dsimp [D0]
      field_simp [Real.pi_ne_zero, hkd.ne']
    rw [← hD0_eq]
    change (4 / π ^ 2 * h ^ 2 / Dx - 4 / π ^ 2 * h ^ 2 / D0) / x = _
    field_simp [hx0.ne', hDx_pos.ne', hD0_pos.ne']
    ring
  rw [hf_sub, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 / π ^ 2 * h ^ 2),
    abs_of_pos (by positivity : 0 < x * (Dx * D0))]
  have hden_ge : x * (m * D0) ≤ x * (Dx * D0) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le hD0_pos.le) hx0.le
  calc 4 / π ^ 2 * h ^ 2 * |Dx - D0| / (x * (Dx * D0))
      ≤ 4 / π ^ 2 * h ^ 2 * (K * x ^ 2 * (1 + |Real.log x|) ^ 2) / (x * (m * D0)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hden_diff (by positivity))
          (by positivity) hden_ge
    _ = 4 / π ^ 2 * h ^ 2 / (m * D0) * K * x * (1 + |Real.log x|) ^ 2 := by
        field_simp [hx0.ne', hm_pos.ne', hD0_pos.ne']

/-- Convergence of the near-origin regularized integral `∫_0^1 ((f(x) - f(0)) / x) dx` in
Eq. `(1.2)` for `h̃ > 0` and `κ̃_D > 0`. -/
theorem integrableOn_boundStateIntegrandF_sub_div_Ioo_zero_one {h kd : ℝ} (hh : 0 < h)
    (hkd : 0 < kd) :
    IntegrableOn (fun x ↦ (boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x)
      (Ioo (0 : ℝ) 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_boundStateIntegrandF_sub_div_le_on_Ioc hh hkd
  have hcont : ContinuousOn (fun x ↦ (boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x)
      (Ioo (0 : ℝ) 1) :=
    (((continuousOn_boundStateIntegrandF hh kd).mono Ioo_subset_Ioi_self).sub
      continuousOn_const).div continuousOn_id fun _ hx ↦ hx.1.ne'
  refine (integrableOn_const (C := 9 * C) (hs := measure_Ioo_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1 := hbd x ⟨hx.1, hx.2.le⟩
  have h3 := sqrt_mul_one_add_abs_log_le_three hx.1 hx.2.le
  have hsq : x * (1 + |Real.log x|) ^ 2 ≤ 9 := by
    have hprod : (Real.sqrt x * (1 + |Real.log x|)) ^ 2 ≤ 3 ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, Real.sq_sqrt hx.1.le] at hprod
    linarith
  rw [Real.norm_eq_abs]
  calc |(boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x|
      ≤ C * (x * (1 + |Real.log x|) ^ 2) := by linarith
    _ ≤ C * 9 := mul_le_mul_of_nonneg_left hsq hC
    _ = 9 * C := by ring

/-! ### Large-argument behavior, `(1, ∞)` convergence, and `(0, ∞)` divergence -/

private lemma sq_sub_norm_le_sq_add_sq {a b u1 v1 u0 v0 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * Real.sqrt (u1 ^ 2 + v1 ^ 2) - b * Real.sqrt (u0 ^ 2 + v0 ^ 2)) ^ 2 ≤
      (a * u1 + b * u0) ^ 2 + (a * v1 + b * v0) ^ 2 := by
  have hlagrange : (u0 ^ 2 + v0 ^ 2) * (u1 ^ 2 + v1 ^ 2) =
      (u0 * u1 + v0 * v1) ^ 2 + (u0 * v1 - u1 * v0) ^ 2 := by ring
  have habs : |u0 * u1 + v0 * v1| ≤ Real.sqrt (u0 ^ 2 + v0 ^ 2) * Real.sqrt (u1 ^ 2 + v1 ^ 2) := by
    rw [← Real.sqrt_mul (add_nonneg (sq_nonneg u0) (sq_nonneg v0)), hlagrange]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg (u0 * v1 - u1 * v0)])
  have hcross : -(Real.sqrt (u0 ^ 2 + v0 ^ 2) * Real.sqrt (u1 ^ 2 + v1 ^ 2)) ≤
      u0 * u1 + v0 * v1 := (abs_le.mp habs).1
  have hsq1 : Real.sqrt (u1 ^ 2 + v1 ^ 2) ^ 2 = u1 ^ 2 + v1 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg u1) (sq_nonneg v1))
  have hsq0 : Real.sqrt (u0 ^ 2 + v0 ^ 2) ^ 2 = u0 ^ 2 + v0 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg u0) (sq_nonneg v0))
  have hdiff : ((a * u1 + b * u0) ^ 2 + (a * v1 + b * v0) ^ 2) -
      (a * Real.sqrt (u1 ^ 2 + v1 ^ 2) - b * Real.sqrt (u0 ^ 2 + v0 ^ 2)) ^ 2 =
      2 * a * b * ((u0 * u1 + v0 * v1) +
        Real.sqrt (u0 ^ 2 + v0 ^ 2) * Real.sqrt (u1 ^ 2 + v1 ^ 2)) := by
    linear_combination -a ^ 2 * hsq1 - b ^ 2 * hsq0
  have hnn : 0 ≤ 2 * a * b * ((u0 * u1 + v0 * v1) +
      Real.sqrt (u0 ^ 2 + v0 ^ 2) * Real.sqrt (u1 ^ 2 + v1 ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Large-argument growth of `α̃(x)^2 + β̃(x)^2`: for `h̃ > 0` and every `κ̃_D : ℝ`, there exists
`c > 0` such that `α̃(x)^2 + β̃(x)^2 ≥ c * x^3` for all `x ≥ 1`. -/
theorem exists_tildeAlpha_sq_add_tildeBeta_sq_ge_rpow {h : ℝ} (hh : 0 < h) (kd : ℝ) :
    ∃ c > 0, ∀ x : ℝ, 1 ≤ x → c * x ^ 3 ≤ tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 := by
  obtain ⟨CJ0, hCJ0, hbdJ0⟩ := Real.exists_abs_besselJ_zero_sub_cos_le
  obtain ⟨CY0, hCY0, hbdY0⟩ := Real.exists_abs_besselYInt_zero_sub_sin_le
  set B0 : ℝ := Real.sqrt (2 / π) + CJ0 + CY0 + 1
  have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
  set R : ℝ := max 2 (max (Real.sqrt (2 * |kd| + 1)) (4 * h * B0 ^ 2 * π))
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_ge1 : 1 ≤ R := by linarith
  have hJ0Y0_upper : ∀ x : ℝ, 1 ≤ x →
      Real.besselJ 0 x ^ 2 + Real.besselY 0 x ^ 2 ≤ 2 * B0 ^ 2 / x := by
    intro x hx1
    have hx0 : 0 < x := by linarith
    have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hsx : Real.sqrt (2 / (π * x)) = Real.sqrt (2 / π) / Real.sqrt x := by
      rw [show 2 / (π * x) = (2 / π) / x by ring, Real.sqrt_div (by positivity)]
    have hpow : x ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt x := by
      have h1 : x ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h2 : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
        rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
      exact h1.trans_eq h2
    have hJ0_bd : |Real.besselJ 0 x| ≤ B0 / Real.sqrt x := by
      have d := hbdJ0 x hx1
      have hc : |Real.sqrt (2 / (π * x)) * Real.cos (x - π / 4)| ≤
          Real.sqrt (2 / π) / Real.sqrt x := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsx]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have hnum : CJ0 + Real.sqrt (2 / π) ≤ B0 := by dsimp [B0]; linarith
      calc |Real.besselJ 0 x|
          ≤ |Real.besselJ 0 x - Real.sqrt (2 / (π * x)) * Real.cos (x - π / 4)| +
              |Real.sqrt (2 / (π * x)) * Real.cos (x - π / 4)| := by
              simpa using abs_add_le
                (Real.besselJ 0 x - Real.sqrt (2 / (π * x)) * Real.cos (x - π / 4))
                (Real.sqrt (2 / (π * x)) * Real.cos (x - π / 4))
        _ ≤ CJ0 * x ^ (-(3 / 2 : ℝ)) + Real.sqrt (2 / π) / Real.sqrt x := add_le_add d hc
        _ ≤ CJ0 * (1 / Real.sqrt x) + Real.sqrt (2 / π) / Real.sqrt x := by gcongr
        _ = (CJ0 + Real.sqrt (2 / π)) / Real.sqrt x := by ring
        _ ≤ B0 / Real.sqrt x := div_le_div_of_nonneg_right hnum hsx_pos.le
    have hY0_bd : |Real.besselY 0 x| ≤ B0 / Real.sqrt x := by
      rw [besselY_zero_eq_besselYInt hx0]
      have d := hbdY0 x hx1
      have hs : |Real.sqrt (2 / (π * x)) * Real.sin (x - π / 4)| ≤
          Real.sqrt (2 / π) / Real.sqrt x := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsx]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      have hnum : CY0 + Real.sqrt (2 / π) ≤ B0 := by dsimp [B0]; linarith
      calc |Real.besselYInt 0 x|
          ≤ |Real.besselYInt 0 x - Real.sqrt (2 / (π * x)) * Real.sin (x - π / 4)| +
              |Real.sqrt (2 / (π * x)) * Real.sin (x - π / 4)| := by
              simpa using abs_add_le
                (Real.besselYInt 0 x - Real.sqrt (2 / (π * x)) * Real.sin (x - π / 4))
                (Real.sqrt (2 / (π * x)) * Real.sin (x - π / 4))
        _ ≤ CY0 * x ^ (-(3 / 2 : ℝ)) + Real.sqrt (2 / π) / Real.sqrt x := add_le_add d hs
        _ ≤ CY0 * (1 / Real.sqrt x) + Real.sqrt (2 / π) / Real.sqrt x := by gcongr
        _ = (CY0 + Real.sqrt (2 / π)) / Real.sqrt x := by ring
        _ ≤ B0 / Real.sqrt x := div_le_div_of_nonneg_right hnum hsx_pos.le
    have hJ0_sq : Real.besselJ 0 x ^ 2 ≤ B0 ^ 2 / x := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hJ0_bd 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hx0.le] at hsq
    have hY0_sq : Real.besselY 0 x ^ 2 ≤ B0 ^ 2 / x := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hY0_bd 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hx0.le] at hsq
    calc Real.besselJ 0 x ^ 2 + Real.besselY 0 x ^ 2
        ≤ B0 ^ 2 / x + B0 ^ 2 / x := add_le_add hJ0_sq hY0_sq
      _ = 2 * B0 ^ 2 / x := by ring
  have htail : ∀ x : ℝ, R ≤ x →
      1 / (8 * B0 ^ 2 * π ^ 2) * x ^ 3 ≤ tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 := by
    intro x hxR
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hR_kd : Real.sqrt (2 * |kd| + 1) ≤ x :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hxR)
    have hR_h : 4 * h * B0 ^ 2 * π ≤ x :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hxR)
    have hkd_sq : 2 * |kd| + 1 ≤ x ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_kd 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hx2_sub : x ^ 2 / 2 ≤ x ^ 2 - kd := by linarith [le_abs_self kd]
    have hx2_nonneg : 0 ≤ x ^ 2 - kd := le_trans (by positivity) hx2_sub
    have hwron : Real.besselJ 0 x * Real.besselY 1 x - Real.besselJ 1 x * Real.besselY 0 x =
        -2 / (π * x) := by
      simpa using Real.besselJ_mul_besselY_sub 0 hx0
    set u0 : ℝ := Real.besselJ 0 x
    set v0 : ℝ := Real.besselY 0 x
    set u1 : ℝ := Real.besselJ 1 x
    set v1 : ℝ := Real.besselY 1 x
    have hlagrange : (u0 ^ 2 + v0 ^ 2) * (u1 ^ 2 + v1 ^ 2) =
        (u0 * u1 + v0 * v1) ^ 2 + (u0 * v1 - u1 * v0) ^ 2 := by ring
    have hwron_sq : (u0 * v1 - u1 * v0) ^ 2 = 4 / (π ^ 2 * x ^ 2) := by
      rw [hwron]; ring
    have hu0v0_le : u0 ^ 2 + v0 ^ 2 ≤ 2 * B0 ^ 2 / x := hJ0Y0_upper x hx1
    have hu1v1_ge : 2 / (B0 ^ 2 * π ^ 2 * x) ≤ u1 ^ 2 + v1 ^ 2 := by
      have hge1 : 4 / (π ^ 2 * x ^ 2) ≤ (u0 ^ 2 + v0 ^ 2) * (u1 ^ 2 + v1 ^ 2) := by
        rw [hlagrange, hwron_sq]
        linarith [sq_nonneg (u0 * u1 + v0 * v1)]
      have hge2 : 4 / (π ^ 2 * x ^ 2) ≤ (2 * B0 ^ 2 / x) * (u1 ^ 2 + v1 ^ 2) :=
        hge1.trans (mul_le_mul_of_nonneg_right hu0v0_le (add_nonneg (sq_nonneg u1) (sq_nonneg v1)))
      have hc_pos : 0 < 2 * B0 ^ 2 / x := by positivity
      rw [← div_le_iff₀' hc_pos] at hge2
      refine le_trans ?_ hge2
      field_simp [hx0.ne', Real.pi_ne_zero, hB0_pos.ne']
      ring_nf
      exact le_rfl
    have hnorm_diff : ((x ^ 2 - kd) * Real.sqrt (u1 ^ 2 + v1 ^ 2) -
        h * x * Real.sqrt (u0 ^ 2 + v0 ^ 2)) ^ 2 ≤
        tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 := by
      rw [tildeAlpha_apply, tildeBeta_apply]
      exact sq_sub_norm_le_sq_add_sq hx2_nonneg (mul_nonneg hh.le hx0.le)
    have hs1 : Real.sqrt 2 / (B0 * π * Real.sqrt x) ≤ Real.sqrt (u1 ^ 2 + v1 ^ 2) := by
      have hs1' := Real.sqrt_le_sqrt hu1v1_ge
      rwa [Real.sqrt_div zero_le_two, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (sq_nonneg B0), Real.sqrt_sq hB0_pos.le, Real.sqrt_sq Real.pi_pos.le] at hs1'
    have hs0 : Real.sqrt (u0 ^ 2 + v0 ^ 2) ≤ Real.sqrt 2 * B0 / Real.sqrt x := by
      have hs0' := Real.sqrt_le_sqrt hu0v0_le
      rwa [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two,
        Real.sqrt_sq hB0_pos.le] at hs0'
    have hterm1 : (x ^ 2 / 2) * (Real.sqrt 2 / (B0 * π * Real.sqrt x)) ≤
        (x ^ 2 - kd) * Real.sqrt (u1 ^ 2 + v1 ^ 2) :=
      mul_le_mul hx2_sub hs1 (by positivity) hx2_nonneg
    have hterm0 : h * x * Real.sqrt (u0 ^ 2 + v0 ^ 2) ≤
        h * x * (Real.sqrt 2 * B0 / Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs0 (by positivity)
    have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have habsorb : h * x * (Real.sqrt 2 * B0 / Real.sqrt x) ≤
        (x ^ 2 / 4) * (Real.sqrt 2 / (B0 * π * Real.sqrt x)) := by
      have hmul : 4 * h * B0 ^ 2 * π * x ≤ x ^ 2 := by
        calc 4 * h * B0 ^ 2 * π * x ≤ x * x := mul_le_mul_of_nonneg_right hR_h hx0.le
          _ = x ^ 2 := (sq x).symm
      rw [div_eq_mul_inv (Real.sqrt 2 * B0), div_eq_mul_inv (Real.sqrt 2)]
      have hrew1 : h * x * (Real.sqrt 2 * B0 * (Real.sqrt x)⁻¹) =
          (Real.sqrt 2 / (4 * B0 * π * Real.sqrt x)) * (4 * h * B0 ^ 2 * π * x) := by
        field_simp [hB0_pos.ne', Real.pi_ne_zero, hsx_pos.ne']
      have hrew2 : x ^ 2 / 4 * (Real.sqrt 2 * (B0 * π * Real.sqrt x)⁻¹) =
          (Real.sqrt 2 / (4 * B0 * π * Real.sqrt x)) * x ^ 2 := by
        field_simp [hB0_pos.ne', Real.pi_ne_zero, hsx_pos.ne']
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
    have hdiff_ge : (x ^ 2 / 4) * (Real.sqrt 2 / (B0 * π * Real.sqrt x)) ≤
        (x ^ 2 - kd) * Real.sqrt (u1 ^ 2 + v1 ^ 2) - h * x * Real.sqrt (u0 ^ 2 + v0 ^ 2) := by
      linarith
    have hsq_ge := pow_le_pow_left₀ (by positivity) hdiff_ge 2
    have hsq_lhs : ((x ^ 2 / 4) * (Real.sqrt 2 / (B0 * π * Real.sqrt x))) ^ 2 =
        1 / (8 * B0 ^ 2 * π ^ 2) * x ^ 3 := by
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt zero_le_two, mul_pow, mul_pow,
        Real.sq_sqrt hx0.le]
      field_simp [hB0_pos.ne', Real.pi_ne_zero, hx0.ne']
      ring
    exact (hsq_lhs.symm.trans_le hsq_ge).trans hnorm_diff
  have hcont_q : ContinuousOn (fun x ↦ (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) / x ^ 3)
      (Icc 1 R) := by
    refine (((((contDiffOn_tildeAlpha h kd).continuousOn.mono
      (Icc_subset_Ioi_iff hR_ge1 |>.mpr zero_lt_one)).pow 2).add
      (((contDiffOn_tildeBeta h kd).continuousOn.mono
        (Icc_subset_Ioi_iff hR_ge1 |>.mpr zero_lt_one)).pow 2)).div
      (continuousOn_id.pow 3)) ?_
    intro x hx
    exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  obtain ⟨x0, hx0_mem, hx0_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR_ge1) hcont_q
  set c_head : ℝ := (tildeAlpha h kd x0 ^ 2 + tildeBeta h kd x0 ^ 2) / x0 ^ 3
  have hc_head_pos : 0 < c_head := by
    dsimp [c_head]
    have hx0_pos : 0 < x0 := by linarith [hx0_mem.1]
    exact div_pos (tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hx0_pos) (by positivity)
  set c_tail : ℝ := 1 / (8 * B0 ^ 2 * π ^ 2)
  have hc_tail_pos : 0 < c_tail := by dsimp [c_tail]; positivity
  refine ⟨min c_head c_tail, lt_min hc_head_pos hc_tail_pos, fun x hx1 ↦ ?_⟩
  by_cases hxR : x ≤ R
  · have hq : c_head ≤ (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) / x ^ 3 :=
      hx0_min ⟨hx1, hxR⟩
    have hx3_pos : 0 < x ^ 3 := by positivity
    calc min c_head c_tail * x ^ 3 ≤ c_head * x ^ 3 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hx3_pos.le
      _ ≤ tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 := (le_div_iff₀ hx3_pos).mp hq
  · push Not at hxR
    have hx3_pos : 0 < x ^ 3 := by positivity
    calc min c_head c_tail * x ^ 3 ≤ c_tail * x ^ 3 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hx3_pos.le
      _ ≤ tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 := htail x hxR.le

/-- Large-argument decay `f(x) ≤ C / x^5` for `x ≥ 1` (since `f(x) = P(x, 1)^2 / x^2` with
`P(x, 1)^2 ≲ x^{-3}`). -/
theorem exists_boundStateIntegrandF_le_div {h : ℝ} (hh : 0 < h) (kd : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → boundStateIntegrandF h kd x ≤ C / x ^ 5 := by
  obtain ⟨c, hc, hge⟩ := exists_tildeAlpha_sq_add_tildeBeta_sq_ge_rpow hh kd
  refine ⟨(4 / π ^ 2 * h ^ 2) / c, by positivity, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  rw [boundStateIntegrandF_eq_div hh kd hx0]
  have hden : c * x ^ 5 ≤ x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) := by
    calc c * x ^ 5 = x ^ 2 * (c * x ^ 3) := by ring
      _ ≤ x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) :=
          mul_le_mul_of_nonneg_left (hge x hx1) (sq_nonneg x)
  calc (4 / π ^ 2 * h ^ 2) / (x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2))
      ≤ (4 / π ^ 2 * h ^ 2) / (c * x ^ 5) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (4 / π ^ 2 * h ^ 2) / c / x ^ 5 := by rw [div_div]

/-- Convergence of the large-argument integral `∫_1^∞ (f(x) / x) dx` in Eq. `(1.2)` for `h̃ > 0`
and every `κ̃_D : ℝ`. -/
theorem integrableOn_boundStateIntegrandF_div_Ioi_one {h : ℝ} (hh : 0 < h) (kd : ℝ) :
    IntegrableOn (fun x ↦ boundStateIntegrandF h kd x / x) (Ioi (1 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_boundStateIntegrandF_le_div hh kd
  have hdom : IntegrableOn (fun x : ℝ ↦ C * x ^ (-6 : ℝ)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) zero_lt_one).const_mul C
  have hcont : ContinuousOn (fun x ↦ boundStateIntegrandF h kd x / x) (Ioi (1 : ℝ)) :=
    ((continuousOn_boundStateIntegrandF hh kd).mono (Ioi_subset_Ioi zero_le_one)).div
      continuousOn_id fun _ hx ↦ (zero_lt_one.trans hx).ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hf_pos := boundStateIntegrandF_pos hh kd hx0
  rw [Real.norm_of_nonneg (div_nonneg hf_pos.le hx0.le)]
  have hpow : x ^ (-6 : ℝ) = 1 / x ^ 6 := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast,
      one_div]
  rw [hpow]
  calc boundStateIntegrandF h kd x / x ≤ (C / x ^ 5) / x :=
        div_le_div_of_nonneg_right (hbd x hx.le) hx0.le
    _ = C * (1 / x ^ 6) := by field_simp [hx0.ne']

/-- Divergence (non-integrability) of the unregularized off-rate integral `∫_0^∞ (f(x) / x) dx`
from Eq. `(2.4)` for `h̃ > 0` and `κ̃_D ≠ 0`. -/
theorem not_integrableOn_boundStateIntegrandF_div_Ioi_zero {h kd : ℝ} (hh : 0 < h)
    (hkd : kd ≠ 0) :
    ¬ IntegrableOn (fun x ↦ boundStateIntegrandF h kd x / x) (Ioi (0 : ℝ)) := by
  intro hint
  have hlim := tendsto_boundStateIntegrandF_nhdsGT_zero hh hkd
  set c : ℝ := boundStateZeroLimit h kd / 2
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [boundStateZeroLimit_apply]
    have hsq : 0 < kd ^ 2 := sq_pos_of_ne_zero hkd
    positivity
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ boundStateIntegrandF h kd x :=
    ((tendsto_order.mp hlim).1 c (by
      dsimp [c]; linarith [show 0 < boundStateZeroLimit h kd by
        rw [boundStateZeroLimit_apply]; have := sq_pos_of_ne_zero hkd; positivity])).mono
      fun _ hx ↦ hx.le
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set r : ℝ := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hint_sub : IntegrableOn (fun x ↦ boundStateIntegrandF h kd x / x) (Ioo 0 r) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 r) := by
    have hmaj : IntegrableOn (fun x ↦ c⁻¹ * (boundStateIntegrandF h kd x / x)) (Ioo 0 r) :=
      hint_sub.const_mul c⁻¹
    refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx0, hxr⟩
    have hxd : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact hxr.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    have hfx : c ≤ boundStateIntegrandF h kd x := hball hxd hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg_one]
    calc x⁻¹ = c⁻¹ * (c / x) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (boundStateIntegrandF h kd x / x) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfx hx0.le)
            (inv_nonneg.mpr hc_pos.le)
  exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff hr_pos).mp hinv_int) (by norm_num)

end Papers.arxiv_1210_1265

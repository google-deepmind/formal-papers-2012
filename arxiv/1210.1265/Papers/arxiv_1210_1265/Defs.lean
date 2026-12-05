module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorsten Prustel, Martin
   Meier-Schellersheim, "Note on an integral expression for the average lifetime of the bound
   state in 2D", arXiv:1210.1265 (v1), https://arxiv.org/abs/1210.1265. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Definitions and Near-Origin Limits for the 2D Bound-State Lifetime Integral

This module formalizes all Section 1 definitions and Section 2 Stieltjes integral carriers of
Thorsten Prüstel and Martin Meier-Schellersheim, *"Note on an integral expression for the average
lifetime of the bound state in 2D"*, `arXiv:1210.1265v1`, on canonical `Mathlib` and `PaperLib`
special-function carriers (`Real.besselJ`, `Real.besselY`, `Real.besselK`, and
`Real.eulerMascheroniConstant`), together with Lommel–Wronskian nonvanishing, smoothness, and the
right-hand limit `f(x) → h̃^2 / κ̃_D^2` as `x → 0⁺`.

## Main declarations

* `Papers.arxiv_1210_1265.tildeH`, `tildeKappaD`: dimensionless association and dissociation
  constants `h̃ = κ_a / (2 π D)` and `κ̃_D = κ_d a^2 / D` (Eqs. `(1.7)`–`(1.8)`).
* `Papers.arxiv_1210_1265.offRateInv`: inverse off-rate / average bound-state lifetime expression
  `1 / κ_d + ((ln 2 - γ) / (2 π D)) * (κ_a / κ_d)` (Eq. `(1.1)`).
* `Papers.arxiv_1210_1265.tildeAlpha`, `tildeBeta`, `radialKernelP`, `boundStateIntegrandF`,
  `boundStateZeroLimit`, `regularizedOffRateIntegral`: Bessel boundary combinations `α̃(x)`,
  `β̃(x)`, radial function `P(x, 1)`, bound-state spectral integrand `f(x) = P(x, 1)^2 / x^2`, its
  origin limit `f(0) = h̃^2 / κ̃_D^2`, and the regularized off-rate integral Eq. `(1.2)`.
* `Papers.arxiv_1210_1265.masterStieltjesLHS`, `masterStieltjesRHS`, `masterStieltjesSubstRHS`:
  left-hand side, `ξ`-variable right-hand side, and `φ`-substituted right-hand side of the master
  Stieltjes identity Eqs. `(2.5)`–`(2.6)`.
* `Papers.arxiv_1210_1265.tildeAlpha_sq_add_tildeBeta_sq_pos`: strict positivity
  `α̃(x)^2 + β̃(x)^2 > 0` for `h̃ > 0` and `x > 0` via Lommel's Wronskian.
* `Papers.arxiv_1210_1265.tendsto_boundStateIntegrandF_nhdsGT_zero`: right-hand limit
  `f(x) → h̃^2 / κ̃_D^2` as `x → 0⁺`.

## Source correspondence

* `Integral_Pruestel.tex` (`arXiv:1210.1265v1`):
  * Eq. `(1.1)` (`\label{koff}`, L120–122): `offRateInv`.
  * Eq. `(1.2)` (`\label{integralOffRate}`, L125–127): `regularizedOffRateIntegral`.
  * Eqs. `(1.3)`–`(1.6)` (`\label{defF}`, L129–137): `tildeAlpha`, `tildeBeta`,
    `radialKernelP`, `boundStateIntegrandF`, `boundStateZeroLimit`,
    `tildeAlpha_sq_add_tildeBeta_sq_pos`, `tendsto_boundStateIntegrandF_nhdsGT_zero`.
  * Eqs. `(1.7)`–`(1.8)` (L139–142): `tildeH`, `tildeKappaD`.
  * Eqs. `(2.5)`–`(2.6)` (`\label{master}`, L167–173): `masterStieltjesLHS`, `masterStieltjesRHS`,
    `masterStieltjesSubstRHS`.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_1265

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

/-! ### Section 1: Physical and dimensionless parameters and radial Bessel kernels -/

/-- Dimensionless association parameter `h̃ = κ_a / (2 π D)` (`Integral_Pruestel.tex`,
Eq. `(1.7)`). -/
def tildeH (kappaA D : ℝ) : ℝ :=
  kappaA / (2 * π * D)

@[simp]
theorem tildeH_apply (kappaA D : ℝ) : tildeH kappaA D = kappaA / (2 * π * D) := by rfl

theorem tildeH_def (kappaA D : ℝ) : tildeH kappaA D = kappaA / (2 * π * D) := by rfl

/-- Dimensionless dissociation parameter `κ̃_D = κ_d a^2 / D` for encounter radius `a`
(`Integral_Pruestel.tex`, Eq. `(1.8)`). -/
def tildeKappaD (kappaD D a : ℝ) : ℝ :=
  kappaD * a ^ 2 / D

@[simp]
theorem tildeKappaD_apply (kappaD D a : ℝ) : tildeKappaD kappaD D a = kappaD * a ^ 2 / D := by rfl

theorem tildeKappaD_def (kappaD D a : ℝ) : tildeKappaD kappaD D a = kappaD * a ^ 2 / D := by rfl

/-- Average lifetime of the 2D bound state / inverse off-rate `k_{\mathrm{off}}^{-1}` from
Eq. `(1.1)`: `1 / κ_d + ((ln 2 - γ) / (2 π D)) * (κ_a / κ_d)`. -/
def offRateInv (kappaA kappaD D : ℝ) : ℝ :=
  1 / kappaD + (Real.log 2 - Real.eulerMascheroniConstant) / (2 * π * D) * (kappaA / kappaD)

@[simp]
theorem offRateInv_apply (kappaA kappaD D : ℝ) :
    offRateInv kappaA kappaD D =
      1 / kappaD +
        (Real.log 2 - Real.eulerMascheroniConstant) / (2 * π * D) * (kappaA / kappaD) := by
  rfl

theorem offRateInv_def (kappaA kappaD D : ℝ) :
    offRateInv kappaA kappaD D =
      1 / kappaD +
        (Real.log 2 - Real.eulerMascheroniConstant) / (2 * π * D) * (kappaA / kappaD) := by
  rfl

/-- Strict positivity of `tildeH` for `κ_a > 0` and `D > 0`. -/
theorem tildeH_pos {kappaA D : ℝ} (hA : 0 < kappaA) (hD : 0 < D) : 0 < tildeH kappaA D := by
  rw [tildeH_apply]
  positivity

/-- Strict positivity of `tildeKappaD` for `κ_d > 0`, `D > 0`, and `a > 0`. -/
theorem tildeKappaD_pos {kappaD D a : ℝ} (hd : 0 < kappaD) (hD : 0 < D) (ha : 0 < a) :
    0 < tildeKappaD kappaD D a := by
  rw [tildeKappaD_apply]
  positivity

/-- First-kind radial backreaction Bessel combination
`α̃(x) = (x^2 - κ̃_D) J_1(x) + h̃ x J_0(x)` (`Integral_Pruestel.tex`, Eq. `(1.5)`). -/
def tildeAlpha (h kd x : ℝ) : ℝ :=
  (x ^ 2 - kd) * Real.besselJ 1 x + h * x * Real.besselJ 0 x

@[simp]
theorem tildeAlpha_apply (h kd x : ℝ) :
    tildeAlpha h kd x = (x ^ 2 - kd) * Real.besselJ 1 x + h * x * Real.besselJ 0 x := by rfl

theorem tildeAlpha_def (h kd x : ℝ) :
    tildeAlpha h kd x = (x ^ 2 - kd) * Real.besselJ 1 x + h * x * Real.besselJ 0 x := by rfl

/-- Second-kind radial backreaction Bessel combination
`β̃(x) = (x^2 - κ̃_D) Y_1(x) + h̃ x Y_0(x)` (`Integral_Pruestel.tex`, Eq. `(1.6)`). -/
def tildeBeta (h kd x : ℝ) : ℝ :=
  (x ^ 2 - kd) * Real.besselY 1 x + h * x * Real.besselY 0 x

@[simp]
theorem tildeBeta_apply (h kd x : ℝ) :
    tildeBeta h kd x = (x ^ 2 - kd) * Real.besselY 1 x + h * x * Real.besselY 0 x := by rfl

theorem tildeBeta_def (h kd x : ℝ) :
    tildeBeta h kd x = (x ^ 2 - kd) * Real.besselY 1 x + h * x * Real.besselY 0 x := by rfl

/-- Radial eigenmode normalization factor `P(x, 1) = ((2 / π) h̃) / √(α̃(x)^2 + β̃(x)^2)`
(`Integral_Pruestel.tex`, Eq. `(1.4)`). -/
def radialKernelP (h kd x : ℝ) : ℝ :=
  (2 / π * h) / Real.sqrt (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2)

@[simp]
theorem radialKernelP_apply (h kd x : ℝ) :
    radialKernelP h kd x =
      (2 / π * h) / Real.sqrt (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) := by rfl

theorem radialKernelP_def (h kd x : ℝ) :
    radialKernelP h kd x =
      (2 / π * h) / Real.sqrt (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2) := by rfl

/-- Bound-state spectral integrand `f(x) = P(x, 1)^2 / x^2` for `x > 0`
(`Integral_Pruestel.tex`, Eq. `(1.3)`). -/
def boundStateIntegrandF (h kd x : ℝ) : ℝ :=
  radialKernelP h kd x ^ 2 / x ^ 2

@[simp]
theorem boundStateIntegrandF_apply (h kd x : ℝ) :
    boundStateIntegrandF h kd x = radialKernelP h kd x ^ 2 / x ^ 2 := by rfl

theorem boundStateIntegrandF_def (h kd x : ℝ) :
    boundStateIntegrandF h kd x = radialKernelP h kd x ^ 2 / x ^ 2 := by rfl

/-- Right-continuous origin value `f(0) = h̃^2 / κ̃_D^2` entering the regularized off-rate integral
Eq. `(1.2)`. -/
def boundStateZeroLimit (h kd : ℝ) : ℝ :=
  h ^ 2 / kd ^ 2

@[simp]
theorem boundStateZeroLimit_apply (h kd : ℝ) : boundStateZeroLimit h kd = h ^ 2 / kd ^ 2 := by rfl

theorem boundStateZeroLimit_def (h kd : ℝ) : boundStateZeroLimit h kd = h ^ 2 / kd ^ 2 := by rfl

/-- Regularized 2D off-rate integral `∫_1^∞ (f(x) / x) dx + ∫_0^1 ((f(x) - f(0)) / x) dx`
(`Integral_Pruestel.tex`, Eq. `(1.2)`). -/
def regularizedOffRateIntegral (h kd : ℝ) : ℝ :=
  (∫ x in Ioi (1 : ℝ), boundStateIntegrandF h kd x / x) +
    ∫ x in Ioo (0 : ℝ) 1, (boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x

theorem regularizedOffRateIntegral_def (h kd : ℝ) :
    regularizedOffRateIntegral h kd =
      (∫ x in Ioi (1 : ℝ), boundStateIntegrandF h kd x / x) +
        ∫ x in Ioo (0 : ℝ) 1, (boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x := by
  rfl

/-- Left-hand side of the master Stieltjes representation Eq. `(2.5)`:
`(h̃ / κ̃_D) / x - h̃ K_1(√x) / (x [(x + κ̃_D) K_1(√x) + h̃ √x K_0(√x)])`. -/
def masterStieltjesLHS (h kd x : ℝ) : ℝ :=
  h / kd * (1 / x) -
    h * Real.besselK 1 (Real.sqrt x) /
      (x * ((x + kd) * Real.besselK 1 (Real.sqrt x) +
        h * Real.sqrt x * Real.besselK 0 (Real.sqrt x)))

@[simp]
theorem masterStieltjesLHS_apply (h kd x : ℝ) :
    masterStieltjesLHS h kd x =
      h / kd * (1 / x) -
        h * Real.besselK 1 (Real.sqrt x) /
          (x * ((x + kd) * Real.besselK 1 (Real.sqrt x) +
            h * Real.sqrt x * Real.besselK 0 (Real.sqrt x))) := by
  rfl

theorem masterStieltjesLHS_def (h kd x : ℝ) :
    masterStieltjesLHS h kd x =
      h / kd * (1 / x) -
        h * Real.besselK 1 (Real.sqrt x) /
          (x * ((x + kd) * Real.besselK 1 (Real.sqrt x) +
            h * Real.sqrt x * Real.besselK 0 (Real.sqrt x))) := by
  rfl

/-- Right-hand side of the master Stieltjes representation Eq. `(2.5)`:
`(2 / π^2) h̃^2 ∫_0^∞ (1 / (ξ (ξ + x) (α̃(√ξ)^2 + β̃(√ξ)^2))) dξ`. -/
def masterStieltjesRHS (h kd x : ℝ) : ℝ :=
  2 / π ^ 2 * h ^ 2 *
    ∫ xi in Ioi (0 : ℝ),
      (1 / (xi * (xi + x))) * (1 / (tildeAlpha h kd (Real.sqrt xi) ^ 2 +
        tildeBeta h kd (Real.sqrt xi) ^ 2))

theorem masterStieltjesRHS_def (h kd x : ℝ) :
    masterStieltjesRHS h kd x =
      2 / π ^ 2 * h ^ 2 *
        ∫ xi in Ioi (0 : ℝ),
          (1 / (xi * (xi + x))) * (1 / (tildeAlpha h kd (Real.sqrt xi) ^ 2 +
            tildeBeta h kd (Real.sqrt xi) ^ 2)) := by
  rfl

/-- Substituted `φ`-variable Stieltjes integral from Eq. `(2.6)`:
`(4 / π^2) h̃^2 ∫_0^∞ (1 / (φ (φ^2 + x) (α̃(φ)^2 + β̃(φ)^2))) dφ`. -/
def masterStieltjesSubstRHS (h kd x : ℝ) : ℝ :=
  4 / π ^ 2 * h ^ 2 *
    ∫ phi in Ioi (0 : ℝ),
      (1 / (phi * (phi ^ 2 + x))) * (1 / (tildeAlpha h kd phi ^ 2 + tildeBeta h kd phi ^ 2))

theorem masterStieltjesSubstRHS_def (h kd x : ℝ) :
    masterStieltjesSubstRHS h kd x =
      4 / π ^ 2 * h ^ 2 *
        ∫ phi in Ioi (0 : ℝ),
          (1 / (phi * (phi ^ 2 + x))) *
            (1 / (tildeAlpha h kd phi ^ 2 + tildeBeta h kd phi ^ 2)) := by
  rfl

/-! ### Lommel Wronskian nonvanishing and algebraic rewrites -/

/-- Lommel Wronskian nonvanishing of `α̃(x)^2 + β̃(x)^2`: for `h̃ > 0`, every `κ̃_D : ℝ`, and every
`x > 0`, `tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 > 0`. -/
theorem tildeAlpha_sq_add_tildeBeta_sq_pos {h : ℝ} (hh : 0 < h) (kd : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 := by
  by_contra hle
  push Not at hle
  have hsq0 : tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 = 0 :=
    le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ha_nn : 0 ≤ tildeAlpha h kd x ^ 2 := sq_nonneg (tildeAlpha h kd x)
  have hb_nn : 0 ≤ tildeBeta h kd x ^ 2 := sq_nonneg (tildeBeta h kd x)
  have ha0 : tildeAlpha h kd x = 0 := sq_eq_zero_iff.mp (by linarith)
  have hb0 : tildeBeta h kd x = 0 := sq_eq_zero_iff.mp (by linarith)
  rw [tildeAlpha_apply] at ha0
  rw [tildeBeta_apply] at hb0
  have hwron : Real.besselJ 0 x * Real.besselY 1 x - Real.besselJ 1 x * Real.besselY 0 x =
      -2 / (π * x) := by
    simpa using Real.besselJ_mul_besselY_sub 0 hx
  have hpi_pos : 0 < 2 / (π * x) := div_pos zero_lt_two (mul_pos Real.pi_pos hx)
  by_cases hxk : x ^ 2 - kd = 0
  · rw [hxk, zero_mul, zero_add] at ha0 hb0
    have hne : h * x ≠ 0 := mul_ne_zero hh.ne' hx.ne'
    have hJ0 : Real.besselJ 0 x = 0 := (mul_eq_zero.mp ha0).resolve_left hne
    have hY0 : Real.besselY 0 x = 0 := (mul_eq_zero.mp hb0).resolve_left hne
    rw [hJ0, hY0, zero_mul, mul_zero, sub_zero] at hwron
    have hwron_neg : -2 / (π * x) = -(2 / (π * x)) := neg_div _ _
    rw [hwron_neg] at hwron
    linarith
  · have hcomb : (x ^ 2 - kd) * (Real.besselJ 1 x * Real.besselY 0 x -
        Real.besselJ 0 x * Real.besselY 1 x) = 0 := by
      linear_combination Real.besselY 0 x * ha0 - Real.besselJ 0 x * hb0
    have hwron' : Real.besselJ 1 x * Real.besselY 0 x - Real.besselJ 0 x * Real.besselY 1 x =
        2 / (π * x) := by
      calc Real.besselJ 1 x * Real.besselY 0 x - Real.besselJ 0 x * Real.besselY 1 x
          = -(Real.besselJ 0 x * Real.besselY 1 x - Real.besselJ 1 x * Real.besselY 0 x) := by ring
        _ = -(-2 / (π * x)) := by rw [hwron]
        _ = 2 / (π * x) := by ring
    rw [hwron'] at hcomb
    exact hxk ((mul_eq_zero.mp hcomb).resolve_right hpi_pos.ne')

theorem tildeAlpha_sq_add_tildeBeta_sq_ne_zero {h : ℝ} (hh : 0 < h) (kd : ℝ) {x : ℝ}
    (hx : 0 < x) : tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 ≠ 0 :=
  (tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hx).ne'

/-- Explicit rational formula `f(x) = (4 h̃^2 / π^2) / (x^2 (α̃(x)^2 + β̃(x)^2))` for `h̃ > 0` and
`x > 0`. -/
theorem boundStateIntegrandF_eq_div {h : ℝ} (hh : 0 < h) (kd : ℝ) {x : ℝ} (hx : 0 < x) :
    boundStateIntegrandF h kd x =
      (4 / π ^ 2 * h ^ 2) / (x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2)) := by
  have hden : 0 ≤ tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2 :=
    (tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hx).le
  rw [boundStateIntegrandF_apply, radialKernelP_apply, div_pow, Real.sq_sqrt hden, div_div,
    mul_comm _ (x ^ 2)]
  congr 1
  ring

/-- Strict positivity `f(x) > 0` for `h̃ > 0`, any `κ̃_D : ℝ`, and `x > 0`. -/
theorem boundStateIntegrandF_pos {h : ℝ} (hh : 0 < h) (kd : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < boundStateIntegrandF h kd x := by
  rw [boundStateIntegrandF_eq_div hh kd hx]
  have hden := tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hx
  positivity

/-- Smoothness (`ContDiffOn ℝ ∞`) of `tildeAlpha h kd` on `(0, ∞)`. -/
theorem contDiffOn_tildeAlpha (h kd : ℝ) : ContDiffOn ℝ ∞ (tildeAlpha h kd) (Ioi 0) := by
  have hJ1 : ContDiffOn ℝ ∞ (Real.besselJ 1) (Ioi 0) := by
    simpa using (Real.contDiff_besselJ_int 1).contDiffOn (s := Ioi 0)
  have hJ0 : ContDiffOn ℝ ∞ (Real.besselJ 0) (Ioi 0) := by
    simpa using (Real.contDiff_besselJ_int 0).contDiffOn (s := Ioi 0)
  exact (((contDiffOn_id.pow 2).sub contDiffOn_const).mul hJ1).add
    ((contDiffOn_const.mul contDiffOn_id).mul hJ0)

/-- Smoothness (`ContDiffOn ℝ ∞`) of `tildeBeta h kd` on `(0, ∞)`. -/
theorem contDiffOn_tildeBeta (h kd : ℝ) : ContDiffOn ℝ ∞ (tildeBeta h kd) (Ioi 0) := by
  exact (((contDiffOn_id.pow 2).sub contDiffOn_const).mul (Real.contDiffOn_besselY_Ioi 1)).add
    ((contDiffOn_const.mul contDiffOn_id).mul (Real.contDiffOn_besselY_Ioi 0))

/-- Continuity of `boundStateIntegrandF h kd` on `(0, ∞)` when `h > 0`. -/
theorem continuousOn_boundStateIntegrandF {h : ℝ} (hh : 0 < h) (kd : ℝ) :
    ContinuousOn (boundStateIntegrandF h kd) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun x ↦
      (4 / π ^ 2 * h ^ 2) / (x ^ 2 * (tildeAlpha h kd x ^ 2 + tildeBeta h kd x ^ 2))) ?_
    (fun x hx ↦ boundStateIntegrandF_eq_div hh kd hx)
  refine continuousOn_const.div
    ((continuousOn_id.pow 2).mul
      (((contDiffOn_tildeAlpha h kd).continuousOn.pow 2).add
        ((contDiffOn_tildeBeta h kd).continuousOn.pow 2))) ?_
  intro x hx
  exact mul_ne_zero (pow_ne_zero 2 (mem_Ioi.mp hx).ne')
    (tildeAlpha_sq_add_tildeBeta_sq_ne_zero hh kd hx)

/-! ### Small-argument behavior, origin limit `f(0) = h̃^2 / κ̃_D^2`, and `(0, 1)` integrability -/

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

/-- Near-origin limit `x * α̃(x) → 0` as `x → 0⁺`. -/
theorem tendsto_mul_tildeAlpha_nhdsGT_zero (h kd : ℝ) :
    Tendsto (fun x : ℝ ↦ x * tildeAlpha h kd x) (𝓝[>] 0) (𝓝 0) := by
  have hJ1 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
  have hJ0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
  have hc : Continuous (fun x : ℝ ↦ x * ((x ^ 2 - kd) * Real.besselJ 1 x +
      h * x * Real.besselJ 0 x)) := by fun_prop
  have ht : Tendsto (fun x : ℝ ↦ x * ((x ^ 2 - kd) * Real.besselJ 1 x +
      h * x * Real.besselJ 0 x)) (𝓝[>] 0) (𝓝 (0 * ((0 ^ 2 - kd) * Real.besselJ 1 0 +
        h * 0 * Real.besselJ 0 0))) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [tildeAlpha_apply] using ht

/-- Near-origin limit `x * β̃(x) → 2 κ̃_D / π` as `x → 0⁺`. -/
theorem tendsto_mul_tildeBeta_nhdsGT_zero (h kd : ℝ) :
    Tendsto (fun x : ℝ ↦ x * tildeBeta h kd x) (𝓝[>] 0) (𝓝 (2 * kd / π)) := by
  have hY1 : Tendsto (fun x : ℝ ↦ x * Real.besselYInt 1 x) (𝓝[>] 0) (𝓝 (-2 / π)) := by
    simpa using Real.tendsto_pow_mul_besselYInt_natCast (m := 1) le_rfl
  have hsq0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hY0_rem : Tendsto (fun x : ℝ ↦ x ^ 2 *
      (Real.besselYInt 0 x - 2 / π * (Real.log (x / 2) + Real.eulerMascheroniConstant)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hsq0.mul Real.tendsto_besselYInt_zero_sub_log
  have hlog : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log (x / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hx ↦ half_pos hx⟩
    have hm := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 2) zero_lt_two).comp hhalf).const_mul
      (4 : ℝ)
    simp only [mul_zero] at hm
    refine hm.congr' (eventually_nhdsWithin_of_forall fun x _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.rpow_two]
    ring
  have hY0 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.besselYInt 0 x) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ x ^ 2 * (2 / π * Real.eulerMascheroniConstant))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hsq0.mul_const (2 / π * Real.eulerMascheroniConstant)
    have hsum := (hY0_rem.add (hlog.const_mul (2 / π))).add hlin
    simp only [add_zero, mul_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun x ↦ by ring)
  have hx2 : Tendsto (fun x : ℝ ↦ x ^ 2 - kd) (𝓝[>] 0) (𝓝 (-kd)) := by
    simpa using (hsq0.sub (tendsto_const_nhds (x := kd)))
  have hprod := (hx2.mul hY1).add (hY0.const_mul h)
  have htarget : (-kd) * (-2 / π) + h * 0 = 2 * kd / π := by ring
  rw [htarget] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [tildeBeta_apply, besselY_one_eq_besselYInt hx, besselY_zero_eq_besselYInt hx]
  ring

/-- Right-hand limit `lim_{x → 0⁺} f(x) = h̃^2 / κ̃_D^2 = f(0)` for `h̃ > 0` and `κ̃_D ≠ 0`. -/
theorem tendsto_boundStateIntegrandF_nhdsGT_zero {h kd : ℝ} (hh : 0 < h) (hkd : kd ≠ 0) :
    Tendsto (boundStateIntegrandF h kd) (𝓝[>] 0) (𝓝 (boundStateZeroLimit h kd)) := by
  have ha := (tendsto_mul_tildeAlpha_nhdsGT_zero h kd).pow 2
  have hb := (tendsto_mul_tildeBeta_nhdsGT_zero h kd).pow 2
  have hden := ha.add hb
  have hden_val : (0 : ℝ) ^ 2 + (2 * kd / π) ^ 2 = 4 * kd ^ 2 / π ^ 2 := by ring
  rw [hden_val] at hden
  have hden_ne : 4 * kd ^ 2 / π ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hkd)) (pow_ne_zero 2 Real.pi_ne_zero)
  have hquot := (tendsto_const_nhds (x := 4 / π ^ 2 * h ^ 2)).div hden hden_ne
  have hval : (4 / π ^ 2 * h ^ 2) / (4 * kd ^ 2 / π ^ 2) = boundStateZeroLimit h kd := by
    rw [boundStateZeroLimit_apply]
    field_simp [Real.pi_ne_zero, hkd]
  rw [hval] at hquot
  refine hquot.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [boundStateIntegrandF_eq_div hh kd hx]
  congr 1
  ring

end Papers.arxiv_1210_1265

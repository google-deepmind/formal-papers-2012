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

public import PaperLib.Analysis.PDE.GrushinOperator.Basic
public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for the Harmonic Oscillator Intertwining Operator

This module collects the shared operators, function spaces, integral kernels, and Cauchy-problem
predicates for the formalization of Mohameden and Moustapha (`arXiv:1209.5572v1`).

## Main declarations

* `Papers.arxiv_1209_5572.fourierPaper`, `Papers.arxiv_1209_5572.fourierInvPaper`: the
  unitary Fourier transform and its inverse `(1.5)`–`(1.6)` with `(2π)^{-1/2}` normalization,
  bridged to Mathlib's `Real.fourierIntegral`.
* `Papers.arxiv_1209_5572.erfcPaper`: the unnormalized complementary error function `(1.9)`,
  `∫ t in Set.Ioi z, Real.exp (-t ^ 2)`, bridged to `TauCeti.Real.erfc`.
* `Papers.arxiv_1209_5572.harmonicOscOp`, `Papers.arxiv_1209_5572.harmonicOscOpReal`,
  `Papers.arxiv_1209_5572.diracOp`, `Papers.arxiv_1209_5572.diracOpReal`,
  `Papers.arxiv_1209_5572.grushinOp`: the harmonic oscillator `Lᵃ = ∂ₓ² - a²x²`, the
  first-order derivative ("Dirac") operator `D = ∂_X`, and the Grushin operator
  `M = ∂ₓ² + x² ∂_y²`.
* `Papers.arxiv_1209_5572.IsSchwartzSa`: the function space `𝒮_a(ℝ)` of functions `φ` with
  `ℱ[e^{-ax²/2} φ] ∈ C₀^∞(ℝ)`.
* `Papers.arxiv_1209_5572.IsIntertwiningOperator`: Definition 2.1 (`T L = D T`).
* `Papers.arxiv_1209_5572.intertwiningT`, `Papers.arxiv_1209_5572.intertwiningTInv`: the
  intertwining operator `(2.9)` on the positive and negative frequency branches `ξ = ±e^{-2aX}`
  and its inverse.
* `Papers.arxiv_1209_5572.IsHeatDiracSol`, `Papers.arxiv_1209_5572.IsWaveDiracSol`,
  `Papers.arxiv_1209_5572.IsHeatOscSol`, `Papers.arxiv_1209_5572.IsHeatGrushinSol`:
  Cauchy-problem solution predicates for `(HD)`, `(WD)`, `(HLᵃ)`, and the Grushin heat equation.
* `Papers.arxiv_1209_5572.diracWaveKernel`, `Papers.arxiv_1209_5572.diracWaveKernelErfc`,
  `Papers.arxiv_1209_5572.diracWaveIntegral`, `Papers.arxiv_1209_5572.mehlerHeatKernel`,
  `Papers.arxiv_1209_5572.literalHeatKernel44`, `Papers.arxiv_1209_5572.grushinHeatKernel`,
  `Papers.arxiv_1209_5572.grushinHeatKernelReal`: kernels from `(1.3)`, `(3.2)`, `(3.2)'`,
  `(3.5)`, `(4.4)`, and Corollary 4.5.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - `(1.1)`, `(1.2)`: `harmonicOscOp`, `harmonicOscOpReal`, `diracOp`, `diracOpReal`.
  - `(HD)`, `(WD)`, `(HL^a)`: `IsHeatDiracSol`, `IsWaveDiracSol`, `IsHeatOscSol`.
  - `S_a(ℝ)` (`main.tex:83`): `IsSchwartzSa`.
  - `(1.3)`: `mehlerHeatKernel`.
  - `(1.5)`, `(1.6)`, `(1.9)`: `fourierPaper`, `fourierInvPaper`, `erfcPaper`.
  - Definition 2.1 (`main.tex:107-108`): `IsIntertwiningOperator`.
  - `(2.9)`: `intertwiningT`, `intertwiningTInv`.
  - `(3.2)`, `(3.2)'`, `(3.5)`: `diracWaveKernel`, `diracWaveKernelErfc`, `diracWaveIntegral`.
  - `(4.4)`: `literalHeatKernel44`.
  - Corollary 4.5 (`main.tex:235-239`): `grushinOp`, `grushinHeatKernel`, `IsHeatGrushinSol`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Fourier Transform and Complementary Error Function -/

/-- The unitary Fourier transform on `ℝ` with `(2π)^{-1/2}` normalization:
`(ℱ f)(ξ) = (2π)^{-1/2} ∫ x, exp (-i x ξ) f(x) dx`. -/
def fourierPaper (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * f x

/-- Defining equation for `fourierPaper`. -/
theorem fourierPaper_def (f : ℝ → ℂ) :
    fourierPaper f = fun ξ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * f x := by
  rfl

/-- Evaluation lemma for `fourierPaper`. -/
@[simp]
theorem fourierPaper_apply (f : ℝ → ℂ) (ξ : ℝ) :
    fourierPaper f ξ = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ) * (ξ : ℂ))) * f x := by
  rfl

/-- The unitary inverse Fourier transform on `ℝ` with `(2π)^{-1/2}` normalization:
`(ℱ⁻¹ f)(x) = (2π)^{-1/2} ∫ ξ, exp (i ξ x) f(ξ) dξ`. -/
def fourierInvPaper (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f ξ

/-- Defining equation for `fourierInvPaper`. -/
theorem fourierInvPaper_def (f : ℝ → ℂ) :
    fourierInvPaper f = fun x : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f ξ := by
  rfl

/-- Evaluation lemma for `fourierInvPaper`. -/
@[simp]
theorem fourierInvPaper_apply (f : ℝ → ℂ) (x : ℝ) :
    fourierInvPaper f x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f ξ := by
  rfl

/-- Bridge from `fourierPaper` to Mathlib's `Real.fourierIntegral`:
`fourierPaper f ξ = (√(2π))⁻¹ * (𝓕 f) (ξ / (2π))`. -/
theorem fourierPaper_eq_mathlib_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    fourierPaper f ξ = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 f) (ξ / (2 * Real.pi)) := by
  rw [fourierPaper_apply, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  push_cast
  field_simp [hpi]

/-- `fourierInvPaper` is the reflected `fourierPaper`: `fourierInvPaper f x = fourierPaper f (-x)`.
-/
theorem fourierInvPaper_eq_fourierPaper_neg (f : ℝ → ℂ) (x : ℝ) :
    fourierInvPaper f x = fourierPaper f (-x) := by
  simp only [fourierInvPaper_apply, fourierPaper_apply, Complex.ofReal_neg, mul_neg, neg_neg]

/-- Bridge from `fourierInvPaper` to Mathlib's `Real.fourierIntegralInv`:
`fourierInvPaper f x = (√(2π))⁻¹ * (𝓕⁻ f) (x / (2π))`. -/
theorem fourierInvPaper_eq_mathlib_fourierInv (f : ℝ → ℂ) (x : ℝ) :
    fourierInvPaper f x =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕⁻ f) (x / (2 * Real.pi)) := by
  rw [fourierInvPaper_eq_fourierPaper_neg, fourierPaper_eq_mathlib_fourier,
    Real.fourierInv_eq_fourier_neg, neg_div]

/-- The unnormalized complementary error function `Erfc(z) = ∫_z^∞ exp (-t²) dt`. -/
def erfcPaper (z : ℝ) : ℝ :=
  ∫ t in Set.Ioi z, Real.exp (-t ^ 2)

/-- Defining equation for `erfcPaper`. -/
theorem erfcPaper_def : erfcPaper = fun z : ℝ ↦ ∫ t in Set.Ioi z, Real.exp (-t ^ 2) := by
  rfl

/-- Evaluation lemma for `erfcPaper`. -/
@[simp]
theorem erfcPaper_apply (z : ℝ) : erfcPaper z = ∫ t in Set.Ioi z, Real.exp (-t ^ 2) := by
  rfl

/-- Bridge between `erfcPaper` and `TauCeti.Real.erfc`:
`erfcPaper z = (√π / 2) * TauCeti.Real.erfc z`. -/
theorem erfcPaper_eq_tauCeti_erfc (z : ℝ) :
    erfcPaper z = (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc z := by
  rw [erfcPaper_apply]
  exact TauCeti.Real.integral_Ioi_exp_neg_sq z

/-- Value of `erfcPaper` at `0`: `erfcPaper 0 = √π / 2`. -/
theorem erfcPaper_zero : erfcPaper 0 = Real.sqrt Real.pi / 2 := by
  rw [erfcPaper_eq_tauCeti_erfc, TauCeti.Real.erfc_zero, mul_one]

/-- Derivative of `erfcPaper`: `HasDerivAt erfcPaper (-exp (-z ^ 2)) z`. -/
theorem hasDerivAt_erfcPaper (z : ℝ) : HasDerivAt erfcPaper (-Real.exp (-z ^ 2)) z := by
  have heq : erfcPaper = fun w ↦ (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc w :=
    funext erfcPaper_eq_tauCeti_erfc
  rw [heq]
  have hd := (TauCeti.Real.hasDerivAt_erfc z).const_mul (Real.sqrt Real.pi / 2)
  refine hd.congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Positivity of `erfcPaper`. -/
theorem erfcPaper_pos (z : ℝ) : 0 < erfcPaper z := by
  rw [erfcPaper_eq_tauCeti_erfc]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos) (TauCeti.Real.erfc_pos z)

/-- Upper bound `erfcPaper z ≤ √π / 2` for `0 ≤ z`. -/
theorem erfcPaper_le_of_nonneg {z : ℝ} (hz : 0 ≤ z) : erfcPaper z ≤ Real.sqrt Real.pi / 2 := by
  rw [erfcPaper_eq_tauCeti_erfc]
  have h1 : TauCeti.Real.erfc z ≤ 1 := by
    rw [TauCeti.Real.erfc_def]
    linarith [TauCeti.Real.erf_nonneg hz]
  nlinarith [Real.sqrt_pos.mpr Real.pi_pos]

/-! ### 2. Differential Operators and the Space `𝒮_a(ℝ)` -/

/-- The one-dimensional harmonic oscillator operator `Lᵃ φ(x) = φ''(x) - a² x² φ(x)` on
complex-valued functions. -/
def harmonicOscOp (a : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv (deriv φ) x - ((a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x

/-- Defining equation for `harmonicOscOp`. -/
theorem harmonicOscOp_def (a : ℝ) (φ : ℝ → ℂ) :
    harmonicOscOp a φ = fun x : ℝ ↦ deriv (deriv φ) x - ((a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x := by
  rfl

/-- Evaluation lemma for `harmonicOscOp`. -/
@[simp]
theorem harmonicOscOp_apply (a : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    harmonicOscOp a φ x = deriv (deriv φ) x - ((a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x := by
  rfl

/-- The one-dimensional harmonic oscillator operator `Lᵃ u(x) = u''(x) - a² x² u(x)` on
real-valued functions. -/
def harmonicOscOpReal (a : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x - a ^ 2 * x ^ 2 * u x

/-- Defining equation for `harmonicOscOpReal`. -/
theorem harmonicOscOpReal_def (a : ℝ) (u : ℝ → ℝ) :
    harmonicOscOpReal a u = fun x : ℝ ↦ deriv (deriv u) x - a ^ 2 * x ^ 2 * u x := by
  rfl

/-- Evaluation lemma for `harmonicOscOpReal`. -/
@[simp]
theorem harmonicOscOpReal_apply (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    harmonicOscOpReal a u x = deriv (deriv u) x - a ^ 2 * x ^ 2 * u x := by
  rfl

/-- The first-order derivative ("Dirac") operator `D f(X) = f'(X)` on complex-valued functions. -/
def diracOp (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  deriv f X

/-- Defining equation for `diracOp`. -/
theorem diracOp_def (f : ℝ → ℂ) : diracOp f = fun X : ℝ ↦ deriv f X := by
  rfl

/-- Evaluation lemma for `diracOp`. -/
@[simp]
theorem diracOp_apply (f : ℝ → ℂ) (X : ℝ) : diracOp f X = deriv f X := by
  rfl

/-- The first-order derivative ("Dirac") operator `D f(X) = f'(X)` on real-valued functions. -/
def diracOpReal (f : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv f X

/-- Defining equation for `diracOpReal`. -/
theorem diracOpReal_def (f : ℝ → ℝ) : diracOpReal f = fun X : ℝ ↦ deriv f X := by
  rfl

/-- Evaluation lemma for `diracOpReal`. -/
@[simp]
theorem diracOpReal_apply (f : ℝ → ℝ) (X : ℝ) : diracOpReal f X = deriv f X := by
  rfl

/-- The two-dimensional Grushin operator `M u(x, y) = ∂ₓ² u(x, y) + x² ∂_y² u(x, y)`. -/
def grushinOp (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv fun x ↦ u (x, p.2)) p.1 + p.1 ^ 2 * deriv (deriv fun y ↦ u (p.1, y)) p.2

/-- Defining equation for `grushinOp`. -/
theorem grushinOp_def (u : ℝ × ℝ → ℝ) :
    grushinOp u = fun p : ℝ × ℝ ↦
      deriv (deriv fun x ↦ u (x, p.2)) p.1 + p.1 ^ 2 * deriv (deriv fun y ↦ u (p.1, y)) p.2 := by
  rfl

/-- Evaluation lemma for `grushinOp`. -/
@[simp]
theorem grushinOp_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    grushinOp u p =
      deriv (deriv fun x ↦ u (x, p.2)) p.1 + p.1 ^ 2 * deriv (deriv fun y ↦ u (p.1, y)) p.2 := by
  rfl

/-- The Gaussian-weighted Fourier space `𝒮_a(ℝ)` consisting of continuous functions `φ : ℝ → ℂ`
such that `x ↦ exp (-a x² / 2) * φ(x)` is integrable and its Fourier transform lies in
`C₀^∞(ℝ)`. -/
def IsSchwartzSa (a : ℝ) (φ : ℝ → ℂ) : Prop :=
  Continuous φ ∧
  Integrable (fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) ∧
  ContDiff ℝ ∞
    (fourierPaper fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) ∧
  HasCompactSupport
    (fourierPaper fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x)

/-- Characterization of `IsSchwartzSa`. -/
@[simp]
theorem isSchwartzSa_iff (a : ℝ) (φ : ℝ → ℂ) :
    IsSchwartzSa a φ ↔
      Continuous φ ∧
      Integrable (fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) ∧
      ContDiff ℝ ∞
        (fourierPaper fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) ∧
      HasCompactSupport
        (fourierPaper fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x) := by
  rfl

/-! ### 3. Intertwining Operator -/

/-- An operator `T` intertwines `L` and `D` on a domain `dom` if `T (L φ) = D (T φ)` for every
`φ ∈ dom`. -/
def IsIntertwiningOperator {α β : Type*} (T : (α → ℂ) → (β → ℂ))
    (L : (α → ℂ) → (α → ℂ)) (D : (β → ℂ) → (β → ℂ)) (dom : Set (α → ℂ)) : Prop :=
  ∀ φ ∈ dom, T (L φ) = D (T φ)

/-- Characterization of `IsIntertwiningOperator`. -/
@[simp]
theorem isIntertwiningOperator_iff {α β : Type*} (T : (α → ℂ) → (β → ℂ))
    (L : (α → ℂ) → (α → ℂ)) (D : (β → ℂ) → (β → ℂ)) (dom : Set (α → ℂ)) :
    IsIntertwiningOperator T L D dom ↔ ∀ φ ∈ dom, T (L φ) = D (T φ) := by
  rfl

/-- The intertwining operator `T` evaluated along the frequency branch `ξ = σ * exp (-2 a X)`
(for `σ ∈ {1, -1}` so that `|ξ| = exp (-2 a X)`):
`intertwiningT a σ φ X = exp (exp (-4 a X) / (4 a) - a X) * ℱ[e^{-ax²/2} φ](σ e^{-2aX})`. -/
def intertwiningT (a σ : ℝ) (φ : ℝ → ℂ) (X : ℝ) : ℂ :=
  Complex.exp ((Real.exp (-4 * a * X) / (4 * a) - a * X : ℝ) : ℂ) *
    fourierPaper (fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x)
      (σ * Real.exp (-2 * a * X))

/-- Defining equation for `intertwiningT`. -/
theorem intertwiningT_def (a σ : ℝ) (φ : ℝ → ℂ) :
    intertwiningT a σ φ = fun X : ℝ ↦
      Complex.exp ((Real.exp (-4 * a * X) / (4 * a) - a * X : ℝ) : ℂ) *
        fourierPaper (fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x)
          (σ * Real.exp (-2 * a * X)) := by
  rfl

/-- Evaluation lemma for `intertwiningT`. -/
@[simp]
theorem intertwiningT_apply (a σ : ℝ) (φ : ℝ → ℂ) (X : ℝ) :
    intertwiningT a σ φ X =
      Complex.exp ((Real.exp (-4 * a * X) / (4 * a) - a * X : ℝ) : ℂ) *
        fourierPaper (fun x : ℝ ↦ Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) * φ x)
          (σ * Real.exp (-2 * a * X)) := by
  rfl

/-- The inverse intertwining operator `T⁻¹`, reconstructing `φ(x)` from its positive-frequency
(`U_pos`, `ξ > 0`) and negative-frequency (`U_neg`, `ξ < 0`) branches via `X = -log |ξ| / (2a)`.
-/
def intertwiningTInv (a : ℝ) (U_pos U_neg : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) *
    fourierInvPaper (fun ξ : ℝ ↦
      if ξ = 0 then 0
      else Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
        (if 0 < ξ then U_pos (-Real.log |ξ| / (2 * a)) else U_neg (-Real.log |ξ| / (2 * a)))) x

/-- Defining equation for `intertwiningTInv`. -/
theorem intertwiningTInv_def (a : ℝ) (U_pos U_neg : ℝ → ℂ) :
    intertwiningTInv a U_pos U_neg = fun x : ℝ ↦
      Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) *
        fourierInvPaper (fun ξ : ℝ ↦
          if ξ = 0 then 0
          else Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
            (if 0 < ξ then U_pos (-Real.log |ξ| / (2 * a))
             else U_neg (-Real.log |ξ| / (2 * a)))) x := by
  rfl

/-- Evaluation lemma for `intertwiningTInv`. -/
@[simp]
theorem intertwiningTInv_apply (a : ℝ) (U_pos U_neg : ℝ → ℂ) (x : ℝ) :
    intertwiningTInv a U_pos U_neg x =
      Complex.exp ((a * x ^ 2 / 2 : ℝ) : ℂ) *
        fourierInvPaper (fun ξ : ℝ ↦
          if ξ = 0 then 0
          else Complex.exp (-(ξ ^ 2 / (4 * a) + Real.log |ξ| / 2 : ℝ) : ℂ) *
            (if 0 < ξ then U_pos (-Real.log |ξ| / (2 * a))
             else U_neg (-Real.log |ξ| / (2 * a)))) x := by
  rfl

/-! ### 4. Cauchy-Problem Predicates -/

/-- A function `U : ℝ → ℝ → ℝ` solves the Dirac heat Cauchy problem `(HD)`:
`∂_t U(t, X) = ∂_X U(t, X)` on `(0, ∞) × ℝ`, continuous on `[0, ∞) × ℝ`, `C^1` on `(0, ∞) × ℝ`,
with `U(0, X) = U₀(X)`. -/
def IsHeatDiracSol (U₀ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry U) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ t > 0, ∀ X : ℝ, DifferentiableAt ℝ (Function.uncurry U) (t, X)) ∧
  (∀ t > 0, ∀ X : ℝ, deriv (fun s ↦ U s X) t = diracOpReal (fun y ↦ U t y) X) ∧
  (∀ X : ℝ, U 0 X = U₀ X)

/-- Characterization of `IsHeatDiracSol`. -/
@[simp]
theorem isHeatDiracSol_iff (U₀ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsHeatDiracSol U₀ U ↔
      ContinuousOn (Function.uncurry U) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t > 0, ∀ X : ℝ, DifferentiableAt ℝ (Function.uncurry U) (t, X)) ∧
      (∀ t > 0, ∀ X : ℝ, deriv (fun s ↦ U s X) t = diracOpReal (fun y ↦ U t y) X) ∧
      (∀ X : ℝ, U 0 X = U₀ X) := by
  rfl

/-- A function `V : ℝ → ℝ → ℝ` solves the Dirac wave Cauchy problem `(WD)`:
for `t > 0`, `V` is differentiable in `t`, `∂_t V` is differentiable in `t`, `V` is
differentiable in `X`, `∂_t² V(t, X) = ∂_X V(t, X)` on `(0, ∞) × ℝ`, and `V(t, X) → 0`,
`∂_t V(t, X) → V₀(X)` as `t → 0⁺`. -/
def IsWaveDiracSol (V₀ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ X : ℝ,
    DifferentiableAt ℝ (fun s ↦ V s X) t ∧
    DifferentiableAt ℝ (deriv fun s ↦ V s X) t ∧
    DifferentiableAt ℝ (fun y ↦ V t y) X) ∧
  (∀ t > 0, ∀ X : ℝ, deriv (deriv fun s ↦ V s X) t = diracOpReal (fun y ↦ V t y) X) ∧
  (∀ X : ℝ, Tendsto (fun t ↦ V t X) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ X : ℝ, Tendsto (fun t ↦ deriv (fun s ↦ V s X) t) (𝓝[>] 0) (𝓝 (V₀ X)))

/-- Characterization of `IsWaveDiracSol`. -/
@[simp]
theorem isWaveDiracSol_iff (V₀ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) :
    IsWaveDiracSol V₀ V ↔
      (∀ t > 0, ∀ X : ℝ,
        DifferentiableAt ℝ (fun s ↦ V s X) t ∧
        DifferentiableAt ℝ (deriv fun s ↦ V s X) t ∧
        DifferentiableAt ℝ (fun y ↦ V t y) X) ∧
      (∀ t > 0, ∀ X : ℝ, deriv (deriv fun s ↦ V s X) t = diracOpReal (fun y ↦ V t y) X) ∧
      (∀ X : ℝ, Tendsto (fun t ↦ V t X) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ X : ℝ, Tendsto (fun t ↦ deriv (fun s ↦ V s X) t) (𝓝[>] 0) (𝓝 (V₀ X))) := by
  rfl

/-- A function `u : ℝ → ℝ → ℝ` solves the harmonic oscillator heat Cauchy problem `(HLᵃ)`:
for `t > 0`, `u` is differentiable in `t` and twice differentiable in `x`,
`∂_t u(t, x) = (∂_x² - a² x²) u(t, x)` on `(0, ∞) × ℝ`, and `u(t, x) → u₀(x)` as `t → 0⁺`. -/
def IsHeatOscSol (a : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x : ℝ,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧
    DifferentiableAt ℝ (fun y ↦ u t y) x ∧
    DifferentiableAt ℝ (deriv fun y ↦ u t y) x) ∧
  (∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ u s x) t = harmonicOscOpReal a (fun y ↦ u t y) x) ∧
  (∀ x : ℝ, Tendsto (fun t ↦ u t x) (𝓝[>] 0) (𝓝 (u₀ x)))

/-- Characterization of `IsHeatOscSol`. -/
@[simp]
theorem isHeatOscSol_iff (a : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHeatOscSol a u₀ u ↔
      (∀ t > 0, ∀ x : ℝ,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (fun y ↦ u t y) x ∧
        DifferentiableAt ℝ (deriv fun y ↦ u t y) x) ∧
      (∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ u s x) t = harmonicOscOpReal a (fun y ↦ u t y) x) ∧
      (∀ x : ℝ, Tendsto (fun t ↦ u t x) (𝓝[>] 0) (𝓝 (u₀ x))) := by
  rfl

/-- A function `u : ℝ → ℝ × ℝ → ℝ` solves the Grushin heat Cauchy problem:
for `t > 0`, `u` is differentiable in `t` and twice differentiable in both spatial coordinates `x`
and `y`, `∂_t u(t, x, y) = (∂_x² + x² ∂_y²) u(t, x, y)`, and `u(t, p) → u₀(p)` as `t → 0⁺`. -/
def IsHeatGrushinSol (u₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ p : ℝ × ℝ,
    DifferentiableAt ℝ (fun s ↦ u s p) t ∧
    DifferentiableAt ℝ (fun x ↦ u t (x, p.2)) p.1 ∧
    DifferentiableAt ℝ (deriv fun x ↦ u t (x, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ u t (p.1, y)) p.2 ∧
    DifferentiableAt ℝ (deriv fun y ↦ u t (p.1, y)) p.2) ∧
  (∀ t > 0, ∀ p : ℝ × ℝ, deriv (fun s ↦ u s p) t = grushinOp (u t) p) ∧
  (∀ p : ℝ × ℝ, Tendsto (fun t ↦ u t p) (𝓝[>] 0) (𝓝 (u₀ p)))

/-- Characterization of `IsHeatGrushinSol`. -/
@[simp]
theorem isHeatGrushinSol_iff (u₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ) :
    IsHeatGrushinSol u₀ u ↔
      (∀ t > 0, ∀ p : ℝ × ℝ,
        DifferentiableAt ℝ (fun s ↦ u s p) t ∧
        DifferentiableAt ℝ (fun x ↦ u t (x, p.2)) p.1 ∧
        DifferentiableAt ℝ (deriv fun x ↦ u t (x, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ u t (p.1, y)) p.2 ∧
        DifferentiableAt ℝ (deriv fun y ↦ u t (p.1, y)) p.2) ∧
      (∀ t > 0, ∀ p : ℝ × ℝ, deriv (fun s ↦ u s p) t = grushinOp (u t) p) ∧
      (∀ p : ℝ × ℝ, Tendsto (fun t ↦ u t p) (𝓝[>] 0) (𝓝 (u₀ p))) := by
  rfl

/-! ### 5. Dirac Wave Kernel, Mehler Heat Kernel, and Grushin Heat Kernel -/

/-- The candidate wave kernel for `D` in Tricomi confluent hypergeometric form:
`W(t, X, X') = (t / √(4π |X - X'|)) * exp (-t² / (4 |X - X'|)) * U(1, 3/2, t² / (4 |X - X'|))`.
-/
def diracWaveKernel (t X X' : ℝ) : ℝ :=
  t / Real.sqrt (4 * Real.pi * |X - X'|) * Real.exp (-t ^ 2 / (4 * |X - X'|)) *
    (Complex.tricomiU 1 (3 / 2 : ℂ) ((t ^ 2 / (4 * |X - X'|) : ℝ) : ℂ)).re

/-- Defining equation for `diracWaveKernel`. -/
theorem diracWaveKernel_def (t X X' : ℝ) :
    diracWaveKernel t X X' =
      t / Real.sqrt (4 * Real.pi * |X - X'|) * Real.exp (-t ^ 2 / (4 * |X - X'|)) *
        (Complex.tricomiU 1 (3 / 2 : ℂ) ((t ^ 2 / (4 * |X - X'|) : ℝ) : ℂ)).re := by
  rfl

/-- The candidate wave kernel for `D` in complementary error function form:
`(2 / √π) * Erfc(t / √(4 |X - X'|))`. -/
def diracWaveKernelErfc (t X X' : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * erfcPaper (t / Real.sqrt (4 * |X - X'|))

/-- Defining equation for `diracWaveKernelErfc`. -/
theorem diracWaveKernelErfc_def (t X X' : ℝ) :
    diracWaveKernelErfc t X X' =
      (2 / Real.sqrt Real.pi) * erfcPaper (t / Real.sqrt (4 * |X - X'|)) := by
  rfl

/-- The candidate solution integral `V(t, X) = ∫_{|X - X'| < t/2} W(t, X, X') V₀(X') dX'`. -/
def diracWaveIntegral (V₀ : ℝ → ℝ) (t X : ℝ) : ℝ :=
  ∫ X' in Set.Ioo (X - t / 2) (X + t / 2), diracWaveKernel t X X' * V₀ X'

/-- Defining equation for `diracWaveIntegral`. -/
theorem diracWaveIntegral_def (V₀ : ℝ → ℝ) (t X : ℝ) :
    diracWaveIntegral V₀ t X =
      ∫ X' in Set.Ioo (X - t / 2) (X + t / 2), diracWaveKernel t X X' * V₀ X' := by
  rfl

/-- Mehler's heat kernel for the harmonic oscillator `Lᵃ = ∂ₓ² - a²x²`:
`K_a(t, x, x') = √(a / (2π sinh(2at))) * exp (-(a/2)(x² + x'²) coth(2at) + a x x' / sinh(2at))`.
-/
def mehlerHeatKernel (a t x x' : ℝ) : ℝ :=
  Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) *
    Real.exp (-(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) +
      a * x * x' / Real.sinh (2 * a * t))

/-- Defining equation for `mehlerHeatKernel`. -/
theorem mehlerHeatKernel_def (a t x x' : ℝ) :
    mehlerHeatKernel a t x x' =
      Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) *
        Real.exp (-(a / 2) * (x ^ 2 + x' ^ 2) *
          (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) +
          a * x * x' / Real.sinh (2 * a * t)) := by
  rfl

/-- The literal misprinted heat kernel formula from the statement of the paper's heat kernel
theorem (missing `-a` in the leading exponential term and carrying prefactor `a √(2/π)`):
`H_a(t, x, x') = a √(2/π) (e^{2at} - e^{-2at})^{-1/2} exp((e^{at} x - e^{-at} x')² /
(e^{2at} - e^{-2at}) + (a/2)(x² - x'²))`. -/
def literalHeatKernel44 (a t x x' : ℝ) : ℝ :=
  a * Real.sqrt (2 / Real.pi) * (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) ^ (-(1 / 2 : ℝ)) *
    Real.exp ((Real.exp (a * t) * x - Real.exp (-a * t) * x') ^ 2 /
      (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) + a / 2 * (x ^ 2 - x' ^ 2))

/-- Defining equation for `literalHeatKernel44`. -/
theorem literalHeatKernel44_def (a t x x' : ℝ) :
    literalHeatKernel44 a t x x' =
      a * Real.sqrt (2 / Real.pi) *
        (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) ^ (-(1 / 2 : ℝ)) *
        Real.exp ((Real.exp (a * t) * x - Real.exp (-a * t) * x') ^ 2 /
          (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) + a / 2 * (x ^ 2 - x' ^ 2)) := by
  rfl

/-- The Grushin heat kernel obtained by Fourier inversion in the second variable of the repaired
Mehler heat kernel `K_{|a|}`:
`K̃(t, x, y, x', y') = (2π)⁻¹ ∫_ℝ exp (i (y - y') a) K_{|a|}(t, x, x') da`. -/
def grushinHeatKernel (t x y x' y' : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) *
    ∫ a : ℝ, Complex.exp (Complex.I * (((y - y') * a : ℝ) : ℂ)) *
      (mehlerHeatKernel |a| t x x' : ℂ)

/-- Defining equation for `grushinHeatKernel`. -/
theorem grushinHeatKernel_def (t x y x' y' : ℝ) :
    grushinHeatKernel t x y x' y' =
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ a : ℝ, Complex.exp (Complex.I * (((y - y') * a : ℝ) : ℂ)) *
          (mehlerHeatKernel |a| t x x' : ℂ) := by
  rfl

/-- Real-valued Grushin heat kernel `(grushinHeatKernel t x y x' y').re`. -/
def grushinHeatKernelReal (t x y x' y' : ℝ) : ℝ :=
  (grushinHeatKernel t x y x' y').re

/-- Defining equation for `grushinHeatKernelReal`. -/
theorem grushinHeatKernelReal_def (t x y x' y' : ℝ) :
    grushinHeatKernelReal t x y x' y' = (grushinHeatKernel t x y x' y').re := by
  rfl

end Papers.arxiv_1209_5572

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Yamaleev, "Summation formula for
   solutions of Riccati-Abel equation", arXiv:1210.2228 (v1), https://arxiv.org/abs/1210.2228.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1210_2228.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Ordinary Riccati Equation, Summation Formula, and 2×2 Companion-Matrix Algebra

Formalization of Section 1 (Eqs. 1.3–1.4) and Section 2 (Eqs. 2.1–2.22) of
`main.tex` (`arXiv:1210.2228v1`), under standard Lean axioms:

* **Abel's equation conversion** (Eqs. 1.3–1.4): transforming
  `(y + s) * y' + p + q * y + r * y^2 = 0` via `y + s = z⁻¹` into the Riccati–Abel equation
  `z' = r * z + (q - s' - 2 * r * s) * z^2 + (p - q * s + r * s^2) * z^3`.
* **Ordinary constant-coefficient Riccati equation** (Eqs. 2.1–2.7): partial-fraction
  decomposition, interval-integral logarithm formula (both in absolute-value form and under
  positivity guards avoiding negative logarithms), ODE invariant and explicit exponential-ratio
  solution, and hyperbolic cotangent parameterization over `ℝ` and `ℂ`.
* **Summation formula** (Eqs. 2.8–2.11): algebraic addition law
  `w = (u * v - a₀) / (u + v - a₁)` derived from cross-ratio multiplicativity.
* **2×2 companion-matrix algebra** (Eqs. 2.12–2.22): the corrected Frobenius companion matrix
  `companion2 a₀ a₁ = Matrix.companion 2 (riccatiPoly a₀ a₁)` satisfying
  `E^2 - a₁ • E + a₀ • 1 = 0`, generalized trigonometric functions `genTrig2₀`, `genTrig2₁`,
  Euler and eigenvalue formulas, derivative system, Riccati ODE for `-genTrig2₀ / genTrig2₁`,
  addition formulas, an explicit counterexample (`paperMatrix2_erratum_witness`) documenting the
  `(2, 2)`-entry erratum `a₁ / 2` in Eq. (2.12), and non-vacuity witnesses on
  `(a₀, a₁) = (-1, 0)` and `(2, 1)`.

## Source correspondence

* `main.tex` (`arXiv:1210.2228v1`):
  - Section 1, Eqs. (1.3)–(1.4): `abel_ode_iff`, `abel_deriv_of_inv_sub`.
  - Section 2.1, Eqs. (2.1)–(2.7): `riccati_partial_fraction`, `intervalIntegral_riccati`,
    `intervalIntegral_riccati_of_pos`, `riccati_ode_invariant_hasDerivAt`,
    `riccati_ode_of_exp_ratio`, `riccati_coth_coeff`, `riccati_coth_coeff_complex`,
    `riccati_eq_coth_diff`, `riccati_eq_coth_diff_complex`.
  - Section 2.2, Eqs. (2.8)–(2.11): `riccati_cross_ratio_mul_iff`, `riccati_solution_add`,
    `riccati_exp_ratio_add`.
  - Section 2.3, Eqs. (2.12)–(2.22): `companion2`, `companion2_sq_sub_add`, `paperMatrix2`,
    `paperMatrix2_erratum_witness`, `genTrig2₀`, `genTrig2₁`, `exp_companion2_euler`,
    `exp_root_eq_genTrig2`, `hasDerivAt_genTrig2₁`, `hasDerivAt_genTrig2₀`,
    `exp_diff_eq_ratio_genTrig2`, `exp_diff_eq_ratio_genTrig2_div`, `hasDerivAt_genTrig2_ratio`,
    `hasDerivAt_neg_genTrig2_ratio`, `genTrig2₀_add`, `genTrig2₁_add`, `genTrig2_ratio_add`,
    `genTrig2_riccati_add`.

## Formalization Notes

* Eq. (2.12)–(2.13) (`main.tex:242-251`): the printed `(2, 2)`-entry `a₁ / 2` in Eq. (2.12) does
  not satisfy `E^2 - a₁ E + a₀ I = 0` when `a₁ ≠ 0` (`paperMatrix2_erratum_witness`); the
  repaired matrix `companion2 a₀ a₁` has `(2, 2)`-entry `a₁` (`companion2_sq_sub_add`).
-/

public section

namespace Papers.arxiv_1210_2228

open Polynomial
open scoped Matrix
open PaperLib

/-! ### Section 1: Abel's Equation Conversion (Eqs. 1.3–1.4) -/

section AbelConversion

/-- Pure algebraic equivalence between Abel's equation (Eq. 1.3) and its transformed Riccati–Abel
form (Eq. 1.4) at a point under `y + s = z⁻¹` (`z ≠ 0`). -/
theorem abel_ode_iff {K : Type*} [Field K] {y s z dz ds p q r : K}
    (hz : z ≠ 0) (hy : y + s = z⁻¹) :
    (y + s) * (-dz / z ^ 2 - ds) + p + q * y + r * y ^ 2 = 0 ↔
      dz = r * z + (q - ds - 2 * r * s) * z ^ 2 + (p - q * s + r * s ^ 2) * z ^ 3 := by
  have hy_eq : y = z⁻¹ - s := eq_sub_of_add_eq hy
  rw [hy, hy_eq]
  have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
  have hdiff : z⁻¹ * (-dz / z ^ 2 - ds) + p + q * (z⁻¹ - s) + r * (z⁻¹ - s) ^ 2 =
      (-dz + (r * z + (q - ds - 2 * r * s) * z ^ 2 +
        (p - q * s + r * s ^ 2) * z ^ 3)) / z ^ 3 := by
    field_simp [hz]
    ring
  rw [hdiff, div_eq_zero_iff, or_iff_left hz3, neg_add_eq_zero]

/-- Derivative and ODE equivalence for Abel's transformation `y + s = z⁻¹` (Eqs. 1.3–1.4). -/
theorem abel_deriv_of_inv_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {y s z p q r : 𝕜 → 𝕜} {x dz ds : 𝕜}
    (hz : HasDerivAt z dz x) (hs : HasDerivAt s ds x) (hzx : z x ≠ 0)
    (hy : ∀ᶠ t in nhds x, y t + s t = (z t)⁻¹) :
    HasDerivAt y (-dz / z x ^ 2 - ds) x ∧
      ((y x + s x) * (-dz / z x ^ 2 - ds) + p x + q x * y x + r x * y x ^ 2 = 0 ↔
        dz = r x * z x + (q x - ds - 2 * r x * s x) * z x ^ 2 +
          (p x - q x * s x + r x * s x ^ 2) * z x ^ 3) := by
  have hy_ev : y =ᶠ[nhds x] fun t ↦ (z t)⁻¹ - s t :=
    hy.mono fun t ht ↦ eq_sub_of_add_eq ht
  have hderiv : HasDerivAt y (-dz / z x ^ 2 - ds) x :=
    ((hz.inv hzx).sub hs).congr_of_eventuallyEq hy_ev
  exact ⟨hderiv, abel_ode_iff hzx hy.self_of_nhds⟩

end AbelConversion

/-! ### Section 2.1: Ordinary Riccati Equation, Quadratures, and Coth Form (Eqs. 2.1–2.7) -/

section OrdinaryRiccatiODE

/-- Partial-fraction identity (Eq. 2.4) for the quadratic denominator `x^2 - a₁ x + a₀` with
distinct roots `x₁ ≠ x₂`. -/
theorem riccati_partial_fraction {K : Type*} [Field K] {a₀ a₁ x₁ x₂ x : K}
    (hx₁₂ : x₁ ≠ x₂) (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂)
    (hx₁ : x ≠ x₁) (hx₂ : x ≠ x₂) :
    2 * x₁ - a₁ = x₁ - x₂ ∧ 2 * x₂ - a₁ = x₂ - x₁ ∧
      (x ^ 2 - a₁ * x + a₀)⁻¹ =
        (2 * x₁ - a₁)⁻¹ * (x - x₁)⁻¹ + (2 * x₂ - a₁)⁻¹ * (x - x₂)⁻¹ := by
  have hm₁ : 2 * x₁ - a₁ = x₁ - x₂ := by rw [h₁]; ring
  have hm₂ : 2 * x₂ - a₁ = x₂ - x₁ := by rw [h₁]; ring
  refine ⟨hm₁, hm₂, ?_⟩
  rw [hm₁, hm₂]
  have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₁₂
  have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂.symm
  have hxx₁ : x - x₁ ≠ 0 := sub_ne_zero.mpr hx₁
  have hxx₂ : x - x₂ ≠ 0 := sub_ne_zero.mpr hx₂
  have hfac : x ^ 2 - a₁ * x + a₀ = (x - x₁) * (x - x₂) := by
    rw [h₁, h₀]
    ring
  rw [hfac]
  field_simp [h12, h21, hxx₁, hxx₂]
  ring

private lemma zero_notMem_uIcc_sub {w u c : ℝ} (hc : c ∉ Set.uIcc w u) :
    (0 : ℝ) ∉ Set.uIcc (w - c) (u - c) := by
  intro h0
  apply hc
  rcases Set.mem_uIcc.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)

private lemma intervalIntegrable_inv_sub {w u c : ℝ} (hc : c ∉ Set.uIcc w u) :
    IntervalIntegrable (fun x : ℝ ↦ (x - c)⁻¹) MeasureTheory.volume w u := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x - c)⁻¹) (Set.uIcc w u) := by
    refine ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn fun x hx h0 ↦ ?_
    exact hc (sub_eq_zero.mp h0 ▸ hx)
  exact hcont.intervalIntegrable

private lemma intervalIntegral_inv_sub {w u c : ℝ} (hc : c ∉ Set.uIcc w u) :
    ∫ x in w..u, (x - c)⁻¹ = Real.log ((u - c) / (w - c)) := by
  rw [intervalIntegral.integral_comp_sub_right (f := Inv.inv) c,
    integral_inv (zero_notMem_uIcc_sub hc)]

/-- Direct integration of the ordinary Riccati reciprocal (Eq. 2.5) in general absolute-value
form, valid whenever neither root lies in the closed interval `Set.uIcc w u`. -/
theorem intervalIntegral_riccati {a₀ a₁ x₁ x₂ w u : ℝ}
    (hx₁₂ : x₁ ≠ x₂) (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂)
    (hwu₁ : x₁ ∉ Set.uIcc w u) (hwu₂ : x₂ ∉ Set.uIcc w u) :
    ∫ x in w..u, (x ^ 2 - a₁ * x + a₀)⁻¹ =
      (x₁ - x₂)⁻¹ * (Real.log |(u - x₁) / (u - x₂)| - Real.log |(w - x₁) / (w - x₂)|) := by
  have hint₁ : IntervalIntegrable (fun x : ℝ ↦ (x₁ - x₂)⁻¹ * (x - x₁)⁻¹)
      MeasureTheory.volume w u :=
    (intervalIntegrable_inv_sub hwu₁).const_mul _
  have hint₂ : IntervalIntegrable (fun x : ℝ ↦ (x₂ - x₁)⁻¹ * (x - x₂)⁻¹)
      MeasureTheory.volume w u :=
    (intervalIntegrable_inv_sub hwu₂).const_mul _
  have hcongr : ∫ x in w..u, (x ^ 2 - a₁ * x + a₀)⁻¹ =
      ∫ x in w..u, ((x₁ - x₂)⁻¹ * (x - x₁)⁻¹ + (x₂ - x₁)⁻¹ * (x - x₂)⁻¹) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx₁ : x ≠ x₁ := fun h ↦ hwu₁ (h ▸ hx)
    have hx₂ : x ≠ x₂ := fun h ↦ hwu₂ (h ▸ hx)
    have hpf := (riccati_partial_fraction hx₁₂ h₁ h₀ hx₁ hx₂)
    rw [hpf.2.2, hpf.1, hpf.2.1]
  rw [hcongr, intervalIntegral.integral_add hint₁ hint₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_inv_sub hwu₁, intervalIntegral_inv_sub hwu₂]
  have hx₂₁ : (x₂ - x₁)⁻¹ = -(x₁ - x₂)⁻¹ := by
    rw [show x₂ - x₁ = -(x₁ - x₂) by ring, inv_neg]
  have hu₁ : u - x₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hwu₁ (h ▸ Set.right_mem_uIcc)
  have hu₂ : u - x₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hwu₂ (h ▸ Set.right_mem_uIcc)
  have hw₁ : w - x₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hwu₁ (h ▸ Set.left_mem_uIcc)
  have hw₂ : w - x₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hwu₂ (h ▸ Set.left_mem_uIcc)
  rw [hx₂₁, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  congr 1
  rw [Real.log_abs, Real.log_abs, Real.log_div hu₁ hw₁, Real.log_div hu₂ hw₂,
    Real.log_div hu₁ hu₂, Real.log_div hw₁ hw₂]
  ring

/-- Positivity-guarded Eq. (2.5) without absolute values, matching the paper's logarithmic form
when both cross-ratios `(u - x₁) / (u - x₂)` and `(w - x₁) / (w - x₂)` are positive. -/
theorem intervalIntegral_riccati_of_pos {a₀ a₁ x₁ x₂ w u : ℝ}
    (hx₁₂ : x₁ ≠ x₂) (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂)
    (hwu₁ : x₁ ∉ Set.uIcc w u) (hwu₂ : x₂ ∉ Set.uIcc w u)
    (hu_pos : 0 < (u - x₁) / (u - x₂)) (hw_pos : 0 < (w - x₁) / (w - x₂)) :
    ∫ x in w..u, (x ^ 2 - a₁ * x + a₀)⁻¹ =
      (x₁ - x₂)⁻¹ * (Real.log ((u - x₁) / (u - x₂)) - Real.log ((w - x₁) / (w - x₂))) := by
  rw [intervalIntegral_riccati hx₁₂ h₁ h₀ hwu₁ hwu₂, abs_of_pos hu_pos, abs_of_pos hw_pos]

private lemma hasDerivAt_normedExp {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    HasDerivAt (NormedSpace.exp : 𝕜 → 𝕜) (NormedSpace.exp z) z := by
  simpa only [smul_eq_mul, mul_one] using hasDerivAt_exp_smul_const (𝕂 := 𝕜) (1 : 𝕜) z

private lemma normedExp_ne_zero {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    NormedSpace.exp z ≠ 0 := by
  have h : NormedSpace.exp z * NormedSpace.exp (-z) = 1 := by
    rw [← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero]
  exact left_ne_zero_of_mul_eq_one h

/-- First-integral invariance for the ordinary Riccati ODE (Eqs. 2.1, 2.6): if `u` solves
`u' = u^2 - a₁ * u + a₀` at `φ` and `u φ ≠ x₂`, then `t ↦ ((u t - x₁) / (u t - x₂)) *
exp (-(x₁ - x₂) * t)` has zero derivative at `φ`. -/
theorem riccati_ode_invariant_hasDerivAt {𝕜 : Type*} [RCLike 𝕜]
    {u : 𝕜 → 𝕜} {u' φ a₀ a₁ x₁ x₂ : 𝕜}
    (hu : HasDerivAt u u' φ) (hode : u' = u φ ^ 2 - a₁ * u φ + a₀)
    (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂) (hux₂ : u φ ≠ x₂) :
    HasDerivAt (fun t ↦ ((u t - x₁) / (u t - x₂)) * NormedSpace.exp (-(x₁ - x₂) * t)) 0 φ := by
  have hsub : u φ - x₂ ≠ 0 := sub_ne_zero.mpr hux₂
  have hq : HasDerivAt (fun t ↦ (u t - x₁) / (u t - x₂))
      ((u' * (u φ - x₂) - (u φ - x₁) * u') / (u φ - x₂) ^ 2) φ :=
    (hu.sub_const x₁).div (hu.sub_const x₂) hsub
  have hexp : HasDerivAt (fun t ↦ NormedSpace.exp (-(x₁ - x₂) * t))
      (NormedSpace.exp (-(x₁ - x₂) * φ) * -(x₁ - x₂)) φ :=
    ((hasDerivAt_normedExp (-(x₁ - x₂) * φ)).comp φ
      ((hasDerivAt_id' φ).const_mul (-(x₁ - x₂)))).congr_deriv (by ring)
  refine (hq.mul hexp).congr_deriv ?_
  rw [hode, h₁, h₀]
  field_simp [hsub]
  ring

/-- Converse to `riccati_ode_invariant_hasDerivAt` (Eq. 2.6): the explicit exponential-ratio
function solves the Riccati ODE `u' = u^2 - a₁ * u + a₀`. -/
theorem riccati_ode_of_exp_ratio {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ x₁ x₂ φ : 𝕜} (hx₁₂ : x₁ ≠ x₂) (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂)
    (hexp : NormedSpace.exp ((x₁ - x₂) * φ) ≠ 1) :
    let u : 𝕜 → 𝕜 := fun t ↦
      (x₂ * NormedSpace.exp ((x₁ - x₂) * t) - x₁) / (NormedSpace.exp ((x₁ - x₂) * t) - 1)
    u φ ≠ x₂ ∧
      NormedSpace.exp ((x₁ - x₂) * φ) = (u φ - x₁) / (u φ - x₂) ∧
      HasDerivAt u (u φ ^ 2 - a₁ * u φ + a₀) φ := by
  intro u
  set E : 𝕜 := NormedSpace.exp ((x₁ - x₂) * φ)
  have hE_eq : NormedSpace.exp ((x₁ - x₂) * φ) = E := rfl
  have hE1 : E - 1 ≠ 0 := sub_ne_zero.mpr hexp
  have hu_ne : u φ ≠ x₂ := by
    intro h
    dsimp only [u] at h
    have hmul := (div_eq_iff hE1).mp h
    apply hx₁₂
    linear_combination -hmul
  have hratio : E = (u φ - x₁) / (u φ - x₂) := by
    rw [eq_div_iff (sub_ne_zero.mpr hu_ne)]
    dsimp only [u]
    rw [hE_eq]
    field_simp [hE1]
    ring
  have hE_deriv : HasDerivAt (fun t ↦ NormedSpace.exp ((x₁ - x₂) * t)) ((x₁ - x₂) * E) φ :=
    ((hasDerivAt_normedExp ((x₁ - x₂) * φ)).comp φ
      ((hasDerivAt_id' φ).const_mul (x₁ - x₂))).congr_deriv (by rw [hE_eq]; ring)
  have hnum : HasDerivAt (fun t ↦ x₂ * NormedSpace.exp ((x₁ - x₂) * t) - x₁)
      (x₂ * ((x₁ - x₂) * E)) φ :=
    (hE_deriv.const_mul x₂).sub_const x₁
  have hden : HasDerivAt (fun t ↦ NormedSpace.exp ((x₁ - x₂) * t) - 1) ((x₁ - x₂) * E) φ :=
    hE_deriv.sub_const 1
  have hderiv : HasDerivAt u (u φ ^ 2 - a₁ * u φ + a₀) φ := by
    refine (hnum.div hden hE1).congr_deriv ?_
    dsimp only [u]
    rw [hE_eq, h₁, h₀]
    field_simp [hE1]
    ring
  exact ⟨hu_ne, hratio, hderiv⟩

private lemma real_coth_eq_exp {z : ℝ} (hz : Real.exp (2 * z) ≠ 1) :
    Real.coth z = (Real.exp (2 * z) + 1) / (Real.exp (2 * z) - 1) := by
  have hexp_ne : Real.exp z ≠ 0 := Real.exp_ne_zero z
  have h2z : Real.exp (2 * z) = Real.exp z * Real.exp z := by rw [two_mul, Real.exp_add]
  have hdiff : Real.exp (2 * z) - 1 = 2 * Real.exp z * Real.sinh z := by
    rw [Real.sinh_eq, h2z, Real.exp_neg]
    field_simp [hexp_ne]
  have hsum : Real.exp (2 * z) + 1 = 2 * Real.exp z * Real.cosh z := by
    rw [Real.cosh_eq, h2z, Real.exp_neg]
    field_simp [hexp_ne]
  have hsh : Real.sinh z ≠ 0 := fun h0 ↦ hz (sub_eq_zero.mp (by rw [hdiff, h0, mul_zero]))
  rw [Real.coth_def, hsum, hdiff]
  field_simp [hexp_ne, hsh]

private lemma complex_coth_eq_exp {z : ℂ} (hz : Complex.exp (2 * z) ≠ 1) :
    Complex.coth z = (Complex.exp (2 * z) + 1) / (Complex.exp (2 * z) - 1) := by
  have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have h2z : Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by
    rw [two_mul, Complex.exp_add]
  have hdiff : Complex.exp (2 * z) - 1 = 2 * Complex.exp z * Complex.sinh z := by
    rw [mul_right_comm, Complex.two_sinh, h2z, Complex.exp_neg]
    field_simp [hexp_ne]
  have hsum : Complex.exp (2 * z) + 1 = 2 * Complex.exp z * Complex.cosh z := by
    rw [mul_right_comm, Complex.two_cosh, h2z, Complex.exp_neg]
    field_simp [hexp_ne]
  have hsh : Complex.sinh z ≠ 0 := fun h0 ↦ hz (sub_eq_zero.mp (by rw [hdiff, h0, mul_zero]))
  rw [Complex.coth_def, hsum, hdiff]
  field_simp [hexp_ne, hsh]

/-- Real hyperbolic cotangent expression for `a₁` when `u(φ₀) = 0` (Eq. 2.7). -/
theorem riccati_coth_coeff {a₁ x₁ x₂ φ₀ : ℝ}
    (hx₁₂ : x₁ ≠ x₂) (hx₂ : x₂ ≠ 0) (h₁ : a₁ = x₁ + x₂)
    (hφ₀ : Real.exp ((x₁ - x₂) * φ₀) = x₁ / x₂) :
    a₁ = (x₁ - x₂) * Real.coth ((x₁ - x₂) * φ₀ / 2) := by
  have hne1 : Real.exp (2 * ((x₁ - x₂) * φ₀ / 2)) ≠ 1 := by
    rw [show 2 * ((x₁ - x₂) * φ₀ / 2) = (x₁ - x₂) * φ₀ by ring, hφ₀]
    exact fun h ↦ hx₁₂ ((div_eq_one_iff_eq hx₂).mp h)
  rw [real_coth_eq_exp hne1, show 2 * ((x₁ - x₂) * φ₀ / 2) = (x₁ - x₂) * φ₀ by ring, hφ₀, h₁]
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₁₂
  field_simp [hx₂, hsub]

/-- Real hyperbolic cotangent representation of the ordinary Riccati solution `u(φ, φ₀)`
(Section 2.1, following Eq. 2.7). -/
theorem riccati_eq_coth_diff {x₁ x₂ φ₀ φ : ℝ}
    (hx₁₂ : x₁ ≠ x₂) (hx₂ : x₂ ≠ 0)
    (hφ₀ : Real.exp ((x₁ - x₂) * φ₀) = x₁ / x₂)
    (hφ : Real.exp ((x₁ - x₂) * φ) ≠ 1) :
    (x₂ * Real.exp ((x₁ - x₂) * φ) - x₁) / (Real.exp ((x₁ - x₂) * φ) - 1) =
      (1 / 2) * (x₁ - x₂) * Real.coth ((x₁ - x₂) * φ₀ / 2) -
        (1 / 2) * (x₁ - x₂) * Real.coth ((x₁ - x₂) * φ / 2) := by
  have hc₀ := riccati_coth_coeff hx₁₂ hx₂ (a₁ := x₁ + x₂) rfl hφ₀
  have hneφ : Real.exp (2 * ((x₁ - x₂) * φ / 2)) ≠ 1 := by
    simpa [show 2 * ((x₁ - x₂) * φ / 2) = (x₁ - x₂) * φ by ring] using hφ
  rw [mul_assoc (1 / 2), ← hc₀, real_coth_eq_exp hneφ,
    show 2 * ((x₁ - x₂) * φ / 2) = (x₁ - x₂) * φ by ring]
  have hE1 : Real.exp ((x₁ - x₂) * φ) - 1 ≠ 0 := sub_ne_zero.mpr hφ
  field_simp [hE1]
  ring

/-- Complex hyperbolic cotangent expression for `a₁` when `u(φ₀) = 0` (Eq. 2.7). -/
theorem riccati_coth_coeff_complex {a₁ x₁ x₂ φ₀ : ℂ}
    (hx₁₂ : x₁ ≠ x₂) (hx₂ : x₂ ≠ 0) (h₁ : a₁ = x₁ + x₂)
    (hφ₀ : Complex.exp ((x₁ - x₂) * φ₀) = x₁ / x₂) :
    a₁ = (x₁ - x₂) * Complex.coth ((x₁ - x₂) * φ₀ / 2) := by
  have hne1 : Complex.exp (2 * ((x₁ - x₂) * φ₀ / 2)) ≠ 1 := by
    rw [show 2 * ((x₁ - x₂) * φ₀ / 2) = (x₁ - x₂) * φ₀ by ring, hφ₀]
    exact fun h ↦ hx₁₂ ((div_eq_one_iff_eq hx₂).mp h)
  rw [complex_coth_eq_exp hne1, show 2 * ((x₁ - x₂) * φ₀ / 2) = (x₁ - x₂) * φ₀ by ring, hφ₀, h₁]
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₁₂
  field_simp [hx₂, hsub]

/-- Complex hyperbolic cotangent representation of the ordinary Riccati solution `u(φ, φ₀)`
(Section 2.1, following Eq. 2.7). -/
theorem riccati_eq_coth_diff_complex {x₁ x₂ φ₀ φ : ℂ}
    (hx₁₂ : x₁ ≠ x₂) (hx₂ : x₂ ≠ 0)
    (hφ₀ : Complex.exp ((x₁ - x₂) * φ₀) = x₁ / x₂)
    (hφ : Complex.exp ((x₁ - x₂) * φ) ≠ 1) :
    (x₂ * Complex.exp ((x₁ - x₂) * φ) - x₁) / (Complex.exp ((x₁ - x₂) * φ) - 1) =
      (1 / 2) * (x₁ - x₂) * Complex.coth ((x₁ - x₂) * φ₀ / 2) -
        (1 / 2) * (x₁ - x₂) * Complex.coth ((x₁ - x₂) * φ / 2) := by
  have hc₀ := riccati_coth_coeff_complex hx₁₂ hx₂ (a₁ := x₁ + x₂) rfl hφ₀
  have hneφ : Complex.exp (2 * ((x₁ - x₂) * φ / 2)) ≠ 1 := by
    simpa [show 2 * ((x₁ - x₂) * φ / 2) = (x₁ - x₂) * φ by ring] using hφ
  rw [mul_assoc (1 / 2), ← hc₀, complex_coth_eq_exp hneφ,
    show 2 * ((x₁ - x₂) * φ / 2) = (x₁ - x₂) * φ by ring]
  have hE1 : Complex.exp ((x₁ - x₂) * φ) - 1 ≠ 0 := sub_ne_zero.mpr hφ
  field_simp [hE1]
  ring

end OrdinaryRiccatiODE

/-! ### Section 2.2: Summation Formula for the Ordinary Riccati Equation (Eqs. 2.8–2.11) -/

section OrdinaryRiccatiAddition

/-- Algebraic cross-ratio equivalence (Eqs. 2.10–2.11): the product of cross-ratios equals the
cross-ratio at `w` if and only if `w = (u * v - a₀) / (u + v - a₁)`. -/
theorem riccati_cross_ratio_mul_iff {K : Type*} [Field K]
    {a₀ a₁ x₁ x₂ u v w : K} (hx₁₂ : x₁ ≠ x₂) (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂)
    (hu : u ≠ x₂) (hv : v ≠ x₂) (hw : w ≠ x₂) (hden : u + v - a₁ ≠ 0) :
    ((u - x₁) / (u - x₂)) * ((v - x₁) / (v - x₂)) = (w - x₁) / (w - x₂) ↔
      w = (u * v - a₀) / (u + v - a₁) := by
  have hux : u - x₂ ≠ 0 := sub_ne_zero.mpr hu
  have hvx : v - x₂ ≠ 0 := sub_ne_zero.mpr hv
  have hwx : w - x₂ ≠ 0 := sub_ne_zero.mpr hw
  have hx12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₁₂
  have hprod : ((u - x₁) / (u - x₂)) * ((v - x₁) / (v - x₂)) = (w - x₁) / (w - x₂) ↔
      (u - x₁) * (v - x₁) * (w - x₂) = (w - x₁) * ((u - x₂) * (v - x₂)) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hux hvx) hwx]
  have hid : (u - x₁) * (v - x₁) * (w - x₂) - (w - x₁) * ((u - x₂) * (v - x₂)) =
      (x₁ - x₂) * ((u * v - a₀) - w * (u + v - a₁)) := by
    rw [h₁, h₀]
    ring
  rw [hprod, ← sub_eq_zero, hid, mul_eq_zero, or_iff_right hx12, sub_eq_zero, eq_comm,
    (eq_div_iff hden).symm]

/-- Summation formula (Eq. 2.11) for any solution `u_fn` satisfying the exponential cross-ratio
equation (Eq. 2.6) at `φ_u`, `φ_v`, and `φ_u + φ_v`. -/
theorem riccati_solution_add {𝕜 : Type*} [RCLike 𝕜]
    {u_fn : 𝕜 → 𝕜} {a₀ a₁ x₁ x₂ φ_u φ_v : 𝕜}
    (hx₁₂ : x₁ ≠ x₂) (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂)
    (hu_ne : u_fn φ_u ≠ x₂) (hv_ne : u_fn φ_v ≠ x₂) (hw_ne : u_fn (φ_u + φ_v) ≠ x₂)
    (hu_eq : NormedSpace.exp ((x₁ - x₂) * φ_u) = (u_fn φ_u - x₁) / (u_fn φ_u - x₂))
    (hv_eq : NormedSpace.exp ((x₁ - x₂) * φ_v) = (u_fn φ_v - x₁) / (u_fn φ_v - x₂))
    (hw_eq : NormedSpace.exp ((x₁ - x₂) * (φ_u + φ_v)) =
      (u_fn (φ_u + φ_v) - x₁) / (u_fn (φ_u + φ_v) - x₂))
    (hden : u_fn φ_u + u_fn φ_v - a₁ ≠ 0) :
    u_fn (φ_u + φ_v) =
      (u_fn φ_u * u_fn φ_v - a₀) / (u_fn φ_u + u_fn φ_v - a₁) := by
  have hmul : ((u_fn φ_u - x₁) / (u_fn φ_u - x₂)) * ((u_fn φ_v - x₁) / (u_fn φ_v - x₂)) =
      (u_fn (φ_u + φ_v) - x₁) / (u_fn (φ_u + φ_v) - x₂) := by
    rw [← hu_eq, ← hv_eq, ← hw_eq, mul_add, NormedSpace.exp_add]
  exact (riccati_cross_ratio_mul_iff hx₁₂ h₁ h₀ hu_ne hv_ne hw_ne hden).mp hmul

/-- Summation formula applied to the explicit exponential-ratio solution of Eq. (2.6). -/
theorem riccati_exp_ratio_add {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ x₁ x₂ φ_u φ_v : 𝕜} (hx₁₂ : x₁ ≠ x₂) (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂)
    (hEu : NormedSpace.exp ((x₁ - x₂) * φ_u) ≠ 1)
    (hEv : NormedSpace.exp ((x₁ - x₂) * φ_v) ≠ 1)
    (hEw : NormedSpace.exp ((x₁ - x₂) * (φ_u + φ_v)) ≠ 1) :
    let u : 𝕜 → 𝕜 := fun t ↦
      (x₂ * NormedSpace.exp ((x₁ - x₂) * t) - x₁) / (NormedSpace.exp ((x₁ - x₂) * t) - 1)
    u (φ_u + φ_v) = (u φ_u * u φ_v - a₀) / (u φ_u + u φ_v - a₁) := by
  intro u
  have hu := riccati_ode_of_exp_ratio hx₁₂ h₁ h₀ hEu
  have hv := riccati_ode_of_exp_ratio hx₁₂ h₁ h₀ hEv
  have hw := riccati_ode_of_exp_ratio hx₁₂ h₁ h₀ hEw
  have hden : u φ_u + u φ_v - a₁ ≠ 0 := by
    set Eu := NormedSpace.exp ((x₁ - x₂) * φ_u)
    set Ev := NormedSpace.exp ((x₁ - x₂) * φ_v)
    have hEu_eq : NormedSpace.exp ((x₁ - x₂) * φ_u) = Eu := rfl
    have hEv_eq : NormedSpace.exp ((x₁ - x₂) * φ_v) = Ev := rfl
    have hEu1 : Eu - 1 ≠ 0 := sub_ne_zero.mpr hEu
    have hEv1 : Ev - 1 ≠ 0 := sub_ne_zero.mpr hEv
    have hEw_prod : Eu * Ev - 1 ≠ 0 := by
      have heq : NormedSpace.exp ((x₁ - x₂) * (φ_u + φ_v)) = Eu * Ev := by
        rw [mul_add, NormedSpace.exp_add]
      exact heq ▸ sub_ne_zero.mpr hEw
    have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂.symm
    have hrewrite : u φ_u + u φ_v - a₁ =
        ((x₂ - x₁) * (Eu * Ev - 1)) / ((Eu - 1) * (Ev - 1)) := by
      dsimp only [u]
      rw [hEu_eq, hEv_eq, h₁]
      field_simp [hEu1, hEv1]
      ring
    rw [hrewrite]
    exact div_ne_zero (mul_ne_zero hsub hEw_prod) (mul_ne_zero hEu1 hEv1)
  exact riccati_solution_add hx₁₂ h₁ h₀ hu.1 hv.1 hw.1 hu.2.1 hv.2.1 hw.2.1 hden

end OrdinaryRiccatiAddition

/-! ### Section 2.3: 2×2 Companion Matrix Algebra, Generalized Trig Functions, and Erratum 1 -/

section CompanionMatrix2

/-- The corrected `2 × 2` Frobenius companion matrix `[[0, -a₀], [1, a₁]]` associated to
`riccatiPoly a₀ a₁ = X^2 - a₁ X + a₀` (repairing the `(2, 2)`-entry `a₁ / 2` printed in Eq. 2.12
of `arXiv:1210.2228v1`). -/
noncomputable def companion2 {R : Type*} [CommRing R] (a₀ a₁ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.companion 2 (riccatiPoly a₀ a₁)

/-- Definitional unfolding of `companion2`. -/
theorem companion2_def {R : Type*} [CommRing R] (a₀ a₁ : R) :
    companion2 a₀ a₁ = Matrix.companion 2 (riccatiPoly a₀ a₁) := by
  rfl

@[simp]
theorem companion2_zero_zero {R : Type*} [CommRing R] (a₀ a₁ : R) :
    companion2 a₀ a₁ 0 0 = 0 := by
  simp [companion2_def, Matrix.companion_apply]

@[simp]
theorem companion2_zero_one {R : Type*} [CommRing R] (a₀ a₁ : R) :
    companion2 a₀ a₁ 0 1 = -a₀ := by
  simp [companion2_def, Matrix.companion_apply]

@[simp]
theorem companion2_one_zero {R : Type*} [CommRing R] (a₀ a₁ : R) :
    companion2 a₀ a₁ 1 0 = 1 := by
  simp [companion2_def, Matrix.companion_apply]

@[simp]
theorem companion2_one_one {R : Type*} [CommRing R] (a₀ a₁ : R) :
    companion2 a₀ a₁ 1 1 = a₁ := by
  simp [companion2_def, Matrix.companion_apply]

/-- Repaired Eq. (2.13): `companion2 a₀ a₁` satisfies the quadratic characteristic equation
`E^2 - a₁ • E + a₀ • 1 = 0`. -/
theorem companion2_sq_sub_add {R : Type*} [CommRing R] (a₀ a₁ : R) :
    companion2 a₀ a₁ ^ 2 - a₁ • companion2 a₀ a₁ + a₀ • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The `2 × 2` matrix printed in Eq. (2.12) of `arXiv:1210.2228v1`, with `(2, 2)`-entry `a₁ / 2`
instead of `a₁`. -/
def paperMatrix2 {K : Type*} [Field K] (a₀ a₁ : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -a₀)
    else (if j = 0 then 1 else a₁ / 2)

/-- Definitional unfolding of `paperMatrix2`. -/
theorem paperMatrix2_def {K : Type*} [Field K] (a₀ a₁ : K) :
    paperMatrix2 a₀ a₁ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else -a₀)
        else (if j = 0 then 1 else a₁ / 2) := by
  rfl

@[simp]
theorem paperMatrix2_zero_zero {K : Type*} [Field K] (a₀ a₁ : K) :
    paperMatrix2 a₀ a₁ 0 0 = 0 := by
  simp [paperMatrix2_def]

@[simp]
theorem paperMatrix2_zero_one {K : Type*} [Field K] (a₀ a₁ : K) :
    paperMatrix2 a₀ a₁ 0 1 = -a₀ := by
  simp [paperMatrix2_def]

@[simp]
theorem paperMatrix2_one_zero {K : Type*} [Field K] (a₀ a₁ : K) :
    paperMatrix2 a₀ a₁ 1 0 = 1 := by
  simp [paperMatrix2_def]

@[simp]
theorem paperMatrix2_one_one {K : Type*} [Field K] (a₀ a₁ : K) :
    paperMatrix2 a₀ a₁ 1 1 = a₁ / 2 := by
  simp [paperMatrix2_def]

/-- **Erratum 1 counterexample**: the printed matrix `paperMatrix2 (1 : ℝ) 2` from Eq. (2.12)
fails Eq. (2.13) (`E^2 - a₁ • E + a₀ • 1 = 0`). -/
theorem paperMatrix2_erratum_witness :
    paperMatrix2 (1 : ℝ) 2 ^ 2 - (2 : ℝ) • paperMatrix2 1 2 +
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Generalized cosine function `g₀(φ; a₀, a₁)` from Eq. (2.14). -/
noncomputable def genTrig2₀ {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ φ : 𝕜) : 𝕜 :=
  (NormedSpace.exp (φ • companion2 a₀ a₁)) 0 0

/-- Definitional unfolding of `genTrig2₀`. -/
theorem genTrig2₀_def {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ φ : 𝕜) :
    genTrig2₀ a₀ a₁ φ = (NormedSpace.exp (φ • companion2 a₀ a₁)) 0 0 := by
  rfl

@[simp]
theorem genTrig2₀_zero {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ : 𝕜) :
    genTrig2₀ a₀ a₁ 0 = 1 := by
  rw [genTrig2₀_def, zero_smul, NormedSpace.exp_zero, Matrix.one_apply_eq]

/-- Generalized sine function `g₁(φ; a₀, a₁)` from Eq. (2.14). -/
noncomputable def genTrig2₁ {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ φ : 𝕜) : 𝕜 :=
  (NormedSpace.exp (φ • companion2 a₀ a₁)) 1 0

/-- Definitional unfolding of `genTrig2₁`. -/
theorem genTrig2₁_def {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ φ : 𝕜) :
    genTrig2₁ a₀ a₁ φ = (NormedSpace.exp (φ • companion2 a₀ a₁)) 1 0 := by
  rfl

@[simp]
theorem genTrig2₁_zero {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ : 𝕜) :
    genTrig2₁ a₀ a₁ 0 = 0 := by
  rw [genTrig2₁_def, zero_smul, NormedSpace.exp_zero, Matrix.one_apply_ne (by decide)]

/-- Generalized Euler formula (Eq. 2.14):
`exp (φ • companion2 a₀ a₁) = g₀ • 1 + g₁ • companion2 a₀ a₁`. -/
theorem exp_companion2_euler {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ φ : 𝕜) :
    NormedSpace.exp (φ • companion2 a₀ a₁) =
      genTrig2₀ a₀ a₁ φ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) +
        genTrig2₁ a₀ a₁ φ • companion2 a₀ a₁ := by
  have haeval : Polynomial.aeval (Matrix.companion 2 (riccatiPoly a₀ a₁)) (C φ * X) =
      φ • companion2 a₀ a₁ := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      companion2_def]
  have h := exp_aeval_companion_eq_sum_col (d := 1)
    (monic_riccatiPoly a₀ a₁) (degree_riccatiPoly a₀ a₁) (C φ * X)
  change NormedSpace.exp (Polynomial.aeval (Matrix.companion 2 (riccatiPoly a₀ a₁)) (C φ * X)) =
    ∑ j : Fin 2,
      (NormedSpace.exp
        (Polynomial.aeval (Matrix.companion 2 (riccatiPoly a₀ a₁)) (C φ * X))) j 0 •
          Matrix.companion 2 (riccatiPoly a₀ a₁) ^ j.1 at h
  rw [haeval, Fin.sum_univ_two] at h
  simpa only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, ← companion2_def, ← genTrig2₀_def,
    ← genTrig2₁_def] using h

/-- Eigenvalue evaluation formula (Eq. 2.15): for any root `x` of `X^2 - a₁ X + a₀`,
`exp (x * φ) = x * g₁(φ) + g₀(φ)`. -/
theorem exp_root_eq_genTrig2 {𝕜 : Type*} [RCLike 𝕜] {a₀ a₁ x : 𝕜}
    (hx : (riccatiPoly a₀ a₁).IsRoot x) (φ : 𝕜) :
    NormedSpace.exp (x * φ) = x * genTrig2₁ a₀ a₁ φ + genTrig2₀ a₀ a₁ φ := by
  have haeval : Polynomial.aeval (Matrix.companion 2 (riccatiPoly a₀ a₁)) (C φ * X) =
      φ • companion2 a₀ a₁ := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      companion2_def]
  have h := sum_exp_aeval_companion_mul_root_pow (d := 1)
    (monic_riccatiPoly a₀ a₁) (degree_riccatiPoly a₀ a₁) hx (C φ * X)
  change ∑ j : Fin 2,
      (NormedSpace.exp
        (Polynomial.aeval (Matrix.companion 2 (riccatiPoly a₀ a₁)) (C φ * X))) j 0 *
          x ^ j.1 =
    NormedSpace.exp ((C φ * X).eval x) at h
  rw [haeval, Fin.sum_univ_two, eval_mul, eval_C, eval_X, mul_comm φ x] at h
  rw [← h]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, ← genTrig2₀_def,
    ← genTrig2₁_def]
  ring

/-- Derivative of `genTrig2₁` (first identity of Eq. 2.16):
`d/dφ g₁(φ) = g₀(φ) + a₁ * g₁(φ)`. -/
theorem hasDerivAt_genTrig2₁ {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ φ : 𝕜) :
    HasDerivAt (genTrig2₁ a₀ a₁) (genTrig2₀ a₀ a₁ φ + a₁ * genTrig2₁ a₀ a₁ φ) φ := by
  have h := hasDerivAt_exp_smul_apply (companion2 a₀ a₁) φ 1 0
  have hfn : (fun t ↦ (NormedSpace.exp (t • companion2 a₀ a₁)) 1 0) = genTrig2₁ a₀ a₁ :=
    funext fun t ↦ (genTrig2₁_def a₀ a₁ t).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two, companion2_one_zero, companion2_one_one,
    ← genTrig2₀_def, ← genTrig2₁_def, one_mul]

/-- Derivative of `genTrig2₀` (second identity of Eq. 2.16):
`d/dφ g₀(φ) = -a₀ * g₁(φ)`. -/
theorem hasDerivAt_genTrig2₀ {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ φ : 𝕜) :
    HasDerivAt (genTrig2₀ a₀ a₁) (-a₀ * genTrig2₁ a₀ a₁ φ) φ := by
  have h := hasDerivAt_exp_smul_apply (companion2 a₀ a₁) φ 0 0
  have hfn : (fun t ↦ (NormedSpace.exp (t • companion2 a₀ a₁)) 0 0) = genTrig2₀ a₀ a₁ :=
    funext fun t ↦ (genTrig2₀_def a₀ a₁ t).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two, companion2_zero_zero, companion2_zero_one,
    ← genTrig2₁_def, zero_mul, zero_add]

/-- Exponential ratio of root evaluations (Eq. 2.17):
`exp ((x₂ - x₁) * φ) = (x₂ * g₁(φ) + g₀(φ)) / (x₁ * g₁(φ) + g₀(φ))`. -/
theorem exp_diff_eq_ratio_genTrig2 {𝕜 : Type*} [RCLike 𝕜] {a₀ a₁ x₁ x₂ : 𝕜}
    (hx₁ : (riccatiPoly a₀ a₁).IsRoot x₁) (hx₂ : (riccatiPoly a₀ a₁).IsRoot x₂) (φ : 𝕜) :
    x₁ * genTrig2₁ a₀ a₁ φ + genTrig2₀ a₀ a₁ φ ≠ 0 ∧
      NormedSpace.exp ((x₂ - x₁) * φ) =
        (x₂ * genTrig2₁ a₀ a₁ φ + genTrig2₀ a₀ a₁ φ) /
          (x₁ * genTrig2₁ a₀ a₁ φ + genTrig2₀ a₀ a₁ φ) := by
  have h1 := exp_root_eq_genTrig2 hx₁ φ
  have h2 := exp_root_eq_genTrig2 hx₂ φ
  have hne : x₁ * genTrig2₁ a₀ a₁ φ + genTrig2₀ a₀ a₁ φ ≠ 0 := by
    rw [← h1]
    exact normedExp_ne_zero (x₁ * φ)
  refine ⟨hne, ?_⟩
  rw [← h1, ← h2, sub_mul, sub_eq_add_neg, NormedSpace.exp_add, NormedSpace.exp_neg,
    div_eq_mul_inv]

/-- Quotient representation in terms of `D = g₀ / g₁` (Eq. 2.18) when `g₁(φ) ≠ 0`. -/
theorem exp_diff_eq_ratio_genTrig2_div {𝕜 : Type*} [RCLike 𝕜] {a₀ a₁ x₁ x₂ φ : 𝕜}
    (hx₁ : (riccatiPoly a₀ a₁).IsRoot x₁) (hx₂ : (riccatiPoly a₀ a₁).IsRoot x₂)
    (hg₁ : genTrig2₁ a₀ a₁ φ ≠ 0) :
    let D : 𝕜 := genTrig2₀ a₀ a₁ φ / genTrig2₁ a₀ a₁ φ
    x₁ + D ≠ 0 ∧ NormedSpace.exp ((x₂ - x₁) * φ) = (x₂ + D) / (x₁ + D) := by
  intro D
  have h := exp_diff_eq_ratio_genTrig2 hx₁ hx₂ φ
  have h1ne : x₁ + D ≠ 0 := by
    intro h0
    apply h.1
    have hmul : (x₁ + D) * genTrig2₁ a₀ a₁ φ = 0 := by rw [h0, zero_mul]
    dsimp only [D] at hmul
    rwa [add_mul, div_mul_cancel₀ _ hg₁] at hmul
  refine ⟨h1ne, ?_⟩
  rw [h.2]
  dsimp only [D]
  field_simp [hg₁]

/-- Differential equation for the cotangent-like ratio `D = g₀ / g₁` (Eq. 2.19):
`dD/dφ = -(D^2 + a₁ * D + a₀)`. -/
theorem hasDerivAt_genTrig2_ratio {𝕜 : Type*} [RCLike 𝕜] {a₀ a₁ φ : 𝕜}
    (hg₁ : genTrig2₁ a₀ a₁ φ ≠ 0) :
    HasDerivAt (fun t ↦ genTrig2₀ a₀ a₁ t / genTrig2₁ a₀ a₁ t)
      (-((genTrig2₀ a₀ a₁ φ / genTrig2₁ a₀ a₁ φ) ^ 2 +
        a₁ * (genTrig2₀ a₀ a₁ φ / genTrig2₁ a₀ a₁ φ) + a₀)) φ := by
  refine ((hasDerivAt_genTrig2₀ a₀ a₁ φ).div (hasDerivAt_genTrig2₁ a₀ a₁ φ) hg₁).congr_deriv ?_
  field_simp [hg₁]
  ring

/-- Ordinary Riccati ODE for `u = -g₀ / g₁` (Eq. 2.20):
`du/dφ = u^2 - a₁ * u + a₀`. -/
theorem hasDerivAt_neg_genTrig2_ratio {𝕜 : Type*} [RCLike 𝕜] {a₀ a₁ φ : 𝕜}
    (hg₁ : genTrig2₁ a₀ a₁ φ ≠ 0) :
    HasDerivAt (fun t ↦ -(genTrig2₀ a₀ a₁ t / genTrig2₁ a₀ a₁ t))
      ((-(genTrig2₀ a₀ a₁ φ / genTrig2₁ a₀ a₁ φ)) ^ 2 -
        a₁ * (-(genTrig2₀ a₀ a₁ φ / genTrig2₁ a₀ a₁ φ)) + a₀) φ := by
  refine (hasDerivAt_genTrig2_ratio hg₁).neg.congr_deriv ?_
  ring

private lemma exp_add_smul_companion2 {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ a b : 𝕜) :
    NormedSpace.exp ((a + b) • companion2 a₀ a₁) =
      (genTrig2₀ a₀ a₁ a * genTrig2₀ a₀ a₁ b -
          a₀ * genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b) •
        (1 : Matrix (Fin 2) (Fin 2) 𝕜) +
      (genTrig2₁ a₀ a₁ a * genTrig2₀ a₀ a₁ b + genTrig2₀ a₀ a₁ a * genTrig2₁ a₀ a₁ b +
          a₁ * genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b) •
        companion2 a₀ a₁ := by
  have hcomm : Commute (a • companion2 a₀ a₁) (b • companion2 a₀ a₁) :=
    ((Commute.refl (companion2 a₀ a₁)).smul_left a).smul_right b
  rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm, exp_companion2_euler, exp_companion2_euler]
  have hsq : companion2 a₀ a₁ ^ 2 =
      a₁ • companion2 a₀ a₁ - a₀ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    have h0 := companion2_sq_sub_add a₀ a₁
    calc companion2 a₀ a₁ ^ 2 =
          (companion2 a₀ a₁ ^ 2 - a₁ • companion2 a₀ a₁ +
            a₀ • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) + a₁ • companion2 a₀ a₁ -
            a₀ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by abel
      _ = a₁ • companion2 a₀ a₁ - a₀ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by rw [h0, zero_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq]
  rw [hsq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Addition formula for `genTrig2₀` (first identity of Eq. 2.21):
`g₀(a + b) = g₀(a) g₀(b) - a₀ g₁(a) g₁(b)`. -/
theorem genTrig2₀_add {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ a b : 𝕜) :
    genTrig2₀ a₀ a₁ (a + b) =
      genTrig2₀ a₀ a₁ a * genTrig2₀ a₀ a₁ b - a₀ * genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b := by
  have h := congrFun (congrFun (exp_add_smul_companion2 a₀ a₁ a b) 0) 0
  simpa [← genTrig2₀_def] using h

/-- Addition formula for `genTrig2₁` (second identity of Eq. 2.21):
`g₁(a + b) = g₁(a) g₀(b) + g₀(a) g₁(b) + a₁ g₁(a) g₁(b)`. -/
theorem genTrig2₁_add {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ a b : 𝕜) :
    genTrig2₁ a₀ a₁ (a + b) =
      genTrig2₁ a₀ a₁ a * genTrig2₀ a₀ a₁ b + genTrig2₀ a₀ a₁ a * genTrig2₁ a₀ a₁ b +
        a₁ * genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b := by
  have h := congrFun (congrFun (exp_add_smul_companion2 a₀ a₁ a b) 1) 0
  simpa [← genTrig2₁_def] using h

/-- Ratio addition formula for `g₀ / g₁` (third identity of Eq. 2.21). -/
theorem genTrig2_ratio_add {𝕜 : Type*} [RCLike 𝕜] (a₀ a₁ a b : 𝕜) :
    genTrig2₀ a₀ a₁ (a + b) / genTrig2₁ a₀ a₁ (a + b) =
      (genTrig2₀ a₀ a₁ a * genTrig2₀ a₀ a₁ b - a₀ * genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b) /
        (genTrig2₁ a₀ a₁ a * genTrig2₀ a₀ a₁ b + genTrig2₀ a₀ a₁ a * genTrig2₁ a₀ a₁ b +
          a₁ * genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b) := by
  rw [genTrig2₀_add, genTrig2₁_add]

/-- Summation formula (Eq. 2.22) for `u(t) = -g₀(t) / g₁(t)` recovered directly from the
companion-matrix addition laws. -/
theorem genTrig2_riccati_add {𝕜 : Type*} [RCLike 𝕜] {a₀ a₁ a b : 𝕜}
    (ha : genTrig2₁ a₀ a₁ a ≠ 0) (hb : genTrig2₁ a₀ a₁ b ≠ 0)
    (hab : genTrig2₁ a₀ a₁ (a + b) ≠ 0) :
    let u : 𝕜 → 𝕜 := fun t ↦ -(genTrig2₀ a₀ a₁ t / genTrig2₁ a₀ a₁ t)
    u a + u b - a₁ ≠ 0 ∧ u (a + b) = (u a * u b - a₀) / (u a + u b - a₁) := by
  intro u
  have hden_eq : u a + u b - a₁ = -(genTrig2₁ a₀ a₁ (a + b)) /
      (genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b) := by
    dsimp only [u]
    rw [genTrig2₁_add]
    field_simp [ha, hb]
    ring
  have hden_ne : u a + u b - a₁ ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero (neg_ne_zero.mpr hab) (mul_ne_zero ha hb)
  refine ⟨hden_ne, ?_⟩
  have hnum_eq : u a * u b - a₀ =
      (genTrig2₀ a₀ a₁ a * genTrig2₀ a₀ a₁ b - a₀ * genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b) /
        (genTrig2₁ a₀ a₁ a * genTrig2₁ a₀ a₁ b) := by
    dsimp only [u]
    field_simp [ha, hb]
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ (mul_ne_zero ha hb), div_neg,
    ← genTrig2₀_add]

end CompanionMatrix2

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- On `(a₀, a₁) = (-1, 0)` over `ℝ`, `genTrig2₀ (-1) 0 φ = Real.cosh φ`. -/
theorem genTrig2₀_neg_one_zero (φ : ℝ) :
    genTrig2₀ (-1 : ℝ) 0 φ = Real.cosh φ := by
  have hr1 : (riccatiPoly (-1 : ℝ) 0).IsRoot 1 := by simp
  have hr2 : (riccatiPoly (-1 : ℝ) 0).IsRoot (-1) := by simp
  have h1 := exp_root_eq_genTrig2 hr1 φ
  have h2 := exp_root_eq_genTrig2 hr2 φ
  rw [← Real.exp_eq_exp_ℝ] at h1 h2
  simp only [one_mul, neg_one_mul] at h1 h2
  rw [Real.cosh_eq]
  linarith

/-- On `(a₀, a₁) = (-1, 0)` over `ℝ`, `genTrig2₁ (-1) 0 φ = Real.sinh φ`. -/
theorem genTrig2₁_neg_one_zero (φ : ℝ) :
    genTrig2₁ (-1 : ℝ) 0 φ = Real.sinh φ := by
  have hr1 : (riccatiPoly (-1 : ℝ) 0).IsRoot 1 := by simp
  have hr2 : (riccatiPoly (-1 : ℝ) 0).IsRoot (-1) := by simp
  have h1 := exp_root_eq_genTrig2 hr1 φ
  have h2 := exp_root_eq_genTrig2 hr2 φ
  rw [← Real.exp_eq_exp_ℝ] at h1 h2
  simp only [one_mul, neg_one_mul] at h1 h2
  rw [Real.sinh_eq]
  linarith

/-- Simultaneous non-vacuity witness on `(a₀, a₁) = (-1, 0)` over `ℝ`: `genTrig2₁ (-1) 0 1 ≠ 0`
and `genTrig2₁ (-1) 0 (1 + 1) ≠ 0`, `u(t) = -genTrig2₀ / genTrig2₁` satisfies both the Riccati
ODE and its addition formula, the invariant holds at `φ = 1`, and Eq. (2.5) holds on `[2, 3]`. -/
theorem ordinaryRiccati_nonvacuity_neg_one_zero :
    genTrig2₁ (-1 : ℝ) 0 1 ≠ 0 ∧
      genTrig2₁ (-1 : ℝ) 0 (1 + 1) ≠ 0 ∧
      (let u : ℝ → ℝ := fun t ↦ -(genTrig2₀ (-1 : ℝ) 0 t / genTrig2₁ (-1 : ℝ) 0 t)
       HasDerivAt u (u 1 ^ 2 - 0 * u 1 + (-1)) 1 ∧
         HasDerivAt (fun t ↦ ((u t - 1) / (u t - (-1))) * NormedSpace.exp (-(1 - (-1)) * t))
           0 1 ∧
         u 1 + u 1 - 0 ≠ 0 ∧
         u (1 + 1) = (u 1 * u 1 - (-1)) / (u 1 + u 1 - 0)) ∧
      ∫ x in (2 : ℝ)..3, (x ^ 2 - 0 * x + (-1))⁻¹ =
        ((1 : ℝ) - (-1))⁻¹ * (Real.log ((3 - 1) / (3 - (-1))) -
          Real.log ((2 - 1) / (2 - (-1)))) := by
  have hg1 : genTrig2₁ (-1 : ℝ) 0 1 ≠ 0 := by
    rw [genTrig2₁_neg_one_zero]
    exact Real.sinh_ne_zero.mpr one_ne_zero
  have hg2 : genTrig2₁ (-1 : ℝ) 0 (1 + 1) ≠ 0 := by
    rw [genTrig2₁_neg_one_zero]
    exact Real.sinh_ne_zero.mpr (by norm_num)
  refine ⟨hg1, hg2, ?_, ?_⟩
  · dsimp only
    have hode := hasDerivAt_neg_genTrig2_ratio (a₀ := (-1 : ℝ)) (a₁ := 0) (φ := 1) hg1
    have hadd := genTrig2_riccati_add (a₀ := (-1 : ℝ)) (a₁ := 0) (a := 1) (b := 1) hg1 hg1 hg2
    have hne_neg1 : -(genTrig2₀ (-1 : ℝ) 0 1 / genTrig2₁ (-1 : ℝ) 0 1) ≠ (-1 : ℝ) := by
      rw [genTrig2₀_neg_one_zero, genTrig2₁_neg_one_zero, ← Real.coth_def]
      have hcoth := Real.one_lt_coth_of_pos (x := (1 : ℝ)) zero_lt_one
      linarith
    have hinv := riccati_ode_invariant_hasDerivAt (x₁ := (1 : ℝ)) (x₂ := -1)
      hode rfl (by norm_num) (by norm_num) hne_neg1
    exact ⟨hode, hinv, hadd.1, hadd.2⟩
  · have h1_notMem : (1 : ℝ) ∉ Set.uIcc 2 3 := by
      rw [Set.uIcc_of_le (by norm_num)]
      norm_num
    have hm1_notMem : (-1 : ℝ) ∉ Set.uIcc 2 3 := by
      rw [Set.uIcc_of_le (by norm_num)]
      norm_num
    exact intervalIntegral_riccati_of_pos (a₀ := (-1 : ℝ)) (a₁ := 0) (x₁ := 1) (x₂ := -1)
      (by norm_num) (by norm_num) (by norm_num) h1_notMem hm1_notMem (by norm_num) (by norm_num)

/-- Non-vacuity witness for the real hyperbolic cotangent parameterization (Eq. 2.7) on
`(x₁, x₂) = (2, 1)` with `φ₀ = Real.log 2` and `φ = Real.log 3`. -/
theorem ordinaryRiccati_coth_nonvacuity :
    (3 : ℝ) = (2 - 1) * Real.coth ((2 - 1) * Real.log 2 / 2) ∧
      ((1 : ℝ) * Real.exp ((2 - 1) * Real.log 3) - 2) /
          (Real.exp ((2 - 1) * Real.log 3) - 1) =
        (1 / 2) * (2 - 1) * Real.coth ((2 - 1) * Real.log 2 / 2) -
          (1 / 2) * (2 - 1) * Real.coth ((2 - 1) * Real.log 3 / 2) := by
  have hφ₀ : Real.exp (((2 : ℝ) - 1) * Real.log 2) = 2 / 1 := by
    norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hφ : Real.exp (((2 : ℝ) - 1) * Real.log 3) ≠ 1 := by
    norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  exact ⟨riccati_coth_coeff (by norm_num) (by norm_num) (by norm_num) hφ₀,
    riccati_eq_coth_diff (by norm_num) (by norm_num) hφ₀ hφ⟩

end NonVacuity

end Papers.arxiv_1210_2228

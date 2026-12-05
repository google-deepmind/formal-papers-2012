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

public import Papers.arxiv_1210_2228.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cubic Riccati-Abel Equation, Polynomial Semigroup Property, and Summation Formula

Formalization of Section 3 (Eqs. 3.1–3.21, Lemma 3.1, Corollary 3.2, Theorem 3.3) of
`main.tex` (`arXiv:1210.2228v1`), proven under standard Lean axioms.

## Main declarations

* `riccatiAbel_partial_fraction`, `riccatiAbel_log_ratio_pos`, `intervalIntegral_riccatiAbel`,
  `riccatiAbel_integral_eq_sub`, `erratum_3_2_counterexample`: partial fractions, logarithmic
  quadrature, ODE integral identity, and sign counterexample for Eq. (3.2).
* `riccatiAbel_logDeriv_identity`, `riccatiAbel_prod_rpow_eq_div_rpow`,
  `riccatiAbel_hasDerivAt_iff_invariant_hasDerivAt`, `riccatiAbel_real_invariant_hasDerivAt`,
  `riccatiAbel_invariant_eq_const_of_ode`, `riccatiAbel_ode_of_real_invariant`,
  `riccatiAbel_invariant_initial_zero`: algebraic first integral equivalence and initial-value
  specialization on positive real domains.
* `lemma_3_1_polynomial_prod_mod`, `lemma_3_1_unique`, `normalizedProdMod`,
  `corollary_3_2_monic_fraction_semigroup`, `cor3_2_degenerate_coeff_zero`: polynomial reduction
  modulo a monic degree-`(n + 1)` polynomial, semigroup law for monic fractions, and sharpness
  witness.
* `vieta_ratio_eq_quad`, `cubic_root_pow_three`, `cubic_root_pow_four`, `riccatiAbelDenom`,
  `riccatiAbelNumR`, `riccatiAbelNumW`, `riccatiAbelAdd`, `quad_prod_mod_riccatiAbelPoly`,
  `theorem_3_3_riccatiAbel_summation`, `theorem_3_3_invariant_add`, `riccatiAbel_vieta_invariant`,
  `paperRiccatiAbelAdd`, `erratum_3_3_counterexample`: repaired summation law for quadratic
  coefficient pairs `(t, s) ⊕ (v, u) = (r, w)` and counterexample to the printed formulas.

## Source correspondence

Formalizes `main.tex` lines 318–562 (Section 3):
§3.1 (Eqs. 3.1–3.10), §3.2 (Lemma 3.1, Corollary 3.2), and §3.3 (Eqs. 3.11–3.21, Theorem 3.3).

## Formalization Notes

See `README.md#formalization-notes` for Erratum 2 (Eq. 3.2 sign) and Erratum 3
(Theorem 3.3 / Eq. 3.17 / Eq. 3.20 / `x^4` reduction coefficients).
-/

public section

open Polynomial

namespace Papers.arxiv_1210_2228

section RiccatiAbelIntegration

/-- Partial fraction expansion of `(x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀)⁻¹` in terms of distinct
roots `x₁, x₂, x₃` and `vandermondeCubic x₁ x₂ x₃`. -/
theorem riccatiAbel_partial_fraction {K : Type*} [Field K] {a₀ a₁ a₂ x₁ x₂ x₃ x : K}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hx : x ∉ ({x₁, x₂, x₃} : Set K)) :
    (x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀)⁻¹ =
      ((x₃ - x₂) / vandermondeCubic x₁ x₂ x₃) * (x - x₁)⁻¹ +
        ((x₁ - x₃) / vandermondeCubic x₁ x₂ x₃) * (x - x₂)⁻¹ +
        ((x₂ - x₁) / vandermondeCubic x₁ x₂ x₃) * (x - x₃)⁻¹ := by
  have hx' : x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ x₃ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx
  have hV : vandermondeCubic x₁ x₂ x₃ ≠ 0 := vandermondeCubic_ne_zero h₁₂ h₂₃ h₁₃
  rw [show x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀ = (x - x₁) * (x - x₂) * (x - x₃) by
    rw [h₂, h₁, h₀]; ring]
  field_simp [hV, sub_ne_zero.mpr hx'.1, sub_ne_zero.mpr hx'.2.1, sub_ne_zero.mpr hx'.2.2]
  rw [vandermondeCubic_def]; ring

private lemma notMem_uIcc_sub_zero {w u c : ℝ} (hc : c ∉ Set.uIcc w u) :
    (0 : ℝ) ∉ Set.uIcc (w - c) (u - c) := by
  simp only [Set.mem_uIcc]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hc <;> simp only [Set.mem_uIcc]
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Positivity of `(u - c) / (w - c)` when `c` lies outside `Set.uIcc w u`. -/
theorem riccatiAbel_log_ratio_pos {w u c : ℝ} (hc : c ∉ Set.uIcc w u) :
    0 < (u - c) / (w - c) := by
  rcases lt_or_gt_of_ne (show w ≠ c from fun h ↦ hc (h ▸ Set.left_mem_uIcc)) with hw | hw
  · exact div_pos_of_neg_of_neg (sub_neg.mpr <| lt_of_not_ge fun hcu ↦
      hc (Set.mem_uIcc.mpr (Or.inl ⟨hw.le, hcu⟩))) (sub_neg.mpr hw)
  · exact div_pos (sub_pos.mpr <| lt_of_not_ge fun huc ↦
      hc (Set.mem_uIcc.mpr (Or.inr ⟨huc, hw.le⟩))) (sub_pos.mpr hw)

private lemma intervalIntegral_inv_sub_eq_log {w u c : ℝ} (hc : c ∉ Set.uIcc w u) :
    (∫ x in w..u, (x - c)⁻¹) = Real.log ((u - c) / (w - c)) := by
  rw [intervalIntegral.integral_comp_sub_right (f := fun y : ℝ ↦ y⁻¹) c]
  exact integral_inv (notMem_uIcc_sub_zero hc)

private lemma intervalIntegrable_inv_sub {w u c : ℝ} (hc : c ∉ Set.uIcc w u) :
    IntervalIntegrable (fun x : ℝ ↦ (x - c)⁻¹) MeasureTheory.volume w u :=
  intervalIntegral.intervalIntegrable_inv (fun _ hx ↦ sub_ne_zero.mpr fun h ↦ hc (h ▸ hx))
    (continuous_id.sub continuous_const).continuousOn

/-- Logarithmic quadrature formula for the reciprocal cubic with three distinct real roots
lying outside `Set.uIcc w u`. -/
theorem intervalIntegral_riccatiAbel {a₀ a₁ a₂ x₁ x₂ x₃ w u : ℝ}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hx₁ : x₁ ∉ Set.uIcc w u) (hx₂ : x₂ ∉ Set.uIcc w u) (hx₃ : x₃ ∉ Set.uIcc w u) :
    (∫ x in w..u, (x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀)⁻¹) =
      ((x₃ - x₂) / vandermondeCubic x₁ x₂ x₃) * Real.log ((u - x₁) / (w - x₁)) +
        ((x₁ - x₃) / vandermondeCubic x₁ x₂ x₃) * Real.log ((u - x₂) / (w - x₂)) +
        ((x₂ - x₁) / vandermondeCubic x₁ x₂ x₃) * Real.log ((u - x₃) / (w - x₃)) := by
  let V := vandermondeCubic x₁ x₂ x₃
  have hcongr : Set.EqOn (fun x : ℝ ↦ (x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀)⁻¹)
      (fun x ↦ (((x₃ - x₂) / V) * (x - x₁)⁻¹ + ((x₁ - x₃) / V) * (x - x₂)⁻¹) +
        ((x₂ - x₁) / V) * (x - x₃)⁻¹) (Set.uIcc w u) := fun x hx ↦
    riccatiAbel_partial_fraction h₂ h₁ h₀ h₁₂ h₂₃ h₁₃ (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hx₁ (h ▸ hx), fun h ↦ hx₂ (h ▸ hx), fun h ↦ hx₃ (h ▸ hx)⟩)
  have hi₁ := (intervalIntegrable_inv_sub hx₁).const_mul ((x₃ - x₂) / V)
  have hi₂ := (intervalIntegrable_inv_sub hx₂).const_mul ((x₁ - x₃) / V)
  have hi₃ := (intervalIntegrable_inv_sub hx₃).const_mul ((x₂ - x₁) / V)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
    intervalIntegral.integral_add hi₁ hi₂]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral_inv_sub_eq_log hx₁,
    intervalIntegral_inv_sub_eq_log hx₂, intervalIntegral_inv_sub_eq_log hx₃]; rfl

/-- Repaired quadrature identity for solutions `u_fn` of the cubic Riccati-Abel ODE with
nonvanishing derivative on `Set.uIcc φ₁ φ₂`: the integral equals `φ₂ - φ₁`. -/
theorem riccatiAbel_integral_eq_sub {a₀ a₁ a₂ φ₁ φ₂ : ℝ} {u_fn : ℝ → ℝ}
    (hu : ∀ t ∈ Set.uIcc φ₁ φ₂,
      HasDerivAt u_fn ((u_fn t) ^ 3 - a₂ * (u_fn t) ^ 2 + a₁ * u_fn t - a₀) t)
    (hne : ∀ t ∈ Set.uIcc φ₁ φ₂,
      (u_fn t) ^ 3 - a₂ * (u_fn t) ^ 2 + a₁ * u_fn t - a₀ ≠ 0) :
    (∫ x in u_fn φ₁..u_fn φ₂, (x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀)⁻¹) = φ₂ - φ₁ := by
  have hu_cont : ContinuousOn u_fn (Set.uIcc φ₁ φ₂) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn
      (fun t ↦ (u_fn t) ^ 3 - a₂ * (u_fn t) ^ 2 + a₁ * u_fn t - a₀) (Set.uIcc φ₁ φ₂) :=
    (((hu_cont.pow 3).sub (continuousOn_const.mul (hu_cont.pow 2))).add
      (continuousOn_const.mul hu_cont)).sub continuousOn_const
  have hg_cont : ContinuousOn (fun x ↦ (x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀)⁻¹)
      (u_fn '' Set.uIcc φ₁ φ₂) := ContinuousOn.inv₀
    ((((continuousOn_id.pow 3).sub (continuousOn_const.mul (continuousOn_id.pow 2))).add
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_const)
    (by rintro y ⟨t, ht, rfl⟩; exact hne t ht)
  rw [← intervalIntegral.integral_comp_mul_deriv' hu hf'_cont hg_cont,
    intervalIntegral.integral_congr (f := fun t ↦
      ((fun x ↦ (x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀)⁻¹) ∘ u_fn) t *
        ((u_fn t) ^ 3 - a₂ * (u_fn t) ^ 2 + a₁ * u_fn t - a₀))
      (g := fun _ ↦ (1 : ℝ)) (fun t ht ↦ inv_mul_cancel₀ (hne t ht)),
    integral_one]

/-- Sign counterexample for direct cubic integration: for `(a₀, a₁, a₂) = (0, 0, 0)`,
`u_fn t = (-2 * t) ^ (-(1/2))` solves `u' = u ^ 3` on `Set.Icc (-2) (-1/2)`, yet the integral
from `u_fn (-2)` to `u_fn (-1/2)` equals `3 / 2 ≠ (-2) - (-1 / 2)`. -/
theorem erratum_3_2_counterexample :
    let u_fn : ℝ → ℝ := fun t ↦ (-2 * t) ^ (-(1 / 2 : ℝ))
    (∀ t ∈ Set.Icc (-2 : ℝ) (-1 / 2), HasDerivAt u_fn (u_fn t ^ 3) t ∧ u_fn t ^ 3 ≠ 0) ∧
      (∫ x in u_fn (-2)..u_fn (-1 / 2), (x ^ 3)⁻¹) = (3 / 2 : ℝ) ∧
      (∫ x in u_fn (-2)..u_fn (-1 / 2), (x ^ 3)⁻¹) ≠ (-2 : ℝ) - (-1 / 2 : ℝ) := by
  let u_fn : ℝ → ℝ := fun t ↦ (-2 * t) ^ (-(1 / 2 : ℝ))
  have hode : ∀ t ∈ Set.Icc (-2 : ℝ) (-1 / 2),
      HasDerivAt u_fn (u_fn t ^ 3) t ∧ u_fn t ^ 3 ≠ 0 := fun t ht ↦ by
    have ht_pos : 0 < -2 * t := by linarith [ht.1, ht.2]
    have hpow : (-2) * (-(1 / 2 : ℝ)) * (-2 * t) ^ (-(1 / 2 : ℝ) - 1) = u_fn t ^ 3 := by
      rw [show (-2 : ℝ) * (-(1 / 2 : ℝ)) = 1 by norm_num, one_mul,
        show (-(1 / 2 : ℝ) - 1 : ℝ) = (-(1 / 2 : ℝ)) * (3 : ℕ) by norm_num,
        Real.rpow_mul ht_pos.le, Real.rpow_natCast]
    exact ⟨hpow ▸ (by simpa using (hasDerivAt_id t).const_mul (-2 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl ht_pos.ne'),
      pow_ne_zero 3 (Real.rpow_pos_of_pos ht_pos _).ne'⟩
  have hu_left : u_fn (-2) = (1 / 2 : ℝ) := by
    dsimp [u_fn]; rw [show (-2 : ℝ) * (-2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hu_right : u_fn (-1 / 2) = (1 : ℝ) := by
    dsimp [u_fn]; rw [show (-2 : ℝ) * (-1 / 2 : ℝ) = 1 by norm_num, Real.one_rpow]
  have hint : (∫ x in u_fn (-2)..u_fn (-1 / 2), (x ^ 3)⁻¹) = (3 / 2 : ℝ) := by
    rw [hu_left, hu_right]
    let F : ℝ → ℝ := fun x ↦ -(2 * x ^ 2)⁻¹
    have hF : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt F ((x ^ 3)⁻¹) x := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      convert ((((hasDerivAt_id x).pow 2).const_mul (2 : ℝ)).inv
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))).neg using 1
      · ext y; simp [F, mul_comm]
      · simp; field_simp [hx0]
    have hi : IntervalIntegrable (fun x : ℝ ↦ (x ^ 3)⁻¹) MeasureTheory.volume (1 / 2) 1 :=
      intervalIntegral.intervalIntegrable_inv (fun x hx ↦ pow_ne_zero 3 (by
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx; linarith [hx.1]))
        (continuous_pow 3).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]; norm_num [F]
  exact ⟨hode, hint, by rw [hint]; norm_num⟩

/-- Algebraic logarithmic-derivative equivalence for the cubic Riccati-Abel ODE over any field. -/
theorem riccatiAbel_logDeriv_identity {K : Type*} [Field K] {a₀ a₁ a₂ x₁ x₂ x₃ u u' : K}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hu : u ∉ ({x₁, x₂, x₃} : Set K)) :
    (x₃ - x₂) * (u' / (u - x₁)) + (x₁ - x₃) * (u' / (u - x₂)) +
        (x₂ - x₁) * (u' / (u - x₃)) = vandermondeCubic x₁ x₂ x₃ ↔
      u' = u ^ 3 - a₂ * u ^ 2 + a₁ * u - a₀ := by
  have hx' : u ≠ x₁ ∧ u ≠ x₂ ∧ u ≠ x₃ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hu
  have hV : vandermondeCubic x₁ x₂ x₃ ≠ 0 := vandermondeCubic_ne_zero h₁₂ h₂₃ h₁₃
  have hp_ne : u ^ 3 - a₂ * u ^ 2 + a₁ * u - a₀ ≠ 0 := by
    rw [show u ^ 3 - a₂ * u ^ 2 + a₁ * u - a₀ = (u - x₁) * (u - x₂) * (u - x₃) by
      rw [h₂, h₁, h₀]; ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx'.1) (sub_ne_zero.mpr hx'.2.1))
      (sub_ne_zero.mpr hx'.2.2)
  have hmul := congrArg (fun z ↦ vandermondeCubic x₁ x₂ x₃ * u' * z)
    (riccatiAbel_partial_fraction h₂ h₁ h₀ h₁₂ h₂₃ h₁₃ hu)
  rw [show (x₃ - x₂) * (u' / (u - x₁)) + (x₁ - x₃) * (u' / (u - x₂)) +
      (x₂ - x₁) * (u' / (u - x₃)) =
      vandermondeCubic x₁ x₂ x₃ * (u' * (u ^ 3 - a₂ * u ^ 2 + a₁ * u - a₀)⁻¹) by
    rw [← mul_assoc (vandermondeCubic x₁ x₂ x₃) u', hmul]; field_simp [hV]]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_inv_cancel₀ hp_ne, mul_one]⟩
  have h1 : u' * (u ^ 3 - a₂ * u ^ 2 + a₁ * u - a₀)⁻¹ = 1 :=
    mul_left_cancel₀ hV (by simpa [mul_one] using h)
  rw [← mul_one u', ← inv_mul_cancel₀ hp_ne, ← mul_assoc, h1, one_mul]

/-- Equivalence between the symmetric three-factor power invariant and its two-ratio fractional
form on positive real differences. -/
theorem riccatiAbel_prod_rpow_eq_div_rpow {x₁ x₂ x₃ y : ℝ}
    (hy₁ : 0 < y - x₁) (hy₂ : 0 < y - x₂) (hy₃ : 0 < y - x₃) :
    (y - x₁) ^ (x₃ - x₂) * (y - x₂) ^ (x₁ - x₃) * (y - x₃) ^ (x₂ - x₁) =
      ((y - x₁) / (y - x₃)) ^ (x₃ - x₂) * ((y - x₂) / (y - x₃)) ^ (x₁ - x₃) := by
  rw [Real.div_rpow hy₁.le hy₃.le, Real.div_rpow hy₂.le hy₃.le,
    show (x₂ - x₁ : ℝ) = -((x₃ - x₂) + (x₁ - x₃)) by ring, Real.rpow_neg hy₃.le,
    Real.rpow_add hy₃]
  field_simp [(Real.rpow_pos_of_pos hy₃ _).ne']

private lemma hasDerivAt_div_rpow {c₁ c₃ p y : ℝ} (hy₁ : 0 < y - c₁) (hy₃ : 0 < y - c₃) :
    HasDerivAt (fun z : ℝ ↦ ((z - c₁) / (z - c₃)) ^ p)
      (((y - c₁) / (y - c₃)) ^ p * (p * ((y - c₁)⁻¹ - (y - c₃)⁻¹))) y := by
  have hq_pos : 0 < (y - c₁) / (y - c₃) := div_pos hy₁ hy₃
  have hq : HasDerivAt (fun z : ℝ ↦ (z - c₁) / (z - c₃)) ((c₁ - c₃) / (y - c₃) ^ 2) y :=
    (show (1 * (y - c₃) - (y - c₁) * 1) / (y - c₃) ^ 2 = (c₁ - c₃) / (y - c₃) ^ 2 by ring) ▸
      ((hasDerivAt_id y).sub_const c₁).div ((hasDerivAt_id y).sub_const c₃) hy₃.ne'
  refine (show (c₁ - c₃) / (y - c₃) ^ 2 * p * ((y - c₁) / (y - c₃)) ^ (p - 1) =
      ((y - c₁) / (y - c₃)) ^ p * (p * ((y - c₁)⁻¹ - (y - c₃)⁻¹)) by
    rw [Real.rpow_sub hq_pos, Real.rpow_one]; field_simp [hy₁.ne', hy₃.ne']; ring) ▸
    hq.rpow_const (p := p) (Or.inl hq_pos.ne')

private lemma hasDerivAt_invariant_fn {a₀ a₁ a₂ x₁ x₂ x₃ y : ℝ}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hy₁ : 0 < y - x₁) (hy₂ : 0 < y - x₂) (hy₃ : 0 < y - x₃) :
    HasDerivAt
      (fun z : ℝ ↦ ((z - x₁) / (z - x₃)) ^ (x₃ - x₂) * ((z - x₂) / (z - x₃)) ^ (x₁ - x₃))
      ((((y - x₁) / (y - x₃)) ^ (x₃ - x₂) * ((y - x₂) / (y - x₃)) ^ (x₁ - x₃)) *
        (vandermondeCubic x₁ x₂ x₃ / (y ^ 3 - a₂ * y ^ 2 + a₁ * y - a₀))) y := by
  have hymem : y ∉ ({x₁, x₂, x₃} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hV : vandermondeCubic x₁ x₂ x₃ ≠ 0 := vandermondeCubic_ne_zero h₁₂ h₂₃ h₁₃
  have hmul := congrArg (fun z ↦ vandermondeCubic x₁ x₂ x₃ * z)
    (riccatiAbel_partial_fraction h₂ h₁ h₀ h₁₂ h₂₃ h₁₃ hymem)
  have hsum : (x₃ - x₂) * ((y - x₁)⁻¹ - (y - x₃)⁻¹) + (x₁ - x₃) * ((y - x₂)⁻¹ - (y - x₃)⁻¹) =
      vandermondeCubic x₁ x₂ x₃ / (y ^ 3 - a₂ * y ^ 2 + a₁ * y - a₀) := by
    rw [div_eq_mul_inv, hmul]; field_simp [hV]; ring
  exact (show ((y - x₁) / (y - x₃)) ^ (x₃ - x₂) * ((x₃ - x₂) * ((y - x₁)⁻¹ - (y - x₃)⁻¹)) *
        ((y - x₂) / (y - x₃)) ^ (x₁ - x₃) +
      ((y - x₁) / (y - x₃)) ^ (x₃ - x₂) * (((y - x₂) / (y - x₃)) ^ (x₁ - x₃) *
        ((x₁ - x₃) * ((y - x₂)⁻¹ - (y - x₃)⁻¹))) =
      (((y - x₁) / (y - x₃)) ^ (x₃ - x₂) * ((y - x₂) / (y - x₃)) ^ (x₁ - x₃)) *
        (vandermondeCubic x₁ x₂ x₃ / (y ^ 3 - a₂ * y ^ 2 + a₁ * y - a₀)) by
    rw [← hsum]; ring) ▸ ((hasDerivAt_div_rpow hy₁ hy₃).mul (hasDerivAt_div_rpow hy₂ hy₃))

/-- Differentiability equivalence: when `u` is differentiable at `φ` with derivative `u'` and
`u φ > max x₁ (max x₂ x₃)`, `u'` satisfies the cubic Riccati-Abel ODE if and only if the
exponentially normalized real algebraic invariant has derivative `0` at `φ`. -/
theorem riccatiAbel_hasDerivAt_iff_invariant_hasDerivAt {a₀ a₁ a₂ x₁ x₂ x₃ φ u' : ℝ}
    {u : ℝ → ℝ} (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hy₁ : 0 < u φ - x₁) (hy₂ : 0 < u φ - x₂) (hy₃ : 0 < u φ - x₃)
    (hu : HasDerivAt u u' φ) :
    u' = (u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀ ↔
      HasDerivAt
        (fun t : ℝ ↦ ((u t - x₁) / (u t - x₃)) ^ (x₃ - x₂) *
          ((u t - x₂) / (u t - x₃)) ^ (x₁ - x₃) * Real.exp (-vandermondeCubic x₁ x₂ x₃ * t))
        0 φ := by
  let V := vandermondeCubic x₁ x₂ x₃
  let Φ : ℝ → ℝ := fun z ↦ ((z - x₁) / (z - x₃)) ^ (x₃ - x₂) * ((z - x₂) / (z - x₃)) ^ (x₁ - x₃)
  let p := (u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀
  have hmul := ((hasDerivAt_invariant_fn h₂ h₁ h₀ h₁₂ h₂₃ h₁₃ hy₁ hy₂ hy₃).comp φ hu).mul
    ((by simpa using (hasDerivAt_id φ).const_mul (-V) :
      HasDerivAt (fun t : ℝ ↦ -V * t) (-V) φ).exp)
  have hΦ_pos : 0 < Φ (u φ) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hy₁ hy₃) _) (Real.rpow_pos_of_pos (div_pos hy₂ hy₃) _)
  have hp_ne : p ≠ 0 := by
    rw [show p = (u φ - x₁) * (u φ - x₂) * (u φ - x₃) by dsimp [p]; rw [h₂, h₁, h₀]; ring]
    exact mul_ne_zero (mul_ne_zero hy₁.ne' hy₂.ne') hy₃.ne'
  refine ⟨fun hode ↦ (show Φ (u φ) * (V / p) * u' * Real.exp (-V * φ) +
      Φ (u φ) * (Real.exp (-V * φ) * -V) = 0 by
    rw [hode, mul_assoc (Φ (u φ)), div_mul_cancel₀ V hp_ne]; ring) ▸ hmul, fun hzero ↦ ?_⟩
  have hnum : Φ (u φ) * Real.exp (-V * φ) * V * (u' / p - 1) = 0 := by
    rw [show Φ (u φ) * Real.exp (-V * φ) * V * (u' / p - 1) =
        Φ (u φ) * (V / p) * u' * Real.exp (-V * φ) + Φ (u φ) * (Real.exp (-V * φ) * -V) by ring]
    exact hmul.unique hzero
  exact eq_of_div_eq_one (sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
    (mul_ne_zero (mul_ne_zero hΦ_pos.ne' (Real.exp_pos _).ne')
      (vandermondeCubic_ne_zero h₁₂ h₂₃ h₁₃))))

/-- Forward direction: any solution of the cubic Riccati-Abel ODE on the positive domain makes the
normalized real algebraic invariant have derivative `0`. -/
theorem riccatiAbel_real_invariant_hasDerivAt {a₀ a₁ a₂ x₁ x₂ x₃ φ : ℝ} {u : ℝ → ℝ}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hy₁ : 0 < u φ - x₁) (hy₂ : 0 < u φ - x₂) (hy₃ : 0 < u φ - x₃)
    (hu : HasDerivAt u ((u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀) φ) :
    HasDerivAt
      (fun t : ℝ ↦ ((u t - x₁) / (u t - x₃)) ^ (x₃ - x₂) *
        ((u t - x₂) / (u t - x₃)) ^ (x₁ - x₃) * Real.exp (-vandermondeCubic x₁ x₂ x₃ * t))
      0 φ :=
  (riccatiAbel_hasDerivAt_iff_invariant_hasDerivAt h₂ h₁ h₀ h₁₂ h₂₃ h₁₃ hy₁ hy₂ hy₃ hu).mp rfl

/-- Conservation of the invariant on an interval: if `u` solves the cubic Riccati-Abel ODE on
`Set.uIcc φ₁ φ₂` with positive root differences, then the normalized invariant is constant across
`[φ₁, φ₂]`. -/
theorem riccatiAbel_invariant_eq_const_of_ode {a₀ a₁ a₂ x₁ x₂ x₃ φ₁ φ₂ : ℝ} {u : ℝ → ℝ}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hy₁ : ∀ t ∈ Set.uIcc φ₁ φ₂, 0 < u t - x₁)
    (hy₂ : ∀ t ∈ Set.uIcc φ₁ φ₂, 0 < u t - x₂)
    (hy₃ : ∀ t ∈ Set.uIcc φ₁ φ₂, 0 < u t - x₃)
    (hu : ∀ t ∈ Set.uIcc φ₁ φ₂,
      HasDerivAt u ((u t) ^ 3 - a₂ * (u t) ^ 2 + a₁ * u t - a₀) t) :
    ((u φ₂ - x₁) / (u φ₂ - x₃)) ^ (x₃ - x₂) * ((u φ₂ - x₂) / (u φ₂ - x₃)) ^ (x₁ - x₃) *
        Real.exp (-vandermondeCubic x₁ x₂ x₃ * φ₂) =
      ((u φ₁ - x₁) / (u φ₁ - x₃)) ^ (x₃ - x₂) * ((u φ₁ - x₂) / (u φ₁ - x₃)) ^ (x₁ - x₃) *
        Real.exp (-vandermondeCubic x₁ x₂ x₃ * φ₁) := by
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ riccatiAbel_real_invariant_hasDerivAt h₂ h₁ h₀ h₁₂ h₂₃ h₁₃
      (hy₁ t ht) (hy₂ t ht) (hy₃ t ht) (hu t ht))
    (intervalIntegrable_const (μ := MeasureTheory.volume))
  rw [intervalIntegral.integral_zero] at heq
  exact sub_eq_zero.mp heq.symm

/-- Converse via local inverse: any continuous function `u` satisfying `Φ (u t) = C * exp (V * t)`
(`C > 0`) near `φ` solves the cubic Riccati-Abel ODE at `φ`. -/
theorem riccatiAbel_ode_of_real_invariant {a₀ a₁ a₂ x₁ x₂ x₃ φ C : ℝ} {u : ℝ → ℝ}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃)
    (hC : 0 < C) (hy₁ : 0 < u φ - x₁) (hy₂ : 0 < u φ - x₂) (hy₃ : 0 < u φ - x₃)
    (hcont : ContinuousAt u φ)
    (hinv : ∀ᶠ t in nhds φ,
      ((u t - x₁) / (u t - x₃)) ^ (x₃ - x₂) * ((u t - x₂) / (u t - x₃)) ^ (x₁ - x₃) =
        C * Real.exp (vandermondeCubic x₁ x₂ x₃ * t)) :
    HasDerivAt u ((u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀) φ := by
  let V := vandermondeCubic x₁ x₂ x₃
  let Φ : ℝ → ℝ := fun z ↦ ((z - x₁) / (z - x₃)) ^ (x₃ - x₂) * ((z - x₂) / (z - x₃)) ^ (x₁ - x₃)
  let ψ : ℝ → ℝ := fun z ↦ (Real.log (Φ z) - Real.log C) / V
  have hΦ_pos : 0 < Φ (u φ) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hy₁ hy₃) _) (Real.rpow_pos_of_pos (div_pos hy₂ hy₃) _)
  have hV : V ≠ 0 := vandermondeCubic_ne_zero h₁₂ h₂₃ h₁₃
  have hp_ne : (u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀ ≠ 0 := by
    rw [show (u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀ = (u φ - x₁) * (u φ - x₂) * (u φ - x₃)
      by rw [h₂, h₁, h₀]; ring]
    exact mul_ne_zero (mul_ne_zero hy₁.ne' hy₂.ne') hy₃.ne'
  have hψ_deriv : HasDerivAt ψ ((u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀)⁻¹ (u φ) :=
    (show (Φ (u φ))⁻¹ * (Φ (u φ) * (V / ((u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀))) /
        V = ((u φ) ^ 3 - a₂ * (u φ) ^ 2 + a₁ * u φ - a₀)⁻¹ by
      rw [← mul_assoc, inv_mul_cancel₀ hΦ_pos.ne', one_mul, div_div, mul_comm _ V,
        ← div_div, div_self hV, one_div]) ▸
      (((Real.hasDerivAt_log hΦ_pos.ne').comp (u φ)
        (hasDerivAt_invariant_fn h₂ h₁ h₀ h₁₂ h₂₃ h₁₃ hy₁ hy₂ hy₃)).sub_const
        (Real.log C)).div_const V
  have hleft : ∀ᶠ t in nhds φ, ψ (u t) = t := hinv.mono fun t ht ↦ by
    dsimp [ψ, Φ]; rw [ht, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hV]
  simpa [inv_inv] using hψ_deriv.of_local_left_inverse hcont (inv_ne_zero hp_ne) hleft

/-- Initial-condition specialization at `u φ₀ = 0`: the invariant equation reduces to
`(x₁ / x₃) ^ (x₃ - x₂) * (x₂ / x₃) ^ (x₁ - x₃) = C * exp (V * φ₀)`. -/
theorem riccatiAbel_invariant_initial_zero {x₁ x₂ x₃ φ₀ C : ℝ} {u : ℝ → ℝ}
    (hu₀ : u φ₀ = 0)
    (hinv : ((u φ₀ - x₁) / (u φ₀ - x₃)) ^ (x₃ - x₂) *
        ((u φ₀ - x₂) / (u φ₀ - x₃)) ^ (x₁ - x₃) =
      C * Real.exp (vandermondeCubic x₁ x₂ x₃ * φ₀)) :
    (x₁ / x₃) ^ (x₃ - x₂) * (x₂ / x₃) ^ (x₁ - x₃) =
      C * Real.exp (vandermondeCubic x₁ x₂ x₃ * φ₀) := by
  simpa [hu₀, zero_sub, neg_div_neg_eq] using hinv

end RiccatiAbelIntegration

section PolynomialSemigroup

/-- Reduction modulo a monic degree-`(n + 1)` polynomial `F`: `(P_a * P_b) %ₘ F` has degree
strictly less than `n + 1` (`natDegree ≤ n`) and matches `P_a * P_b` on every root of `F`. -/
theorem lemma_3_1_polynomial_prod_mod {R : Type*} [CommRing R] {n : ℕ} {F : R[X]}
    (hF : F.Monic) (hdeg : F.degree = (n + 1 : ℕ)) (P_a P_b : R[X]) :
    ((P_a * P_b) %ₘ F).degree < ((n + 1 : ℕ) : WithBot ℕ) ∧
      ((P_a * P_b) %ₘ F).natDegree ≤ n ∧
      ∀ x : R, F.IsRoot x → ((P_a * P_b) %ₘ F).eval x = P_a.eval x * P_b.eval x := by
  have hF0 : F ≠ 0 := fun h0 ↦ by
    rw [h0, degree_zero] at hdeg; exact absurd hdeg WithBot.bot_ne_coe
  have : Nontrivial R := ⟨⟨F.leadingCoeff, 0, fun h ↦ hF0 (leadingCoeff_eq_zero.mp h)⟩⟩
  have hlt : ((P_a * P_b) %ₘ F).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    hdeg ▸ Polynomial.degree_modByMonic_lt (P_a * P_b) hF
  have hnat : ((P_a * P_b) %ₘ F).natDegree ≤ n := by
    by_cases hr0 : (P_a * P_b) %ₘ F = 0
    · simp [hr0]
    · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hlt)
  exact ⟨hlt, hnat, fun x hx ↦ by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, hx.eq_zero] using
      congrArg (Polynomial.eval x) (Polynomial.modByMonic_add_div (P_a * P_b) F)⟩

/-- Uniqueness of the reduced polynomial on `(n + 1)` distinct roots of `F` over an integral
domain. -/
theorem lemma_3_1_unique {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {F P_a P_b Q : R[X]}
    (hF : F.Monic) (hdeg : F.degree = (n + 1 : ℕ))
    {roots : Fin (n + 1) → R} (hinj : Function.Injective roots)
    (hroots : ∀ i, F.IsRoot (roots i)) (hQdeg : Q.natDegree ≤ n)
    (hQeval : ∀ i, Q.eval (roots i) = P_a.eval (roots i) * P_b.eval (roots i)) :
    Q = (P_a * P_b) %ₘ F := by
  have hmod := lemma_3_1_polynomial_prod_mod hF hdeg P_a P_b
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    (fun i ↦ by rw [Polynomial.eval_sub, hQeval i, hmod.2.2 (roots i) (hroots i), sub_self]) ?_)
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
    (max_lt_iff.mpr ⟨Nat.lt_succ_of_le hQdeg, Nat.lt_succ_of_le hmod.2.1⟩)

/-- Monic normalization of `(P_a * P_b) %ₘ F` by the inverse of its degree-`n` coefficient. -/
noncomputable def normalizedProdMod {K : Type*} [Field K] (F P_a P_b : K[X]) (n : ℕ) : K[X] :=
  C (((P_a * P_b) %ₘ F).coeff n)⁻¹ * ((P_a * P_b) %ₘ F)

/-- Definitional unfolding of `normalizedProdMod`. -/
lemma normalizedProdMod_def {K : Type*} [Field K] (F P_a P_b : K[X]) (n : ℕ) :
    normalizedProdMod F P_a P_b n =
      C (((P_a * P_b) %ₘ F).coeff n)⁻¹ * ((P_a * P_b) %ₘ F) := by rfl

/-- Semigroup property of ratios of polynomials on roots of a monic degree-`(n + 1)` polynomial
`F`: whenever `(P_a * P_b) %ₘ F` has nonzero degree-`n` coefficient, its monic normalization
`P_c` has degree `n` and reproduces the product of root ratios. -/
theorem corollary_3_2_monic_fraction_semigroup {K : Type*} [Field K] {n : ℕ}
    {F P_a P_b : K[X]} (hF : F.Monic) (hdeg : F.degree = (n + 1 : ℕ))
    (hcoeff : ((P_a * P_b) %ₘ F).coeff n ≠ 0) :
    let P_c := normalizedProdMod F P_a P_b n
    P_c.Monic ∧ P_c.natDegree = n ∧
      ∀ {x_i x_k : K}, F.IsRoot x_i → F.IsRoot x_k →
        P_a.eval x_k ≠ 0 → P_b.eval x_k ≠ 0 →
        P_c.eval x_k ≠ 0 ∧
          (P_a.eval x_i / P_a.eval x_k) * (P_b.eval x_i / P_b.eval x_k) =
            P_c.eval x_i / P_c.eval x_k := by
  let c := ((P_a * P_b) %ₘ F).coeff n
  let P_c := normalizedProdMod F P_a P_b n
  have hmod := lemma_3_1_polynomial_prod_mod hF hdeg P_a P_b
  have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hcoeff
  have hPc_deg : P_c.natDegree = n := by
    rw [show P_c = normalizedProdMod F P_a P_b n from rfl, normalizedProdMod_def,
      Polynomial.natDegree_C_mul hc_inv,
      le_antisymm hmod.2.1 (Polynomial.le_natDegree_of_ne_zero hcoeff)]
  have hPc_monic : P_c.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPc_deg,
      show P_c = normalizedProdMod F P_a P_b n from rfl, normalizedProdMod_def,
      Polynomial.coeff_C_mul, inv_mul_cancel₀ hcoeff]
  refine ⟨hPc_monic, hPc_deg, fun {x_i x_k} hxi hxk hPak hPbk ↦ ?_⟩
  have hval : ∀ x, F.IsRoot x → P_c.eval x = c⁻¹ * (P_a.eval x * P_b.eval x) := fun x hx ↦ by
    rw [show P_c = normalizedProdMod F P_a P_b n from rfl, normalizedProdMod_def,
      Polynomial.eval_mul, Polynomial.eval_C, hmod.2.2 x hx]
  refine ⟨(hval x_k hxk) ▸ mul_ne_zero hc_inv (mul_ne_zero hPak hPbk), ?_⟩
  rw [hval x_i hxi, hval x_k hxk, mul_div_mul_left _ _ hc_inv, div_mul_div_comm]

/-- Sharpness witness: for `F = X * (X - 1) * (X - 2)`, `P_a = X ^ 2 - 3 * X`, and
`P_b = X ^ 2 + 2`, the remainder `(P_a * P_b) %ₘ F` has degree-`2` coefficient `0`, and no monic
quadratic `P_c` satisfies the ratio identity on both `(0, 2)` and `(1, 2)`. -/
theorem cor3_2_degenerate_coeff_zero :
    let F : ℝ[X] := X * (X - 1) * (X - 2)
    let P_a : ℝ[X] := X ^ 2 - 3 * X
    let P_b : ℝ[X] := X ^ 2 + 2
    ((P_a * P_b) %ₘ F).coeff 2 = 0 ∧
      ¬ ∃ P_c : ℝ[X], P_c.Monic ∧ P_c.natDegree = 2 ∧ P_c.eval 2 ≠ 0 ∧
        (P_a.eval 0 / P_a.eval 2) * (P_b.eval 0 / P_b.eval 2) = P_c.eval 0 / P_c.eval 2 ∧
        (P_a.eval 1 / P_a.eval 2) * (P_b.eval 1 / P_b.eval 2) = P_c.eval 1 / P_c.eval 2 := by
  let F : ℝ[X] := X * (X - 1) * (X - 2)
  let P_a : ℝ[X] := X ^ 2 - 3 * X
  let P_b : ℝ[X] := X ^ 2 + 2
  have hF_eq : F = riccatiAbelPoly (0 : ℝ) 2 3 := by
    rw [riccatiAbelPoly_def]; simp only [map_zero, sub_zero, map_ofNat]; dsimp [F]; ring
  have hrem_deg : (-C (6 : ℝ) * X : ℝ[X]).degree < F.degree := by
    rw [hF_eq, degree_riccatiAbelPoly, neg_mul, degree_neg]
    exact (degree_C_mul_X_le (6 : ℝ)).trans_lt (by decide)
  have hrem : (P_a * P_b) %ₘ F = -C (6 : ℝ) * X :=
    (Polynomial.div_modByMonic_unique X (-C (6 : ℝ) * X) (hF_eq ▸ monic_riccatiAbelPoly 0 2 3)
      ⟨by dsimp [F, P_a, P_b]; simp only [map_ofNat]; ring, hrem_deg⟩).2
  refine ⟨by rw [hrem]; simp, ?_⟩
  rintro ⟨P_c, hPc_monic, hPc_deg, hPc2, hratio0, hratio1⟩
  have hPc_form : P_c = X ^ 2 + C (P_c.coeff 1) * X + C (P_c.coeff 0) := by
    ext k; rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp [hPc_deg ▸ hPc_monic.coeff_natDegree]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hPc_deg ▸ (by omega : 2 < k + 3))]
  have hPc0 : P_c.eval 0 = P_c.coeff 0 := by (conv_lhs => rw [hPc_form]); simp
  have hPc1 : P_c.eval 1 = 1 + P_c.coeff 1 + P_c.coeff 0 := by
    (conv_lhs => rw [hPc_form]); simp
  have hPc2_v : P_c.eval 2 = 4 + 2 * P_c.coeff 1 + P_c.coeff 0 := by
    (conv_lhs => rw [hPc_form]); simp; ring
  have h0 : P_c.eval 0 = 0 := (div_eq_zero_iff.mp (by
    rw [← hratio0]; norm_num [P_a, P_b])).resolve_right hPc2
  have h1 : P_c.eval 1 / P_c.eval 2 = 1 / 2 := by rw [← hratio1]; norm_num [P_a, P_b]
  have h2 : 2 * P_c.eval 1 = P_c.eval 2 := by field_simp [hPc2] at h1; linarith
  linarith [hPc0, hPc1, hPc2_v, h0, h2]

end PolynomialSemigroup

section SummationFormula

/-- Vieta product identity: the product of ratios for two scalar values `u, v` equals the ratio
of a single monic quadratic polynomial `x ^ 2 + (-(u + v)) * x + u * v`. -/
theorem vieta_ratio_eq_quad {K : Type*} [Field K] (u v x_k x₃ : K) :
    ((u - x_k) / (u - x₃)) * ((v - x_k) / (v - x₃)) =
      (x_k ^ 2 + (-(u + v)) * x_k + u * v) / (x₃ ^ 2 + (-(u + v)) * x₃ + u * v) := by
  rw [div_mul_div_comm]; congr 1 <;> ring

/-- Cube reduction at a root of `x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀ = 0`. -/
theorem cubic_root_pow_three {R : Type*} [CommRing R] {a₀ a₁ a₂ x : R}
    (hx : x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀ = 0) :
    x ^ 3 = a₂ * x ^ 2 - a₁ * x + a₀ := by
  linear_combination hx

/-- Repaired fourth-power reduction at a root of `x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀ = 0`. -/
theorem cubic_root_pow_four {R : Type*} [CommRing R] {a₀ a₁ a₂ x : R}
    (hx : x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀ = 0) :
    x ^ 4 = (a₂ ^ 2 - a₁) * x ^ 2 + (a₀ - a₁ * a₂) * x + a₂ * a₀ := by
  linear_combination (x + a₂) * hx

/-- Repaired quadratic denominator coefficient `A` in the cubic Riccati-Abel summation law. -/
def riccatiAbelDenom {R : Type*} [CommRing R] (a₁ a₂ t s v u : R) : R :=
  (a₂ ^ 2 - a₁) + a₂ * (v + t) + (s + u + t * v)

/-- Definitional unfolding of `riccatiAbelDenom`. -/
lemma riccatiAbelDenom_def {R : Type*} [CommRing R] (a₁ a₂ t s v u : R) :
    riccatiAbelDenom a₁ a₂ t s v u = (a₂ ^ 2 - a₁) + a₂ * (v + t) + (s + u + t * v) := by rfl

/-- Repaired linear-term numerator coefficient `B` in the cubic Riccati-Abel summation law. -/
def riccatiAbelNumR {R : Type*} [CommRing R] (a₀ a₁ a₂ t s v u : R) : R :=
  (a₀ - a₁ * a₂) - a₁ * (v + t) + (t * u + s * v)

/-- Definitional unfolding of `riccatiAbelNumR`. -/
lemma riccatiAbelNumR_def {R : Type*} [CommRing R] (a₀ a₁ a₂ t s v u : R) :
    riccatiAbelNumR a₀ a₁ a₂ t s v u = (a₀ - a₁ * a₂) - a₁ * (v + t) + (t * u + s * v) := by rfl

/-- Constant-term numerator coefficient `C` in the cubic Riccati-Abel summation law. -/
def riccatiAbelNumW {R : Type*} [CommRing R] (a₀ a₂ t s v u : R) : R :=
  a₂ * a₀ + (v + t) * a₀ + s * u

/-- Definitional unfolding of `riccatiAbelNumW`. -/
lemma riccatiAbelNumW_def {R : Type*} [CommRing R] (a₀ a₂ t s v u : R) :
    riccatiAbelNumW a₀ a₂ t s v u = a₂ * a₀ + (v + t) * a₀ + s * u := by rfl

/-- Repaired summation law `(t, s) ⊕ (v, u) = (r, w)` on quadratic coefficient pairs. -/
def riccatiAbelAdd {K : Type*} [Field K] (a₀ a₁ a₂ : K) (p q : K × K) : K × K :=
  (riccatiAbelNumR a₀ a₁ a₂ p.1 p.2 q.1 q.2 / riccatiAbelDenom a₁ a₂ p.1 p.2 q.1 q.2,
    riccatiAbelNumW a₀ a₂ p.1 p.2 q.1 q.2 / riccatiAbelDenom a₁ a₂ p.1 p.2 q.1 q.2)

/-- Definitional unfolding of `riccatiAbelAdd`. -/
lemma riccatiAbelAdd_def {K : Type*} [Field K] (a₀ a₁ a₂ : K) (p q : K × K) :
    riccatiAbelAdd a₀ a₁ a₂ p q =
      (riccatiAbelNumR a₀ a₁ a₂ p.1 p.2 q.1 q.2 / riccatiAbelDenom a₁ a₂ p.1 p.2 q.1 q.2,
        riccatiAbelNumW a₀ a₂ p.1 p.2 q.1 q.2 / riccatiAbelDenom a₁ a₂ p.1 p.2 q.1 q.2) := by rfl

/-- Exact polynomial remainder identity for multiplying two monic quadratics modulo
`riccatiAbelPoly a₀ a₁ a₂`. -/
theorem quad_prod_mod_riccatiAbelPoly {R : Type*} [CommRing R] (a₀ a₁ a₂ t s v u : R) :
    ((X ^ 2 + C t * X + C s) * (X ^ 2 + C v * X + C u)) %ₘ riccatiAbelPoly a₀ a₁ a₂ =
      C (riccatiAbelDenom a₁ a₂ t s v u) * X ^ 2 +
        C (riccatiAbelNumR a₀ a₁ a₂ t s v u) * X +
        C (riccatiAbelNumW a₀ a₂ t s v u) := by
  let r : R[X] := C (riccatiAbelDenom a₁ a₂ t s v u) * X ^ 2 +
    C (riccatiAbelNumR a₀ a₁ a₂ t s v u) * X + C (riccatiAbelNumW a₀ a₂ t s v u)
  let q : R[X] := X + C (a₂ + v + t)
  have heq : r + riccatiAbelPoly a₀ a₁ a₂ * q =
      (X ^ 2 + C t * X + C s) * (X ^ 2 + C v * X + C u) := by
    dsimp [r, q]; rw [riccatiAbelPoly_def, riccatiAbelDenom_def, riccatiAbelNumR_def,
      riccatiAbelNumW_def]; simp only [map_add, map_sub, map_mul, map_pow]; ring
  nontriviality R
  have hdeg_r : r.degree < (riccatiAbelPoly a₀ a₁ a₂).degree := by
    rw [degree_riccatiAbelPoly]
    exact (degree_add_le _ _).trans_lt <| max_lt ((degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_pow_le _ _).trans_lt (by decide))
      ((degree_C_mul_X_le _).trans_lt (by decide)))) (degree_C_le.trans_lt (by decide))
  exact (Polynomial.div_modByMonic_unique q r (monic_riccatiAbelPoly a₀ a₁ a₂) ⟨heq, hdeg_r⟩).2

/-- Repaired summation formula for quadratic ratios evaluated on roots `x_i, x_k` of
`riccatiAbelPoly a₀ a₁ a₂`. -/
theorem theorem_3_3_riccatiAbel_summation {K : Type*} [Field K] {a₀ a₁ a₂ t s v u x_i x_k : K}
    (hxi : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x_i)
    (hxk : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x_k)
    (hA : riccatiAbelDenom a₁ a₂ t s v u ≠ 0)
    (hk1 : x_k ^ 2 + t * x_k + s ≠ 0) (hk2 : x_k ^ 2 + v * x_k + u ≠ 0) :
    let (r, w) := riccatiAbelAdd a₀ a₁ a₂ (t, s) (v, u)
    x_k ^ 2 + r * x_k + w ≠ 0 ∧
      ((x_i ^ 2 + t * x_i + s) / (x_k ^ 2 + t * x_k + s)) *
          ((x_i ^ 2 + v * x_i + u) / (x_k ^ 2 + v * x_k + u)) =
        (x_i ^ 2 + r * x_i + w) / (x_k ^ 2 + r * x_k + w) := by
  let F := riccatiAbelPoly a₀ a₁ a₂
  let P_a : K[X] := X ^ 2 + C t * X + C s
  let P_b : K[X] := X ^ 2 + C v * X + C u
  have hrem := quad_prod_mod_riccatiAbelPoly a₀ a₁ a₂ t s v u
  have hcoeff : ((P_a * P_b) %ₘ F).coeff 2 = riccatiAbelDenom a₁ a₂ t s v u := by
    dsimp [P_a, P_b, F]; rw [hrem]; simp
  have hcor := corollary_3_2_monic_fraction_semigroup (monic_riccatiAbelPoly a₀ a₁ a₂)
    (degree_riccatiAbelPoly a₀ a₁ a₂) (hcoeff ▸ hA)
  have hPc_eq : normalizedProdMod F P_a P_b 2 =
      X ^ 2 + C (riccatiAbelAdd a₀ a₁ a₂ (t, s) (v, u)).1 * X +
        C (riccatiAbelAdd a₀ a₁ a₂ (t, s) (v, u)).2 := by
    rw [normalizedProdMod_def, hcoeff]; dsimp [F, P_a, P_b]; rw [hrem, riccatiAbelAdd_def]
    ext k; rcases k with _ | _ | _ | k <;> simp [div_eq_inv_mul, hA]
  have hres := hcor.2.2 hxi hxk (by simpa [P_a] using hk1) (by simpa [P_b] using hk2)
  rw [hPc_eq] at hres; simpa [P_a, P_b] using hres

private lemma rpow_prod_mul_rpow_prod {a₁ a₂ b₁ b₂ p q : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ ^ p * a₂ ^ q) * (b₁ ^ p * b₂ ^ q) = (a₁ * b₁) ^ p * (a₂ * b₂) ^ q := by
  calc (a₁ ^ p * a₂ ^ q) * (b₁ ^ p * b₂ ^ q) = (a₁ ^ p * b₁ ^ p) * (a₂ ^ q * b₂ ^ q) := by ring
    _ = (a₁ * b₁) ^ p * (a₂ * b₂) ^ q := by
      rw [← Real.mul_rpow ha₁.le hb₁.le, ← Real.mul_rpow ha₂.le hb₂.le]

/-- Real `rpow` product of invariants for quadratic parameter pairs `(t, s)` and `(v, u)` equals
the invariant evaluated at `riccatiAbelAdd a₀ a₁ a₂ (t, s) (v, u)`. -/
theorem theorem_3_3_invariant_add {a₀ a₁ a₂ x₁ x₂ x₃ t s v u : ℝ}
    (hx₁ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₁)
    (hx₂ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₂)
    (hx₃ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₃)
    (hA : riccatiAbelDenom a₁ a₂ t s v u ≠ 0)
    (ht1 : 0 < (x₁ ^ 2 + t * x₁ + s) / (x₃ ^ 2 + t * x₃ + s))
    (ht2 : 0 < (x₂ ^ 2 + t * x₂ + s) / (x₃ ^ 2 + t * x₃ + s))
    (hv1 : 0 < (x₁ ^ 2 + v * x₁ + u) / (x₃ ^ 2 + v * x₃ + u))
    (hv2 : 0 < (x₂ ^ 2 + v * x₂ + u) / (x₃ ^ 2 + v * x₃ + u)) :
    let (r, w) := riccatiAbelAdd a₀ a₁ a₂ (t, s) (v, u)
    (((x₁ ^ 2 + t * x₁ + s) / (x₃ ^ 2 + t * x₃ + s)) ^ (x₃ - x₂) *
        ((x₂ ^ 2 + t * x₂ + s) / (x₃ ^ 2 + t * x₃ + s)) ^ (x₁ - x₃)) *
      (((x₁ ^ 2 + v * x₁ + u) / (x₃ ^ 2 + v * x₃ + u)) ^ (x₃ - x₂) *
        ((x₂ ^ 2 + v * x₂ + u) / (x₃ ^ 2 + v * x₃ + u)) ^ (x₁ - x₃)) =
      ((x₁ ^ 2 + r * x₁ + w) / (x₃ ^ 2 + r * x₃ + w)) ^ (x₃ - x₂) *
        ((x₂ ^ 2 + r * x₂ + w) / (x₃ ^ 2 + r * x₃ + w)) ^ (x₁ - x₃) := by
  have hk1 : x₃ ^ 2 + t * x₃ + s ≠ 0 := fun h0 ↦ by simp [h0] at ht1
  have hk2 : x₃ ^ 2 + v * x₃ + u ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hs1 := (theorem_3_3_riccatiAbel_summation hx₁ hx₃ hA hk1 hk2).2
  have hs2 := (theorem_3_3_riccatiAbel_summation hx₂ hx₃ hA hk1 hk2).2
  rw [rpow_prod_mul_rpow_prod ht1 ht2 hv1 hv2]; dsimp only at hs1 hs2 ⊢
  rw [riccatiAbelAdd_def, hs1, hs2]

/-- Vieta link between the product of two solution invariants and the quadratic parameter
invariant at `(t, s) = (-(u + v), u * v)`. -/
theorem riccatiAbel_vieta_invariant {x₁ x₂ x₃ u v : ℝ}
    (hu1 : 0 < (u - x₁) / (u - x₃)) (hu2 : 0 < (u - x₂) / (u - x₃))
    (hv1 : 0 < (v - x₁) / (v - x₃)) (hv2 : 0 < (v - x₂) / (v - x₃)) :
    let t := -(u + v)
    let s := u * v
    (((u - x₁) / (u - x₃)) ^ (x₃ - x₂) * ((u - x₂) / (u - x₃)) ^ (x₁ - x₃)) *
      (((v - x₁) / (v - x₃)) ^ (x₃ - x₂) * ((v - x₂) / (v - x₃)) ^ (x₁ - x₃)) =
      ((x₁ ^ 2 + t * x₁ + s) / (x₃ ^ 2 + t * x₃ + s)) ^ (x₃ - x₂) *
        ((x₂ ^ 2 + t * x₂ + s) / (x₃ ^ 2 + t * x₃ + s)) ^ (x₁ - x₃) := by
  rw [rpow_prod_mul_rpow_prod hu1 hu2 hv1 hv2]; dsimp only
  rw [vieta_ratio_eq_quad u v x₁ x₃, vieta_ratio_eq_quad u v x₂ x₃]

/-- Unrepaired printed summation formula containing `3 * a₂ ^ 2 - a₁` and `a₀ - 2 * a₂ * a₁`,
exposed solely for `erratum_3_3_counterexample`. -/
def paperRiccatiAbelAdd {K : Type*} [Field K] (a₀ a₁ a₂ : K) (p q : K × K) : K × K :=
  let den := (3 * a₂ ^ 2 - a₁) + a₂ * (q.1 + p.1) + (p.2 + q.2 + p.1 * q.1)
  (((a₀ - 2 * a₂ * a₁) - a₁ * (q.1 + p.1) + (p.1 * q.2 + p.2 * q.1)) / den,
    (a₂ * a₀ + (q.1 + p.1) * a₀ + p.2 * q.2) / den)

/-- Definitional unfolding of `paperRiccatiAbelAdd`. -/
lemma paperRiccatiAbelAdd_def {K : Type*} [Field K] (a₀ a₁ a₂ : K) (p q : K × K) :
    paperRiccatiAbelAdd a₀ a₁ a₂ p q =
      (((a₀ - 2 * a₂ * a₁) - a₁ * (q.1 + p.1) + (p.1 * q.2 + p.2 * q.1)) /
          ((3 * a₂ ^ 2 - a₁) + a₂ * (q.1 + p.1) + (p.2 + q.2 + p.1 * q.1)),
        (a₂ * a₀ + (q.1 + p.1) * a₀ + p.2 * q.2) /
          ((3 * a₂ ^ 2 - a₁) + a₂ * (q.1 + p.1) + (p.2 + q.2 + p.1 * q.1))) := by rfl

/-- Rational counterexample showing the printed quadratic summation formula disagrees with
the cubic Riccati-Abel root-ratio product at `(a₀, a₁, a₂) = (6, 11, 6)`. -/
theorem erratum_3_3_counterexample :
    let a₀ : ℚ := 6
    let a₁ : ℚ := 11
    let a₂ : ℚ := 6
    let x₁ : ℚ := 1
    let x₂ : ℚ := 2
    let x₃ : ℚ := 3
    let (rp, wp) := paperRiccatiAbelAdd a₀ a₁ a₂ (0, 0) (0, 0)
    let (r, w) := riccatiAbelAdd a₀ a₁ a₂ (0, 0) (0, 0)
    (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₁ ∧
      (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₂ ∧
      (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₃ ∧
      ((x₁ ^ 2 + 0 * x₁ + 0) / (x₃ ^ 2 + 0 * x₃ + 0)) *
        ((x₁ ^ 2 + 0 * x₁ + 0) / (x₃ ^ 2 + 0 * x₃ + 0)) = (1 / 81 : ℚ) ∧
      (x₁ ^ 2 + rp * x₁ + wp) / (x₃ ^ 2 + rp * x₃ + wp) = (7 / 531 : ℚ) ∧
      (x₁ ^ 2 + rp * x₁ + wp) / (x₃ ^ 2 + rp * x₃ + wp) ≠ (1 / 81 : ℚ) ∧
      (x₁ ^ 2 + r * x₁ + w) / (x₃ ^ 2 + r * x₃ + w) = (1 / 81 : ℚ) := by
  dsimp only
  have h1 : (riccatiAbelPoly (6 : ℚ) 11 6).IsRoot 1 := by
    rw [Polynomial.IsRoot, eval_riccatiAbelPoly]; norm_num
  have h2 : (riccatiAbelPoly (6 : ℚ) 11 6).IsRoot 2 := by
    rw [Polynomial.IsRoot, eval_riccatiAbelPoly]; norm_num
  have h3 : (riccatiAbelPoly (6 : ℚ) 11 6).IsRoot 3 := by
    rw [Polynomial.IsRoot, eval_riccatiAbelPoly]; norm_num
  have hsum := theorem_3_3_riccatiAbel_summation (t := (0 : ℚ)) (s := 0) (v := 0) (u := 0)
    h1 h3 (by norm_num [riccatiAbelDenom_def]) (by norm_num) (by norm_num)
  refine ⟨h1, h2, h3, by norm_num, by norm_num [paperRiccatiAbelAdd_def],
    by norm_num [paperRiccatiAbelAdd_def], ?_⟩
  dsimp only at hsum; rw [← hsum.2]; norm_num

end SummationFormula

end Papers.arxiv_1210_2228

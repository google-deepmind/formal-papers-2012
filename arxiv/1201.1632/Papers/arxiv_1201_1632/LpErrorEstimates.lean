module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Yin, Hehu Xie, "Metric tensors for
   the interpolation error and its gradient in $L^p$ norm", arXiv:1201.1632 (v1),
   https://arxiv.org/abs/1201.1632. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1632.QuadraticInterpolation
public import Papers.arxiv_1201_1632.ClassicalErrorBounds
public import Papers.arxiv_1201_1632.NormEquivalence
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Elementwise $L^p$ and $W^{1,p}$ Quadratic Interpolation Error Estimates (Yin–Xie, Section 2)

This module formalizes the elementwise $L^p$ and $W^{1,p}$ (`0 < p ≤ ∞`) linear finite element
interpolation error estimates for quadratic functions from Sections 2.1–2.2 of Yin–Xie
(`arXiv:1201.1632v1`), proved unconditionally without nonnegativity or Hessian definiteness
hypotheses:

1. **Section 2.1 (`(2.8)`–`(2.11)`)**:
   - `interpError_Linf_le_nine_avg`: unconditional $L^\infty$–$L^1$ bound
     `‖e‖_{L^∞(K)} ≤ 9 |K|⁻¹ ‖e‖_{L^1(K)}` (from `(135 / 16) |K|⁻¹ ∫ e^2`) for every quadratic
     function `u`, even when the Hessian is indefinite and `e = u - u_I` changes sign.
   - `relation1_p` (`(2.8)`), `relation1_p_toReal`: two-sided $L^p$–$L^1$ equivalence across all
     `0 < p ≤ ∞`.
   - `relation2_1` (`(2.9)`) and `relation2_p` (`(2.10)`): $L^1$–$L^2$ and $L^p$–$L^2$ norm
     equivalences across all `0 < p ≤ ∞`.
   - `error_estimate_Lp` (repaired `(2.11)`) and `error_estimate_Lp_literal_false`: two-sided
     $L^p$ error equivalence and disproof of the literal `|K| / 180` and `+` RHS equality printed
     at L347–348.
2. **Section 2.2 (`(2.12)`–`(2.14)`)**:
   - `interpGradComp`, `interpGradCompSq`: gradient components `∂e/∂x_j` and their nonnegative
     quadratic squares `(∂e/∂x_j)^2`.
   - `gradComp_lower_p2` (`(2.12)`), `gradComp_upper_p2` (`(2.13)`), and `p = ∞` bounds
     `gradComp_lower_top`, `gradComp_upper_top`.
   - `gradComponentLpNorm`, `gradEuclidLpNorm`, `grad_lp_l2_equiv` (Section 2.2, lines 387–392),
     and `gradEuclid_lp_l2_equiv`.
   - `error_estimate_W1p` (`(2.14)`), `error_estimate_W1p_euclid`, and `error_estimate_W1inf`
     (`p = ∞`).

## Source correspondence

* `Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex`, lines 306–411.

## Formalization notes

* Equation `(2.11)` (L345–349) repeats the `1 / 180` leading constant and `+` sign on
  `d₁ d₂ + d₂ d₃ + d₁ d₃` from Nadler's formula `(2.1)`.
-/

public section

namespace Papers.arxiv_1201_1632

open Finset MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix

/-! ### Private Measure-Theoretic and Simplicial Helpers -/

section Helpers

private lemma ofReal_volume_real {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ENNReal.ofReal (volume.real T.closedSimplex) = volume T.closedSimplex :=
  ENNReal.ofReal_toReal T.isCompact_closedSimplex.measure_lt_top.ne

private lemma volume_closedSimplex_pos_and_ne_top {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < volume T.closedSimplex ∧ volume T.closedSimplex ≠ ∞ :=
  ⟨ofReal_volume_real T ▸ ENNReal.ofReal_pos.mpr (SimplexSpline.volume_real_closedSimplex_pos T),
    T.isCompact_closedSimplex.measure_lt_top.ne⟩

private lemma memLp_of_continuous {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict T.closedSimplex) := by
  have : IsFiniteMeasure (volume.restrict T.closedSimplex) :=
    ⟨by simpa using T.isCompact_closedSimplex.measure_lt_top⟩
  obtain ⟨C, hC⟩ := T.isCompact_closedSimplex.exists_bound_of_continuousOn hf_cont.continuousOn
  exact MemLp.of_bound hf_cont.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem T.measurableSet_closedSimplex] with x hx; exact hC x hx)

private lemma eLpNorm_eq_ofReal_integral_of_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ T.closedSimplex, 0 ≤ f x)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm f p (volume.restrict T.closedSimplex) =
      ENNReal.ofReal ((∫ x in T.closedSimplex, f x ^ p.toReal) ^ (1 / p.toReal)) := by
  rw [(memLp_of_continuous T hf_cont p).eLpNorm_eq_integral_rpow_norm hp0 hp_top, one_div]
  congr 2
  exact setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦ by
    rw [Real.norm_of_nonneg (hf_nn x hx)]

private lemma eLpNorm_one_eq_ofReal_integral_abs {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) :
    eLpNorm f 1 (volume.restrict T.closedSimplex) =
      ENNReal.ofReal (∫ x in T.closedSimplex, |f x|) := by
  have hnorm : (fun x ↦ |f x|) = fun x ↦ ‖f x‖ := by ext x; rw [Real.norm_eq_abs]
  rw [← eLpNorm_norm f hf_cont.aestronglyMeasurable, ← hnorm]
  simpa using eLpNorm_eq_ofReal_integral_of_nonneg T hf_cont.abs (fun _ _ ↦ abs_nonneg _)
    one_ne_zero ENNReal.one_ne_top

private lemma eLpNorm_two_toReal_sq_eq_integral {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) :
    (eLpNorm f 2 (volume.restrict T.closedSimplex)).toReal ^ 2 =
      ∫ x in T.closedSimplex, f x ^ 2 := by
  have he := (memLp_of_continuous T hf_cont 2).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.coe_ne_top
  simp only [ENNReal.toReal_ofNat] at he
  have hint : 0 ≤ ∫ a in T.closedSimplex, ‖f a‖ ^ (2 : ℝ) :=
    integral_nonneg fun a ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hint, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine setIntegral_congr_fun T.measurableSet_closedSimplex fun a _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_sq_rpow_half {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (p : ℝ≥0∞) :
    let μ := volume.restrict T.closedSimplex
    (eLpNorm (fun x ↦ f x ^ 2) (p / 2) μ).toReal ^ (1 / 2 : ℝ) = (eLpNorm f p μ).toReal := by
  intro μ
  have hsq_eq : (fun x ↦ f x ^ 2) = fun x ↦ ‖f x‖ ^ (2 : ℝ) := by
    ext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hrpow := eLpNorm_norm_rpow (μ := μ) (p := p / 2) f hf_cont.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2)
  have hmul2 : (p / 2) * ENNReal.ofReal 2 = p := by
    rw [ENNReal.ofReal_ofNat]
    by_cases hp_top : p = ⊤
    · subst hp_top
      rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.top_mul (by norm_num)]
    · exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  rw [hsq_eq, hrpow, hmul2, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one]

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, Nat.cast_ofNat,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]

private lemma barycentricCoord_mem_closedSimplex_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ T.closedSimplex) (i : Fin (d + 1)) :
    0 ≤ FiniteElement.barycentricCoord T i x :=
  (FiniteElement.mem_closedSimplex_iff_barycentricCoord_nonneg T).mp hx i

end Helpers

/-! ### 1. Unconditional $L^p$ Error Estimates `(2.8)`–`(2.11)` (Section 2.1) -/

section LpInterpolationEstimates

private lemma four_sum_sq_sub_sq_sum_le_ordered {x y z : ℝ}
    (hx_le : x ≤ 1 / 4) (hyx : y ≤ x) (hzx : z ≤ x) (hsum : x + y + z ≤ 1 / 3)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    4 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 ≤ 3 / 16 := by
  set s := x + y + z
  by_cases hs : s ≤ 1 / 4
  · nlinarith [mul_nonneg hy hz]
  · have hyz : y ^ 2 + z ^ 2 ≤ (s - x) ^ 2 := by
      have : y + z = s - x := by dsimp [s]; ring
      nlinarith
    have h1 : 0 ≤ (1 / 4 - x) * (1 / 4 + x - s) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (s - 1 / 4) * (5 / 4 - 3 * s) :=
      mul_nonneg (by linarith [not_le.mp hs]) (by linarith)
    nlinarith

private lemma four_sum_sq_sub_sq_sum_le {a₀ a₁ a₂ : ℝ}
    (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂)
    (h0_le : a₀ ≤ 1 / 4) (h1_le : a₁ ≤ 1 / 4) (h2_le : a₂ ≤ 1 / 4)
    (hsum : a₀ + a₁ + a₂ ≤ 1 / 3) :
    4 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - (a₀ + a₁ + a₂) ^ 2 ≤ 3 / 16 := by
  rcases le_total a₁ a₀ with h10 | h01 <;> rcases le_total a₂ a₀ with h20 | h02
  · exact four_sum_sq_sub_sq_sum_le_ordered h0_le h10 h20 hsum h1 h2
  · have h := four_sum_sq_sub_sq_sum_le_ordered h2_le h02 (h10.trans h02) (by linarith) h0 h1
    linarith
  · have h := four_sum_sq_sub_sq_sum_le_ordered h1_le h01 (h20.trans h01) (by linarith) h0 h2
    linarith
  · rcases le_total a₂ a₁ with h21 | h12
    · have h := four_sum_sq_sub_sq_sum_le_ordered h1_le h01 h21 (by linarith) h0 h2; linarith
    · have h := four_sum_sq_sub_sq_sum_le_ordered h2_le h02 h12 (by linarith) h0 h1; linarith

private lemma barycentric_quad_sos_identity (a₀ a₁ a₂ d₀ d₁ d₂ : ℝ) :
    let sa := a₀ + a₁ + a₂; let sd := d₀ + d₁ + d₂
    let ap₀ := a₀ - sa / 3; let ap₁ := a₁ - sa / 3; let ap₂ := a₂ - sa / 3
    let dp₀ := d₀ - sd / 3; let dp₁ := d₁ - sd / 3; let dp₂ := d₂ - sd / 3
    (2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - (1 / 2 : ℝ) * sa ^ 2) *
        (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₀ * d₁ + d₁ * d₂ + d₂ * d₀) -
      (d₀ * a₀ + d₁ * a₁ + d₂ * a₂) ^ 2 =
      ((ap₀ * dp₁ - ap₁ * dp₀) ^ 2 + (ap₁ * dp₂ - ap₂ * dp₁) ^ 2 +
        (ap₂ * dp₀ - ap₀ * dp₂) ^ 2) +
      (1 / 3 : ℝ) * ((2 * ap₀ * sd - (1 / 2 : ℝ) * sa * dp₀) ^ 2 +
        (2 * ap₁ * sd - (1 / 2 : ℝ) * sa * dp₁) ^ 2 +
        (2 * ap₂ * sd - (1 / 2 : ℝ) * sa * dp₂) ^ 2) := by
  ring

private lemma interpError_sq_le_pointwise (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    interpError T u x ^ 2 ≤
      9 * (FiniteElement.triArea T)⁻¹ * ∫ y in T.closedSimplex, interpError T u y ^ 2 := by
  let H := TauCeti.PDE.hessianMatrix u 0
  let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
  let lam := fun i : Fin 3 ↦ FiniteElement.barycentricCoord T i x
  let a₀ := lam 1 * lam 2; let a₁ := lam 2 * lam 0; let a₂ := lam 0 * lam 1
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ barycentricCoord_mem_closedSimplex_nonneg T hx i
  have hlam_sum : lam 0 + lam 1 + lam 2 = 1 := by
    have h := FiniteElement.sum_barycentricCoord T x; rwa [Fin.sum_univ_three] at h
  have hmul_le : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → p * q ≤ 1 / 4 :=
    fun {p q} hp hq hpq ↦ by nlinarith [sq_nonneg (p - q), add_nonneg hp hq]
  have ha0_le : a₀ ≤ 1 / 4 := hmul_le (hlam_nn 1) (hlam_nn 2) (by linarith [hlam_nn 0])
  have ha1_le : a₁ ≤ 1 / 4 := hmul_le (hlam_nn 2) (hlam_nn 0) (by linarith [hlam_nn 1])
  have ha2_le : a₂ ≤ 1 / 4 := hmul_le (hlam_nn 0) (hlam_nn 1) (by linarith [hlam_nn 2])
  have ha_sum : a₀ + a₁ + a₂ ≤ 1 / 3 := by
    nlinarith [sq_nonneg (lam 0 - lam 1), sq_nonneg (lam 1 - lam 2), sq_nonneg (lam 2 - lam 0)]
  have h2_le : 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - (1 / 2 : ℝ) * (a₀ + a₁ + a₂) ^ 2 ≤ 3 / 32 := by
    linarith [four_sum_sq_sub_sq_sum_le (mul_nonneg (hlam_nn 1) (hlam_nn 2))
      (mul_nonneg (hlam_nn 2) (hlam_nn 0)) (mul_nonneg (hlam_nn 0) (hlam_nn 1))
      ha0_le ha1_le ha2_le ha_sum]
  let sa := a₀ + a₁ + a₂; let sd := d 0 + d 1 + d 2
  let Q := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 0 * d 1 + d 1 * d 2 + d 2 * d 0
  have hQ_nn : 0 ≤ Q := by
    have hq : Q = (1 / 2 : ℝ) * ((d 0 + d 1 + d 2) ^ 2 + d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
      dsimp [Q]; ring
    rw [hq]; positivity
  have hsos_nn : (d 0 * a₀ + d 1 * a₁ + d 2 * a₂) ^ 2 ≤
      (2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - (1 / 2 : ℝ) * sa ^ 2) * Q := by
    have hid := barycentric_quad_sos_identity a₀ a₁ a₂ (d 0) (d 1) (d 2)
    have hrhs : 0 ≤ (((a₀ - sa / 3) * (d 1 - sd / 3) - (a₁ - sa / 3) * (d 0 - sd / 3)) ^ 2 +
        ((a₁ - sa / 3) * (d 2 - sd / 3) - (a₂ - sa / 3) * (d 1 - sd / 3)) ^ 2 +
        ((a₂ - sa / 3) * (d 0 - sd / 3) - (a₀ - sa / 3) * (d 2 - sd / 3)) ^ 2) +
        (1 / 3 : ℝ) * ((2 * (a₀ - sa / 3) * sd - (1 / 2 : ℝ) * sa * (d 0 - sd / 3)) ^ 2 +
          (2 * (a₁ - sa / 3) * sd - (1 / 2 : ℝ) * sa * (d 1 - sd / 3)) ^ 2 +
          (2 * (a₂ - sa / 3) * sd - (1 / 2 : ℝ) * sa * (d 2 - sd / 3)) ^ 2) := by positivity
    dsimp only [Q, sa, sd] at *; linarith
  have he_sq : interpError T u x ^ 2 = (1 / 4 : ℝ) * (d 0 * a₀ + d 1 * a₁ + d 2 * a₂) ^ 2 := by
    rw [interpError_eq_barycentric T hu x]; dsimp [a₀, a₁, a₂, lam, d, H]; ring
  have hint_eq : ∫ y in T.closedSimplex, interpError T u y ^ 2 =
      (FiniteElement.triArea T / 360) * Q := by
    have hnad := nadler_L2_integral_eq T hu
    dsimp at hnad; rw [hnad]; dsimp [Q, d, H]; ring
  have hQ_eq : Q = 360 * (FiniteElement.triArea T)⁻¹ * ∫ y in T.closedSimplex,
      interpError T u y ^ 2 := by
    rw [hint_eq]; field_simp [FiniteElement.triArea_ne_zero T]
  have havg_nn :
      0 ≤ (FiniteElement.triArea T)⁻¹ * ∫ y in T.closedSimplex, interpError T u y ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (FiniteElement.triArea_pos T).le)
      (setIntegral_nonneg T.measurableSet_closedSimplex fun _ _ ↦ sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right h2_le hQ_nn
  calc interpError T u x ^ 2
      ≤ (1 / 4 : ℝ) * ((3 / 32 : ℝ) * Q) := by rw [he_sq]; linarith
    _ = (135 / 16 : ℝ) * ((FiniteElement.triArea T)⁻¹ *
          ∫ y in T.closedSimplex, interpError T u y ^ 2) := by rw [hQ_eq]; ring
    _ ≤ 9 * ((FiniteElement.triArea T)⁻¹ *
          ∫ y in T.closedSimplex, interpError T u y ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) havg_nn
    _ = 9 * (FiniteElement.triArea T)⁻¹ * ∫ y in T.closedSimplex, interpError T u y ^ 2 := by ring

/-- Unconditional simplicial $L^\infty$–$L^1$ bound for the linear interpolation error of any
quadratic function `u` on a planar triangle `T`:
`‖e‖_{L^∞(T)} ≤ 9 * |T|⁻¹ * ‖e‖_{L^1(T)}`. -/
theorem interpError_Linf_le_nine_avg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    (eLpNorm (interpError T u) ⊤ μ).toReal ≤
      9 * (FiniteElement.triArea T)⁻¹ * (eLpNorm (interpError T u) 1 μ).toReal := by
  intro μ
  have he_cont : Continuous (interpError T u) :=
    (contDiff_interpError T (contDiff_of_mem_polyFunSubmodule_two hu 2)).continuous
  have htop_ne : eLpNorm (interpError T u) ⊤ μ ≠ ⊤ :=
    (memLp_of_continuous T he_cont ⊤).eLpNorm_lt_top.ne
  set M : ℝ := (eLpNorm (interpError T u) ⊤ μ).toReal
  set I₁ : ℝ := ∫ x in T.closedSimplex, |interpError T u x|
  set I₂ : ℝ := ∫ x in T.closedSimplex, interpError T u x ^ 2
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hL1 : (eLpNorm (interpError T u) 1 μ).toReal = I₁ := by
    rw [eLpNorm_one_eq_ofReal_integral_abs T he_cont,
      ENNReal.toReal_ofReal (setIntegral_nonneg T.measurableSet_closedSimplex
        fun _ _ ↦ abs_nonneg _)]
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg T.measurableSet_closedSimplex fun _ _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ 9 * (FiniteElement.triArea T)⁻¹ * I₂ :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (FiniteElement.triArea_pos T).le)) hI₂_nn
  have hM_sq_le : M ^ 2 ≤ 9 * (FiniteElement.triArea T)⁻¹ * I₂ := by
    have hbound : eLpNorm (interpError T u) ⊤ μ ≤
        ENNReal.ofReal (Real.sqrt (9 * (FiniteElement.triArea T)⁻¹ * I₂)) := by
      rw [eLpNorm_exponent_top he_cont.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [ae_restrict_mem T.measurableSet_closedSimplex] with x hx
      rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt (interpError_sq_le_pointwise T hu hx)
    have hM_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hM_le
    calc M ^ 2 ≤ (Real.sqrt (9 * (FiniteElement.triArea T)⁻¹ * I₂)) ^ 2 :=
          pow_le_pow_left₀ hM_nn hM_le 2
      _ = 9 * (FiniteElement.triArea T)⁻¹ * I₂ := Real.sq_sqrt hC_nn
  have hae_le : ∀ᵐ x ∂μ, |interpError T u x| ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (interpError T u) μ] with x hx
    rw [← eLpNorm_exponent_top he_cont.aestronglyMeasurable, ← ENNReal.ofReal_toReal htop_ne,
      Real.eNorm_eq_ofReal_abs] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hx
  have hI₂_le : I₂ ≤ M * I₁ := by
    have hmono : ∫ x, interpError T u x ^ 2 ∂μ ≤ ∫ x, M * |interpError T u x| ∂μ := by
      refine integral_mono_ae
        ((he_cont.pow 2).continuousOn.integrableOn_compact T.isCompact_closedSimplex)
        ((continuous_const.mul he_cont.abs).continuousOn.integrableOn_compact
          T.isCompact_closedSimplex) ?_
      filter_upwards [hae_le] with x hx
      rw [← sq_abs (interpError T u x), sq]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    change ∫ x, interpError T u x ^ 2 ∂μ ≤ M * ∫ x, |interpError T u x| ∂μ
    rwa [integral_const_mul] at hmono
  have hM_mul : M ^ 2 ≤ M * (9 * (FiniteElement.triArea T)⁻¹ * I₁) := by
    calc M ^ 2 ≤ 9 * (FiniteElement.triArea T)⁻¹ * I₂ := hM_sq_le
      _ ≤ 9 * (FiniteElement.triArea T)⁻¹ * (M * I₁) :=
          mul_le_mul_of_nonneg_left hI₂_le
            (mul_nonneg (by norm_num) (inv_nonneg.mpr (FiniteElement.triArea_pos T).le))
      _ = M * (9 * (FiniteElement.triArea T)⁻¹ * I₁) := by ring
  rw [hL1]
  rcases eq_or_lt_of_le hM_nn with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (FiniteElement.triArea_pos T).le))
      (setIntegral_nonneg T.measurableSet_closedSimplex fun _ _ ↦ abs_nonneg _)
  · exact le_of_mul_le_mul_left (by rwa [← sq]) hpos

private lemma nine_rpow_one_sub_inv_le_agouzalConst {p : ℝ} (hp : 1 < p) :
    (9 : ℝ) ^ (1 - 1 / p) ≤ agouzalConst 2 (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hexp_lt : Real.exp 1 < (4 / 3 : ℝ) ^ (4 : ℝ) := by
    have h1 := Real.exp_one_lt_d9; norm_num at h1 ⊢; linarith
  have hexp_p4 : Real.exp (p / 4) ≤ (4 / 3 : ℝ) ^ p := by
    have hpow := Real.rpow_le_rpow (Real.exp_pos 1).le hexp_lt.le
      (div_nonneg hp0.le (by norm_num : (0 : ℝ) ≤ 4))
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
      show (4 : ℝ) * (p / 4) = p by ring] at hpow
    exact hpow
  have hpoly : 1 + p / 4 + p ^ 2 / 32 + p ^ 3 / 384 ≤ Real.exp (p / 4) := by
    have hs := Real.sum_le_exp_of_nonneg (div_nonneg hp0.le (by norm_num : (0 : ℝ) ≤ 4)) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one] at hs
    have heq : 1 + p / 4 + (p / 4) ^ 2 / ((2 : ℕ).factorial : ℝ) +
        (p / 4) ^ 3 / ((3 : ℕ).factorial : ℝ) = 1 + p / 4 + p ^ 2 / 32 + p ^ 3 / 384 := by
      norm_num [Nat.factorial]; ring
    linarith
  have h18 : (p + 1) * (p + 2) ≤ 18 * (4 / 3 : ℝ) ^ p := by
    have hdiff : 18 * (1 + p / 4 + p ^ 2 / 32 + p ^ 3 / 384) - (p + 1) * (p + 2) =
        (3 * p * (p - 5) ^ 2 + 2 * p ^ 2 + 21 * p + 1024) / 64 := by ring
    have hnn : 0 ≤ 18 * (1 + p / 4 + p ^ 2 / 32 + p ^ 3 / 384) - (p + 1) * (p + 2) := by
      rw [hdiff]; positivity
    linarith [mul_le_mul_of_nonneg_left (hpoly.trans hexp_p4) (by norm_num : (0 : ℝ) ≤ 18)]
  have hp12 : 0 < (p + 1) * (p + 2) := by positivity
  have h9p : (9 : ℝ) ^ (p - 1) ≤ (12 : ℝ) ^ p * (2 / ((p + 1) * (p + 2))) := by
    have hmul : (9 : ℝ) ^ (p - 1) * ((p + 1) * (p + 2)) ≤ 2 * (12 : ℝ) ^ p := by
      calc (9 : ℝ) ^ (p - 1) * ((p + 1) * (p + 2))
          ≤ (9 : ℝ) ^ (p - 1) * (18 * (4 / 3 : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left h18 (Real.rpow_nonneg (by norm_num) _)
        _ = 2 * ((9 : ℝ) ^ p * (4 / 3 : ℝ) ^ p) := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 9), Real.rpow_one]; ring
        _ = 2 * (12 : ℝ) ^ p := by
            rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) ≤ 4 / 3)]
            norm_num
    rw [← mul_div_assoc, mul_comm ((12 : ℝ) ^ p) 2, le_div_iff₀ hp12]; exact hmul
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h9p
    (div_nonneg zero_le_one hp0.le)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9),
    show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hp0.ne'],
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12), mul_one_div_cancel hp0.ne',
    Real.rpow_one] at hraise
  have hag : agouzalConst 2 (ENNReal.ofReal p) = 12 * (2 / ((p + 1) * (p + 2))) ^ (1 / p) := by
    rw [agouzalConst_of_one_lt 2 ENNReal.ofReal_ne_top (by rwa [ENNReal.toReal_ofReal hp0.le]),
      ENNReal.toReal_ofReal hp0.le, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]
    norm_num [Nat.factorial]; ring_nf
  rwa [← hag] at hraise

private lemma relation1_p_upper_of_one_lt (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp_top : p ≠ ⊤) (hp1 : 1 < p.toReal) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    eLpNorm (interpError T u) p μ ≤ ENNReal.ofReal (agouzalConst 2 p) *
      (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm (interpError T u) 1 μ := by
  intro μ
  have hp0 : p ≠ 0 := by intro h; rw [h, ENNReal.toReal_zero] at hp1; norm_num at hp1
  set r : ℝ := p.toReal
  have hr_pos : 0 < r := zero_lt_one.trans hp1
  have he_cont : Continuous (interpError T u) :=
    (contDiff_interpError T (contDiff_of_mem_polyFunSubmodule_two hu 2)).continuous
  have htop_ne : eLpNorm (interpError T u) ⊤ μ ≠ ⊤ :=
    (memLp_of_continuous T he_cont ⊤).eLpNorm_lt_top.ne
  have hp_ne : eLpNorm (interpError T u) p μ ≠ ⊤ :=
    (memLp_of_continuous T he_cont p).eLpNorm_lt_top.ne
  set M : ℝ := (eLpNorm (interpError T u) ⊤ μ).toReal
  set I₁ : ℝ := ∫ x in T.closedSimplex, |interpError T u x|
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg T.measurableSet_closedSimplex fun _ _ ↦ abs_nonneg _
  have hL1 : eLpNorm (interpError T u) 1 μ = ENNReal.ofReal I₁ :=
    eLpNorm_one_eq_ofReal_integral_abs T he_cont
  have hL1_real : (eLpNorm (interpError T u) 1 μ).toReal = I₁ := by
    rw [hL1, ENNReal.toReal_ofReal hI₁_nn]
  have hae_le : ∀ᵐ x ∂μ, |interpError T u x| ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (interpError T u) μ] with x hx
    rw [← eLpNorm_exponent_top he_cont.aestronglyMeasurable, ← ENNReal.ofReal_toReal htop_ne,
      Real.eNorm_eq_ofReal_abs] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hx
  have hint_r : ∫ x in T.closedSimplex, |interpError T u x| ^ r ≤ M ^ (r - 1) * I₁ := by
    have hmono : ∫ x, |interpError T u x| ^ r ∂μ ≤
        ∫ x, M ^ (r - 1) * |interpError T u x| ∂μ := by
      refine integral_mono_ae
        ((he_cont.abs.rpow_const fun _ ↦ Or.inr hr_pos.le).continuousOn.integrableOn_compact
          T.isCompact_closedSimplex)
        ((continuous_const.mul he_cont.abs).continuousOn.integrableOn_compact
          T.isCompact_closedSimplex) ?_
      filter_upwards [hae_le] with x hx
      have hpow :
          |interpError T u x| ^ r = |interpError T u x| ^ (r - 1) * |interpError T u x| := by
        rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith : (r - 1) + 1 ≠ 0), sub_add_cancel]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith : 0 ≤ r - 1)) (abs_nonneg _)
    change ∫ x, |interpError T u x| ^ r ∂μ ≤ M ^ (r - 1) * ∫ x, |interpError T u x| ∂μ
    rwa [integral_const_mul] at hmono
  have hLp_eq : eLpNorm (interpError T u) p μ =
      ENNReal.ofReal ((∫ x in T.closedSimplex, |interpError T u x| ^ r) ^ (1 / r)) := by
    have h := (memLp_of_continuous T he_cont p).eLpNorm_eq_integral_rpow_norm hp0 hp_top
    rw [h, one_div]; simp_rw [Real.norm_eq_abs]; rfl
  have hint_nn : 0 ≤ ∫ x in T.closedSimplex, |interpError T u x| ^ r :=
    setIntegral_nonneg T.measurableSet_closedSimplex fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hLp_real : (eLpNorm (interpError T u) p μ).toReal ≤ M ^ (1 - 1 / r) * I₁ ^ (1 / r) := by
    rw [hLp_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
    have hraise := Real.rpow_le_rpow hint_nn hint_r (div_nonneg zero_le_one hr_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) hI₁_nn, ← Real.rpow_mul hM_nn,
      show (r - 1) * (1 / r) = 1 - 1 / r by field_simp [hr_pos.ne']] at hraise
    exact hraise
  have hM_bound : M ≤ 9 * (FiniteElement.triArea T)⁻¹ * I₁ := by
    have h9 := interpError_Linf_le_nine_avg T hu; dsimp at h9; rwa [hL1_real] at h9
  have hA_pos : 0 < FiniteElement.triArea T := FiniteElement.triArea_pos T
  have hreal_bound : (eLpNorm (interpError T u) p μ).toReal ≤
      agouzalConst 2 p * (FiniteElement.triArea T) ^ (1 / r - 1) * I₁ := by
    have h9 := nine_rpow_one_sub_inv_le_agouzalConst hp1; rw [ENNReal.ofReal_toReal hp_top] at h9
    rcases eq_or_lt_of_le hI₁_nn with h0 | hpos
    · have hI0 : I₁ = 0 := h0.symm
      have hM0 : M = 0 := le_antisymm (by rw [hI0, mul_zero] at hM_bound; exact hM_bound) hM_nn
      rw [hI0, hM0, Real.zero_rpow (sub_pos.mpr ((div_lt_one hr_pos).mpr hp1)).ne',
        zero_mul] at hLp_real
      rw [hI0, mul_zero]; exact hLp_real
    · have hpow_M := Real.rpow_le_rpow hM_nn hM_bound
        (sub_nonneg.mpr ((div_le_one hr_pos).mpr hp1.le))
      rw [Real.mul_rpow (by positivity) hI₁_nn,
        Real.mul_rpow (by norm_num) (inv_nonneg.mpr hA_pos.le)] at hpow_M
      have hI_sum : I₁ ^ (1 - 1 / r) * I₁ ^ (1 / r) = I₁ := by
        rw [← Real.rpow_add hpos, show (1 - 1 / r) + 1 / r = 1 by ring, Real.rpow_one]
      have hA_inv : ((FiniteElement.triArea T)⁻¹) ^ (1 - 1 / r) =
          (FiniteElement.triArea T) ^ (1 / r - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hA_pos.le, neg_mul, one_mul, neg_sub]
      calc (eLpNorm (interpError T u) p μ).toReal
          ≤ M ^ (1 - 1 / r) * I₁ ^ (1 / r) := hLp_real
        _ ≤ (9 ^ (1 - 1 / r) * ((FiniteElement.triArea T)⁻¹) ^ (1 - 1 / r) *
              I₁ ^ (1 - 1 / r)) * I₁ ^ (1 / r) :=
            mul_le_mul_of_nonneg_right hpow_M (Real.rpow_nonneg hI₁_nn _)
        _ = 9 ^ (1 - 1 / r) * (FiniteElement.triArea T) ^ (1 / r - 1) * I₁ := by
            rw [hA_inv]; calc _ = 9 ^ (1 - 1 / r) * (FiniteElement.triArea T) ^ (1 / r - 1) *
                  (I₁ ^ (1 - 1 / r) * I₁ ^ (1 / r)) := by ring
              _ = _ := by rw [hI_sum]
        _ ≤ agouzalConst 2 p * (FiniteElement.triArea T) ^ (1 / r - 1) * I₁ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hA_pos.le _)) hI₁_nn
  rw [← ENNReal.ofReal_toReal hp_ne, hL1, ← ofReal_volume_real T, ← FiniteElement.triArea_def,
    ENNReal.ofReal_rpow_of_pos hA_pos, ← ENNReal.ofReal_mul (agouzalConst_pos 2 p).le,
    ← ENNReal.ofReal_mul (mul_nonneg (agouzalConst_pos 2 p).le (Real.rpow_nonneg hA_pos.le _))]
  exact ENNReal.ofReal_le_ofReal hreal_bound

private lemma relation1_p_lower_of_lt_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (hp1 : p.toReal < 1)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    ENNReal.ofReal (agouzalInvConst 2 p) *
      (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm (interpError T u) 1 μ ≤
        eLpNorm (interpError T u) p μ := by
  intro μ
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set r : ℝ := p.toReal; set q : ℝ≥0∞ := ENNReal.ofReal (1 / r)
  have hq_toReal : q.toReal = 1 / r := ENNReal.toReal_ofReal (by positivity)
  have hq1 : 1 < q.toReal := by rw [hq_toReal]; exact (one_lt_div hr).mpr hp1
  have he_cont : Continuous (interpError T u) :=
    (contDiff_interpError T (contDiff_of_mem_polyFunSubmodule_two hu 2)).continuous
  let abs_e : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |interpError T u x|
  have habs_cont : Continuous abs_e := he_cont.abs
  have habs_nn : ∀ x, 0 ≤ abs_e x := fun _ ↦ abs_nonneg _
  let a : ℝ := r / (1 + r); let b : ℝ := 1 / (1 + r)
  let p₁ : ℝ := 1 + r; let q₁ : ℝ := (1 + r) / r
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [show 1 + r ≠ 0 by positivity]; ring
  have hpq₁ : p₁.HolderConjugate q₁ := Real.holderConjugate_iff.mpr
    ⟨by linarith, by dsimp [p₁, q₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq₁
    (ae_of_all μ fun x ↦ Real.rpow_nonneg (habs_nn x) a)
    (ae_of_all μ fun x ↦ Real.rpow_nonneg (habs_nn x) b)
    (memLp_of_continuous T (habs_cont.rpow_const fun _ ↦ Or.inr ha_pos.le) (ENNReal.ofReal p₁))
    (memLp_of_continuous T (habs_cont.rpow_const fun _ ↦ Or.inr hb_pos.le) (ENNReal.ofReal q₁))
  set I₁ : ℝ := ∫ x in T.closedSimplex, abs_e x
  set Ir : ℝ := ∫ x in T.closedSimplex, abs_e x ^ r
  set Iq : ℝ := ∫ x in T.closedSimplex, abs_e x ^ (1 / r)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg T.measurableSet_closedSimplex fun x _ ↦ habs_nn x
  have hpow_nn (s : ℝ) : 0 ≤ ∫ x in T.closedSimplex, abs_e x ^ s :=
    setIntegral_nonneg T.measurableSet_closedSimplex fun x _ ↦ Real.rpow_nonneg (habs_nn x) s
  have hfg_eq : ∫ x in T.closedSimplex, abs_e x ^ a * abs_e x ^ b = I₁ :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ by
      rw [← Real.rpow_add' (habs_nn x) (by linarith), hab, Real.rpow_one]
  have hf_eq : ∫ x in T.closedSimplex, (abs_e x ^ a) ^ p₁ = Ir :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ by
      rw [← Real.rpow_mul (habs_nn x),
        show a * p₁ = r by dsimp [a, p₁]; field_simp [show 1 + r ≠ 0 by positivity]]
  have hg_eq : ∫ x in T.closedSimplex, (abs_e x ^ b) ^ q₁ = Iq :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ by
      rw [← Real.rpow_mul (habs_nn x),
        show b * q₁ = 1 / r by dsimp [b, q₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]]
  rw [hfg_eq, hf_eq, hg_eq] at hholder
  have heq_abs (s : ℝ≥0∞) : eLpNorm (interpError T u) s μ = eLpNorm abs_e s μ := by
    have hn : abs_e = fun x ↦ ‖interpError T u x‖ := by ext x; simp [abs_e, Real.norm_eq_abs]
    rw [hn, eLpNorm_norm _ he_cont.aestronglyMeasurable]
  have hq_up := relation1_p_upper_of_one_lt T ENNReal.ofReal_ne_top hq1 hu
  have hq_lhs : eLpNorm (interpError T u) q μ = ENNReal.ofReal (Iq ^ r) := by
    rw [heq_abs, eLpNorm_eq_ofReal_integral_of_nonneg T habs_cont (fun x _ ↦ habs_nn x)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      hq_toReal, one_div_one_div]
  set V : ℝ := volume.real T.closedSimplex
  have hvol_pos : 0 < V := SimplexSpline.volume_real_closedSimplex_pos T
  have hq_rhs : (volume T.closedSimplex) ^ (1 / q.toReal - 1) = ENNReal.ofReal (V ^ (r - 1)) := by
    rw [hq_toReal, one_div_one_div, ← ofReal_volume_real T, ENNReal.ofReal_rpow_of_pos hvol_pos]
  dsimp at hq_up
  rw [hq_lhs, hq_rhs, eLpNorm_one_eq_ofReal_integral_abs T he_cont] at hq_up
  set C : ℝ := agouzalConst 2 q; have hC_pos : 0 < C := agouzalConst_pos 2 q
  have hq_real : Iq ^ r ≤ C * V ^ (r - 1) * I₁ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hq_up
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hq_up
  have hp_lhs : eLpNorm (interpError T u) p μ = ENNReal.ofReal (Ir ^ (1 / r)) := by
    rw [heq_abs,
      eLpNorm_eq_ofReal_integral_of_nonneg T habs_cont (fun x _ ↦ habs_nn x) hp0 hp_top]
  rw [hp_lhs, eLpNorm_one_eq_ofReal_integral_abs T he_cont, ← ofReal_volume_real T,
    ENNReal.ofReal_rpow_of_pos hvol_pos, ← ENNReal.ofReal_mul (agouzalInvConst_pos 2 p).le,
    ← ENNReal.ofReal_mul (mul_nonneg (agouzalInvConst_pos 2 p).le
      (Real.rpow_nonneg hvol_pos.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  change agouzalInvConst 2 p * V ^ (1 / r - 1) * I₁ ≤ Ir ^ (1 / r)
  rcases eq_or_lt_of_le hI₁_nn with hI0 | hIpos
  · rw [← hI0, mul_zero]; exact Real.rpow_nonneg (hpow_nn r) _
  · have hpow1 : Ir ^ (1 / p₁) = (Ir ^ (1 / r)) ^ a := by
      rw [← Real.rpow_mul (hpow_nn r), show (1 / r) * a = 1 / p₁ by
        dsimp [a, p₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]]
    have hpow2 : Iq ^ (1 / q₁) = (Iq ^ r) ^ b := by
      rw [← Real.rpow_mul (hpow_nn (1 / r)), show r * b = 1 / q₁ by
        dsimp [b, q₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]]
    rw [hpow1, hpow2] at hholder
    have hstep1 : I₁ ≤ (Ir ^ (1 / r)) ^ a * (C * V ^ (r - 1) * I₁) ^ b :=
      hholder.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.rpow_nonneg (hpow_nn (1 / r)) r) hq_real hb_pos.le)
        (Real.rpow_nonneg (Real.rpow_nonneg (hpow_nn r) _) _))
    rw [Real.mul_rpow (by positivity) hI₁_nn] at hstep1
    have hIb_pos : 0 < I₁ ^ b := Real.rpow_pos_of_pos hIpos b
    have hstep2 : I₁ ^ a ≤ (Ir ^ (1 / r)) ^ a * (C * V ^ (r - 1)) ^ b := by
      have hdiv := div_le_div_of_nonneg_right hstep1 hIb_pos.le
      have hI₁_eq : I₁ / I₁ ^ b = I₁ ^ a := by
        rw [div_eq_iff hIb_pos.ne', ← Real.rpow_add hIpos, hab, Real.rpow_one]
      rwa [hI₁_eq, ← mul_assoc _ _ (I₁ ^ b), mul_div_cancel_right₀ _ hIb_pos.ne'] at hdiv
    have hstep3 :=
      Real.rpow_le_rpow (Real.rpow_nonneg hI₁_nn a) hstep2 (by positivity : 0 ≤ 1 / a)
    have hr_nn : 0 ≤ Ir ^ (1 / r) := Real.rpow_nonneg (hpow_nn r) _
    rw [← Real.rpow_mul hI₁_nn, mul_one_div_cancel ha_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hr_nn _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hr_nn, mul_one_div_cancel ha_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), show b * (1 / a) = 1 / r by
        dsimp [a, b]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity],
      Real.mul_rpow hC_pos.le (Real.rpow_nonneg hvol_pos.le _), ← Real.rpow_mul hvol_pos.le,
      show (r - 1) * (1 / r) = -(1 / r - 1) by field_simp [hr.ne']; ring] at hstep3
    have hinv_eq : agouzalInvConst 2 p = C ^ (-(1 / r)) := by
      rw [agouzalInvConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hp_top,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp1)]
    have hstep4 := mul_le_mul_of_nonneg_left hstep3 (mul_nonneg
      (Real.rpow_nonneg hC_pos.le (-(1 / r))) (Real.rpow_nonneg hvol_pos.le (1 / r - 1)))
    have hcancel : (C ^ (-(1 / r)) * V ^ (1 / r - 1)) *
        (Ir ^ (1 / r) * (C ^ (1 / r) * V ^ (-(1 / r - 1)))) = Ir ^ (1 / r) := by
      calc _ = Ir ^ (1 / r) * (C ^ (-(1 / r)) * C ^ (1 / r)) *
            (V ^ (1 / r - 1) * V ^ (-(1 / r - 1))) := by ring
        _ = Ir ^ (1 / r) := by
            rw [← Real.rpow_add hC_pos, neg_add_cancel, Real.rpow_zero,
              ← Real.rpow_add hvol_pos, add_neg_cancel, Real.rpow_zero, mul_one, mul_one]
    rw [hinv_eq]; rwa [hcancel] at hstep4

/-- Unconditional $L^p$–$L^1$ norm equivalence for the linear interpolation error of any
quadratic function `u` on a planar triangle `T` across all `p ∈ (0, +∞]` (`ENNReal` form). -/
theorem relation1_p (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    ENNReal.ofReal (agouzalInvConst 2 p) *
        (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm (interpError T u) 1 μ ≤
      eLpNorm (interpError T u) p μ ∧
    eLpNorm (interpError T u) p μ ≤
      ENNReal.ofReal (agouzalConst 2 p) *
        (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm (interpError T u) 1 μ := by
  intro μ
  have he_cont : Continuous (interpError T u) :=
    (contDiff_interpError T (contDiff_of_mem_polyFunSubmodule_two hu 2)).continuous
  have hvol_pos : volume T.closedSimplex ≠ 0 := (volume_closedSimplex_pos_and_ne_top T).1.ne'
  have hvol_ne_top : volume T.closedSimplex ≠ ∞ := (volume_closedSimplex_pos_and_ne_top T).2
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hlow : ENNReal.ofReal (agouzalInvConst 2 ⊤) *
        (volume T.closedSimplex) ^ (1 / (⊤ : ℝ≥0∞).toReal - 1) *
          eLpNorm (interpError T u) 1 μ ≤ eLpNorm (interpError T u) ⊤ μ := by
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := interpError T u)
        (μ := μ) (p := 1) (q := ⊤) le_top zero_lt_one
      dsimp [μ] at hcomp
      simp only [Measure.restrict_apply_univ, one_div, inv_one, inv_zero, sub_zero,
        ENNReal.rpow_one] at hcomp
      have hmul := mul_le_mul_right hcomp ((volume T.closedSimplex) ^ (-1 : ℝ))
      have hvm : (volume T.closedSimplex) ^ (-1 : ℝ) * volume T.closedSimplex = 1 := by
        nth_rw 2 [← ENNReal.rpow_one (volume T.closedSimplex)]
        rw [← ENNReal.rpow_add _ _ hvol_pos hvol_ne_top, neg_add_cancel, ENNReal.rpow_zero]
      conv_rhs at hmul => rw [mul_comm (eLpNorm (interpError T u) ⊤ _), ← mul_assoc, hvm, one_mul]
      simpa [agouzalInvConst_apply, mul_comm ((volume T.closedSimplex) ^ (-1 : ℝ))] using hmul
    have hup : eLpNorm (interpError T u) ⊤ μ ≤
        ENNReal.ofReal (agouzalConst 2 ⊤) *
          (volume T.closedSimplex) ^ (1 / (⊤ : ℝ≥0∞).toReal - 1) *
            eLpNorm (interpError T u) 1 μ := by
      have htop_ne : eLpNorm (interpError T u) ⊤ μ ≠ ⊤ :=
        (memLp_of_continuous T he_cont ⊤).eLpNorm_lt_top.ne
      have h1_ne : eLpNorm (interpError T u) 1 μ ≠ ⊤ :=
        (memLp_of_continuous T he_cont 1).eLpNorm_lt_top.ne
      have h9 := interpError_Linf_le_nine_avg T hu
      have h12 : (eLpNorm (interpError T u) ⊤ μ).toReal ≤
          agouzalConst 2 ⊤ * (FiniteElement.triArea T)⁻¹ *
            (eLpNorm (interpError T u) 1 μ).toReal := by
        rw [agouzalConst_top]
        have hr_nn : 0 ≤ (FiniteElement.triArea T)⁻¹ * (eLpNorm (interpError T u) 1 μ).toReal :=
          mul_nonneg (inv_nonneg.mpr (FiniteElement.triArea_pos T).le) ENNReal.toReal_nonneg
        calc (eLpNorm (interpError T u) ⊤ μ).toReal
            ≤ 9 * ((FiniteElement.triArea T)⁻¹ * (eLpNorm (interpError T u) 1 μ).toReal) := by
              linarith
          _ ≤ ((2 : ℝ) + 1) * ((2 : ℝ) + 2) *
                ((FiniteElement.triArea T)⁻¹ * (eLpNorm (interpError T u) 1 μ).toReal) :=
              mul_le_mul_of_nonneg_right (by norm_num) hr_nn
          _ = _ := by ring
      have hle := ENNReal.ofReal_le_ofReal h12
      rw [ENNReal.ofReal_toReal htop_ne,
        ENNReal.ofReal_mul (mul_nonneg (agouzalConst_pos 2 ⊤).le
          (inv_nonneg.mpr (FiniteElement.triArea_pos T).le)),
        ENNReal.ofReal_mul (agouzalConst_pos 2 ⊤).le, ENNReal.ofReal_toReal h1_ne,
        ENNReal.ofReal_inv_of_pos (FiniteElement.triArea_pos T), FiniteElement.triArea_def,
        ofReal_volume_real T, ← ENNReal.rpow_neg_one] at hle
      simpa using hle
    exact ⟨hlow, hup⟩
  · by_cases hp1 : 1 < p.toReal
    · have hp_ge1 : 1 ≤ p := by
        rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hp1.le
      have hlow : ENNReal.ofReal (agouzalInvConst 2 p) *
          (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm (interpError T u) 1 μ ≤
          eLpNorm (interpError T u) p μ := by
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := interpError T u)
          (μ := μ) (p := 1) (q := p) hp_ge1 zero_lt_one
        dsimp [μ] at hcomp; simp only [Measure.restrict_apply_univ, div_one] at hcomp
        have hmul := mul_le_mul_right hcomp ((volume T.closedSimplex) ^ (1 / p.toReal - 1))
        rw [mul_comm (eLpNorm (interpError T u) p _)
            ((volume T.closedSimplex) ^ (1 - 1 / p.toReal)),
          ← mul_assoc ((volume T.closedSimplex) ^ (1 / p.toReal - 1)),
          ← ENNReal.rpow_add _ _ hvol_pos hvol_ne_top,
          show (1 / p.toReal - 1) + (1 - 1 / p.toReal) = 0 by ring, ENNReal.rpow_zero,
          one_mul] at hmul
        have hC : agouzalInvConst 2 p = 1 := by simp [hp_top, hp1.le]
        rwa [hC, ENNReal.ofReal_one, one_mul]
      exact ⟨hlow, relation1_p_upper_of_one_lt T hp_top hp1 hu⟩
    · have hp_le1_real : p.toReal ≤ 1 := not_lt.mp hp1
      have hp_le1 : p ≤ 1 := by
        rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hp_le1_real
      have hup : eLpNorm (interpError T u) p μ ≤ ENNReal.ofReal (agouzalConst 2 p) *
          (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm (interpError T u) 1 μ := by
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := interpError T u)
          (μ := μ) (p := p) (q := 1) hp_le1 hp
        dsimp [μ] at hcomp; simp only [Measure.restrict_apply_univ, div_one] at hcomp
        rw [agouzalConst_of_le_one 2 hp_top hp_le1_real, ENNReal.ofReal_one, one_mul,
          mul_comm ((volume T.closedSimplex) ^ (1 / p.toReal - 1))]
        exact hcomp
      refine ⟨?_, hup⟩
      rcases eq_or_lt_of_le hp_le1_real with hp_eq1 | hp_lt1
      · have hp_one : p = 1 := by rw [← ENNReal.ofReal_toReal hp_top, hp_eq1, ENNReal.ofReal_one]
        subst hp_one; simp [agouzalInvConst_apply]
      · exact relation1_p_lower_of_lt_one T hp.ne' hp_top hp_lt1 hu

/-- Unconditional $L^p$–$L^1$ norm equivalence for the linear interpolation error of any
quadratic function `u` on a planar triangle `T` across all `p ∈ (0, +∞]` (`.toReal` form). -/
theorem relation1_p_toReal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    agouzalInvConst 2 p * (FiniteElement.triArea T) ^ (1 / p.toReal - 1) *
        (eLpNorm (interpError T u) 1 μ).toReal ≤ (eLpNorm (interpError T u) p μ).toReal ∧
      (eLpNorm (interpError T u) p μ).toReal ≤
        agouzalConst 2 p * (FiniteElement.triArea T) ^ (1 / p.toReal - 1) *
          (eLpNorm (interpError T u) 1 μ).toReal := by
  intro μ
  obtain ⟨hlow, hup⟩ := relation1_p T hp hu
  have he_cont : Continuous (interpError T u) :=
    (contDiff_interpError T (contDiff_of_mem_polyFunSubmodule_two hu 2)).continuous
  have hp_lt_top : eLpNorm (interpError T u) p μ ≠ ∞ :=
    (memLp_of_continuous T he_cont p).eLpNorm_lt_top.ne
  have h1_lt_top : eLpNorm (interpError T u) 1 μ ≠ ∞ :=
    (memLp_of_continuous T he_cont 1).eLpNorm_lt_top.ne
  have hrpow_ne_top : (volume T.closedSimplex) ^ (1 / p.toReal - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (volume_closedSimplex_pos_and_ne_top T).1.ne'
      (volume_closedSimplex_pos_and_ne_top T).2
  have hrpow_toReal : ((volume T.closedSimplex) ^ (1 / p.toReal - 1)).toReal =
      (FiniteElement.triArea T) ^ (1 / p.toReal - 1) := by
    rw [← ENNReal.toReal_rpow, FiniteElement.triArea_def, measureReal_def]
  have hlow_real := ENNReal.toReal_mono hp_lt_top hlow
  have hup_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrpow_ne_top) h1_lt_top) hup
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (agouzalInvConst_pos 2 p).le,
    hrpow_toReal] at hlow_real
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (agouzalConst_pos 2 p).le,
    hrpow_toReal] at hup_real
  exact ⟨hlow_real, hup_real⟩

/-- Unconditional $L^1$–$L^2$ norm equivalence for the linear interpolation error of any
quadratic function `u` on a planar triangle `T`:
`C₂⁻¹ |T|^(1/2) ‖e‖_{L²(T)} ≤ ‖e‖_{L¹(T)} ≤ |T|^(1/2) ‖e‖_{L²(T)}`. -/
theorem relation2_1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    (agouzalConst 2 2)⁻¹ * (FiniteElement.triArea T) ^ (1 / 2 : ℝ) *
        (eLpNorm (interpError T u) 2 μ).toReal ≤ (eLpNorm (interpError T u) 1 μ).toReal ∧
      (eLpNorm (interpError T u) 1 μ).toReal ≤
        (FiniteElement.triArea T) ^ (1 / 2 : ℝ) * (eLpNorm (interpError T u) 2 μ).toReal := by
  intro μ
  obtain ⟨hlow, hup⟩ := relation1_p_toReal T (p := 2) (by norm_num) hu
  have hA_pos : 0 < FiniteElement.triArea T := FiniteElement.triArea_pos T
  have hC_pos : 0 < agouzalConst 2 2 := agouzalConst_pos 2 2
  have hinv2 : agouzalInvConst 2 2 = 1 := by
    rw [agouzalInvConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp),
      ite_eq_left_iff.mpr fun h ↦ by simp at h]
  have hexp : 1 / (2 : ℝ≥0∞).toReal - 1 = -(1 / 2 : ℝ) := by norm_num
  have hApow : (FiniteElement.triArea T) ^ (1 / 2 : ℝ) *
      (FiniteElement.triArea T) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hA_pos, add_neg_cancel, Real.rpow_zero]
  rw [hinv2, hexp, one_mul] at hlow
  rw [hexp] at hup
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hup
      (mul_nonneg (inv_nonneg.mpr hC_pos.le) (Real.rpow_nonneg hA_pos.le (1 / 2 : ℝ)))
    have hsimp : ((agouzalConst 2 2)⁻¹ * (FiniteElement.triArea T) ^ (1 / 2 : ℝ)) *
        (agouzalConst 2 2 * (FiniteElement.triArea T) ^ (-(1 / 2 : ℝ)) *
          (eLpNorm (interpError T u) 1 μ).toReal) = (eLpNorm (interpError T u) 1 μ).toReal := by
      calc _ = ((agouzalConst 2 2)⁻¹ * agouzalConst 2 2) *
            ((FiniteElement.triArea T) ^ (1 / 2 : ℝ) *
              (FiniteElement.triArea T) ^ (-(1 / 2 : ℝ))) *
            (eLpNorm (interpError T u) 1 μ).toReal := by ring
        _ = (eLpNorm (interpError T u) 1 μ).toReal := by
            rw [inv_mul_cancel₀ hC_pos.ne', hApow, one_mul, one_mul]
    linarith [hsimp]
  · have hmul := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hA_pos.le (1 / 2 : ℝ))
    have hsimp : (FiniteElement.triArea T) ^ (1 / 2 : ℝ) *
        ((FiniteElement.triArea T) ^ (-(1 / 2 : ℝ)) * (eLpNorm (interpError T u) 1 μ).toReal) =
        (eLpNorm (interpError T u) 1 μ).toReal := by
      rw [← mul_assoc, hApow, one_mul]
    linarith [hsimp]

/-- Unconditional $L^p$–$L^2$ norm equivalence for the linear interpolation error of any
quadratic function `u` on a planar triangle `T` across all `p ∈ (0, +∞]`. -/
theorem relation2_p (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    (agouzalInvConst 2 p * (agouzalConst 2 2)⁻¹) *
        (FiniteElement.triArea T) ^ (1 / p.toReal - 1 / 2) *
        (eLpNorm (interpError T u) 2 μ).toReal ≤ (eLpNorm (interpError T u) p μ).toReal ∧
      (eLpNorm (interpError T u) p μ).toReal ≤
        agouzalConst 2 p * (FiniteElement.triArea T) ^ (1 / p.toReal - 1 / 2) *
          (eLpNorm (interpError T u) 2 μ).toReal := by
  intro μ
  obtain ⟨h1_low, h1_up⟩ := relation1_p_toReal T hp hu
  obtain ⟨h2_low, h2_up⟩ := relation2_1 T hu
  have hA_pos : 0 < FiniteElement.triArea T := FiniteElement.triArea_pos T
  have hApow : (FiniteElement.triArea T) ^ (1 / p.toReal - 1) *
      (FiniteElement.triArea T) ^ (1 / 2 : ℝ) =
      (FiniteElement.triArea T) ^ (1 / p.toReal - 1 / 2) := by
    rw [← Real.rpow_add hA_pos, show (1 / p.toReal - 1) + 1 / 2 = 1 / p.toReal - 1 / 2 by ring]
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left h2_low
      (mul_nonneg (agouzalInvConst_pos 2 p).le (Real.rpow_nonneg hA_pos.le (1 / p.toReal - 1)))
    exact le_trans (le_of_eq (by rw [← hApow]; ring)) (hm.trans h1_low)
  · have hm := mul_le_mul_of_nonneg_left h2_up
      (mul_nonneg (agouzalConst_pos 2 p).le (Real.rpow_nonneg hA_pos.le (1 / p.toReal - 1)))
    exact h1_up.trans (hm.trans (le_of_eq (by rw [← hApow]; ring)))

/-- **Unconditional a posteriori $L^p$ interpolation error estimate** (repaired) for any quadratic
function `u` on a planar triangle `T` and any `p ∈ (0, +∞]`. -/
theorem error_estimate_Lp (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let μ := volume.restrict T.closedSimplex
    let H := TauCeti.PDE.hessianMatrix u 0
    let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
    let Q := ((FiniteElement.triArea T) ^ (2 / p.toReal) / 360) *
      ((d 0 + d 1 + d 2) ^ 2 - (d 0 * d 1 + d 1 * d 2 + d 2 * d 0))
    (agouzalInvConst 2 p * (agouzalConst 2 2)⁻¹) ^ 2 * Q ≤
        (eLpNorm (interpError T u) p μ).toReal ^ 2 ∧
      (eLpNorm (interpError T u) p μ).toReal ^ 2 ≤ (agouzalConst 2 p) ^ 2 * Q := by
  intro μ H d Q
  obtain ⟨hlow, hup⟩ := relation2_p T hp hu
  have hA_pos : 0 < FiniteElement.triArea T := FiniteElement.triArea_pos T
  have hC1_nn : 0 ≤ agouzalInvConst 2 p * (agouzalConst 2 2)⁻¹ :=
    mul_nonneg (agouzalInvConst_pos 2 p).le (inv_nonneg.mpr (agouzalConst_pos 2 2).le)
  have hlow_sq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC1_nn
    (Real.rpow_nonneg hA_pos.le _)) ENNReal.toReal_nonneg) hlow 2
  have hup_sq := pow_le_pow_left₀ ENNReal.toReal_nonneg hup 2
  have hpow2 : ((FiniteElement.triArea T) ^ (1 / p.toReal - 1 / 2)) ^ 2 =
      (FiniteElement.triArea T) ^ (2 / p.toReal - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_pos.le, Nat.cast_ofNat]; congr 1; ring
  have hnad := nadler_L2_error_sq T hu
  dsimp at hnad
  have hscale : (FiniteElement.triArea T) ^ (2 / p.toReal - 1) * (FiniteElement.triArea T / 360) =
      (FiniteElement.triArea T) ^ (2 / p.toReal) / 360 := by
    have hA_eq : (FiniteElement.triArea T) ^ (2 / p.toReal - 1) * FiniteElement.triArea T =
        (FiniteElement.triArea T) ^ (2 / p.toReal) := by
      nth_rw 2 [← Real.rpow_one (FiniteElement.triArea T)]
      rw [← Real.rpow_add hA_pos, sub_add_cancel]
    calc _ = ((FiniteElement.triArea T) ^ (2 / p.toReal - 1) * FiniteElement.triArea T) /
          360 := by ring
      _ = (FiniteElement.triArea T) ^ (2 / p.toReal) / 360 := by rw [hA_eq]
  have hQ_eq : (FiniteElement.triArea T) ^ (2 / p.toReal - 1) *
      (eLpNorm (interpError T u) 2 μ).toReal ^ 2 = Q := by
    rw [hnad]; dsimp [Q, d, H]; rw [← mul_assoc, hscale]
  rw [mul_pow, mul_pow, hpow2, mul_assoc _ ((FiniteElement.triArea T) ^ (2 / p.toReal - 1)),
    hQ_eq] at hlow_sq hup_sq
  exact ⟨hlow_sq, hup_sq⟩

/-- Disproof of the literal `|T| / 180` and `+` RHS equality printed in the preprint's $L^p$
error estimate under all standing hypotheses (specialized at `p = 2`). -/
theorem error_estimate_Lp_literal_false :
    ¬ ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (p : ℝ≥0∞),
      0 < p → ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 →
          let H := TauCeti.PDE.hessianMatrix u 0
          let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
          (FiniteElement.triArea T) ^ (2 / p.toReal - 1) *
              (eLpNorm (interpError T u) 2 (volume.restrict T.closedSimplex)).toReal ^ 2 =
            ((FiniteElement.triArea T) ^ (2 / p.toReal) / 180) *
              ((d 0 + d 1 + d 2) ^ 2 + d 0 * d 1 + d 1 * d 2 + d 2 * d 0) := by
  intro hforall
  apply nadler_literal_false
  intro T u hu
  simpa using hforall T 2 (by norm_num) u hu

end LpInterpolationEstimates

/-! ### 2. $W^{1,p}$ Gradient Error Estimates `(2.12)`–`(2.14)` (Section 2.2) -/

section GradientLpEstimates

/-- Component `j` of the gradient of the linear interpolation error `∂(u - u_I)/∂x_j`. -/
noncomputable def interpGradComp {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradient (interpError T u) x j

/-- Unapplied definitional unfolding of `interpGradComp`. -/
theorem interpGradComp_def {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) :
    interpGradComp T u j = fun x ↦ gradient (interpError T u) x j := by
  ext x; rw [interpGradComp]

/-- Pointwise evaluation formula for `interpGradComp`. -/
@[simp]
theorem interpGradComp_apply {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    interpGradComp T u j x = gradient (interpError T u) x j := by
  rw [interpGradComp_def]

/-- Squared gradient component `(∂(u - u_I)/∂x_j(x))^2`. -/
noncomputable def interpGradCompSq {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  interpGradComp T u j x ^ 2

/-- Unapplied definitional unfolding of `interpGradCompSq`. -/
theorem interpGradCompSq_def {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) :
    interpGradCompSq T u j = fun x ↦ interpGradComp T u j x ^ 2 := by
  ext x; rw [interpGradCompSq]

/-- Pointwise evaluation formula for `interpGradCompSq`. -/
@[simp]
theorem interpGradCompSq_apply {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    interpGradCompSq T u j x = interpGradComp T u j x ^ 2 := by
  rw [interpGradCompSq_def]

/-- Componentwise $L^p$ gradient seminorm `(∑ j, ‖∂(u - u_I)/∂x_j‖_{L^p(T)}^p)^{1/p}`. -/
noncomputable def gradComponentLpNorm {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) : ℝ :=
  (∑ j : Fin d,
    (eLpNorm (interpGradComp T u j) (ENNReal.ofReal p)
      (volume.restrict T.closedSimplex)).toReal ^ p) ^ (1 / p)

/-- Unapplied definitional unfolding of `gradComponentLpNorm`. -/
theorem gradComponentLpNorm_def {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) :
    gradComponentLpNorm T u p = (∑ j : Fin d,
      (eLpNorm (interpGradComp T u j) (ENNReal.ofReal p)
        (volume.restrict T.closedSimplex)).toReal ^ p) ^ (1 / p) := by
  rw [gradComponentLpNorm]

/-- Evaluation formula for `gradComponentLpNorm`. -/
@[simp]
theorem gradComponentLpNorm_apply {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) :
    gradComponentLpNorm T u p = (∑ j : Fin d,
      (eLpNorm (interpGradComp T u j) (ENNReal.ofReal p)
        (volume.restrict T.closedSimplex)).toReal ^ p) ^ (1 / p) := by
  rw [gradComponentLpNorm_def]

/-- Nonnegativity of `gradComponentLpNorm`. -/
theorem gradComponentLpNorm_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) :
    0 ≤ gradComponentLpNorm T u p := by
  rw [gradComponentLpNorm_apply]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) _

/-- Euclidean $L^p$ gradient seminorm `‖x ↦ ‖∇(u - u_I)(x)‖‖_{L^p(T)}`. -/
noncomputable def gradEuclidLpNorm {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞) : ℝ :=
  (eLpNorm (fun x ↦ ‖gradient (interpError T u) x‖) p
    (volume.restrict T.closedSimplex)).toReal

/-- Unapplied definitional unfolding of `gradEuclidLpNorm`. -/
theorem gradEuclidLpNorm_def {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞) :
    gradEuclidLpNorm T u p = (eLpNorm (fun x ↦ ‖gradient (interpError T u) x‖) p
      (volume.restrict T.closedSimplex)).toReal := by
  rw [gradEuclidLpNorm]

/-- Evaluation formula for `gradEuclidLpNorm`. -/
@[simp]
theorem gradEuclidLpNorm_apply {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞) :
    gradEuclidLpNorm T u p = (eLpNorm (fun x ↦ ‖gradient (interpError T u) x‖) p
      (volume.restrict T.closedSimplex)).toReal := by
  rw [gradEuclidLpNorm_def]

/-- Nonnegativity of `gradEuclidLpNorm`. -/
theorem gradEuclidLpNorm_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞) :
    0 ≤ gradEuclidLpNorm T u p := by
  rw [gradEuclidLpNorm_apply]
  exact ENNReal.toReal_nonneg

/-- Pointwise nonnegativity of `interpGradCompSq`. -/
theorem interpGradCompSq_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ interpGradCompSq T u j x := by
  rw [interpGradCompSq_apply]; exact sq_nonneg _

/-- Continuity of `interpGradComp T u j` whenever `u` is quadratic. -/
theorem interpGradComp_continuous {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    Continuous (interpGradComp T u j) := by
  obtain ⟨H, b, c, hH, heq⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp
    (interpError_mem_polyFunSubmodule_two T hu)
  have hgrad : interpGradComp T u j = fun x ↦ ⟪WithLp.toLp 2 (H j), x⟫_ℝ + b.ofLp j := by
    ext x
    rw [interpGradComp_apply, heq, gradient_quadraticFun_of_isSymm hH b c x]
    simp only [PiLp.add_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct]
    exact congrArg (· + b.ofLp j) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  rw [hgrad]
  exact (innerSL ℝ (WithLp.toLp 2 (H j))).continuous.add continuous_const

/-- Continuity of `x ↦ ‖gradient (interpError T u) x‖` whenever `u` is quadratic. -/
theorem gradEuclid_continuous {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    Continuous fun x ↦ ‖gradient (interpError T u) x‖ := by
  obtain ⟨H, b, c, hH, heq⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp
    (interpError_mem_polyFunSubmodule_two T hu)
  have hfun : (fun x ↦ ‖gradient (interpError T u) x‖) =
      fun x ↦ ‖WithLp.toLp 2 (H *ᵥ x.ofLp) + b‖ := by
    ext x; rw [heq, gradient_quadraticFun_of_isSymm hH b c x]
  rw [hfun]
  exact (((Matrix.toEuclideanLin H).toContinuousLinearMap.continuous).add continuous_const).norm

/-- Every squared gradient component `interpGradCompSq T u j` of a quadratic function `u`
is again a quadratic function in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2`. -/
theorem interpGradCompSq_mem_polyFunSubmodule_two {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    interpGradCompSq T u j ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
  obtain ⟨H, b, c, hH, heq⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp
    (interpError_mem_polyFunSubmodule_two T hu)
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (H j)
  let s : ℝ := b.ofLp j
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k ↦ 2 * w.ofLp i * w.ofLp k
  have hM : M.IsSymm := by ext i k; simp only [M, Matrix.transpose_apply, Matrix.of_apply]; ring
  rw [mem_polyFunSubmodule_two_iff_quadraticFun]
  refine ⟨M, (2 * s) • w, s ^ 2, hM, ?_⟩
  ext x
  have hcomp : interpGradComp T u j x = ⟪w, x⟫_ℝ + s := by
    rw [interpGradComp_apply, heq, gradient_quadraticFun_of_isSymm hH b c x]
    simp only [PiLp.add_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, w, s]
    exact congrArg (· + b.ofLp j) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  have hquad : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = 2 * ⟪w, x⟫_ℝ ^ 2 := by
    have hdot : ⟪w, x⟫_ℝ = ∑ i : Fin d, w.ofLp i * x.ofLp i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, hdot, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [interpGradCompSq_apply, hcomp, quadraticFun_apply, hquad, inner_smul_left, conj_trivial]
  ring

/-- The squared Euclidean gradient norm `x ↦ ‖gradient (interpError T u) x‖ ^ 2` of a quadratic
function `u` belongs to `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2`. -/
theorem interpGradNormSq_mem_polyFunSubmodule_two {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    (fun x ↦ ‖gradient (interpError T u) x‖ ^ 2) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
  have hsum : (fun x ↦ ‖gradient (interpError T u) x‖ ^ 2) =
      ∑ j : Fin d, interpGradCompSq T u j := by
    ext x
    rw [Finset.sum_apply, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [interpGradCompSq_apply, interpGradComp_apply, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦ interpGradCompSq_mem_polyFunSubmodule_two T hu j

/-- Constant equivalence `agouzalInvConst d (ENNReal.ofReal (p / 2)) ^ (1 / 2) =
agouzalConst d (ENNReal.ofReal (2 / p)) ^ (-(1 / p))` for all `p > 0`. -/
theorem agouzalInvConst_half_rpow_half (d : ℕ) {p : ℝ} (hp : 0 < p) :
    agouzalInvConst d (ENNReal.ofReal (p / 2)) ^ (1 / 2 : ℝ) =
      agouzalConst d (ENNReal.ofReal (2 / p)) ^ (-(1 / p)) := by
  have hp2 : 0 < p / 2 := half_pos hp
  by_cases h2p : 2 ≤ p
  · have h1 : 1 ≤ (ENNReal.ofReal (p / 2)).toReal := by
      rw [ENNReal.toReal_ofReal hp2.le]; linarith
    have h2 : (ENNReal.ofReal (2 / p)).toReal ≤ 1 := by
      rw [ENNReal.toReal_ofReal (by positivity)]; exact (div_le_one hp).mpr h2p
    rw [agouzalInvConst_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.ofReal_ne_top),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), Real.one_rpow,
      agouzalConst_of_le_one d ENNReal.ofReal_ne_top h2, Real.one_rpow]
  · have hp_lt : p < 2 := not_le.mp h2p
    have h1 : ¬ 1 ≤ (ENNReal.ofReal (p / 2)).toReal := by
      rw [ENNReal.toReal_ofReal hp2.le]; linarith
    rw [agouzalInvConst_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.ofReal_ne_top),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ENNReal.toReal_ofReal hp2.le,
      show 1 / (p / 2) = 2 / p by ring, ← Real.rpow_mul (agouzalConst_pos d _).le,
      show -(2 / p) * (1 / 2 : ℝ) = -(1 / p) by ring]

/-- Equivalence `(‖v_j‖_{L^{p/2}(T)})^{1/2} = ‖∂(u - u_I)/∂x_j‖_{L^p(T)}` for `0 < p`. -/
theorem eLpNorm_interpGradCompSq_rpow_half {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ} (_hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    let μ := volume.restrict T.closedSimplex
    (eLpNorm (interpGradCompSq T u j) (ENNReal.ofReal (p / 2)) μ).toReal ^ (1 / 2 : ℝ) =
      (eLpNorm (interpGradComp T u j) (ENNReal.ofReal p) μ).toReal := by
  have hdiv : ENNReal.ofReal (p / 2) = ENNReal.ofReal p / 2 := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [interpGradCompSq_def, hdiv]
  exact eLpNorm_sq_rpow_half T (interpGradComp_continuous T hu j) (ENNReal.ofReal p)

/-- Equivalence `(‖v_j‖_{L^∞(T)})^{1/2} = ‖∂(u - u_I)/∂x_j‖_{L^∞(T)}`. -/
theorem eLpNorm_interpGradCompSq_top_rpow_half {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    let μ := volume.restrict T.closedSimplex
    (eLpNorm (interpGradCompSq T u j) ⊤ μ).toReal ^ (1 / 2 : ℝ) =
      (eLpNorm (interpGradComp T u j) ⊤ μ).toReal := by
  have hdiv : (⊤ : ℝ≥0∞) / 2 = ⊤ :=
    ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  rw [interpGradCompSq_def]
  nth_rw 1 [← hdiv]
  exact eLpNorm_sq_rpow_half T (interpGradComp_continuous T hu j) ⊤

private lemma lp_l2_of_sq_polyFun {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ≥0∞} (hp : 0 < p) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f)
    (hf2 : (fun x ↦ f x ^ 2) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    let μ := volume.restrict T.closedSimplex
    agouzalInvConst d (p / 2) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (1 / p.toReal - 1 / 2) * (eLpNorm f 2 μ).toReal ≤
      (eLpNorm f p μ).toReal ∧
    (eLpNorm f p μ).toReal ≤
      agouzalConst d (p / 2) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (1 / p.toReal - 1 / 2) * (eLpNorm f 2 μ).toReal := by
  intro μ
  have hq : 0 < p / 2 := by
    by_cases hp_top : p = ⊤
    · subst hp_top
      rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact zero_lt_one.trans_le le_top
    · exact ENNReal.div_pos_iff.mpr ⟨hp.ne', by norm_num⟩
  obtain ⟨hlow, hup⟩ := cnormequi_toReal T hq hf2 (fun _ _ ↦ sq_nonneg _)
  have hV_pos : 0 < volume.real T.closedSimplex := SimplexSpline.volume_real_closedSimplex_pos T
  have hexp : (1 / (p / 2).toReal - 1) * (1 / 2 : ℝ) = 1 / p.toReal - 1 / 2 := by
    by_cases hp_top : p = ⊤
    · subst hp_top
      rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]; norm_num
    · rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
      field_simp [(ENNReal.toReal_pos hp.ne' hp_top).ne']
  have hL1 : (eLpNorm (fun x ↦ f x ^ 2) 1 μ).toReal ^ (1 / 2 : ℝ) = (eLpNorm f 2 μ).toReal := by
    have h := eLpNorm_sq_rpow_half T hf_cont 2
    simpa [show (2 : ℝ≥0∞) / 2 = 1 from ENNReal.div_self (by norm_num) (by norm_num)] using h
  have hlow_r := Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg (agouzalInvConst_pos d _).le (Real.rpow_nonneg hV_pos.le _))
      ENNReal.toReal_nonneg) hlow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hup_r := Real.rpow_le_rpow ENNReal.toReal_nonneg hup (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (mul_nonneg (agouzalInvConst_pos d _).le (Real.rpow_nonneg hV_pos.le _))
      ENNReal.toReal_nonneg,
    Real.mul_rpow (agouzalInvConst_pos d _).le (Real.rpow_nonneg hV_pos.le _),
    ← Real.rpow_mul hV_pos.le, hexp, hL1, eLpNorm_sq_rpow_half T hf_cont p] at hlow_r
  rw [Real.mul_rpow (mul_nonneg (agouzalConst_pos d _).le (Real.rpow_nonneg hV_pos.le _))
      ENNReal.toReal_nonneg,
    Real.mul_rpow (agouzalConst_pos d _).le (Real.rpow_nonneg hV_pos.le _),
    ← Real.rpow_mul hV_pos.le, hexp, hL1, eLpNorm_sq_rpow_half T hf_cont p] at hup_r
  exact ⟨hlow_r, hup_r⟩

/-- Componentwise $L^p$–$L^2$ gradient lower bound for all `p > 0`:
`C_{2/p}^{-1/p} |T|^{1/p - 1/2} ‖∂(u - u_I)/∂x_j‖_{L^2(T)} ≤ ‖∂(u - u_I)/∂x_j‖_{L^p(T)}`. -/
theorem gradComp_lower_p2 {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    let μ := volume.restrict T.closedSimplex
    agouzalConst d (ENNReal.ofReal (2 / p)) ^ (-(1 / p)) *
        (volume.real T.closedSimplex) ^ (1 / p - 1 / 2) *
        (eLpNorm (interpGradComp T u j) 2 μ).toReal ≤
      (eLpNorm (interpGradComp T u j) (ENNReal.ofReal p) μ).toReal := by
  have hf2 : (fun x ↦ interpGradComp T u j x ^ 2) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
    simpa [interpGradCompSq_def] using interpGradCompSq_mem_polyFunSubmodule_two T hu j
  have h := (lp_l2_of_sq_polyFun T (ENNReal.ofReal_pos.mpr hp)
    (interpGradComp_continuous T hu j) hf2).1
  have hdiv : ENNReal.ofReal p / 2 = ENNReal.ofReal (p / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rwa [hdiv, agouzalInvConst_half_rpow_half d hp, ENNReal.toReal_ofReal hp.le] at h

/-- Componentwise $L^p$–$L^2$ gradient upper bound for all `p > 0`:
`‖∂(u - u_I)/∂x_j‖_{L^p(T)} ≤ C_{p/2}^{1/2} |T|^{1/p - 1/2} ‖∂(u - u_I)/∂x_j‖_{L^2(T)}`. -/
theorem gradComp_upper_p2 {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    let μ := volume.restrict T.closedSimplex
    (eLpNorm (interpGradComp T u j) (ENNReal.ofReal p) μ).toReal ≤
      agouzalConst d (ENNReal.ofReal (p / 2)) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (1 / p - 1 / 2) *
        (eLpNorm (interpGradComp T u j) 2 μ).toReal := by
  have hf2 : (fun x ↦ interpGradComp T u j x ^ 2) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
    simpa [interpGradCompSq_def] using interpGradCompSq_mem_polyFunSubmodule_two T hu j
  have h := (lp_l2_of_sq_polyFun T (ENNReal.ofReal_pos.mpr hp)
    (interpGradComp_continuous T hu j) hf2).2
  have hdiv : ENNReal.ofReal p / 2 = ENNReal.ofReal (p / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rwa [hdiv, ENNReal.toReal_ofReal hp.le] at h

/-- Componentwise $L^\infty$–$L^2$ gradient lower bound:
`|T|^{-1/2} ‖∂(u - u_I)/∂x_j‖_{L^2(T)} ≤ ‖∂(u - u_I)/∂x_j‖_{L^∞(T)}`. -/
theorem gradComp_lower_top {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    let μ := volume.restrict T.closedSimplex
    (volume.real T.closedSimplex) ^ (-(1 / 2 : ℝ)) *
        (eLpNorm (interpGradComp T u j) 2 μ).toReal ≤
      (eLpNorm (interpGradComp T u j) ⊤ μ).toReal := by
  have hf2 : (fun x ↦ interpGradComp T u j x ^ 2) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
    simpa [interpGradCompSq_def] using interpGradCompSq_mem_polyFunSubmodule_two T hu j
  have h := (lp_l2_of_sq_polyFun T (p := ⊤) (zero_lt_one.trans_le le_top)
    (interpGradComp_continuous T hu j) hf2).1
  rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at h
  simpa [agouzalInvConst_apply] using h

/-- Componentwise $L^\infty$–$L^2$ gradient upper bound:
`‖∂(u - u_I)/∂x_j‖_{L^∞(T)} ≤ ((d + 1)(d + 2))^{1/2} |T|^{-1/2} ‖∂(u - u_I)/∂x_j‖_{L^2(T)}`. -/
theorem gradComp_upper_top {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (j : Fin d) :
    let μ := volume.restrict T.closedSimplex
    (eLpNorm (interpGradComp T u j) ⊤ μ).toReal ≤
      ((d + 1 : ℝ) * (d + 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (-(1 / 2 : ℝ)) *
        (eLpNorm (interpGradComp T u j) 2 μ).toReal := by
  have hf2 : (fun x ↦ interpGradComp T u j x ^ 2) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
    simpa [interpGradCompSq_def] using interpGradCompSq_mem_polyFunSubmodule_two T hu j
  have h := (lp_l2_of_sq_polyFun T (p := ⊤) (zero_lt_one.trans_le le_top)
    (interpGradComp_continuous T hu j) hf2).2
  rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), agouzalConst_top] at h
  simpa using h

/-- Coincidence of `gradComponentLpNorm T u 2` and `gradEuclidLpNorm T u 2` for quadratic `u`. -/
theorem gradComponentLpNorm_two_eq {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    gradComponentLpNorm T u 2 = gradEuclidLpNorm T u 2 := by
  rw [gradComponentLpNorm_apply, gradEuclidLpNorm_apply]
  have hsum_sq : ∑ j : Fin d, (eLpNorm (interpGradComp T u j) (ENNReal.ofReal 2)
      (volume.restrict T.closedSimplex)).toReal ^ (2 : ℝ) =
      (eLpNorm (fun x ↦ ‖gradient (interpError T u) x‖) 2
        (volume.restrict T.closedSimplex)).toReal ^ 2 := by
    have hint_j : ∀ j : Fin d, IntegrableOn (fun x ↦ interpGradComp T u j x ^ 2)
        T.closedSimplex := fun j ↦
      ((interpGradComp_continuous T hu j).pow 2).continuousOn.integrableOn_compact
        T.isCompact_closedSimplex
    have hsq_j : ∀ j : Fin d, (eLpNorm (interpGradComp T u j) (ENNReal.ofReal 2)
        (volume.restrict T.closedSimplex)).toReal ^ (2 : ℝ) =
        ∫ x in T.closedSimplex, interpGradComp T u j x ^ 2 := fun j ↦ by
      rw [ENNReal.ofReal_ofNat, Real.rpow_two]
      exact eLpNorm_two_toReal_sq_eq_integral T (interpGradComp_continuous T hu j)
    simp_rw [hsq_j]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j,
      eLpNorm_two_toReal_sq_eq_integral T (gradEuclid_continuous T hu)]
    refine setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [interpGradComp_apply, Real.norm_eq_abs, sq_abs]
  rw [hsum_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Componentwise $L^p$–$L^2$ gradient norm equivalence for all `p > 0` and any quadratic
function `u` on a `d`-simplex `T`. -/
theorem grad_lp_l2_equiv {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    dnormUnder d p * agouzalInvConst d (ENNReal.ofReal (p / 2)) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (1 / p - 1 / 2) * gradEuclidLpNorm T u 2 ≤
      gradComponentLpNorm T u p ∧
    gradComponentLpNorm T u p ≤
      dnormOver d p * agouzalConst d (ENNReal.ofReal (p / 2)) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (1 / p - 1 / 2) * gradEuclidLpNorm T u 2 := by
  let μ := volume.restrict T.closedSimplex
  let a : Fin d → ℝ := fun j ↦ (eLpNorm (interpGradComp T u j) 2 μ).toReal
  let b : Fin d → ℝ := fun j ↦ (eLpNorm (interpGradComp T u j) (ENNReal.ofReal p) μ).toReal
  have ha_nn : ∀ j, 0 ≤ a j := fun _ ↦ ENNReal.toReal_nonneg
  have hV_pos : 0 < volume.real T.closedSimplex := SimplexSpline.volume_real_closedSimplex_pos T
  let cLow : ℝ := agouzalInvConst d (ENNReal.ofReal (p / 2)) ^ (1 / 2 : ℝ) *
    (volume.real T.closedSimplex) ^ (1 / p - 1 / 2)
  let cHigh : ℝ := agouzalConst d (ENNReal.ofReal (p / 2)) ^ (1 / 2 : ℝ) *
    (volume.real T.closedSimplex) ^ (1 / p - 1 / 2)
  have hcLow_nn : 0 ≤ cLow :=
    mul_nonneg (Real.rpow_nonneg (agouzalInvConst_pos d _).le _) (Real.rpow_nonneg hV_pos.le _)
  have hcHigh_nn : 0 ≤ cHigh :=
    mul_nonneg (Real.rpow_nonneg (agouzalConst_pos d _).le _) (Real.rpow_nonneg hV_pos.le _)
  have hsum_low : cLow ^ p * ∑ j : Fin d, a j ^ p ≤ ∑ j : Fin d, b j ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := gradComp_lower_p2 T hp hu j
    rw [← agouzalInvConst_half_rpow_half d hp] at hj
    rw [← Real.mul_rpow hcLow_nn (ha_nn j)]
    exact Real.rpow_le_rpow (mul_nonneg hcLow_nn (ha_nn j)) hj hp.le
  have hsum_up : ∑ j : Fin d, b j ^ p ≤ cHigh ^ p * ∑ j : Fin d, a j ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Real.mul_rpow hcHigh_nn (ha_nn j)]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (gradComp_upper_p2 T hp hu j) hp.le
  have ha_sum_nn : 0 ≤ ∑ j : Fin d, a j ^ p :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha_nn j) _
  have hr_low := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hcLow_nn _) ha_sum_nn) hsum_low
    (div_nonneg zero_le_one hp.le)
  have hr_up := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hsum_up
    (div_nonneg zero_le_one hp.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hcLow_nn _) ha_sum_nn, ← Real.rpow_mul hcLow_nn,
    mul_one_div_cancel hp.ne', Real.rpow_one] at hr_low
  rw [Real.mul_rpow (Real.rpow_nonneg hcHigh_nn _) ha_sum_nn, ← Real.rpow_mul hcHigh_nn,
    mul_one_div_cancel hp.ne', Real.rpow_one] at hr_up
  obtain ⟨hd_low, hd_up⟩ := dnormequi (d := d) hp ha_nn
  have ha2_eq : (∑ j : Fin d, a j ^ 2) ^ (1 / 2 : ℝ) = gradEuclidLpNorm T u 2 := by
    have h2 := gradComponentLpNorm_two_eq T hu
    rw [gradComponentLpNorm_apply] at h2
    convert h2 using 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.ofReal_ofNat, Real.rpow_two]
  rw [ha2_eq] at hd_low hd_up
  change _ ≤ (∑ j : Fin d, b j ^ p) ^ (1 / p) ∧ (∑ j : Fin d, b j ^ p) ^ (1 / p) ≤ _
  rw [← gradComponentLpNorm_apply]
  refine ⟨?_, ?_⟩
  · exact le_trans (le_of_eq (by dsimp [cLow]; ring))
      ((mul_le_mul_of_nonneg_left hd_low hcLow_nn).trans hr_low)
  · exact hr_up.trans ((mul_le_mul_of_nonneg_left hd_up hcHigh_nn).trans
      (le_of_eq (by dsimp [cHigh]; ring)))

/-- Euclidean $L^p$–$L^2$ gradient norm equivalence across all `p ∈ (0, +∞]`:
`agouzalInvConst d (p / 2) ^ (1 / 2) * |T|^{1/p - 1/2} * ‖∇e‖_{L^2} ≤ ‖∇e‖_{L^p} ≤
agouzalConst d (p / 2) ^ (1 / 2) * |T|^{1/p - 1/2} * ‖∇e‖_{L^2}`. -/
theorem gradEuclid_lp_l2_equiv {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ≥0∞} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    agouzalInvConst d (p / 2) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (1 / p.toReal - 1 / 2) * gradEuclidLpNorm T u 2 ≤
      gradEuclidLpNorm T u p ∧
    gradEuclidLpNorm T u p ≤
      agouzalConst d (p / 2) ^ (1 / 2 : ℝ) *
        (volume.real T.closedSimplex) ^ (1 / p.toReal - 1 / 2) * gradEuclidLpNorm T u 2 := by
  simpa [gradEuclidLpNorm_apply] using lp_l2_of_sq_polyFun T hp (gradEuclid_continuous T hu)
    (interpGradNormSq_mem_polyFunSubmodule_two T hu)

private lemma square_lp_l2_H1_bound (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2)
    {r cLow cHigh Np : ℝ} (hcL : 0 ≤ cLow) (hNp : 0 ≤ Np)
    (hlow : cLow * (volume.real T.closedSimplex) ^ (1 / r - 1 / 2) * gradEuclidLpNorm T u 2 ≤ Np)
    (hup : Np ≤ cHigh * (volume.real T.closedSimplex) ^ (1 / r - 1 / 2) *
      gradEuclidLpNorm T u 2) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let Q := ((FiniteElement.triArea T) ^ (2 / r - 2) / 48) *
      ∑ i : Fin 3, ((triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
        ‖triEdge T i‖ ^ 2
    cLow ^ 2 * Q ≤ Np ^ 2 ∧ Np ^ 2 ≤ cHigh ^ 2 * Q := by
  intro H Q
  have hA_pos : 0 < FiniteElement.triArea T := FiniteElement.triArea_pos T
  rw [← FiniteElement.triArea_def] at hlow hup
  have hlow_sq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hcL
    (Real.rpow_nonneg hA_pos.le _)) (gradEuclidLpNorm_nonneg T u 2)) hlow 2
  have hup_sq := pow_le_pow_left₀ hNp hup 2
  have hpow2 : ((FiniteElement.triArea T) ^ (1 / r - 1 / 2)) ^ 2 =
      (FiniteElement.triArea T) ^ (2 / r - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_pos.le, Nat.cast_ofNat]; congr 1; ring
  have hH1 : gradEuclidLpNorm T u 2 ^ 2 = (1 / (48 * FiniteElement.triArea T)) *
      ∑ i : Fin 3, ((triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
        ‖triEdge T i‖ ^ 2 := by
    rw [gradEuclidLpNorm_apply]; exact error_estimate_H1 T hu
  have hscale : (FiniteElement.triArea T) ^ (2 / r - 1) * (1 / (48 * FiniteElement.triArea T)) =
      (FiniteElement.triArea T) ^ (2 / r - 2) / 48 := by
    have hA_inv : (FiniteElement.triArea T) ^ (2 / r - 1) * (FiniteElement.triArea T)⁻¹ =
        (FiniteElement.triArea T) ^ (2 / r - 2) := by
      rw [← Real.rpow_neg_one (FiniteElement.triArea T), ← Real.rpow_add hA_pos]; congr 1; ring
    calc _ = ((FiniteElement.triArea T) ^ (2 / r - 1) * (FiniteElement.triArea T)⁻¹) / 48 := by
          ring
      _ = (FiniteElement.triArea T) ^ (2 / r - 2) / 48 := by rw [hA_inv]
  have hQ_eq : (FiniteElement.triArea T) ^ (2 / r - 1) * gradEuclidLpNorm T u 2 ^ 2 = Q := by
    rw [hH1, ← mul_assoc, hscale]
  rw [mul_pow, mul_pow, hpow2, mul_assoc _ ((FiniteElement.triArea T) ^ (2 / r - 1)),
    hQ_eq] at hlow_sq hup_sq
  exact ⟨hlow_sq, hup_sq⟩

/-- **A posteriori componentwise $W^{1,p}$ gradient error estimate** for any quadratic function
`u` on a planar triangle `T` and any `0 < p < ∞`. -/
theorem error_estimate_W1p (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let Q := ((FiniteElement.triArea T) ^ (2 / p - 2) / 48) *
      ∑ i : Fin 3, ((triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
        ‖triEdge T i‖ ^ 2
    (dnormUnder 2 p) ^ 2 * agouzalInvConst 2 (ENNReal.ofReal (p / 2)) * Q ≤
        gradComponentLpNorm T u p ^ 2 ∧
      gradComponentLpNorm T u p ^ 2 ≤
        (dnormOver 2 p) ^ 2 * agouzalConst 2 (ENNReal.ofReal (p / 2)) * Q := by
  obtain ⟨hlow, hup⟩ := grad_lp_l2_equiv T hp hu
  have hd_nn : 0 ≤ dnormUnder 2 p := by rw [dnormUnder_apply]; split_ifs <;> positivity
  have hsq := square_lp_l2_H1_bound T hu
    (mul_nonneg hd_nn (Real.rpow_nonneg (agouzalInvConst_pos 2 _).le _))
    (gradComponentLpNorm_nonneg T u p) hlow hup
  rwa [mul_pow, mul_pow, rpow_half_sq (agouzalInvConst_pos 2 _).le,
    rpow_half_sq (agouzalConst_pos 2 _).le] at hsq

/-- **A posteriori Euclidean $W^{1,p}$ gradient error estimate** for any quadratic function `u`
on a planar triangle `T` across all `p ∈ (0, +∞]`. -/
theorem error_estimate_W1p_euclid (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let Q := ((FiniteElement.triArea T) ^ (2 / p.toReal - 2) / 48) *
      ∑ i : Fin 3, ((triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
        ‖triEdge T i‖ ^ 2
    agouzalInvConst 2 (p / 2) * Q ≤ gradEuclidLpNorm T u p ^ 2 ∧
      gradEuclidLpNorm T u p ^ 2 ≤ agouzalConst 2 (p / 2) * Q := by
  obtain ⟨hlow, hup⟩ := gradEuclid_lp_l2_equiv T hp hu
  have hsq := square_lp_l2_H1_bound T hu
    (Real.rpow_nonneg (agouzalInvConst_pos 2 _).le _)
    (gradEuclidLpNorm_nonneg T u p) hlow hup
  rwa [rpow_half_sq (agouzalInvConst_pos 2 _).le, rpow_half_sq (agouzalConst_pos 2 _).le] at hsq

/-- **A posteriori $W^{1,\infty}$ gradient error estimate** for any quadratic function `u` on a
planar triangle `T`. -/
theorem error_estimate_W1inf (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let Q := (1 / (48 * FiniteElement.triArea T ^ 2)) *
      ∑ i : Fin 3, ((triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
        ‖triEdge T i‖ ^ 2
    Q ≤ gradEuclidLpNorm T u ⊤ ^ 2 ∧ gradEuclidLpNorm T u ⊤ ^ 2 ≤ 12 * Q := by
  intro H Q
  have h := error_estimate_W1p_euclid T (p := ⊤) (zero_lt_one.trans_le le_top) hu
  have htop : (⊤ : ℝ≥0∞) / 2 = ⊤ :=
    ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hQ_eq : ((FiniteElement.triArea T) ^ (2 / (⊤ : ℝ≥0∞).toReal - 2) / 48) *
      ∑ i : Fin 3, ((triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
        ‖triEdge T i‖ ^ 2 = Q := by
    have hpow : (FiniteElement.triArea T) ^ (2 / (⊤ : ℝ≥0∞).toReal - 2) =
        (FiniteElement.triArea T ^ 2)⁻¹ := by
      simp only [ENNReal.toReal_top, div_zero, zero_sub]
      rw [← Real.rpow_natCast (FiniteElement.triArea T) 2, Nat.cast_ofNat,
        Real.rpow_neg (FiniteElement.triArea_pos T).le]
    rw [hpow]; dsimp [Q]; ring_nf
  have hinv_top : agouzalInvConst 2 ⊤ = 1 := by simp [agouzalInvConst_apply]
  dsimp at h
  rw [htop, hinv_top, one_mul, agouzalConst_top] at h
  rw [ENNReal.toReal_top] at hQ_eq
  rw [hQ_eq] at h
  simpa [show ((2 : ℝ) + 1) * ((2 : ℝ) + 2) = 12 by norm_num] using h

end GradientLpEstimates

end Papers.arxiv_1201_1632

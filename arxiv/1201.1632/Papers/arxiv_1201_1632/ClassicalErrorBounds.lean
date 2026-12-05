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

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Classical Quadratic Interpolation Error Bounds on Planar Triangles

This module formalizes the two classical interpolation error formulas for linear finite element
interpolation of quadratic functions on a planar triangle
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` discussed in Section 2 of Yin–Xie
(`arXiv:1201.1632v1`), proving both the repaired identities under standard Lean axioms and exact
counterexamples refuting the literal formulas printed in the preprint:

1. **Nadler $L^2$ error formula (Equation `(2.1)`)**:
   `nadler_L2_integral_eq`, `nadler_L2_error_sq`, `nadler_literal_counterexample`, and
   `nadler_literal_false`.
2. **D'Azevedo–Simpson $L^\infty$ error formula (Equation `(2.2)`)**:
   `diagMat`, `quadDiagFun`, `D_entry`, `stretchMap`, `stretchedCircumcenter`,
   `interpError_quadDiagFun_eq_norm_sq_sub`, `dazevedoSimpson_Linf_error`,
   `dazevedoSimpson_nonvacuous`, `dazevedoSimpson_literal_false_equilateral`, and
   `dazevedoSimpson_literal_false`.

## Source correspondence

* `Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex`, lines 185–201:
  - `(2.1)`: `nadler_L2_error_sq`, `nadler_literal_false`.
  - `(2.2)`: `dazevedoSimpson_Linf_error`, `dazevedoSimpson_literal_false`.

## Formalization notes

* Equation `(2.1)` (L189–191) prints leading constant `|K| / 180` in place of `|K| / 360` and `+`
  in place of `-` before `d₁ d₂ + d₂ d₃ + d₃ d₁`.
* Equation `(2.2)` (L197–199) squares the left-hand side `‖u - u_I‖_{L^∞(K)}`, writes the
  off-diagonal product `D₁₂ D₂₃ D₃₁` in place of the diagonal product `D₁₁ D₂₂ D₃₃`, and leaves
  the positivity `0 < λ₁, λ₂` and stretched non-obtuse `D_{ij} ≤ 0` (`i ≠ j`) hypotheses implicit.
-/

public section

namespace Papers.arxiv_1201_1632

open Finset MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### Private Measure-Theoretic Helpers -/

private lemma eLpNorm_two_toReal_sq_eq_integral
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    (MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict T.closedSimplex)).toReal ^ 2 =
      ∫ x in T.closedSimplex, f x ^ 2 := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict T.closedSimplex) :=
    ⟨by simpa using T.isCompact_closedSimplex.measure_lt_top⟩
  obtain ⟨C, hC⟩ := T.isCompact_closedSimplex.exists_bound_of_continuousOn hf.continuousOn
  have hmem : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict T.closedSimplex) := by
    refine MeasureTheory.MemLp.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [MeasureTheory.ae_restrict_mem T.measurableSet_closedSimplex] with x hx
    exact hC x hx
  have he : MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict T.closedSimplex) =
      ENNReal.ofReal ((∫ a in T.closedSimplex, ‖f a‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
    simpa using hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.coe_ne_top
  rw [he]
  have hint : 0 ≤ ∫ a in T.closedSimplex, ‖f a‖ ^ (2 : ℝ) :=
    MeasureTheory.integral_nonneg fun a ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hint, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine MeasureTheory.setIntegral_congr_fun T.measurableSet_closedSimplex fun a _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_top_toReal_eq_of_continuous_attained
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ T.closedSimplex, |f x| ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ T.closedSimplex) (hatt : |f x₀| = M) :
    (MeasureTheory.eLpNorm f ⊤ (MeasureTheory.volume.restrict T.closedSimplex)).toReal = M := by
  set μ := MeasureTheory.volume.restrict T.closedSimplex
  rw [MeasureTheory.eLpNorm_exponent_top hf.aestronglyMeasurable]
  have hle : MeasureTheory.eLpNormEssSup f μ ≤ ENNReal.ofReal M := by
    refine MeasureTheory.eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [MeasureTheory.ae_restrict_mem T.measurableSet_closedSimplex] with x hx
    simpa [Real.norm_eq_abs] using hbound x hx
  have hge : ENNReal.ofReal M ≤ MeasureTheory.eLpNormEssSup f μ := by
    by_contra! hlt
    have hne : MeasureTheory.eLpNormEssSup f μ ≠ ⊤ := ne_top_of_lt hlt
    set r : ℝ := (MeasureTheory.eLpNormEssSup f μ).toReal
    have hr_eq : ENNReal.ofReal r = MeasureTheory.eLpNormEssSup f μ := ENNReal.ofReal_toReal hne
    have hr_lt : r < M := (ENNReal.lt_ofReal_iff_toReal_lt hne).mp hlt
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {x | r < |f x|}
    have hV_open : IsOpen V := isOpen_lt continuous_const hf.abs
    have hx₀_V : x₀ ∈ V := by simp [V, hatt, hr_lt]
    have hx₀_cl : x₀ ∈ closure T.openSimplex := by simpa [T.closure_openSimplex] using hx₀
    obtain ⟨z, hzV, hzO⟩ := mem_closure_iff_nhds.mp hx₀_cl V (hV_open.mem_nhds hx₀_V)
    let U : Set (EuclideanSpace ℝ (Fin 2)) := V ∩ T.openSimplex
    have hU_open : IsOpen U := hV_open.inter T.isOpen_openSimplex
    have hU_ne : U.Nonempty := ⟨z, hzV, hzO⟩
    have hvol_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos MeasureTheory.volume hU_ne
    have hU_sub : U ⊆ T.closedSimplex :=
      Set.inter_subset_right.trans T.openSimplex_subset_closedSimplex
    have hμU_pos : 0 < μ U := by
      rw [MeasureTheory.Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_left.mpr hU_sub]
      exact hvol_pos
    have hae : ∀ᵐ x ∂μ, |f x| ≤ r := by
      filter_upwards [MeasureTheory.eNorm_ae_le_eLpNormEssSup f μ] with x hx
      rw [← hr_eq, Real.eNorm_eq_ofReal_abs] at hx
      have hnr : ‖f x‖ ≤ r := by
        simpa [Real.norm_eq_abs] using
          (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
      simpa [Real.norm_eq_abs] using hnr
    have hμV_zero : μ V = 0 := by
      have hsub : V ⊆ {x | ¬ |f x| ≤ r} := fun x hx ↦ not_le.mpr hx
      exact measure_mono_null hsub (MeasureTheory.ae_iff.mp hae)
    have hμU_zero : μ U = 0 := measure_mono_null Set.inter_subset_left hμV_zero
    exact hμU_pos.ne' hμU_zero
  rw [le_antisymm hle hge, ENNReal.toReal_ofReal hM]

private lemma setIntegral_add_fun {s : Set (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MeasureTheory.IntegrableOn f s) (hg : MeasureTheory.IntegrableOn g s) :
    ∫ x in s, (f x + g x) = (∫ x in s, f x) + ∫ x in s, g x :=
  MeasureTheory.integral_add hf hg

private lemma integrableOn_barycentric_pow_mul
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ₀ μ₁ μ₂ : ℕ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ FiniteElement.barycentricCoord T 0 x ^ μ₀ *
        FiniteElement.barycentricCoord T 1 x ^ μ₁ *
        FiniteElement.barycentricCoord T 2 x ^ μ₂)
      T.closedSimplex := by
  have hcont : Continuous fun x ↦ FiniteElement.barycentricCoord T 0 x ^ μ₀ *
      FiniteElement.barycentricCoord T 1 x ^ μ₁ *
      FiniteElement.barycentricCoord T 2 x ^ μ₂ :=
    (((contDiff_affineMap (FiniteElement.barycentricCoord T 0) 0).continuous.pow μ₀).mul
      ((contDiff_affineMap (FiniteElement.barycentricCoord T 1) 0).continuous.pow μ₁)).mul
      ((contDiff_affineMap (FiniteElement.barycentricCoord T 2) 0).continuous.pow μ₂)
  exact hcont.continuousOn.integrableOn_compact T.isCompact_closedSimplex

/-! ### 1. Nadler $L^2$ Error Formula -/

section NadlerFormula

/-- Exact $L^2$-integral identity for the linear interpolation error of a quadratic function `u`
on a planar triangle `T` (repaired Nadler formula). -/
theorem nadler_L2_integral_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
    ∫ x in T.closedSimplex, interpError T u x ^ 2 =
      (FiniteElement.triArea T / 360) *
        ((d 0 + d 1 + d 2) ^ 2 - (d 0 * d 1 + d 1 * d 2 + d 2 * d 0)) := by
  intro H d
  let m022 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    FiniteElement.barycentricCoord T 0 x ^ 0 * FiniteElement.barycentricCoord T 1 x ^ 2 *
      FiniteElement.barycentricCoord T 2 x ^ 2
  let m202 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    FiniteElement.barycentricCoord T 0 x ^ 2 * FiniteElement.barycentricCoord T 1 x ^ 0 *
      FiniteElement.barycentricCoord T 2 x ^ 2
  let m220 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    FiniteElement.barycentricCoord T 0 x ^ 2 * FiniteElement.barycentricCoord T 1 x ^ 2 *
      FiniteElement.barycentricCoord T 2 x ^ 0
  let m112 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    FiniteElement.barycentricCoord T 0 x ^ 1 * FiniteElement.barycentricCoord T 1 x ^ 1 *
      FiniteElement.barycentricCoord T 2 x ^ 2
  let m211 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    FiniteElement.barycentricCoord T 0 x ^ 2 * FiniteElement.barycentricCoord T 1 x ^ 1 *
      FiniteElement.barycentricCoord T 2 x ^ 1
  let m121 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    FiniteElement.barycentricCoord T 0 x ^ 1 * FiniteElement.barycentricCoord T 1 x ^ 2 *
      FiniteElement.barycentricCoord T 2 x ^ 1
  have hsq : (fun x ↦ interpError T u x ^ 2) = fun x ↦
      (1 / 4 : ℝ) * (d 0 ^ 2 * m022 x + d 1 ^ 2 * m202 x + d 2 ^ 2 * m220 x +
        2 * d 0 * d 1 * m112 x + 2 * d 1 * d 2 * m211 x + 2 * d 2 * d 0 * m121 x) := by
    ext x
    rw [interpError_eq_barycentric T hu x]
    dsimp [m022, m202, m220, m112, m211, m121]
    ring
  have h022 : MeasureTheory.IntegrableOn m022 T.closedSimplex :=
    integrableOn_barycentric_pow_mul T 0 2 2
  have h202 : MeasureTheory.IntegrableOn m202 T.closedSimplex :=
    integrableOn_barycentric_pow_mul T 2 0 2
  have h220 : MeasureTheory.IntegrableOn m220 T.closedSimplex :=
    integrableOn_barycentric_pow_mul T 2 2 0
  have h112 : MeasureTheory.IntegrableOn m112 T.closedSimplex :=
    integrableOn_barycentric_pow_mul T 1 1 2
  have h211 : MeasureTheory.IntegrableOn m211 T.closedSimplex :=
    integrableOn_barycentric_pow_mul T 2 1 1
  have h121 : MeasureTheory.IntegrableOn m121 T.closedSimplex :=
    integrableOn_barycentric_pow_mul T 1 2 1
  have h022c := h022.const_mul (d 0 ^ 2)
  have h202c := h202.const_mul (d 1 ^ 2)
  have h220c := h220.const_mul (d 2 ^ 2)
  have h112c := h112.const_mul (2 * d 0 * d 1)
  have h211c := h211.const_mul (2 * d 1 * d 2)
  have h121c := h121.const_mul (2 * d 2 * d 0)
  have ha1 : ∫ x in T.closedSimplex, (d 0 ^ 2 * m022 x + d 1 ^ 2 * m202 x) =
      (∫ x in T.closedSimplex, d 0 ^ 2 * m022 x) +
        (∫ x in T.closedSimplex, d 1 ^ 2 * m202 x) :=
    setIntegral_add_fun h022c h202c
  have ha2 : ∫ x in T.closedSimplex,
        (d 0 ^ 2 * m022 x + d 1 ^ 2 * m202 x + d 2 ^ 2 * m220 x) =
      (∫ x in T.closedSimplex, d 0 ^ 2 * m022 x) +
        (∫ x in T.closedSimplex, d 1 ^ 2 * m202 x) +
        (∫ x in T.closedSimplex, d 2 ^ 2 * m220 x) := by
    rw [← ha1]; exact setIntegral_add_fun (h022c.add h202c) h220c
  have ha3 : ∫ x in T.closedSimplex,
        (d 0 ^ 2 * m022 x + d 1 ^ 2 * m202 x + d 2 ^ 2 * m220 x + 2 * d 0 * d 1 * m112 x) =
      (∫ x in T.closedSimplex, d 0 ^ 2 * m022 x) +
        (∫ x in T.closedSimplex, d 1 ^ 2 * m202 x) +
        (∫ x in T.closedSimplex, d 2 ^ 2 * m220 x) +
        (∫ x in T.closedSimplex, 2 * d 0 * d 1 * m112 x) := by
    rw [← ha2]; exact setIntegral_add_fun ((h022c.add h202c).add h220c) h112c
  have ha4 : ∫ x in T.closedSimplex,
        (d 0 ^ 2 * m022 x + d 1 ^ 2 * m202 x + d 2 ^ 2 * m220 x +
          2 * d 0 * d 1 * m112 x + 2 * d 1 * d 2 * m211 x) =
      (∫ x in T.closedSimplex, d 0 ^ 2 * m022 x) +
        (∫ x in T.closedSimplex, d 1 ^ 2 * m202 x) +
        (∫ x in T.closedSimplex, d 2 ^ 2 * m220 x) +
        (∫ x in T.closedSimplex, 2 * d 0 * d 1 * m112 x) +
        (∫ x in T.closedSimplex, 2 * d 1 * d 2 * m211 x) := by
    rw [← ha3]; exact setIntegral_add_fun (((h022c.add h202c).add h220c).add h112c) h211c
  have hint_sum :
      ∫ x in T.closedSimplex, (d 0 ^ 2 * m022 x + d 1 ^ 2 * m202 x + d 2 ^ 2 * m220 x +
        2 * d 0 * d 1 * m112 x + 2 * d 1 * d 2 * m211 x + 2 * d 2 * d 0 * m121 x) =
      (∫ x in T.closedSimplex, d 0 ^ 2 * m022 x) +
        (∫ x in T.closedSimplex, d 1 ^ 2 * m202 x) +
        (∫ x in T.closedSimplex, d 2 ^ 2 * m220 x) +
        (∫ x in T.closedSimplex, 2 * d 0 * d 1 * m112 x) +
        (∫ x in T.closedSimplex, 2 * d 1 * d 2 * m211 x) +
        (∫ x in T.closedSimplex, 2 * d 2 * d 0 * m121 x) := by
    rw [← ha4]
    exact setIntegral_add_fun ((((h022c.add h202c).add h220c).add h112c).add h211c) h121c
  rw [hsq, MeasureTheory.integral_const_mul, hint_sum,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have i022 : ∫ x in T.closedSimplex, m022 x = FiniteElement.triArea T / 90 := by
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 0 2 2
    dsimp [m022]; rw [h]; norm_num; ring
  have i202 : ∫ x in T.closedSimplex, m202 x = FiniteElement.triArea T / 90 := by
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 2 0 2
    dsimp [m202]; rw [h]; norm_num; ring
  have i220 : ∫ x in T.closedSimplex, m220 x = FiniteElement.triArea T / 90 := by
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 2 2 0
    dsimp [m220]; rw [h]; norm_num; ring
  have i112 : ∫ x in T.closedSimplex, m112 x = FiniteElement.triArea T / 180 := by
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 1 1 2
    dsimp [m112]; rw [h]; norm_num; ring
  have i211 : ∫ x in T.closedSimplex, m211 x = FiniteElement.triArea T / 180 := by
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 2 1 1
    dsimp [m211]; rw [h]; norm_num; ring
  have i121 : ∫ x in T.closedSimplex, m121 x = FiniteElement.triArea T / 180 := by
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 1 2 1
    dsimp [m121]; rw [h]; norm_num; ring
  rw [i022, i202, i220, i112, i211, i121]
  ring

/-- Exact $L^2$-norm-squared identity for the linear interpolation error of a quadratic function
`u` on a planar triangle `T` (repaired Nadler formula). -/
theorem nadler_L2_error_sq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
    (MeasureTheory.eLpNorm (interpError T u) 2
      (MeasureTheory.volume.restrict T.closedSimplex)).toReal ^ 2 =
      (FiniteElement.triArea T / 360) *
        ((d 0 + d 1 + d 2) ^ 2 - (d 0 * d 1 + d 1 * d 2 + d 2 * d 0)) := by
  have hcont : Continuous (interpError T u) :=
    (contDiff_interpError T (contDiff_of_mem_polyFunSubmodule_two hu 2)).continuous
  rw [eLpNorm_two_toReal_sq_eq_integral T hcont]
  exact nadler_L2_integral_eq T hu

/-- Concrete counterexample on `Affine.Simplex.stdEuclideanSimplex 2` and `u(x) = (1/2) * ‖x‖²`
refuting the literal `L²` formula quoted in the preprint (`11 / 720 ≠ 42 / 720`). -/
theorem nadler_literal_counterexample :
    let T := Affine.Simplex.stdEuclideanSimplex 2
    let u := quadraticFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let H := TauCeti.PDE.hessianMatrix u 0
    let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
    u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 ∧
      (MeasureTheory.eLpNorm (interpError T u) 2
        (MeasureTheory.volume.restrict T.closedSimplex)).toReal ^ 2 ≠
        (FiniteElement.triArea T / 180) *
          ((d 0 + d 1 + d 2) ^ 2 + d 0 * d 1 + d 1 * d 2 + d 2 * d 0) := by
  intro T u H d
  have hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 :=
    mem_polyFunSubmodule_two_iff_quadraticFun.mpr
      ⟨1, 0, 0, Matrix.isSymm_one, rfl⟩
  refine ⟨hu, ?_⟩
  have hH : H = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    hessianMatrix_quadraticFun_of_isSymm Matrix.isSymm_one 0 0 0
  have hp0 : T.points 0 = 0 := Affine.Simplex.stdEuclideanSimplex_points_zero 2
  have hp1 : T.points 1 = EuclideanSpace.single 0 (1 : ℝ) :=
    Affine.Simplex.stdEuclideanSimplex_points_succ 2 0
  have hp2 : T.points 2 = EuclideanSpace.single 1 (1 : ℝ) :=
    Affine.Simplex.stdEuclideanSimplex_points_succ 2 1
  have harea : FiniteElement.triArea T = 1 / 2 := by
    rw [FiniteElement.triArea_eq_abs_triSignedArea, FiniteElement.triSignedArea_eq_coords,
      hp0, hp1, hp2]
    simp
  have hd0 : d 0 = 2 := by
    dsimp [d]
    rw [hH, triEdge_zero, hp1, hp2]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hd1 : d 1 = 1 := by
    dsimp [d]
    rw [hH, triEdge_one, hp0, hp2]
    simp [dotProduct]
  have hd2 : d 2 = 1 := by
    dsimp [d]
    rw [hH, triEdge_two, hp0, hp1]
    simp [dotProduct]
  rw [nadler_L2_error_sq T hu]
  change (FiniteElement.triArea T / 360) *
      ((d 0 + d 1 + d 2) ^ 2 - (d 0 * d 1 + d 1 * d 2 + d 2 * d 0)) ≠
    (FiniteElement.triArea T / 180) *
      ((d 0 + d 1 + d 2) ^ 2 + d 0 * d 1 + d 1 * d 2 + d 2 * d 0)
  rw [harea, hd0, hd1, hd2]
  norm_num

/-- Disproof of the literal `L²` formula from the preprint under all standing hypotheses. -/
theorem nadler_literal_false :
    ¬ ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 →
        let H := TauCeti.PDE.hessianMatrix u 0
        let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
        (MeasureTheory.eLpNorm (interpError T u) 2
          (MeasureTheory.volume.restrict T.closedSimplex)).toReal ^ 2 =
          (FiniteElement.triArea T / 180) *
            ((d 0 + d 1 + d 2) ^ 2 + d 0 * d 1 + d 1 * d 2 + d 2 * d 0) := by
  intro hforall
  exact nadler_literal_counterexample.2 (hforall _ _ nadler_literal_counterexample.1)

end NadlerFormula

/-! ### 2. D'Azevedo–Simpson $L^\infty$ Error Formula -/

section DAzevedoSimpson

/-- Diagonal `2 × 2` matrix `diag(lam₁, lam₂)`. -/
def diagMat (lam₁ lam₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![lam₁, lam₂]

/-- Unapplied definitional unfolding of `diagMat`. -/
theorem diagMat_def (lam₁ lam₂ : ℝ) :
    diagMat lam₁ lam₂ = Matrix.diagonal ![lam₁, lam₂] := by
  rw [diagMat]

/-- Entrywise formula for `diagMat`. -/
@[simp]
theorem diagMat_apply (lam₁ lam₂ : ℝ) (i j : Fin 2) :
    diagMat lam₁ lam₂ i j = if i = j then (if i = 0 then lam₁ else lam₂) else 0 := by
  rw [diagMat_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `diagMat lam₁ lam₂` is symmetric for all `lam₁, lam₂ : ℝ`. -/
theorem diagMat_isSymm (lam₁ lam₂ : ℝ) : (diagMat lam₁ lam₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Diagonal quadratic form `u(x) = lam₁ * x₀² + lam₂ * x₁²` on `EuclideanSpace ℝ (Fin 2)`. -/
def quadDiagFun (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam₁ * x 0 ^ 2 + lam₂ * x 1 ^ 2

/-- Unapplied definitional unfolding of `quadDiagFun`. -/
theorem quadDiagFun_def (lam₁ lam₂ : ℝ) :
    quadDiagFun lam₁ lam₂ = fun x ↦ lam₁ * x 0 ^ 2 + lam₂ * x 1 ^ 2 := by
  ext x; rw [quadDiagFun]

/-- Pointwise evaluation formula for `quadDiagFun`. -/
@[simp]
theorem quadDiagFun_apply (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    quadDiagFun lam₁ lam₂ x = lam₁ * x 0 ^ 2 + lam₂ * x 1 ^ 2 := by
  rw [quadDiagFun_def]

/-- `quadDiagFun lam₁ lam₂` equals `quadraticFun (diagMat (2 * lam₁) (2 * lam₂)) 0 0`. -/
theorem quadDiagFun_eq_quadraticFun (lam₁ lam₂ : ℝ) :
    quadDiagFun lam₁ lam₂ = quadraticFun (diagMat (2 * lam₁) (2 * lam₂)) 0 0 := by
  ext x
  rw [quadDiagFun_apply, quadraticFun_apply]
  simp only [inner_zero_left, add_zero, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    diagMat_apply]
  simp only [Fin.isValue, ↓reduceIte, Fin.zero_ne_one, one_ne_zero]
  change _ = (1 / 2 : ℝ) * (x 0 * (2 * lam₁ * x 0 + 0 * x 1) +
    x 1 * (0 * x 0 + 2 * lam₂ * x 1))
  ring

/-- `quadDiagFun lam₁ lam₂` belongs to `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2`. -/
theorem quadDiagFun_mem_polyFunSubmodule_two (lam₁ lam₂ : ℝ) :
    quadDiagFun lam₁ lam₂ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 :=
  mem_polyFunSubmodule_two_iff_quadraticFun.mpr
    ⟨_, 0, 0, diagMat_isSymm _ _, quadDiagFun_eq_quadraticFun lam₁ lam₂⟩

/-- Constant Hessian matrix of `quadDiagFun lam₁ lam₂`. -/
theorem hessianMatrix_quadDiagFun_zero (lam₁ lam₂ : ℝ) :
    TauCeti.PDE.hessianMatrix (quadDiagFun lam₁ lam₂) 0 = diagMat (2 * lam₁) (2 * lam₂) := by
  rw [quadDiagFun_eq_quadraticFun, hessianMatrix_quadraticFun_of_isSymm (diagMat_isSymm _ _)]

/-- Metric-tensor inner product `D_{ij} = ℓ_i · diag(lam₁, lam₂) ℓ_j` of cyclic triangle edges. -/
def D_entry (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ)
    (i j : Fin 3) : ℝ :=
  (triEdge T i).ofLp ⬝ᵥ (diagMat lam₁ lam₂ *ᵥ (triEdge T j).ofLp)

/-- Unapplied definitional unfolding of `D_entry`. -/
theorem D_entry_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ) :
    D_entry T lam₁ lam₂ = fun i j ↦
      (triEdge T i).ofLp ⬝ᵥ (diagMat lam₁ lam₂ *ᵥ (triEdge T j).ofLp) := by
  ext i j; rw [D_entry]

/-- Coordinate expansion of `D_entry`. -/
@[simp]
theorem D_entry_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ)
    (i j : Fin 3) :
    D_entry T lam₁ lam₂ i j =
      lam₁ * triEdge T i 0 * triEdge T j 0 + lam₂ * triEdge T i 1 * triEdge T j 1 := by
  rw [D_entry_def]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Symmetry of `D_entry` in its edge indices. -/
theorem D_entry_symm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ)
    (i j : Fin 3) : D_entry T lam₁ lam₂ i j = D_entry T lam₁ lam₂ j i := by
  rw [D_entry_apply, D_entry_apply]; ring

/-- Stretching map `w(x) = (√lam₁ * x₀, √lam₂ * x₁)` associated with `diag(lam₁, lam₂)`. -/
noncomputable def stretchMap (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt lam₁ * x 0, Real.sqrt lam₂ * x 1]

/-- Unapplied definitional unfolding of `stretchMap`. -/
theorem stretchMap_def (lam₁ lam₂ : ℝ) :
    stretchMap lam₁ lam₂ =
      fun x ↦ WithLp.toLp 2 ![Real.sqrt lam₁ * x 0, Real.sqrt lam₂ * x 1] := by
  ext x; rw [stretchMap]

/-- Pointwise evaluation formula for `stretchMap`. -/
@[simp]
theorem stretchMap_apply (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stretchMap lam₁ lam₂ x =
      WithLp.toLp 2 ![Real.sqrt lam₁ * x 0, Real.sqrt lam₂ * x 1] := by
  rw [stretchMap_def]

private lemma stretchMap_add (lam₁ lam₂ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    stretchMap lam₁ lam₂ (x + y) = stretchMap lam₁ lam₂ x + stretchMap lam₁ lam₂ y := by
  ext k; fin_cases k <;> simp <;> ring

private lemma stretchMap_sub (lam₁ lam₂ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    stretchMap lam₁ lam₂ (x - y) = stretchMap lam₁ lam₂ x - stretchMap lam₁ lam₂ y := by
  ext k; fin_cases k <;> simp <;> ring

private lemma stretchMap_smul (lam₁ lam₂ r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stretchMap lam₁ lam₂ (r • x) = r • stretchMap lam₁ lam₂ x := by
  ext k; fin_cases k <;> simp <;> ring

private lemma stretchMap_sum {ι : Type*} (s : Finset ι) (lam₁ lam₂ : ℝ)
    (f : ι → EuclideanSpace ℝ (Fin 2)) :
    stretchMap lam₁ lam₂ (∑ i ∈ s, f i) = ∑ i ∈ s, stretchMap lam₁ lam₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; fin_cases k <;> simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, stretchMap_add, ih, Finset.sum_insert ha]

private lemma norm_sq_stretchMap {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖stretchMap lam₁ lam₂ x‖ ^ 2 = quadDiagFun lam₁ lam₂ x := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, quadDiagFun_apply]
  have h1 : Real.sqrt lam₁ * Real.sqrt lam₁ = lam₁ := Real.mul_self_sqrt hlam₁
  have h2 : Real.sqrt lam₂ * Real.sqrt lam₂ = lam₂ := Real.mul_self_sqrt hlam₂
  calc (Real.sqrt lam₁ * x 0) * (Real.sqrt lam₁ * x 0) +
        (Real.sqrt lam₂ * x 1) * (Real.sqrt lam₂ * x 1)
      = (Real.sqrt lam₁ * Real.sqrt lam₁) * x 0 ^ 2 +
          (Real.sqrt lam₂ * Real.sqrt lam₂) * x 1 ^ 2 := by ring
    _ = lam₁ * x 0 ^ 2 + lam₂ * x 1 ^ 2 := by rw [h1, h2]

private lemma inner_stretchMap_triEdge {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    ⟪stretchMap lam₁ lam₂ (triEdge T i), stretchMap lam₁ lam₂ (triEdge T j)⟫_ℝ =
      D_entry T lam₁ lam₂ i j := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, D_entry_apply]
  simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Real.sqrt lam₁ * Real.sqrt lam₁ = lam₁ := Real.mul_self_sqrt hlam₁
  have h2 : Real.sqrt lam₂ * Real.sqrt lam₂ = lam₂ := Real.mul_self_sqrt hlam₂
  calc (Real.sqrt lam₁ * triEdge T j 0) * (Real.sqrt lam₁ * triEdge T i 0) +
        (Real.sqrt lam₂ * triEdge T j 1) * (Real.sqrt lam₂ * triEdge T i 1)
      = (Real.sqrt lam₁ * Real.sqrt lam₁) * triEdge T i 0 * triEdge T j 0 +
          (Real.sqrt lam₂ * Real.sqrt lam₂) * triEdge T i 1 * triEdge T j 1 := by ring
    _ = lam₁ * triEdge T i 0 * triEdge T j 0 + lam₂ * triEdge T i 1 * triEdge T j 1 := by
          rw [h1, h2]

/-- Nonnegativity of diagonal metric entries `D_entry T lam₁ lam₂ i i` for `0 ≤ lam₁, lam₂`. -/
theorem D_entry_diag_nonneg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (i : Fin 3) :
    0 ≤ D_entry T lam₁ lam₂ i i := by
  rw [← inner_stretchMap_triEdge hlam₁ hlam₂ T i i, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Lagrange determinant identity relating `D_entry` and the squared triangle area:
`D₁₁ D₂₂ - D₁₂² = 4 λ₁ λ₂ |T|²`. -/
theorem D_entry_det_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ) :
    D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 - D_entry T lam₁ lam₂ 1 2 ^ 2 =
      4 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 := by
  have harea_sq : FiniteElement.triArea T ^ 2 = FiniteElement.triSignedArea T ^ 2 := by
    rw [FiniteElement.triArea_eq_abs_triSignedArea, sq_abs]
  have hs : 2 * FiniteElement.triSignedArea T =
      triEdge T 1 0 * triEdge T 2 1 - triEdge T 1 1 * triEdge T 2 0 := by
    rw [FiniteElement.triSignedArea_eq_coords, triEdge_one, triEdge_two]
    simp only [PiLp.sub_apply]
    ring
  rw [harea_sq, D_entry_apply, D_entry_apply, D_entry_apply]
  calc (lam₁ * triEdge T 1 0 * triEdge T 1 0 + lam₂ * triEdge T 1 1 * triEdge T 1 1) *
        (lam₁ * triEdge T 2 0 * triEdge T 2 0 + lam₂ * triEdge T 2 1 * triEdge T 2 1) -
        (lam₁ * triEdge T 1 0 * triEdge T 2 0 + lam₂ * triEdge T 1 1 * triEdge T 2 1) ^ 2
      = lam₁ * lam₂ * (triEdge T 1 0 * triEdge T 2 1 - triEdge T 1 1 * triEdge T 2 0) ^ 2 := by
          ring
    _ = lam₁ * lam₂ * (2 * FiniteElement.triSignedArea T) ^ 2 := by rw [hs]
    _ = 4 * lam₁ * lam₂ * FiniteElement.triSignedArea T ^ 2 := by ring

private lemma D_entry_zero_zero_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : ℝ) :
    D_entry T lam₁ lam₂ 0 0 =
      D_entry T lam₁ lam₂ 1 1 + 2 * D_entry T lam₁ lam₂ 1 2 + D_entry T lam₁ lam₂ 2 2 := by
  have hsum : triEdge T 0 = -(triEdge T 1 + triEdge T 2) := by
    have h := sum_triEdge T
    rw [Fin.sum_univ_three] at h
    exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
  rw [D_entry_apply, D_entry_apply, D_entry_apply, D_entry_apply, hsum]
  simp only [PiLp.neg_apply, PiLp.add_apply]
  ring

private lemma D_entry_zero_one_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : ℝ) :
    D_entry T lam₁ lam₂ 0 1 = -(D_entry T lam₁ lam₂ 1 1 + D_entry T lam₁ lam₂ 1 2) := by
  have hsum : triEdge T 0 = -(triEdge T 1 + triEdge T 2) := by
    have h := sum_triEdge T
    rw [Fin.sum_univ_three] at h
    exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
  rw [D_entry_apply, D_entry_apply, D_entry_apply, hsum]
  simp only [PiLp.neg_apply, PiLp.add_apply]
  ring

private lemma D_entry_two_zero_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : ℝ) :
    D_entry T lam₁ lam₂ 2 0 = -(D_entry T lam₁ lam₂ 1 2 + D_entry T lam₁ lam₂ 2 2) := by
  have hsum : triEdge T 0 = -(triEdge T 1 + triEdge T 2) := by
    have h := sum_triEdge T
    rw [Fin.sum_univ_three] at h
    exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
  rw [D_entry_apply, D_entry_apply, D_entry_apply, hsum]
  simp only [PiLp.neg_apply, PiLp.add_apply]
  ring

/-- Barycentric weights of the circumcenter of the stretched triangle. -/
noncomputable def circumcenterWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : ℝ) (i : Fin 3) : ℝ :=
  D_entry T lam₁ lam₂ i i * (-D_entry T lam₁ lam₂ (i + 1) (i + 2)) /
    (8 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2)

/-- Unapplied definitional unfolding of `circumcenterWeight`. -/
theorem circumcenterWeight_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : ℝ) :
    circumcenterWeight T lam₁ lam₂ = fun i ↦
      D_entry T lam₁ lam₂ i i * (-D_entry T lam₁ lam₂ (i + 1) (i + 2)) /
        (8 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  ext i; rw [circumcenterWeight]

/-- Pointwise evaluation formula for `circumcenterWeight`. -/
@[simp]
theorem circumcenterWeight_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : ℝ) (i : Fin 3) :
    circumcenterWeight T lam₁ lam₂ i =
      D_entry T lam₁ lam₂ i i * (-D_entry T lam₁ lam₂ (i + 1) (i + 2)) /
        (8 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  rw [circumcenterWeight_def]

/-- The stretched circumcenter barycentric weights sum to `1` whenever `lam₁ ≠ 0` and
`lam₂ ≠ 0`. -/
theorem sum_circumcenterWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    ∑ i : Fin 3, circumcenterWeight T lam₁ lam₂ i = 1 := by
  have hden : 8 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam₁) hlam₂)
      (pow_ne_zero 2 (FiniteElement.triArea_ne_zero T))
  have hdet := D_entry_det_eq T lam₁ lam₂
  rw [Fin.sum_univ_three]
  simp only [circumcenterWeight_apply, Fin.isValue, Fin.reduceAdd]
  rw [D_entry_zero_zero_eq, D_entry_zero_one_eq, D_entry_two_zero_eq]
  have hnum : (D_entry T lam₁ lam₂ 1 1 + 2 * D_entry T lam₁ lam₂ 1 2 + D_entry T lam₁ lam₂ 2 2) *
        (-D_entry T lam₁ lam₂ 1 2) +
      D_entry T lam₁ lam₂ 1 1 * -(-(D_entry T lam₁ lam₂ 1 2 + D_entry T lam₁ lam₂ 2 2)) +
      D_entry T lam₁ lam₂ 2 2 * -(-(D_entry T lam₁ lam₂ 1 1 + D_entry T lam₁ lam₂ 1 2)) =
      2 * (D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 -
        D_entry T lam₁ lam₂ 1 2 ^ 2) := by ring
  rw [← add_div, ← add_div, hnum, hdet]
  field_simp [hlam₁, hlam₂, FiniteElement.triArea_ne_zero T]
  ring

/-- Nonnegativity of `circumcenterWeight` under positivity `0 < lam₁, lam₂` and the stretched
non-obtuse condition. -/
theorem circumcenterWeight_nonneg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hnonobt : ∀ i j : Fin 3, i ≠ j → D_entry T lam₁ lam₂ i j ≤ 0) (i : Fin 3) :
    0 ≤ circumcenterWeight T lam₁ lam₂ i := by
  rw [circumcenterWeight_apply]
  have hdiag : 0 ≤ D_entry T lam₁ lam₂ i i :=
    D_entry_diag_nonneg T hlam₁.le hlam₂.le i
  have hne : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hoff : 0 ≤ -D_entry T lam₁ lam₂ (i + 1) (i + 2) :=
    neg_nonneg.mpr (hnonobt (i + 1) (i + 2) hne)
  have hden : 0 < 8 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 := by
    have hA := FiniteElement.triArea_pos T
    positivity
  exact div_nonneg (mul_nonneg hdiag hoff) hden.le

/-- Preimage in `ℝ²` of the stretched circumcenter of `T` under `stretchMap lam₁ lam₂`. -/
noncomputable def stretchedCircumcenterPreimage
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin 3, circumcenterWeight T lam₁ lam₂ i • T.points i

/-- Unapplied definitional unfolding of `stretchedCircumcenterPreimage`. -/
theorem stretchedCircumcenterPreimage_def
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ) :
    stretchedCircumcenterPreimage T lam₁ lam₂ =
      ∑ i : Fin 3, circumcenterWeight T lam₁ lam₂ i • T.points i := by
  rw [stretchedCircumcenterPreimage]

/-- Circumcenter of the stretched triangle `(stretchMap lam₁ lam₂ ∘ T.points)`. -/
noncomputable def stretchedCircumcenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  stretchMap lam₁ lam₂ (stretchedCircumcenterPreimage T lam₁ lam₂)

/-- Unapplied definitional unfolding of `stretchedCircumcenter`. -/
theorem stretchedCircumcenter_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : ℝ) :
    stretchedCircumcenter T lam₁ lam₂ =
      stretchMap lam₁ lam₂ (stretchedCircumcenterPreimage T lam₁ lam₂) := by
  rw [stretchedCircumcenter]

/-- When `0 < lam₁`, `0 < lam₂`, and the stretched triangle is non-obtuse, the circumcenter
preimage lies in `T.closedSimplex`. -/
theorem stretchedCircumcenterPreimage_mem_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hnonobt : ∀ i j : Fin 3, i ≠ j → D_entry T lam₁ lam₂ i j ≤ 0) :
    stretchedCircumcenterPreimage T lam₁ lam₂ ∈ T.closedSimplex := by
  rw [FiniteElement.mem_closedSimplex_iff_barycentricCoord_nonneg]
  intro j
  have hsum : ∑ i : Fin 3, circumcenterWeight T lam₁ lam₂ i = 1 :=
    sum_circumcenterWeight T hlam₁.ne' hlam₂.ne'
  have hpoints : T.points = (FiniteElement.simplexAffineBasis T : Fin 3 → _) :=
    funext fun k ↦ (FiniteElement.simplexAffineBasis_apply T k).symm
  have haff : stretchedCircumcenterPreimage T lam₁ lam₂ =
      Finset.univ.affineCombination ℝ (FiniteElement.simplexAffineBasis T)
        (circumcenterWeight T lam₁ lam₂) := by
    rw [stretchedCircumcenterPreimage_def,
      Finset.affineCombination_eq_linear_combination _ _ _ hsum, hpoints]
  rw [haff, FiniteElement.barycentricCoord_def,
    (FiniteElement.simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ j) hsum]
  exact circumcenterWeight_nonneg T hlam₁ hlam₂ hnonobt j

/-- Exact squared distance from each stretched vertex `stretchMap lam₁ lam₂ (T.points i)` to
`stretchedCircumcenter T lam₁ lam₂`. -/
theorem norm_sq_stretchMap_vertex_sub_stretchedCircumcenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (i : Fin 3) :
    ‖stretchMap lam₁ lam₂ (T.points i) - stretchedCircumcenter T lam₁ lam₂‖ ^ 2 =
      D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
        (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  have hsum : ∑ j : Fin 3, circumcenterWeight T lam₁ lam₂ j = 1 :=
    sum_circumcenterWeight T hlam₁.ne' hlam₂.ne'
  have hden : 8 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam₁.ne') hlam₂.ne')
      (pow_ne_zero 2 (FiniteElement.triArea_ne_zero T))
  have hdet := D_entry_det_eq T lam₁ lam₂
  have h8 : 8 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 =
      2 * (D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 -
        D_entry T lam₁ lam₂ 1 2 ^ 2) := by linarith
  have h16 : 16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 =
      4 * (D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 -
        D_entry T lam₁ lam₂ 1 2 ^ 2) := by linarith
  have hnz : D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 -
      D_entry T lam₁ lam₂ 1 2 ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h8
    exact hden h8
  have hcomb : ∀ (a b : ℝ) (p q : Fin 3),
      ‖stretchMap lam₁ lam₂ (a • triEdge T p + b • triEdge T q)‖ ^ 2 =
        a ^ 2 * D_entry T lam₁ lam₂ p p + 2 * a * b * D_entry T lam₁ lam₂ p q +
          b ^ 2 * D_entry T lam₁ lam₂ q q := fun a b p q ↦ by
    rw [stretchMap_add, stretchMap_smul, stretchMap_smul, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right,
      inner_stretchMap_triEdge hlam₁.le hlam₂.le T p p,
      inner_stretchMap_triEdge hlam₁.le hlam₂.le T p q,
      inner_stretchMap_triEdge hlam₁.le hlam₂.le T q p,
      inner_stretchMap_triEdge hlam₁.le hlam₂.le T q q,
      D_entry_symm T lam₁ lam₂ q p]
    simp only [conj_trivial]
    ring
  have hdiff_pre : T.points i - stretchedCircumcenterPreimage T lam₁ lam₂ =
      ∑ j : Fin 3, circumcenterWeight T lam₁ lam₂ j • (T.points i - T.points j) := by
    rw [stretchedCircumcenterPreimage_def]
    calc T.points i - ∑ j : Fin 3, circumcenterWeight T lam₁ lam₂ j • T.points j
        = (∑ j : Fin 3, circumcenterWeight T lam₁ lam₂ j) • T.points i -
            ∑ j : Fin 3, circumcenterWeight T lam₁ lam₂ j • T.points j := by
          rw [hsum, one_smul]
      _ = ∑ j : Fin 3, circumcenterWeight T lam₁ lam₂ j • (T.points i - T.points j) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  rw [stretchedCircumcenter_def, ← stretchMap_sub, hdiff_pre, Fin.sum_univ_three]
  fin_cases i <;> dsimp
  · have hv : circumcenterWeight T lam₁ lam₂ 0 • (T.points 0 - T.points 0) +
        circumcenterWeight T lam₁ lam₂ 1 • (T.points 0 - T.points 1) +
        circumcenterWeight T lam₁ lam₂ 2 • (T.points 0 - T.points 2) =
        (-circumcenterWeight T lam₁ lam₂ 1) • triEdge T 2 +
          (circumcenterWeight T lam₁ lam₂ 2) • triEdge T 1 := by
      rw [triEdge_two, triEdge_one]
      module
    rw [hv, hcomb]
    simp only [circumcenterWeight_apply, Fin.isValue, Fin.reduceAdd]
    rw [D_entry_zero_zero_eq, D_entry_zero_one_eq, D_entry_two_zero_eq,
      D_entry_symm T lam₁ lam₂ 2 1, h8, h16]
    field_simp [hnz]
    ring
  · have hv : circumcenterWeight T lam₁ lam₂ 0 • (T.points 1 - T.points 0) +
        circumcenterWeight T lam₁ lam₂ 1 • (T.points 1 - T.points 1) +
        circumcenterWeight T lam₁ lam₂ 2 • (T.points 1 - T.points 2) =
        (circumcenterWeight T lam₁ lam₂ 0) • triEdge T 2 +
          (-circumcenterWeight T lam₁ lam₂ 2) • triEdge T 0 := by
      rw [triEdge_two, triEdge_zero]
      module
    rw [hv, hcomb]
    simp only [circumcenterWeight_apply, Fin.isValue, Fin.reduceAdd]
    rw [D_entry_zero_zero_eq, D_entry_zero_one_eq, D_entry_two_zero_eq, h8, h16]
    field_simp [hnz]
    ring
  · have hv : circumcenterWeight T lam₁ lam₂ 0 • (T.points 2 - T.points 0) +
        circumcenterWeight T lam₁ lam₂ 1 • (T.points 2 - T.points 1) +
        circumcenterWeight T lam₁ lam₂ 2 • (T.points 2 - T.points 2) =
        (-circumcenterWeight T lam₁ lam₂ 0) • triEdge T 1 +
          (circumcenterWeight T lam₁ lam₂ 1) • triEdge T 0 := by
      rw [triEdge_one, triEdge_zero]
      module
    rw [hv, hcomb]
    simp only [circumcenterWeight_apply, Fin.isValue, Fin.reduceAdd]
    rw [D_entry_zero_zero_eq, D_entry_symm T lam₁ lam₂ 1 0, D_entry_zero_one_eq,
      D_entry_two_zero_eq, h8, h16]
    field_simp [hnz]
    ring

/-- Global stretched circumcircle representation of the linear interpolation error for
`quadDiagFun lam₁ lam₂` whenever `0 < lam₁` and `0 < lam₂`. -/
theorem interpError_quadDiagFun_eq_norm_sq_sub
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (x : EuclideanSpace ℝ (Fin 2)) :
    interpError T (quadDiagFun lam₁ lam₂) x =
      ‖stretchMap lam₁ lam₂ x - stretchedCircumcenter T lam₁ lam₂‖ ^ 2 -
        D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
          (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  set c := stretchedCircumcenter T lam₁ lam₂
  set R2 := D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
    (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2)
  let lam := fun i : Fin 3 ↦ FiniteElement.barycentricCoord T i x
  have hsum_lam : ∑ i : Fin 3, lam i = 1 := FiniteElement.sum_barycentricCoord T x
  have hx : x = ∑ i : Fin 3, lam i • T.points i := by
    have h1 := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
    have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h1
    simpa [lam, FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply]
      using h1.symm
  have hwx : stretchMap lam₁ lam₂ x =
      ∑ i : Fin 3, lam i • stretchMap lam₁ lam₂ (T.points i) := by
    conv_lhs => rw [hx, stretchMap_sum]
    refine Finset.sum_congr rfl fun i _ ↦ stretchMap_smul lam₁ lam₂ (lam i) (T.points i)
  have hu_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      quadDiagFun lam₁ lam₂ y =
        ‖stretchMap lam₁ lam₂ y - c‖ ^ 2 + 2 * ⟪stretchMap lam₁ lam₂ y, c⟫_ℝ - ‖c‖ ^ 2 := by
    intro y
    rw [← norm_sq_stretchMap hlam₁.le hlam₂.le y, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm c (stretchMap lam₁ lam₂ y)]
    ring
  have hvert : ∀ i : Fin 3,
      quadDiagFun lam₁ lam₂ (T.points i) =
        R2 + 2 * ⟪stretchMap lam₁ lam₂ (T.points i), c⟫_ℝ - ‖c‖ ^ 2 := fun i ↦ by
    rw [hu_eq, norm_sq_stretchMap_vertex_sub_stretchedCircumcenter T hlam₁ hlam₂ i]
  have hinterp : linearInterpolant T (quadDiagFun lam₁ lam₂) x =
      R2 + 2 * ⟪stretchMap lam₁ lam₂ x, c⟫_ℝ - ‖c‖ ^ 2 := by
    rw [linearInterpolant_apply]
    simp_rw [hvert]
    calc ∑ i : Fin 3, (R2 + 2 * ⟪stretchMap lam₁ lam₂ (T.points i), c⟫_ℝ - ‖c‖ ^ 2) * lam i
        = (R2 - ‖c‖ ^ 2) * ∑ i : Fin 3, lam i +
            2 * ⟪∑ i : Fin 3, lam i • stretchMap lam₁ lam₂ (T.points i), c⟫_ℝ := by
          rw [sum_inner]
          simp only [inner_smul_left, conj_trivial, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = R2 + 2 * ⟪stretchMap lam₁ lam₂ x, c⟫_ℝ - ‖c‖ ^ 2 := by
          rw [hsum_lam, ← hwx]; ring
  rw [interpError_apply, hu_eq x, hinterp]
  ring

/-- Pointwise bound on `T.closedSimplex` for the interpolation error of
`quadDiagFun lam₁ lam₂`. -/
theorem abs_interpError_quadDiagFun_le_of_mem_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    |interpError T (quadDiagFun lam₁ lam₂) x| ≤
      D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
        (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  set c := stretchedCircumcenter T lam₁ lam₂
  set R2 := D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
    (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2)
  have hR2_nonneg : 0 ≤ R2 := by
    have h0 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 0
    have h1 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 1
    have h2 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 2
    have hA := FiniteElement.triArea_pos T
    positivity
  let lam := fun i : Fin 3 ↦ FiniteElement.barycentricCoord T i x
  have hlam_nonneg : ∀ i : Fin 3, 0 ≤ lam i :=
    (FiniteElement.mem_closedSimplex_iff_barycentricCoord_nonneg T).mp hx
  have hsum_lam : ∑ i : Fin 3, lam i = 1 := FiniteElement.sum_barycentricCoord T x
  have hx_eq : x = ∑ i : Fin 3, lam i • T.points i := by
    have h1 := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
    have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h1
    simpa [lam, FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply]
      using h1.symm
  have hdiff : stretchMap lam₁ lam₂ x - c =
      ∑ i : Fin 3, lam i • (stretchMap lam₁ lam₂ (T.points i) - c) := by
    conv_lhs =>
      rw [hx_eq, stretchMap_sum]
      rhs
      rw [← one_smul ℝ c, ← hsum_lam, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stretchMap_smul, ← smul_sub]
  have hnorm_le : ‖stretchMap lam₁ lam₂ x - c‖ ≤ Real.sqrt R2 := by
    calc ‖stretchMap lam₁ lam₂ x - c‖
        = ‖∑ i : Fin 3, lam i • (stretchMap lam₁ lam₂ (T.points i) - c)‖ := by rw [hdiff]
      _ ≤ ∑ i : Fin 3, ‖lam i • (stretchMap lam₁ lam₂ (T.points i) - c)‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, lam i * Real.sqrt R2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hlam_nonneg i)]
          have hsq : ‖stretchMap lam₁ lam₂ (T.points i) - c‖ ^ 2 = R2 :=
            norm_sq_stretchMap_vertex_sub_stretchedCircumcenter T hlam₁ hlam₂ i
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt R2 := by
          rw [← Finset.sum_mul, hsum_lam, one_mul]
  have hsq_le : ‖stretchMap lam₁ lam₂ x - c‖ ^ 2 ≤ R2 := by
    calc ‖stretchMap lam₁ lam₂ x - c‖ ^ 2
        ≤ Real.sqrt R2 ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = R2 := Real.sq_sqrt hR2_nonneg
  rw [interpError_quadDiagFun_eq_norm_sq_sub T hlam₁ hlam₂ x]
  exact abs_le.mpr ⟨by linarith [sq_nonneg ‖stretchMap lam₁ lam₂ x - c‖], by linarith⟩

/-- At `stretchedCircumcenterPreimage T lam₁ lam₂`, the interpolation error of `quadDiagFun`
attains `-R̃²`, so its absolute value equals `R̃²`. -/
theorem abs_interpError_quadDiagFun_at_preimage
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    |interpError T (quadDiagFun lam₁ lam₂) (stretchedCircumcenterPreimage T lam₁ lam₂)| =
      D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
        (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  have hR2_nonneg : 0 ≤ D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 *
      D_entry T lam₁ lam₂ 2 2 / (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
    have h0 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 0
    have h1 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 1
    have h2 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 2
    have hA := FiniteElement.triArea_pos T
    positivity
  rw [interpError_quadDiagFun_eq_norm_sq_sub T hlam₁ hlam₂, ← stretchedCircumcenter_def,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg hR2_nonneg]

/-- **D'Azevedo–Simpson $L^\infty$ error formula (repaired)**: for `u(x) = λ₁ x₀² + λ₂ x₁²` with
`0 < λ₁, λ₂` on a triangle `T` that is non-obtuse in the stretched metric
(`∀ i ≠ j, D_entry T λ₁ λ₂ i j ≤ 0`), the `L^∞(T)` error equals
`D₀₀ D₁₁ D₂₂ / (16 λ₁ λ₂ |T|²)`. -/
theorem dazevedoSimpson_Linf_error
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hnonobt : ∀ i j : Fin 3, i ≠ j → D_entry T lam₁ lam₂ i j ≤ 0) :
    (MeasureTheory.eLpNorm (interpError T (quadDiagFun lam₁ lam₂)) ⊤
      (MeasureTheory.volume.restrict T.closedSimplex)).toReal =
      D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
        (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  have hcont : Continuous (interpError T (quadDiagFun lam₁ lam₂)) :=
    (contDiff_interpError T
      (contDiff_of_mem_polyFunSubmodule_two (quadDiagFun_mem_polyFunSubmodule_two lam₁ lam₂)
        2)).continuous
  have hR2_nonneg : 0 ≤ D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 *
      D_entry T lam₁ lam₂ 2 2 / (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
    have h0 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 0
    have h1 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 1
    have h2 := D_entry_diag_nonneg T hlam₁.le hlam₂.le 2
    have hA := FiniteElement.triArea_pos T
    positivity
  exact eLpNorm_top_toReal_eq_of_continuous_attained T hcont hR2_nonneg
    (fun _ hx ↦ abs_interpError_quadDiagFun_le_of_mem_closedSimplex T hlam₁ hlam₂ hx)
    (stretchedCircumcenterPreimage_mem_closedSimplex T hlam₁ hlam₂ hnonobt)
    (abs_interpError_quadDiagFun_at_preimage T hlam₁ hlam₂)

end DAzevedoSimpson

/-! ### 3. Equilateral Witness and Disproof of Literal `(2.2)` -/

section EquilateralDisproof

/-- Vertices `(0, 0)`, `(2, 0)`, `(1, √3)` of an equilateral planar triangle of side
length `2`. -/
@[expose] noncomputable def equilateralVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Fin.cases 0 (Fin.cases (WithLp.toLp 2 ![2, 0]) (fun _ ↦ WithLp.toLp 2 ![1, Real.sqrt 3]))

/-- Unapplied definitional unfolding of `equilateralVertices`. -/
theorem equilateralVertices_def :
    equilateralVertices =
      Fin.cases 0 (Fin.cases (WithLp.toLp 2 ![2, 0])
        (fun _ ↦ WithLp.toLp 2 ![1, Real.sqrt 3])) := rfl

@[simp]
theorem equilateralVertices_zero : equilateralVertices 0 = 0 := rfl

@[simp]
theorem equilateralVertices_one : equilateralVertices 1 = WithLp.toLp 2 ![2, 0] := rfl

@[simp]
theorem equilateralVertices_two : equilateralVertices 2 = WithLp.toLp 2 ![1, Real.sqrt 3] := rfl

/-- Linear independence of the edge vectors of `equilateralVertices`. -/
theorem linearIndependent_equilateralVertices :
    LinearIndependent ℝ
      (fun i : Fin 2 ↦ equilateralVertices i.succ - equilateralVertices 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, equilateralVertices_zero, sub_zero, show (0 : Fin 2).succ = 1 from rfl,
    show (1 : Fin 2).succ = 2 from rfl, equilateralVertices_one, equilateralVertices_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hg1 : g 1 = 0 := by
    have h : g 1 * Real.sqrt 3 = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_right hsqrt
  fin_cases i
  · exact show g 0 = 0 by linarith
  · exact hg1

/-- Concrete equilateral planar triangle with vertices `(0, 0)`, `(2, 0)`, `(1, √3)`. -/
@[expose] noncomputable def equilateralTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Affine.Simplex.ofLinearIndependentSubZero
    equilateralVertices linearIndependent_equilateralVertices

/-- Unapplied definitional unfolding of `equilateralTriangle`. -/
theorem equilateralTriangle_def :
    equilateralTriangle = Affine.Simplex.ofLinearIndependentSubZero
      equilateralVertices linearIndependent_equilateralVertices := rfl

@[simp]
theorem equilateralTriangle_points_zero : equilateralTriangle.points 0 = 0 := rfl

@[simp]
theorem equilateralTriangle_points_one :
    equilateralTriangle.points 1 = WithLp.toLp 2 ![2, 0] := rfl

@[simp]
theorem equilateralTriangle_points_two :
    equilateralTriangle.points 2 = WithLp.toLp 2 ![1, Real.sqrt 3] := rfl

/-- The area of `equilateralTriangle` equals `√3`. -/
theorem triArea_equilateralTriangle :
    FiniteElement.triArea equilateralTriangle = Real.sqrt 3 := by
  rw [FiniteElement.triArea_eq_abs_triSignedArea, FiniteElement.triSignedArea_eq_coords]
  simp only [equilateralTriangle_points_zero, equilateralTriangle_points_one,
    equilateralTriangle_points_two, PiLp.zero_apply, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs : (2 * Real.sqrt 3 - 0 * 1) / 2 = Real.sqrt 3 := by ring
  rw [hs, abs_of_nonneg (Real.sqrt_nonneg 3)]

/-- Diagonal metric entries of `equilateralTriangle` for `lam₁ = lam₂ = 1` all equal `4`. -/
theorem D_entry_equilateralTriangle_diag (i : Fin 3) :
    D_entry equilateralTriangle 1 1 i i = 4 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> dsimp
  · rw [D_entry_apply, triEdge_zero]
    simp only [PiLp.sub_apply, equilateralTriangle_points_one, equilateralTriangle_points_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [D_entry_apply, triEdge_one]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_two,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [D_entry_apply, triEdge_two]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_one,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Off-diagonal metric entries of `equilateralTriangle` for `lam₁ = lam₂ = 1` all equal `-2`. -/
theorem D_entry_equilateralTriangle_offDiag {i j : Fin 3} (hij : i ≠ j) :
    D_entry equilateralTriangle 1 1 i j = -2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> dsimp <;> try exact (hij rfl).elim
  · rw [D_entry_apply, triEdge_zero, triEdge_one]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [D_entry_apply, triEdge_zero, triEdge_two]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [D_entry_apply, triEdge_one, triEdge_zero]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [D_entry_apply, triEdge_one, triEdge_two]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [D_entry_apply, triEdge_two, triEdge_zero]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [D_entry_apply, triEdge_two, triEdge_one]
    simp only [PiLp.sub_apply, equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Non-vacuity witness for `dazevedoSimpson_Linf_error`: `equilateralTriangle` with
`lam₁ = lam₂ = 1` satisfies positivity and strict stretched non-obtuseness. -/
theorem dazevedoSimpson_nonvacuous :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ),
      0 < lam₁ ∧ 0 < lam₂ ∧ (∀ i j : Fin 3, i ≠ j → D_entry T lam₁ lam₂ i j ≤ 0) :=
  ⟨equilateralTriangle, 1, 1, zero_lt_one, zero_lt_one, fun i j hij ↦ by
    rw [D_entry_equilateralTriangle_offDiag hij]; norm_num⟩

/-- On the equilateral triangle with `lam₁ = lam₂ = 1`, the literal `L^∞` identity printed in the
preprint fails strictly (`(4 / 3)² = 16 / 9 ≠ -1 / 6`). -/
theorem dazevedoSimpson_literal_false_equilateral :
    (∀ i j : Fin 3, i ≠ j → D_entry equilateralTriangle 1 1 i j ≤ 0) ∧
      (MeasureTheory.eLpNorm (interpError equilateralTriangle (quadDiagFun 1 1)) ⊤
        (MeasureTheory.volume.restrict equilateralTriangle.closedSimplex)).toReal ^ 2 ≠
        D_entry equilateralTriangle 1 1 0 1 * D_entry equilateralTriangle 1 1 1 2 *
            D_entry equilateralTriangle 1 1 2 0 /
          (16 * 1 * 1 * FiniteElement.triArea equilateralTriangle ^ 2) := by
  have hno : ∀ i j : Fin 3, i ≠ j → D_entry equilateralTriangle 1 1 i j ≤ 0 := fun i j hij ↦ by
    rw [D_entry_equilateralTriangle_offDiag hij]; norm_num
  refine ⟨hno, ?_⟩
  rw [dazevedoSimpson_Linf_error equilateralTriangle zero_lt_one zero_lt_one hno,
    D_entry_equilateralTriangle_diag 0, D_entry_equilateralTriangle_diag 1,
    D_entry_equilateralTriangle_diag 2,
    D_entry_equilateralTriangle_offDiag (by decide : (0 : Fin 3) ≠ 1),
    D_entry_equilateralTriangle_offDiag (by decide : (1 : Fin 3) ≠ 2),
    D_entry_equilateralTriangle_offDiag (by decide : (2 : Fin 3) ≠ 0),
    triArea_equilateralTriangle, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Disproof of the literal `L^∞` formula from the preprint even under `0 < lam₁`, `0 < lam₂`,
and the stretched non-obtuse hypothesis. -/
theorem dazevedoSimpson_literal_false :
    ¬ ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam₁ lam₂ : ℝ),
      0 < lam₁ → 0 < lam₂ →
      (∀ i j : Fin 3, i ≠ j → D_entry T lam₁ lam₂ i j ≤ 0) →
        (MeasureTheory.eLpNorm (interpError T (quadDiagFun lam₁ lam₂)) ⊤
          (MeasureTheory.volume.restrict T.closedSimplex)).toReal ^ 2 =
          D_entry T lam₁ lam₂ 0 1 * D_entry T lam₁ lam₂ 1 2 * D_entry T lam₁ lam₂ 2 0 /
            (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  intro hforall
  exact dazevedoSimpson_literal_false_equilateral.2
    (hforall equilateralTriangle 1 1 zero_lt_one zero_lt_one
      dazevedoSimpson_literal_false_equilateral.1)

end EquilateralDisproof

end Papers.arxiv_1201_1632

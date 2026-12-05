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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_1201_1632.ClassicalErrorBounds
public import Papers.arxiv_1201_1632.LpErrorEstimates
public import Papers.arxiv_1201_1632.MetricAffineMap
public import Papers.arxiv_1201_1632.MonitorFunctions
public import Papers.arxiv_1201_1632.QuadraticInterpolation

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Metric Equidistribution Derivations for $W^{1,p}$ and $L^p$ Norms (Sections 1 & 3.1–3.2)

This module formalizes the derivations of the monitor functions `M_{1,p}^n` and `M_{0,p}^n` and
normalized metric tensors `ℳ_{1,p}^n` and `ℳ_{0,p}^n` from Sections 3.1–3.2 of Yin–Xie
(`arXiv:1201.1632v1`), together with the dimension-general Huang–Russell formula and a
non-isotropic Section 3 witness.

## Main declarations

* `dot_H_eq_inv_inner_hat`, `w1p_quadFactor_eq_L491`, `sum_norm_sq_invSqrtDiag_triEdge_eq`,
  `w1p_L501_literal_false`, `sum_norm_sq_triEdge_eq`, `w1p_quadFactor_eq_repaired_L502`,
  `error_estimate_W1p_euclid_of_equilateral`, `w1p_equidistribution_C_K` (Section 3.1).
* `d_eq_of_isEquilateralTriangle`, `lp_quadFactor_eq_repaired_L564`,
  `error_estimate_Lp_of_equilateral`, `lp_equilateral_L564_literal_false`,
  `lp_equidistribution_C_K`, `metricTensor_partition_normalization` (Section 3.2).
* `huangRussellMonitorDim`, `huangRussellMonitorDim_two` (dimension-general Huang–Russell monitor),
  and `section3_joint_nonvacuity` (non-isotropic SPD witness).

## Source correspondence

* `Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex`
  (`arXiv:1201.1632v1`):
  - `(1.1)` (L109–113): `huangRussellMonitorDim`, `huangRussellMonitorDim_two`.
  - Section 3.1 (L481–556): `w1p_quadFactor_eq_L491`, `sum_norm_sq_invSqrtDiag_triEdge_eq`,
    `w1p_L501_literal_false`, `w1p_quadFactor_eq_repaired_L502`, `w1p_equidistribution_C_K`,
    `metricTensor_partition_normalization`.
  - Section 3.2 (L557–587): `lp_quadFactor_eq_repaired_L564`,
    `lp_equilateral_L564_literal_false`, `lp_equidistribution_C_K`.

## Formalization notes

* Line 501 omits `(3 / 2) L²` from `∑_{i=1}^3 |Λ^{-1/2} \hat{\ell}_i|²`, yielding `1 / 192` and
  `L⁴` at L502 instead of `1 / 128` and `L⁶` (disproved in `w1p_L501_literal_false`; repaired in
  `sum_norm_sq_invSqrtDiag_triEdge_eq` and `w1p_quadFactor_eq_repaired_L502`).
* Section 3.2 (L562–565) propagates the `1 / 180` constant and `+` sign from `(2.1)`, yielding
  `1 / 15` instead of `1 / 60` (disproved in `lp_equilateral_L564_literal_false`; repaired in
  `lp_quadFactor_eq_repaired_L564`).

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1201_1632

open Finset MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Section 3.1: $W^{1,p}$ Equilateral Error & Monitor Derivation (`L481–556`) -/

section W1pMonitorDerivation

private lemma trace_eq_sum_eigenvalues (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    H_K.trace = hH.isHermitian.eigenvalues 0 + hH.isHermitian.eigenvalues 1 := by
  simpa [Fin.sum_univ_two] using hH.isHermitian.trace_eq_sum_eigenvalues

/-- Inner-product pull-back `(triEdge K i) ⬝ᵥ (H_K *ᵥ triEdge K j) = C_K⁻¹ ⟪ℓ̂_i, ℓ̂_j⟫`. -/
theorem dot_H_eq_inv_inner_hat (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K : ℝ} (hC : 0 < C_K) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    (triEdge K i).ofLp ⬝ᵥ (H_K *ᵥ (triEdge K j).ofLp) =
      C_K⁻¹ * ⟪triEdge (mappedTriangle K C_K hC H_K hH t_K) i,
        triEdge (mappedTriangle K C_K hC H_K hH t_K) j⟫_ℝ := by
  have hM : (triEdge K i).ofLp ⬝ᵥ ((C_K • H_K) *ᵥ (triEdge K j).ofLp) =
      ⟪triEdge (mappedTriangle K C_K hC H_K hH t_K) i,
        triEdge (mappedTriangle K C_K hC H_K hH t_K) j⟫_ℝ := by
    rw [← metricFactor_transpose_mul_self hC.le H_K hH, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      triEdge_mappedTriangle, triEdge_mappedTriangle,
      metricLinearEquiv_apply, metricLinearEquiv_apply, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [← hM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hC.ne']

/-- Exact $W^{1,p}$ equilateral identity:
`(|K|^{2/p - 2} / 48) ∑ (ℓ_{i+1} · H_K ℓ_{i+2})² |ℓ_i|²` equals
`(L⁴ |K|^{2/p - 2} / (192 C_K²)) ∑ |ℓ_i|²`. -/
theorem w1p_quadFactor_eq_L491 (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K L : ℝ} (hC : 0 < C_K) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2))
    (hEq : IsEquilateralTriangle (mappedTriangle K C_K hC H_K hH t_K) L) (p : ℝ) :
    (FiniteElement.triArea K ^ (2 / p - 2) / 48) *
        ∑ i : Fin 3,
          ((triEdge K (i + 1)).ofLp ⬝ᵥ (H_K *ᵥ (triEdge K (i + 2)).ofLp)) ^ 2 *
            ‖triEdge K i‖ ^ 2 =
      (L ^ 4 * FiniteElement.triArea K ^ (2 / p - 2) / (192 * C_K ^ 2)) *
        ∑ i : Fin 3, ‖triEdge K i‖ ^ 2 := by
  have hterm : ∀ i : Fin 3,
      ((triEdge K (i + 1)).ofLp ⬝ᵥ (H_K *ᵥ (triEdge K (i + 2)).ofLp)) ^ 2 =
        (L ^ 4 / (4 * C_K ^ 2)) := fun i ↦ by
    rw [dot_H_eq_inv_inner_hat K hC hH t_K (i + 1) (i + 2),
      (inner_triEdge_eq_of_isEquilateralTriangle hEq i).1]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Repaired equilateral trace/determinant identity:
`∑ i, ‖Λ^{-1/2} ℓ̂_i‖² = (3 / 2) L² (tr(H_K) / det(H_K))`. -/
theorem sum_norm_sq_invSqrtDiag_triEdge_eq
    {Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {L : ℝ}
    (hEq : IsEquilateralTriangle Khat L) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef) :
    ∑ i : Fin 3, ‖WithLp.toLp 2 (invSqrtDiag H_K hH *ᵥ (triEdge Khat i).ofLp)‖ ^ 2 =
      (3 / 2 : ℝ) * L ^ 2 * (H_K.trace / H_K.det) := by
  have heig : ∀ k : Fin 2, 0 < hH.isHermitian.eigenvalues k := hH.eigenvalues_pos
  have hcoord : ∀ i : Fin 3,
      ‖WithLp.toLp 2 (invSqrtDiag H_K hH *ᵥ (triEdge Khat i).ofLp)‖ ^ 2 =
        (hH.isHermitian.eigenvalues 0)⁻¹ * ⟪triEdge Khat i, EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
        (hH.isHermitian.eigenvalues 1)⁻¹ * ⟪triEdge Khat i, EuclideanSpace.single 1 1⟫_ℝ ^ 2 :=
    fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [invSqrtDiag_def, Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial]
      have h0 := Real.sq_sqrt (heig 0).le
      have h1 := Real.sq_sqrt (heig 1).le
      have hs0 : ⟪triEdge Khat i, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = triEdge Khat i 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
      have hs1 : ⟪triEdge Khat i, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ = triEdge Khat i 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
      rw [hs0, hs1]
      have hi0 : (Real.sqrt (hH.isHermitian.eigenvalues 0))⁻¹ *
          (Real.sqrt (hH.isHermitian.eigenvalues 0))⁻¹ = (hH.isHermitian.eigenvalues 0)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (heig 0).le]
      have hi1 : (Real.sqrt (hH.isHermitian.eigenvalues 1))⁻¹ *
          (Real.sqrt (hH.isHermitian.eigenvalues 1))⁻¹ = (hH.isHermitian.eigenvalues 1)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (heig 1).le]
      calc _ = ((Real.sqrt (hH.isHermitian.eigenvalues 0))⁻¹ *
              (Real.sqrt (hH.isHermitian.eigenvalues 0))⁻¹) * triEdge Khat i 0 ^ 2 +
            ((Real.sqrt (hH.isHermitian.eigenvalues 1))⁻¹ *
              (Real.sqrt (hH.isHermitian.eigenvalues 1))⁻¹) * triEdge Khat i 1 ^ 2 := by ring
        _ = _ := by rw [hi0, hi1]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sq_inner_of_isEquilateralTriangle hEq]
  have hn0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by simp
  have hn1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by simp
  rw [hn0, hn1, mul_one, trace_eq_sum_eigenvalues H_K hH, det_eq_prod_eigenvalues H_K hH]
  field_simp [(heig 0).ne', (heig 1).ne']
  ring

/-- Disproof of the literal trace/determinant equality omitting `(3 / 2) L²`:
`∑ i, ‖Λ^{-1/2} ℓ̂_i‖² = tr(H_K) / det(H_K)` fails on `equilateralTriangle` with `L = 2`
and `H_K = 1`, where `12 ≠ 2`. -/
theorem w1p_L501_literal_false :
    ¬ ∀ (Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (L : ℝ)
        (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef),
      IsEquilateralTriangle Khat L →
        ∑ i : Fin 3, ‖WithLp.toLp 2 (invSqrtDiag H_K hH *ᵥ (triEdge Khat i).ofLp)‖ ^ 2 =
          H_K.trace / H_K.det := by
  intro hforall
  have hEq : IsEquilateralTriangle equilateralTriangle 2 := by
    rw [isEquilateralTriangle_iff]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    have hdiag : D_entry equilateralTriangle 1 1 i i = 4 := D_entry_equilateralTriangle_diag i
    have hsq : ‖triEdge equilateralTriangle i‖ ^ 2 = 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      rw [D_entry_apply] at hdiag
      simp only [RCLike.inner_apply, conj_trivial]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have h1 := hforall equilateralTriangle 2 1 Matrix.PosDef.one hEq
  rw [sum_norm_sq_invSqrtDiag_triEdge_eq hEq Matrix.PosDef.one] at h1
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace_one]
  rw [htr, Matrix.det_one, div_one] at h1
  norm_num at h1

/-- Edge length-squared sum under the equilateral metric pullback:
`∑ i, ‖ℓ_i‖² = (3 / 2) L² C_K⁻¹ (tr(H_K) / det(H_K))`. -/
theorem sum_norm_sq_triEdge_eq (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K L : ℝ} (hC : 0 < C_K) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2))
    (hEq : IsEquilateralTriangle (mappedTriangle K C_K hC H_K hH t_K) L) :
    ∑ i : Fin 3, ‖triEdge K i‖ ^ 2 =
      (3 / 2 : ℝ) * L ^ 2 * C_K⁻¹ * (H_K.trace / H_K.det) := by
  have hnorm_i : ∀ i : Fin 3, ‖triEdge K i‖ ^ 2 =
      C_K⁻¹ * ‖WithLp.toLp 2 (invSqrtDiag H_K hH *ᵥ
        (triEdge (mappedTriangle K C_K hC H_K hH t_K) i).ofLp)‖ ^ 2 := fun i ↦ by
    have he := triEdge_eq_metricInvFactor_mappedTriangle K C_K hC H_K hH t_K i
    rw [he, metricLinearEquiv_symm_apply, metricInvFactor_def, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
    have horth : ∀ v : EuclideanSpace ℝ (Fin 2),
        ‖WithLp.toLp 2 ((specR H_K hH)ᵀ *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        PiLp.inner_apply]
      have hdot : ((specR H_K hH)ᵀ *ᵥ v.ofLp) ⬝ᵥ ((specR H_K hH)ᵀ *ᵥ v.ofLp) =
          v.ofLp ⬝ᵥ v.ofLp := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          specR_mul_transpose, Matrix.one_mulVec]
      simpa [dotProduct, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, pow_two] using hdot
    have hsm : WithLp.toLp 2 ((Real.sqrt C_K)⁻¹ •
        ((specR H_K hH)ᵀ *ᵥ (invSqrtDiag H_K hH *ᵥ
          (triEdge (mappedTriangle K C_K hC H_K hH t_K) i).ofLp))) =
        (Real.sqrt C_K)⁻¹ • WithLp.toLp 2 ((specR H_K hH)ᵀ *ᵥ
          (invSqrtDiag H_K hH *ᵥ (triEdge (mappedTriangle K C_K hC H_K hH t_K) i).ofLp)) := rfl
    rw [hsm, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg C_K)),
      inv_pow, Real.sq_sqrt hC.le]
    congr 1
    exact horth (WithLp.toLp 2 (invSqrtDiag H_K hH *ᵥ
      (triEdge (mappedTriangle K C_K hC H_K hH t_K) i).ofLp))
  simp_rw [hnorm_i, ← Finset.mul_sum, sum_norm_sq_invSqrtDiag_triEdge_eq hEq hH]
  ring

/-- **Repaired Section 3.1 $W^{1,p}$ equilateral identity**:
`(|K|^{2/p - 2} / 48) ∑ (ℓ_{i+1} · H_K ℓ_{i+2})² |ℓ_i|² =
  (L⁶ |K̂|^{2/p - 2} det(H_K)^{-1/p} tr(H_K)) / (128 C_K^{1 + 2/p})`. -/
theorem w1p_quadFactor_eq_repaired_L502 (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K L : ℝ} (hC : 0 < C_K) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2))
    (hEq : IsEquilateralTriangle (mappedTriangle K C_K hC H_K hH t_K) L) (p : ℝ) :
    let Khat := mappedTriangle K C_K hC H_K hH t_K
    (FiniteElement.triArea K ^ (2 / p - 2) / 48) *
        ∑ i : Fin 3,
          ((triEdge K (i + 1)).ofLp ⬝ᵥ (H_K *ᵥ (triEdge K (i + 2)).ofLp)) ^ 2 *
            ‖triEdge K i‖ ^ 2 =
      (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) * H_K.det ^ (-1 / p) * H_K.trace) /
        (128 * C_K ^ (1 + 2 / p)) := by
  intro Khat
  rw [w1p_quadFactor_eq_L491 K hC hH t_K hEq p, sum_norm_sq_triEdge_eq K hC hH t_K hEq,
    triArea_eq_mappedTriangle_div K C_K hC H_K hH t_K]
  have hKhat_pos : 0 < FiniteElement.triArea Khat := FiniteElement.triArea_pos Khat
  have hdet_pos : 0 < H_K.det := hH.det_pos
  have hden_pos : 0 < C_K * Real.sqrt H_K.det := mul_pos hC (Real.sqrt_pos.mpr hdet_pos)
  have hdiv : (FiniteElement.triArea Khat / (C_K * Real.sqrt H_K.det)) ^ (2 / p - 2) =
      FiniteElement.triArea Khat ^ (2 / p - 2) *
        (C_K ^ (-(2 / p - 2)) * H_K.det ^ (1 / 2 * -(2 / p - 2))) := by
    rw [Real.div_rpow hKhat_pos.le hden_pos.le,
      Real.mul_rpow hC.le (Real.sqrt_nonneg H_K.det), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hdet_pos.le, div_eq_mul_inv _ (C_K ^ _ * _), mul_inv,
      ← Real.rpow_neg hC.le, ← Real.rpow_neg hdet_pos.le]
    congr 2; ring
  have hC_exp : C_K ^ (-(2 / p - 2)) * C_K ^ (-2 : ℝ) * C_K⁻¹ = C_K ^ (-(1 + 2 / p)) := by
    rw [← Real.rpow_neg_one C_K, ← Real.rpow_add hC, ← Real.rpow_add hC]; congr 1; ring
  have hD_exp : H_K.det ^ (1 / 2 * -(2 / p - 2)) * (H_K.det)⁻¹ = H_K.det ^ (-1 / p) := by
    rw [← Real.rpow_neg_one H_K.det, ← Real.rpow_add hdet_pos]; congr 1; ring
  change (L ^ 4 * (FiniteElement.triArea Khat / (C_K * Real.sqrt H_K.det)) ^ (2 / p - 2) /
      (192 * C_K ^ 2)) * ((3 / 2 : ℝ) * L ^ 2 * C_K⁻¹ * (H_K.trace / H_K.det)) = _
  rw [hdiv]
  calc (L ^ 4 * (FiniteElement.triArea Khat ^ (2 / p - 2) *
          (C_K ^ (-(2 / p - 2)) * H_K.det ^ (1 / 2 * -(2 / p - 2)))) / (192 * C_K ^ 2)) *
        ((3 / 2 : ℝ) * L ^ 2 * C_K⁻¹ * (H_K.trace / H_K.det))
      = (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) * H_K.trace / 128) *
          (C_K ^ (-(2 / p - 2)) * C_K ^ (-2 : ℝ) * C_K⁻¹) *
          (H_K.det ^ (1 / 2 * -(2 / p - 2)) * (H_K.det)⁻¹) := by
        have hCm2 : C_K ^ (-2 : ℝ) = (C_K ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hC.le, Real.rpow_natCast]
        rw [hCm2, div_eq_mul_inv _ (192 * C_K ^ 2), mul_inv]
        ring
    _ = (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) * H_K.det ^ (-1 / p) * H_K.trace) /
          (128 * C_K ^ (1 + 2 / p)) := by
        rw [hC_exp, hD_exp, Real.rpow_neg hC.le, div_eq_mul_inv _ (128 * _), mul_inv]; ring

/-- Full $W^{1,p}$ error equivalence on a triangle `K` whose metric image is equilateral,
combining `error_estimate_W1p_euclid` with `w1p_quadFactor_eq_repaired_L502`. -/
theorem error_estimate_W1p_euclid_of_equilateral
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K L p : ℝ} (hC : 0 < C_K) (hp : 0 < p) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2))
    (hEq : IsEquilateralTriangle (mappedTriangle K C_K hC H_K hH t_K) L)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2)
    (hHu : TauCeti.PDE.hessianMatrix u 0 = H_K) :
    let Khat := mappedTriangle K C_K hC H_K hH t_K
    let Q := (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) *
      H_K.det ^ (-1 / p) * H_K.trace) / (128 * C_K ^ (1 + 2 / p))
    agouzalInvConst 2 (ENNReal.ofReal p / 2) * Q ≤ gradEuclidLpNorm K u (ENNReal.ofReal p) ^ 2 ∧
      gradEuclidLpNorm K u (ENNReal.ofReal p) ^ 2 ≤
        agouzalConst 2 (ENNReal.ofReal p / 2) * Q := by
  intro Khat Q
  have h := error_estimate_W1p_euclid K (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp) hu
  dsimp at h
  rw [ENNReal.toReal_ofReal hp.le, hHu, w1p_quadFactor_eq_repaired_L502 K hC hH t_K hEq p] at h
  exact h

/-- Equidistribution derivation of `M_{1,p}^n`: solving
`((L⁶ |K̂|^{2/p - 2} det(H_K)^{-1/p} tr(H_K)) / (128 C_K^{1 + 2/p}))^{p/2} = ε^p / N`
for `C_K > 0` yields `C_K • H_K = c • monitorFunction 1 (ENNReal.ofReal p) H_K` for a
global constant `c > 0` independent of `H_K`. -/
theorem w1p_equidistribution_C_K
    {Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {L C_K p ε N : ℝ}
    (hL : 0 < L) (hC : 0 < C_K) (hp : 0 < p) (hε : 0 < ε) (hN : 0 < N)
    {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (hEqui : ((L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) *
      H_K.det ^ (-1 / p) * H_K.trace) / (128 * C_K ^ (1 + 2 / p))) ^ (p / 2) = ε ^ p / N) :
    let c := (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) / 128) ^ (p / (p + 2)) *
      (N / ε ^ p) ^ (2 / (p + 2))
    0 < c ∧
      C_K = c * (H_K.det ^ (-1 / (p + 2)) * H_K.trace ^ (p / (p + 2))) ∧
      C_K • H_K = c • monitorFunction 1 (ENNReal.ofReal p) H_K := by
  intro c
  have hKhat_pos : 0 < FiniteElement.triArea Khat := FiniteElement.triArea_pos Khat
  have hdet_pos : 0 < H_K.det := hH.det_pos
  have htr_pos : 0 < H_K.trace := hH.trace_pos
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hA_pos : 0 < L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) / 128 := by positivity
  have hB_pos : 0 < H_K.det ^ (-1 / p) * H_K.trace := by positivity
  have hp2 : p + 2 ≠ 0 := by positivity
  have hraise := congrArg (· ^ (2 / (p + 2))) hEqui
  have hbase_nn : 0 ≤ (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) *
      H_K.det ^ (-1 / p) * H_K.trace) / (128 * C_K ^ (1 + 2 / p)) := by positivity
  have heq1 : (((L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) *
      H_K.det ^ (-1 / p) * H_K.trace) / (128 * C_K ^ (1 + 2 / p))) ^ (p / 2)) ^ (2 / (p + 2)) =
      (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) / 128) ^ (p / (p + 2)) *
        (H_K.det ^ (-1 / (p + 2)) * H_K.trace ^ (p / (p + 2))) / C_K := by
    rw [← Real.rpow_mul hbase_nn,
      show p / 2 * (2 / (p + 2)) = p / (p + 2) by field_simp [hp2]]
    have hsplit : (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) *
        H_K.det ^ (-1 / p) * H_K.trace) / (128 * C_K ^ (1 + 2 / p)) =
        (L ^ 6 * FiniteElement.triArea Khat ^ (2 / p - 2) / 128) *
          (H_K.det ^ (-1 / p) * H_K.trace) * C_K ^ (-(1 + 2 / p)) := by
      rw [Real.rpow_neg hC.le]; ring
    rw [hsplit, Real.mul_rpow (mul_nonneg hA_pos.le hB_pos.le) (Real.rpow_nonneg hC.le _),
      Real.mul_rpow hA_pos.le hB_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hdet_pos.le _) htr_pos.le,
      ← Real.rpow_mul hdet_pos.le, ← Real.rpow_mul hC.le,
      show -1 / p * (p / (p + 2)) = -1 / (p + 2) by field_simp [hp.ne', hp2],
      show -(1 + 2 / p) * (p / (p + 2)) = -1 by field_simp [hp.ne', hp2],
      Real.rpow_neg_one]
    ring
  have hrhs : (ε ^ p / N) ^ (2 / (p + 2)) = (N / ε ^ p) ^ (-(2 / (p + 2))) := by
    rw [Real.rpow_neg (div_nonneg hN.le (Real.rpow_nonneg hε.le p)),
      ← Real.inv_rpow (div_nonneg hN.le (Real.rpow_nonneg hε.le p)), inv_div]
  rw [heq1, hrhs] at hraise
  have hC_eq : C_K = c * (H_K.det ^ (-1 / (p + 2)) * H_K.trace ^ (p / (p + 2))) := by
    have hrpow_pos : 0 < (N / ε ^ p) ^ (2 / (p + 2)) := by positivity
    rw [Real.rpow_neg (div_nonneg hN.le (Real.rpow_nonneg hε.le p)), div_eq_iff hC.ne'] at hraise
    have hmul := congrArg (· * (N / ε ^ p) ^ (2 / (p + 2))) hraise
    have hC_rhs : ((N / ε ^ p) ^ (2 / (p + 2)))⁻¹ * C_K *
        (N / ε ^ p) ^ (2 / (p + 2)) = C_K := by
      rw [mul_right_comm, inv_mul_cancel₀ hrpow_pos.ne', one_mul]
    rw [hC_rhs] at hmul
    rw [← hmul]
    dsimp [c]; ring
  refine ⟨hc_pos, hC_eq, ?_⟩
  rw [hC_eq, monitorFunction_one_eq ENNReal.ofReal_ne_top H_K,
    ENNReal.toReal_ofReal hp.le, smul_smul]

end W1pMonitorDerivation

/-! ### 2. Section 3.2: $L^p$ Equilateral Error & Partition Size Normalization (`L527–587`) -/

section LpMonitorDerivation

/-- Under the shape requirement on `K̂ = ℱ_K(K)`, every quadratic edge form satisfies
`d_i = ℓ_i · H_K ℓ_i = L² / C_K`. -/
theorem d_eq_of_isEquilateralTriangle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K L : ℝ} (hC : 0 < C_K) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2))
    (hEq : IsEquilateralTriangle (mappedTriangle K C_K hC H_K hH t_K) L) (i : Fin 3) :
    (triEdge K i).ofLp ⬝ᵥ (H_K *ᵥ (triEdge K i).ofLp) = L ^ 2 / C_K := by
  rw [dot_H_eq_inv_inner_hat K hC hH t_K i i, real_inner_self_eq_norm_sq,
    (isEquilateralTriangle_iff.mp hEq).2 i, inv_mul_eq_div]

/-- **Repaired Section 3.2 $L^p$ equilateral identity**: using the repaired Nadler formula
(`1 / 360` and `-`),
`(|K|^{2/p} / 360) [(d₀ + d₁ + d₂)² - (d₀ d₁ + d₁ d₂ + d₂ d₀)] =
  L⁴ |K|^{2/p} / (60 C_K²) = L⁴ |K̂|^{2/p} / (60 C_K^{2 + 2/p} det(H_K)^{1/p})`. -/
theorem lp_quadFactor_eq_repaired_L564 (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K L : ℝ} (hC : 0 < C_K) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2))
    (hEq : IsEquilateralTriangle (mappedTriangle K C_K hC H_K hH t_K) L) (p : ℝ) :
    let Khat := mappedTriangle K C_K hC H_K hH t_K
    let d : Fin 3 → ℝ := fun i ↦ (triEdge K i).ofLp ⬝ᵥ (H_K *ᵥ (triEdge K i).ofLp)
    (FiniteElement.triArea K ^ (2 / p) / 360) *
        ((d 0 + d 1 + d 2) ^ 2 - (d 0 * d 1 + d 1 * d 2 + d 2 * d 0)) =
      (L ^ 4 * FiniteElement.triArea K ^ (2 / p)) / (60 * C_K ^ 2) ∧
    (L ^ 4 * FiniteElement.triArea K ^ (2 / p)) / (60 * C_K ^ 2) =
      (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p)) /
        (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p)) := by
  intro Khat d
  have hd0 := d_eq_of_isEquilateralTriangle K hC hH t_K hEq 0
  have hd1 := d_eq_of_isEquilateralTriangle K hC hH t_K hEq 1
  have hd2 := d_eq_of_isEquilateralTriangle K hC hH t_K hEq 2
  have h1 : (FiniteElement.triArea K ^ (2 / p) / 360) *
      ((d 0 + d 1 + d 2) ^ 2 - (d 0 * d 1 + d 1 * d 2 + d 2 * d 0)) =
      (L ^ 4 * FiniteElement.triArea K ^ (2 / p)) / (60 * C_K ^ 2) := by
    dsimp only [d]; rw [hd0, hd1, hd2]; ring
  refine ⟨h1, ?_⟩
  rw [triArea_eq_mappedTriangle_div K C_K hC H_K hH t_K]
  have hKhat_pos : 0 < FiniteElement.triArea Khat := FiniteElement.triArea_pos Khat
  have hdet_pos : 0 < H_K.det := hH.det_pos
  have hden_pos : 0 < C_K * Real.sqrt H_K.det := mul_pos hC (Real.sqrt_pos.mpr hdet_pos)
  have hdiv : (FiniteElement.triArea Khat / (C_K * Real.sqrt H_K.det)) ^ (2 / p) =
      FiniteElement.triArea Khat ^ (2 / p) *
        (C_K ^ (-(2 / p)) * H_K.det ^ (1 / 2 * -(2 / p))) := by
    rw [Real.div_rpow hKhat_pos.le hden_pos.le,
      Real.mul_rpow hC.le (Real.sqrt_nonneg H_K.det), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hdet_pos.le, div_eq_mul_inv _ (C_K ^ _ * _), mul_inv,
      ← Real.rpow_neg hC.le, ← Real.rpow_neg hdet_pos.le]
    congr 2; ring
  have hC_exp : C_K ^ (-(2 / p)) * C_K ^ (-2 : ℝ) = C_K ^ (-(2 + 2 / p)) := by
    rw [← Real.rpow_add hC]; congr 1; ring
  have hD_exp : H_K.det ^ (1 / 2 * -(2 / p)) = H_K.det ^ (-1 / p) := by
    congr 1; ring
  change L ^ 4 * (FiniteElement.triArea Khat / (C_K * Real.sqrt H_K.det)) ^ (2 / p) /
      (60 * C_K ^ 2) = _
  rw [hdiv]
  calc (L ^ 4 * (FiniteElement.triArea Khat ^ (2 / p) *
          (C_K ^ (-(2 / p)) * H_K.det ^ (1 / 2 * -(2 / p))))) / (60 * C_K ^ 2)
      = (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p) / 60) *
          (C_K ^ (-(2 / p)) * C_K ^ (-2 : ℝ)) * H_K.det ^ (1 / 2 * -(2 / p)) := by
        have hCm2 : C_K ^ (-2 : ℝ) = (C_K ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hC.le, Real.rpow_natCast]
        rw [hCm2, div_eq_mul_inv _ (60 * C_K ^ 2), mul_inv]
        ring
    _ = (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p)) /
          (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p)) := by
        rw [hC_exp, hD_exp, show (-1 / p : ℝ) = -(1 / p) from neg_div _ _,
          Real.rpow_neg hC.le, Real.rpow_neg hdet_pos.le,
          div_eq_mul_inv _ (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p)), mul_inv, mul_inv]
        ring

/-- Full $L^p$ error equivalence on a triangle `K` whose metric image is equilateral,
combining `error_estimate_Lp` with `lp_quadFactor_eq_repaired_L564`. -/
theorem error_estimate_Lp_of_equilateral
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {C_K L p : ℝ} (hC : 0 < C_K) (hp : 0 < p) {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2))
    (hEq : IsEquilateralTriangle (mappedTriangle K C_K hC H_K hH t_K) L)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2)
    (hHu : TauCeti.PDE.hessianMatrix u 0 = H_K) :
    let μ := volume.restrict K.closedSimplex
    let Khat := mappedTriangle K C_K hC H_K hH t_K
    let Q := (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p)) /
      (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p))
    (agouzalInvConst 2 (ENNReal.ofReal p) * (agouzalConst 2 2)⁻¹) ^ 2 * Q ≤
        (eLpNorm (interpError K u) (ENNReal.ofReal p) μ).toReal ^ 2 ∧
      (eLpNorm (interpError K u) (ENNReal.ofReal p) μ).toReal ^ 2 ≤
        (agouzalConst 2 (ENNReal.ofReal p)) ^ 2 * Q := by
  intro μ Khat Q
  have h := error_estimate_Lp K (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp) hu
  dsimp at h
  have hrep := lp_quadFactor_eq_repaired_L564 K hC hH t_K hEq p
  rw [ENNReal.toReal_ofReal hp.le, hHu, hrep.1, hrep.2] at h
  exact h

/-- Disproof of the literal `1 / 15` formula in Section 3.2: on `equilateralTriangle`
with `C_K = 1`, `H_K = 1`, `L = 2`, `p = 2`, and `u(x) = (1/2) ‖x‖²`, the true $L^2$ error squared
equals `4 √3 / 15` (`1 / 60`), not `16 √3 / 15` (`1 / 15`). -/
theorem lp_equilateral_L564_literal_false :
    let K := equilateralTriangle
    let u := quadraticFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let H_K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C_K : ℝ := 1
    let L : ℝ := 2
    u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 ∧
      TauCeti.PDE.hessianMatrix u 0 = H_K ∧
      IsEquilateralTriangle (mappedTriangle K C_K one_pos H_K Matrix.PosDef.one 0) L ∧
      (eLpNorm (interpError K u) 2 (volume.restrict K.closedSimplex)).toReal ^ 2 ≠
        (L ^ 4 * FiniteElement.triArea K ^ (2 / (2 : ℝ))) / (15 * C_K ^ 2) := by
  intro K u H_K C_K L
  have hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 :=
    mem_polyFunSubmodule_two_iff_quadraticFun.mpr ⟨1, 0, 0, Matrix.isSymm_one, rfl⟩
  have hHu : TauCeti.PDE.hessianMatrix u 0 = H_K :=
    hessianMatrix_quadraticFun_of_isSymm Matrix.isSymm_one 0 0 0
  have hEq : IsEquilateralTriangle (mappedTriangle K C_K one_pos H_K Matrix.PosDef.one 0) L := by
    rw [isEquilateralTriangle_iff]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    have hM : C_K • H_K = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [C_K, H_K]
    have hnorm : ‖triEdge (mappedTriangle K C_K one_pos H_K Matrix.PosDef.one 0) i‖ ^ 2 =
        (triEdge K i).ofLp ⬝ᵥ ((C_K • H_K) *ᵥ (triEdge K i).ofLp) := by
      have hd := dot_H_eq_inv_inner_hat K one_pos Matrix.PosDef.one 0 i i
      simp only [inv_one, one_mul, real_inner_self_eq_norm_sq] at hd
      dsimp only [C_K, H_K]
      rw [one_smul, hd]
    rw [hM, Matrix.one_mulVec] at hnorm
    have hdiag : D_entry equilateralTriangle 1 1 i i = 4 := D_entry_equilateralTriangle_diag i
    rw [D_entry_apply] at hdiag
    have hdot : (triEdge K i).ofLp ⬝ᵥ (triEdge K i).ofLp = 4 := by
      simpa [dotProduct, Fin.sum_univ_two, K] using hdiag
    rw [hdot] at hnorm
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)
  refine ⟨hu, hHu, hEq, ?_⟩
  rw [nadler_L2_error_sq K hu, hHu]
  have hrep := (lp_quadFactor_eq_repaired_L564 K one_pos Matrix.PosDef.one 0 hEq 2).1
  dsimp only at hrep
  have hA : FiniteElement.triArea K ^ (2 / (2 : ℝ)) = FiniteElement.triArea K := by
    norm_num
  rw [hA] at hrep ⊢
  dsimp only [H_K, C_K, L] at hrep ⊢
  rw [hrep, triArea_equilateralTriangle]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro heq
  linarith

/-- Equidistribution derivation of `M_{0,p}^n`: solving
`((L⁴ |K̂|^{2/p}) / (60 C_K^{2 + 2/p} det(H_K)^{1/p}))^{p/2} = ε^p / N`
for `C_K > 0` yields `C_K • H_K = c • monitorFunction 0 (ENNReal.ofReal p) H_K`. -/
theorem lp_equidistribution_C_K
    {Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {L C_K p ε N : ℝ}
    (hL : 0 < L) (hC : 0 < C_K) (hp : 0 < p) (hε : 0 < ε) (hN : 0 < N)
    {H_K : Matrix (Fin 2) (Fin 2) ℝ} (hH : H_K.PosDef)
    (hEqui : ((L ^ 4 * FiniteElement.triArea Khat ^ (2 / p)) /
      (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p))) ^ (p / 2) = ε ^ p / N) :
    let c := (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p) / 60) ^ (p / (2 * (p + 1))) *
      (N / ε ^ p) ^ (1 / (p + 1))
    0 < c ∧
      C_K = c * H_K.det ^ (-1 / (2 * (p + 1))) ∧
      C_K • H_K = c • monitorFunction 0 (ENNReal.ofReal p) H_K := by
  intro c
  have hKhat_pos : 0 < FiniteElement.triArea Khat := FiniteElement.triArea_pos Khat
  have hdet_pos : 0 < H_K.det := hH.det_pos
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hA_pos : 0 < L ^ 4 * FiniteElement.triArea Khat ^ (2 / p) / 60 := by positivity
  have hp1 : p + 1 ≠ 0 := by positivity
  have hraise := congrArg (· ^ (1 / (p + 1))) hEqui
  have hbase_nn : 0 ≤ (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p)) /
      (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p)) := by positivity
  have heq1 : (((L ^ 4 * FiniteElement.triArea Khat ^ (2 / p)) /
      (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p))) ^ (p / 2)) ^ (1 / (p + 1)) =
      (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p) / 60) ^ (p / (2 * (p + 1))) *
        H_K.det ^ (-1 / (2 * (p + 1))) / C_K := by
    rw [← Real.rpow_mul hbase_nn,
      show p / 2 * (1 / (p + 1)) = p / (2 * (p + 1)) by field_simp [hp1]]
    have hsplit : (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p)) /
        (60 * C_K ^ (2 + 2 / p) * H_K.det ^ (1 / p)) =
        (L ^ 4 * FiniteElement.triArea Khat ^ (2 / p) / 60) *
          H_K.det ^ (-1 / p) * C_K ^ (-(2 + 2 / p)) := by
      rw [show (-1 / p : ℝ) = -(1 / p) from neg_div _ _,
        Real.rpow_neg hdet_pos.le, Real.rpow_neg hC.le]; ring
    rw [hsplit,
      Real.mul_rpow (mul_nonneg hA_pos.le (Real.rpow_nonneg hdet_pos.le _))
        (Real.rpow_nonneg hC.le _),
      Real.mul_rpow hA_pos.le (Real.rpow_nonneg hdet_pos.le _),
      ← Real.rpow_mul hdet_pos.le, ← Real.rpow_mul hC.le,
      show -1 / p * (p / (2 * (p + 1))) = -1 / (2 * (p + 1)) by field_simp [hp.ne', hp1],
      show -(2 + 2 / p) * (p / (2 * (p + 1))) = -1 by field_simp [hp.ne', hp1],
      Real.rpow_neg_one]
    ring
  have hrhs : (ε ^ p / N) ^ (1 / (p + 1)) = (N / ε ^ p) ^ (-(1 / (p + 1))) := by
    rw [Real.rpow_neg (div_nonneg hN.le (Real.rpow_nonneg hε.le p)),
      ← Real.inv_rpow (div_nonneg hN.le (Real.rpow_nonneg hε.le p)), inv_div]
  rw [heq1, hrhs] at hraise
  have hC_eq : C_K = c * H_K.det ^ (-1 / (2 * (p + 1))) := by
    have hrpow_pos : 0 < (N / ε ^ p) ^ (1 / (p + 1)) := by positivity
    rw [Real.rpow_neg (div_nonneg hN.le (Real.rpow_nonneg hε.le p)), div_eq_iff hC.ne'] at hraise
    have hmul := congrArg (· * (N / ε ^ p) ^ (1 / (p + 1))) hraise
    have hC_rhs : ((N / ε ^ p) ^ (1 / (p + 1)))⁻¹ * C_K *
        (N / ε ^ p) ^ (1 / (p + 1)) = C_K := by
      rw [mul_right_comm, inv_mul_cancel₀ hrpow_pos.ne', one_mul]
    rw [hC_rhs] at hmul
    rw [← hmul]
    dsimp [c]; ring
  refine ⟨hc_pos, hC_eq, ?_⟩
  rw [hC_eq, monitorFunction_zero_eq ENNReal.ofReal_ne_top H_K,
    ENNReal.toReal_ofReal hp.le, smul_smul]

/-- Mesh-partition normalization: if `Ω` is partitioned into `N` measurable elements `K_k` and
`θ > 0` satisfies the unitary area condition `θ * ∫_{K_k} ρ(x) dx = 1` on every element, then
`θ * σ = N` where `σ = metricTotalMass M Ω`, so `θ • M x = metricTensor N σ (M x)`. -/
theorem metricTensor_partition_normalization {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {K : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hK_meas : ∀ k, MeasurableSet (K k))
    (hK_disj : Pairwise (fun i j ↦ Disjoint (K i) (K j)))
    (hΩ_eq : Ω = ⋃ k : Fin N, K k)
    {M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hInt : IntegrableOn (metricDensity M) Ω)
    {θ : ℝ} (hunit : ∀ k : Fin N, θ * ∫ x in K k, metricDensity M x = 1) :
    θ * metricTotalMass M Ω = N ∧ θ = (N : ℝ) / metricTotalMass M Ω ∧
      ∀ x, θ • M x = metricTensor N (metricTotalMass M Ω) (M x) := by
  have hsum_int : metricTotalMass M Ω = ∑ k : Fin N, ∫ x in K k, metricDensity M x := by
    rw [metricTotalMass_apply, hΩ_eq,
      integral_iUnion hK_meas hK_disj (by rwa [← hΩ_eq])]
    exact tsum_fintype _
  have hsum : θ * metricTotalMass M Ω = N := by
    rw [hsum_int, Finset.mul_sum]
    simp_rw [hunit]
    simp
  have hσ_ne : metricTotalMass M Ω ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hsum
    exact absurd hsum (Nat.cast_pos.mpr hN).ne
  have hθ : θ = (N : ℝ) / metricTotalMass M Ω := eq_div_of_mul_eq hσ_ne hsum
  refine ⟨hsum, hθ, fun x ↦ ?_⟩
  rw [metricTensor_apply, hθ]

end LpMonitorDerivation

/-! ### 3. Dimension-General Huang–Russell Monitor and Section 3 Joint Non-Vacuity -/

section HuangRussellDimAndWitness

/-- Dimension-general Huang–Russell monitor function:
`det(H)^{-1/(d + p(2 - m))} ‖H‖^{mp / (d + p(2 - m))} H`, for dimension `d : ℕ`,
`m : Fin 2`, `p : ℝ≥0∞`, and matrix `H : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def huangRussellMonitorDim {d : ℕ} (m : Fin 2) (p : ℝ≥0∞)
    (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let den := (d : ℝ) + p.toReal * (2 - ((m : ℕ) : ℝ))
  let eDet := if p = ⊤ then 0 else if den = 0 then 0 else -1 / den
  let eNorm := if p = ⊤ then ((m : ℕ) : ℝ)
    else if den = 0 then 0 else ((m : ℕ) : ℝ) * p.toReal / den
  (H.det ^ eDet * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H‖ ^ eNorm) • H

/-- Unapplied definitional unfolding of `huangRussellMonitorDim`. -/
theorem huangRussellMonitorDim_def {d : ℕ} (m : Fin 2) (p : ℝ≥0∞)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    huangRussellMonitorDim m p H =
      let den := (d : ℝ) + p.toReal * (2 - ((m : ℕ) : ℝ))
      let eDet := if p = ⊤ then 0 else if den = 0 then 0 else -1 / den
      let eNorm := if p = ⊤ then ((m : ℕ) : ℝ)
        else if den = 0 then 0 else ((m : ℕ) : ℝ) * p.toReal / den
      (H.det ^ eDet * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H‖ ^ eNorm) • H := by
  rw [huangRussellMonitorDim]

/-- Specialization of `huangRussellMonitorDim` to `d = 2` matches `huangRussellMonitor`. -/
theorem huangRussellMonitorDim_two (m : Fin 2) (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    huangRussellMonitorDim m p H = huangRussellMonitor m p H := by
  rw [huangRussellMonitorDim_def, huangRussellMonitor_apply, symmSpectralNorm_apply]
  by_cases hp : p = ⊤
  · simp [hp]
  · have hm : ((m : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
    have hden : (2 : ℝ) + p.toReal * (2 - ((m : ℕ) : ℝ)) ≠ 0 := by
      have : 0 ≤ p.toReal * (2 - ((m : ℕ) : ℝ)) := mul_nonneg ENNReal.toReal_nonneg (by linarith)
      linarith
    simp [hp, hden]

/-- Concrete non-isotropic Section 3 witness: for `H_K = diag(4, 1)` (distinct eigenvalues
`4 ≠ 1`) and `C_K = 1`, pulling back `equilateralTriangle` yields a non-degenerate triangle `K`
whose mapped image is equilateral of side `2`, jointly satisfying `H_K.PosDef`,
`IsEquilateralTriangle`, and the repaired Section 3.1/3.2 formulas. -/
theorem section3_joint_nonvacuity :
    ∃ (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef),
      H_K 0 0 ≠ H_K 1 1 ∧
      IsEquilateralTriangle (mappedTriangle K 1 one_pos H_K hH 0) 2 ∧
      (monitorFunction 0 2 H_K).PosDef ∧
      (monitorFunction 1 2 H_K).PosDef ∧
      FiniteElement.triArea (mappedTriangle K 1 one_pos H_K hH 0) =
        1 * Real.sqrt H_K.det * FiniteElement.triArea K := by
  let H_K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hH : H_K.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let φ := (metricAffineMap 1 one_pos H_K hH 0).symm
  let K := equilateralTriangle.map φ.toAffineMap φ.injective
  have hKhat : mappedTriangle K 1 one_pos H_K hH 0 = equilateralTriangle := by
    apply Affine.Simplex.ext
    intro i
    simp [K, φ, Affine.Simplex.map]
  have hEq : IsEquilateralTriangle (mappedTriangle K 1 one_pos H_K hH 0) 2 := by
    rw [hKhat, isEquilateralTriangle_iff]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    have hdiag : D_entry equilateralTriangle 1 1 i i = 4 := D_entry_equilateralTriangle_diag i
    rw [D_entry_apply] at hdiag
    have hsq : ‖triEdge equilateralTriangle i‖ ^ 2 = 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  refine ⟨K, H_K, hH, ?_, hEq, posDef_monitorFunction 0 2 hH,
    posDef_monitorFunction 1 2 hH, triArea_mappedTriangle K 1 one_pos H_K hH 0⟩
  simp [H_K]

end HuangRussellDimAndWitness

end Papers.arxiv_1201_1632

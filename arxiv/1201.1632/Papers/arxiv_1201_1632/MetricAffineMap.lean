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
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1201_1632.QuadraticInterpolation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_1201_1632.ClassicalErrorBounds

/-!
# Metric Affine Transformation and Equilateral Shape Requirement (Section 3.1)

This module formalizes the spectral decomposition of positive-definite Hessian matrices, the
metric-induced affine map `ℱ_K(x) = F_K x + t_K` (Figure 1), and the equilateral shape
requirement (Equation `(3.2)`) from Section 3.1 of Yin–Xie (`arXiv:1201.1632v1`):

1. **Spectral decomposition & metric map**: `specR`, `eigDiag`, `sqrtDiag`, `invSqrtDiag`,
   `metricFactor`, `metricInvFactor`, `metricLinearEquiv`, `metricAffineMap`, `mappedTriangle`,
   `triEdge_mappedTriangle`, `triArea_mappedTriangle`, and `triArea_eq_mappedTriangle_div`.
2. **Equilateral shape requirement**: `IsEquilateralTriangle`,
   `inner_triEdge_eq_of_isEquilateralTriangle`, `shape_literal_false`,
   `triArea_of_isEquilateralTriangle`, and `sum_sq_inner_of_isEquilateralTriangle`.

## Source correspondence

* `Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex`
  (`arXiv:1201.1632v1`):
  - Figure 1 (L440–473, L495): `metricAffineMap`, `mappedTriangle`,
    `triArea_mappedTriangle`, `triArea_eq_mappedTriangle_div`.
  - Equation `(3.2)` (L475–478): `IsEquilateralTriangle`,
    `inner_triEdge_eq_of_isEquilateralTriangle`, `shape_literal_false`.

## Formalization notes

* Equation `(3.2)` (L477) writes `\hat{\ell}_{i+1} \cdot \hat{\ell}_{i+2} / L^2 = 1 / 2` for
  cyclic edge vectors satisfying `\sum \hat{\ell}_i = 0`, which instead satisfy `-1 / 2`
  (disproved in `shape_literal_false`; repaired in `inner_triEdge_eq_of_isEquilateralTriangle`).

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1201_1632

open Finset MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Spectral Decomposition and Metric Affine Map (Figure 1, Section 3.1) -/

section MetricAffineMap

/-- Orthogonal matrix `R` having as rows the orthonormal eigenvectors of a positive-definite
`2 × 2` symmetric matrix `H_K`, so that `H_K = Rᵀ * diag(λ) * R`. -/
noncomputable def specR (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ

/-- Unapplied definitional unfolding of `specR`. -/
theorem specR_def (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    specR H_K hH = (hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  rw [specR]

/-- Orthogonality `specR H_K hH * (specR H_K hH)ᵀ = 1`. -/
theorem specR_mul_transpose (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    specR H_K hH * (specR H_K hH)ᵀ = 1 := by
  rw [specR_def, Matrix.transpose_transpose]
  have hstar :
      ((hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) =
        star (hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar]
  exact Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary

/-- Orthogonality `(specR H_K hH)ᵀ * specR H_K hH = 1`. -/
theorem transpose_mul_specR (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    (specR H_K hH)ᵀ * specR H_K hH = 1 := by
  rw [specR_def, Matrix.transpose_transpose]
  have hstar :
      ((hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) =
        star (hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar]
  exact Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary

/-- `|(specR H_K hH).det| = 1`. -/
theorem abs_det_specR (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    |(specR H_K hH).det| = 1 := by
  have hsq : (specR H_K hH).det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det (transpose_mul_specR H_K hH)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    linarith [sq ((specR H_K hH).det)]
  exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq)).resolve_right
    (by linarith [abs_nonneg (specR H_K hH).det])

/-- Diagonal eigenvalue matrix `Λ = diag(λ₀, λ₁)` of `H_K`. -/
noncomputable def eigDiag (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal hH.isHermitian.eigenvalues

/-- Unapplied definitional unfolding of `eigDiag`. -/
theorem eigDiag_def (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    eigDiag H_K hH = Matrix.diagonal hH.isHermitian.eigenvalues := by
  rw [eigDiag]

/-- Square-root eigenvalue matrix `Λ^{1/2} = diag(√λ₀, √λ₁)` of positive-definite `H_K`. -/
noncomputable def sqrtDiag (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (hH.isHermitian.eigenvalues i)

/-- Unapplied definitional unfolding of `sqrtDiag`. -/
theorem sqrtDiag_def (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    sqrtDiag H_K hH = Matrix.diagonal fun i ↦ Real.sqrt (hH.isHermitian.eigenvalues i) := by
  rw [sqrtDiag]

/-- Inverse square-root eigenvalue matrix `Λ^{-1/2} = diag(λ₀^{-1/2}, λ₁^{-1/2})`. -/
noncomputable def invSqrtDiag (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹

/-- Unapplied definitional unfolding of `invSqrtDiag`. -/
theorem invSqrtDiag_def (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    invSqrtDiag H_K hH =
      Matrix.diagonal fun i ↦ (Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹ := by
  rw [invSqrtDiag]

/-- Spectral factorization `Rᵀ Λ R = H_K` for positive-definite `H_K`. -/
theorem specR_transpose_mul_eigDiag_mul_specR (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    (specR H_K hH)ᵀ * eigDiag H_K hH * specR H_K hH = H_K := by
  rw [specR_def, Matrix.transpose_transpose, eigDiag_def]
  have hstar :
      ((hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) =
        star (hH.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar]
  simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
    hH.isHermitian.spectral_theorem.symm

/-- `sqrtDiag H_K hH` is symmetric and squares to `eigDiag H_K hH`. -/
theorem sqrtDiag_mul_self (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    sqrtDiag H_K hH * sqrtDiag H_K hH = eigDiag H_K hH := by
  rw [sqrtDiag_def, eigDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (hH.eigenvalues_pos i).le

/-- `sqrtDiag H_K hH * invSqrtDiag H_K hH = 1`. -/
theorem sqrtDiag_mul_invSqrtDiag (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    sqrtDiag H_K hH * invSqrtDiag H_K hH = 1 := by
  rw [sqrtDiag_def, invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  rw [show (fun i ↦ Real.sqrt (hH.isHermitian.eigenvalues i) *
      (Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹) = fun _ ↦ (1 : ℝ) from
    funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hH.eigenvalues_pos i)).ne']
  exact Matrix.diagonal_one

/-- `invSqrtDiag H_K hH * sqrtDiag H_K hH = 1`. -/
theorem invSqrtDiag_mul_sqrtDiag (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    invSqrtDiag H_K hH * sqrtDiag H_K hH = 1 := by
  rw [sqrtDiag_def, invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  rw [show (fun i ↦ (Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹ *
      Real.sqrt (hH.isHermitian.eigenvalues i)) = fun _ ↦ (1 : ℝ) from
    funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hH.eigenvalues_pos i)).ne']
  exact Matrix.diagonal_one

/-- `H_K.det` equals the product of the two positive eigenvalues of `H_K`. -/
theorem det_eq_prod_eigenvalues (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    H_K.det = hH.isHermitian.eigenvalues 0 * hH.isHermitian.eigenvalues 1 := by
  have hspec := specR_transpose_mul_eigDiag_mul_specR H_K hH
  have hdet := congrArg Matrix.det hspec
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, ← sq,
    show (specR H_K hH).det ^ 2 = 1 by rw [← sq_abs, abs_det_specR, one_pow],
    one_mul, eigDiag_def, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  exact hdet.symm

/-- Metric factor `F_K = C_K^{1/2} Λ^{1/2} R`. -/
noncomputable def metricFactor (C_K : ℝ) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt C_K • (sqrtDiag H_K hH * specR H_K hH)

/-- Unapplied definitional unfolding of `metricFactor`. -/
theorem metricFactor_def (C_K : ℝ) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    metricFactor C_K H_K hH = Real.sqrt C_K • (sqrtDiag H_K hH * specR H_K hH) := by
  rw [metricFactor]

/-- Inverse metric factor `F_K⁻¹ = C_K^{-1/2} Rᵀ Λ^{-1/2}`. -/
noncomputable def metricInvFactor (C_K : ℝ) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt C_K)⁻¹ • ((specR H_K hH)ᵀ * invSqrtDiag H_K hH)

/-- Unapplied definitional unfolding of `metricInvFactor`. -/
theorem metricInvFactor_def (C_K : ℝ) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    metricInvFactor C_K H_K hH =
      (Real.sqrt C_K)⁻¹ • ((specR H_K hH)ᵀ * invSqrtDiag H_K hH) := by
  rw [metricInvFactor]

/-- Factorization `F_Kᵀ * F_K = C_K • H_K`. -/
theorem metricFactor_transpose_mul_self {C_K : ℝ} (hC : 0 ≤ C_K)
    (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    (metricFactor C_K H_K hH)ᵀ * metricFactor C_K H_K hH = C_K • H_K := by
  rw [metricFactor_def, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hC, sqrtDiag_def H_K hH,
    Matrix.diagonal_transpose, ← sqrtDiag_def H_K hH, Matrix.mul_assoc,
    ← Matrix.mul_assoc (sqrtDiag H_K hH), sqrtDiag_mul_self H_K hH, ← Matrix.mul_assoc,
    specR_transpose_mul_eigDiag_mul_specR]

/-- Left inverse identity `metricInvFactor * metricFactor = 1` for `C_K > 0`. -/
theorem metricInvFactor_mul_metricFactor {C_K : ℝ} (hC : 0 < C_K)
    (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    metricInvFactor C_K H_K hH * metricFactor C_K H_K hH = 1 := by
  rw [metricInvFactor_def, metricFactor_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hC).ne', one_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (invSqrtDiag H_K hH), invSqrtDiag_mul_sqrtDiag,
    Matrix.one_mul, transpose_mul_specR]

/-- Right inverse identity `metricFactor * metricInvFactor = 1` for `C_K > 0`. -/
theorem metricFactor_mul_metricInvFactor {C_K : ℝ} (hC : 0 < C_K)
    (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    metricFactor C_K H_K hH * metricInvFactor C_K H_K hH = 1 := by
  rw [metricFactor_def, metricInvFactor_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hC).ne', one_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (specR H_K hH), specR_mul_transpose,
    Matrix.one_mul, sqrtDiag_mul_invSqrtDiag]

/-- Determinant modulus identity `|(metricFactor C_K H_K hH).det| = C_K * √(H_K.det)`
for `0 ≤ C_K`. -/
theorem abs_det_metricFactor {C_K : ℝ} (hC : 0 ≤ C_K)
    (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    |(metricFactor C_K H_K hH).det| = C_K * Real.sqrt H_K.det := by
  rw [metricFactor_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, sqrtDiag_def H_K hH,
    Matrix.det_diagonal, Fin.prod_univ_two, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg C_K) 2),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    abs_det_specR, mul_one, Real.sq_sqrt hC,
    ← Real.sqrt_mul (hH.eigenvalues_pos 0).le, ← det_eq_prod_eigenvalues H_K hH]

/-- Metric linear equivalence `v ↦ F_K v` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def metricLinearEquiv (C_K : ℝ) (hC : 0 < C_K)
    (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { Matrix.toEuclideanLin (metricFactor C_K H_K hH) with
    invFun := Matrix.toEuclideanLin (metricInvFactor C_K H_K hH)
    left_inv := fun v ↦ by
      change (Matrix.toEuclideanLin (metricInvFactor C_K H_K hH))
          ((Matrix.toEuclideanLin (metricFactor C_K H_K hH)) v) = v
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        metricInvFactor_mul_metricFactor hC H_K hH]
    right_inv := fun v ↦ by
      change (Matrix.toEuclideanLin (metricFactor C_K H_K hH))
          ((Matrix.toEuclideanLin (metricInvFactor C_K H_K hH)) v) = v
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        metricFactor_mul_metricInvFactor hC H_K hH]
    continuous_toFun :=
      (Matrix.toEuclideanLin (metricFactor C_K H_K hH)).continuous_of_finiteDimensional
    continuous_invFun :=
      (Matrix.toEuclideanLin (metricInvFactor C_K H_K hH)).continuous_of_finiteDimensional }

/-- Pointwise evaluation formula for `metricLinearEquiv`. -/
@[simp]
theorem metricLinearEquiv_apply (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H_K.PosDef) (v : EuclideanSpace ℝ (Fin 2)) :
    metricLinearEquiv C_K hC H_K hH v = WithLp.toLp 2 (metricFactor C_K H_K hH *ᵥ v.ofLp) := by
  change Matrix.toEuclideanLin (metricFactor C_K H_K hH) v = _
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Pointwise evaluation formula for `(metricLinearEquiv C_K hC H_K hH).symm`. -/
@[simp]
theorem metricLinearEquiv_symm_apply (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H_K.PosDef) (v : EuclideanSpace ℝ (Fin 2)) :
    (metricLinearEquiv C_K hC H_K hH).symm v =
      WithLp.toLp 2 (metricInvFactor C_K H_K hH *ᵥ v.ofLp) := by
  change Matrix.toEuclideanLin (metricInvFactor C_K H_K hH) v = _
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Invertible metric affine map `ℱ_K(x) = F_K x + t_K`. -/
noncomputable def metricAffineMap (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H_K.PosDef) (t_K : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (metricLinearEquiv C_K hC H_K hH).toLinearEquiv.toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ t_K)

/-- Pointwise evaluation formula for `metricAffineMap`. -/
@[simp]
theorem metricAffineMap_apply (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H_K.PosDef) (t_K x : EuclideanSpace ℝ (Fin 2)) :
    metricAffineMap C_K hC H_K hH t_K x = metricLinearEquiv C_K hC H_K hH x + t_K := by
  simp [metricAffineMap, vadd_eq_add, add_comm]

/-- Mapped reference triangle `K̂ = ℱ_K(K)`. -/
noncomputable def mappedTriangle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2)) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  K.map (metricAffineMap C_K hC H_K hH t_K).toAffineMap
    (metricAffineMap C_K hC H_K hH t_K).injective

/-- Pointwise vertex formula for `mappedTriangle`. -/
@[simp]
theorem mappedTriangle_points (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    (mappedTriangle K C_K hC H_K hH t_K).points i =
      metricAffineMap C_K hC H_K hH t_K (K.points i) := by
  rw [mappedTriangle]; rfl

/-- Cyclic edges transform linearly under `ℱ_K`: `ℓ̂_i = F_K ℓ_i`. -/
theorem triEdge_mappedTriangle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triEdge (mappedTriangle K C_K hC H_K hH t_K) i =
      metricLinearEquiv C_K hC H_K hH (triEdge K i) := by
  fin_cases i
  · change triEdge _ 0 = metricLinearEquiv C_K hC H_K hH (triEdge K 0)
    simp only [triEdge_zero, mappedTriangle, Affine.Simplex.map, Function.comp_apply,
      AffineEquiv.coe_toAffineMap, metricAffineMap_apply, add_sub_add_right_eq_sub, ← map_sub]
  · change triEdge _ 1 = metricLinearEquiv C_K hC H_K hH (triEdge K 1)
    simp only [triEdge_one, mappedTriangle, Affine.Simplex.map, Function.comp_apply,
      AffineEquiv.coe_toAffineMap, metricAffineMap_apply, add_sub_add_right_eq_sub, ← map_sub]
  · change triEdge _ 2 = metricLinearEquiv C_K hC H_K hH (triEdge K 2)
    simp only [triEdge_two, mappedTriangle, Affine.Simplex.map, Function.comp_apply,
      AffineEquiv.coe_toAffineMap, metricAffineMap_apply, add_sub_add_right_eq_sub, ← map_sub]

/-- Inverse cyclic edge relation `ℓ_i = F_K⁻¹ ℓ̂_i`. -/
theorem triEdge_eq_metricInvFactor_mappedTriangle
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triEdge K i =
      (metricLinearEquiv C_K hC H_K hH).symm
        (triEdge (mappedTriangle K C_K hC H_K hH t_K) i) := by
  rw [triEdge_mappedTriangle, ContinuousLinearEquiv.symm_apply_apply]

/-- Area transformation `|K̂| = C_K √(det H_K) |K|`. -/
theorem triArea_mappedTriangle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2)) :
    FiniteElement.triArea (mappedTriangle K C_K hC H_K hH t_K) =
      C_K * Real.sqrt H_K.det * FiniteElement.triArea K := by
  set F := metricFactor C_K H_K hH
  set Khat := mappedTriangle K C_K hC H_K hH t_K
  have h1 : triEdge Khat 1 = WithLp.toLp 2 (F *ᵥ (triEdge K 1).ofLp) := by
    rw [triEdge_mappedTriangle, metricLinearEquiv_apply]
  have h2 : triEdge Khat 2 = WithLp.toLp 2 (F *ᵥ (triEdge K 2).ofLp) := by
    rw [triEdge_mappedTriangle, metricLinearEquiv_apply]
  have hs_K : 2 * FiniteElement.triSignedArea K =
      triEdge K 2 0 * (-triEdge K 1 1) - triEdge K 2 1 * (-triEdge K 1 0) := by
    rw [FiniteElement.triSignedArea_eq_coords, triEdge_one, triEdge_two]
    simp only [PiLp.sub_apply]; ring
  have hs_hat : 2 * FiniteElement.triSignedArea Khat =
      triEdge Khat 2 0 * (-triEdge Khat 1 1) - triEdge Khat 2 1 * (-triEdge Khat 1 0) := by
    rw [FiniteElement.triSignedArea_eq_coords, triEdge_one, triEdge_two]
    simp only [PiLp.sub_apply]; ring
  have hdet_mul : 2 * FiniteElement.triSignedArea Khat =
      F.det * (2 * FiniteElement.triSignedArea K) := by
    rw [hs_hat, hs_K, h1, h2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  have h2K : 2 * FiniteElement.triArea K = |2 * FiniteElement.triSignedArea K| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      FiniteElement.triArea_eq_abs_triSignedArea]
  have h2hat : 2 * FiniteElement.triArea Khat = |2 * FiniteElement.triSignedArea Khat| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      FiniteElement.triArea_eq_abs_triSignedArea]
  have h2 : 2 * FiniteElement.triArea Khat =
      2 * (C_K * Real.sqrt H_K.det * FiniteElement.triArea K) := by
    rw [h2hat, hdet_mul, abs_mul, abs_det_metricFactor hC.le H_K hH, ← h2K]
    ring
  linarith

/-- Inverse area identity `|K| = |K̂| / (C_K √(det H_K))`. -/
theorem triArea_eq_mappedTriangle_div (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (C_K : ℝ) (hC : 0 < C_K) (H_K : Matrix (Fin 2) (Fin 2) ℝ) (hH : H_K.PosDef)
    (t_K : EuclideanSpace ℝ (Fin 2)) :
    FiniteElement.triArea K =
      FiniteElement.triArea (mappedTriangle K C_K hC H_K hH t_K) /
        (C_K * Real.sqrt H_K.det) := by
  have hden : C_K * Real.sqrt H_K.det ≠ 0 :=
    (mul_pos hC (Real.sqrt_pos.mpr hH.det_pos)).ne'
  rw [triArea_mappedTriangle, mul_div_cancel_left₀ _ hden]

end MetricAffineMap

/-! ### 2. Equilateral Shape Requirement -/

section EquilateralShape

/-- Equilateral triangle predicate: all three cyclic edges have common positive length `L`. -/
def IsEquilateralTriangle (Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (L : ℝ) : Prop :=
  0 < L ∧ ∀ i : Fin 3, ‖triEdge Khat i‖ = L

/-- Definitional unfolding of `IsEquilateralTriangle`. -/
theorem isEquilateralTriangle_def (Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (L : ℝ) :
    IsEquilateralTriangle Khat L = (0 < L ∧ ∀ i : Fin 3, ‖triEdge Khat i‖ = L) := by
  rw [IsEquilateralTriangle]

/-- Characterization of `IsEquilateralTriangle`. -/
@[simp]
theorem isEquilateralTriangle_iff {Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {L : ℝ} :
    IsEquilateralTriangle Khat L ↔ 0 < L ∧ ∀ i : Fin 3, ‖triEdge Khat i‖ = L := by
  rw [isEquilateralTriangle_def]

/-- Repaired equilateral shape identity: for cyclic edge vectors (`∑ i, triEdge Khat i = 0`) of
an equilateral triangle of side `L`, `⟪ℓ̂_{i+1}, ℓ̂_{i+2}⟫ = -(1 / 2) L²`, so the interior angle
cosine satisfies `⟪-ℓ̂_{i+1}, ℓ̂_{i+2}⟫ / L² = 1 / 2`. -/
theorem inner_triEdge_eq_of_isEquilateralTriangle
    {Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {L : ℝ}
    (hEq : IsEquilateralTriangle Khat L) (i : Fin 3) :
    ⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ = -(1 / 2 : ℝ) * L ^ 2 ∧
      ⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ / L ^ 2 = -(1 / 2 : ℝ) ∧
      ⟪-triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ / L ^ 2 = 1 / 2 := by
  have hsum : triEdge Khat 0 + triEdge Khat 1 + triEdge Khat 2 = 0 := by
    have h := sum_triEdge Khat
    rwa [Fin.sum_univ_three] at h
  have hneg : triEdge Khat i = -(triEdge Khat (i + 1) + triEdge Khat (i + 2)) := by
    fin_cases i
    · exact eq_neg_of_add_eq_zero_left
        (by change triEdge Khat 0 + (triEdge Khat 1 + triEdge Khat 2) = 0; rw [← hsum]; abel)
    · exact eq_neg_of_add_eq_zero_left
        (by change triEdge Khat 1 + (triEdge Khat 2 + triEdge Khat 0) = 0; rw [← hsum]; abel)
    · exact eq_neg_of_add_eq_zero_left
        (by change triEdge Khat 2 + (triEdge Khat 0 + triEdge Khat 1) = 0; rw [← hsum]; abel)
  have hnorm_sq : ∀ k : Fin 3, ‖triEdge Khat k‖ ^ 2 = L ^ 2 := fun k ↦ by rw [hEq.2 k]
  have hexp : L ^ 2 = L ^ 2 + 2 * ⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ + L ^ 2 := by
    calc L ^ 2 = ‖triEdge Khat i‖ ^ 2 := (hnorm_sq i).symm
      _ = ‖triEdge Khat (i + 1) + triEdge Khat (i + 2)‖ ^ 2 := by rw [hneg, norm_neg]
      _ = ‖triEdge Khat (i + 1)‖ ^ 2 +
            2 * ⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ + ‖triEdge Khat (i + 2)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm (triEdge Khat (i + 1)) (triEdge Khat (i + 2)),
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          ring
      _ = L ^ 2 + 2 * ⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ + L ^ 2 := by
          rw [hnorm_sq (i + 1), hnorm_sq (i + 2)]
  have h1 : ⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ = -(1 / 2 : ℝ) * L ^ 2 := by linarith
  have hL2 : L ^ 2 ≠ 0 := (pow_pos hEq.1 2).ne'
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, mul_div_cancel_right₀ _ hL2]
  · rw [inner_neg_left, h1, neg_mul, neg_neg, mul_div_cancel_right₀ _ hL2]

/-- Disproof of the literal cyclic inner-product sign `1 / 2`: no triangle `Khat` with `L > 0`
and `‖triEdge Khat i‖ = L` satisfies `⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫ / L² = 1 / 2`.
-/
theorem shape_literal_false :
    ¬ ∃ (Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (L : ℝ),
      0 < L ∧ (∀ i : Fin 3, ‖triEdge Khat i‖ = L) ∧
        (∀ i : Fin 3, ⟪triEdge Khat (i + 1), triEdge Khat (i + 2)⟫_ℝ / L ^ 2 = 1 / 2) := by
  rintro ⟨Khat, L, hL, hnorm, hlit⟩
  have h := (inner_triEdge_eq_of_isEquilateralTriangle ⟨hL, hnorm⟩ 0).2.1
  linarith [hlit 0]

/-- Area of an equilateral triangle of side length `L`: `triArea Khat = (√3 / 4) * L²`. -/
theorem triArea_of_isEquilateralTriangle
    {Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {L : ℝ}
    (hEq : IsEquilateralTriangle Khat L) :
    FiniteElement.triArea Khat = (Real.sqrt 3 / 4) * L ^ 2 := by
  have hlam : D_entry Khat 1 1 1 1 * D_entry Khat 1 1 2 2 - D_entry Khat 1 1 1 2 ^ 2 =
      4 * FiniteElement.triArea Khat ^ 2 := by
    simpa using D_entry_det_eq Khat 1 1
  have hd1 : D_entry Khat 1 1 1 1 = L ^ 2 := by
    rw [D_entry_apply]
    have hn : ‖triEdge Khat 1‖ ^ 2 = triEdge Khat 1 0 ^ 2 + triEdge Khat 1 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [← hEq.2 1, hn]; ring
  have hd2 : D_entry Khat 1 1 2 2 = L ^ 2 := by
    rw [D_entry_apply]
    have hn : ‖triEdge Khat 2‖ ^ 2 = triEdge Khat 2 0 ^ 2 + triEdge Khat 2 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [← hEq.2 2, hn]; ring
  have hd12 : D_entry Khat 1 1 1 2 = -(1 / 2 : ℝ) * L ^ 2 := by
    have hin : ⟪triEdge Khat (0 + 1), triEdge Khat (0 + 2)⟫_ℝ = -(1 / 2 : ℝ) * L ^ 2 :=
      (inner_triEdge_eq_of_isEquilateralTriangle hEq 0).1
    simp only [Fin.zero_add] at hin
    rw [D_entry_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hin
    simp only [RCLike.inner_apply, conj_trivial] at hin
    linarith
  have hsq : (4 * FiniteElement.triArea Khat) ^ 2 = (Real.sqrt 3 * L ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [hd1, hd2, hd12, hlam]
  have hpos1 : 0 ≤ 4 * FiniteElement.triArea Khat :=
    mul_nonneg (by norm_num) (FiniteElement.triArea_pos Khat).le
  have hpos2 : 0 ≤ Real.sqrt 3 * L ^ 2 := mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg L)
  have heq : 4 * FiniteElement.triArea Khat = Real.sqrt 3 * L ^ 2 :=
    (sq_eq_sq₀ hpos1 hpos2).mp hsq
  linarith

/-- Isotropic frame identity for equilateral cyclic edges:
`∑ i, ⟪triEdge Khat i, v⟫² = (3 / 2) L² ‖v‖²` for every `v : EuclideanSpace ℝ (Fin 2)`. -/
theorem sum_sq_inner_of_isEquilateralTriangle
    {Khat : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {L : ℝ}
    (hEq : IsEquilateralTriangle Khat L) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, ⟪triEdge Khat i, v⟫_ℝ ^ 2 = (3 / 2 : ℝ) * L ^ 2 * ‖v‖ ^ 2 := by
  have hL : 0 < L := hEq.1
  have hL0 : L ≠ 0 := hL.ne'
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let u₁ : EuclideanSpace ℝ (Fin 2) := triEdge Khat 1
  let u₂ : EuclideanSpace ℝ (Fin 2) := triEdge Khat 2
  have hu1_sq : ‖u₁‖ ^ 2 = L ^ 2 := by rw [hEq.2 1]
  have hu2_sq : ‖u₂‖ ^ 2 = L ^ 2 := by rw [hEq.2 2]
  have hu12 : ⟪u₁, u₂⟫_ℝ = -(1 / 2 : ℝ) * L ^ 2 := by
    simpa [u₁, u₂] using (inner_triEdge_eq_of_isEquilateralTriangle hEq 0).1
  let e₀ : EuclideanSpace ℝ (Fin 2) := L⁻¹ • u₁
  let e₁ : EuclideanSpace ℝ (Fin 2) := (2 / (Real.sqrt 3 * L)) • (u₂ + (1 / 2 : ℝ) • u₁)
  have he0_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), hEq.2 1, inv_mul_cancel₀ hL0]
  have he01_inner : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hu12, hu1_sq]
    ring
  have he1_norm_sq : ‖e₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, conj_trivial,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm u₁ u₂, hu1_sq, hu2_sq, hu12]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs3.ne', hL0]; rw [hs]; ring
  have he1_norm : ‖e₁‖ = 1 := by
    nlinarith [norm_nonneg e₁]
  have horth : Orthonormal ℝ ![e₀, e₁] := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [↓reduceIte]
    · exact (real_inner_self_eq_norm_sq e₀).trans (by rw [he0_norm, one_pow])
    · exact he01_inner
    · rw [real_inner_comm]; exact he01_inner
    · exact (real_inner_self_eq_norm_sq e₁).trans (by rw [he1_norm, one_pow])
  let onb : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk horth (by
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hsp : Submodule.span ℝ (Set.range ![e₀, e₁]) = ⊤ :=
        horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin])
      exact le_of_eq hsp.symm)
  have honb0 : onb 0 = e₀ := by simp [onb]
  have honb1 : onb 1 = e₁ := by simp [onb]
  have hv_sq : ‖v‖ ^ 2 = ⟪e₀, v⟫_ℝ ^ 2 + ⟪e₁, v⟫_ℝ ^ 2 := by
    have h := (onb.sum_sq_inner_right v).symm
    rwa [Fin.sum_univ_two, honb0, honb1] at h
  have hu1_in : ⟪u₁, v⟫_ℝ = L * ⟪e₀, v⟫_ℝ := by
    simp only [e₀, inner_smul_left, conj_trivial]
    field_simp [hL0]
  have hu2_in : ⟪u₂, v⟫_ℝ = -(1 / 2 : ℝ) * L * ⟪e₀, v⟫_ℝ + (Real.sqrt 3 * L / 2) * ⟪e₁, v⟫_ℝ := by
    have he1v : ⟪e₁, v⟫_ℝ = (2 / (Real.sqrt 3 * L)) * (⟪u₂, v⟫_ℝ + (1 / 2 : ℝ) * ⟪u₁, v⟫_ℝ) := by
      simp only [e₁, inner_smul_left, inner_add_left, conj_trivial]
    rw [he1v, hu1_in]
    field_simp [hs3.ne', hL0]
    ring
  have hu0_eq : triEdge Khat 0 = -(u₁ + u₂) := by
    have hsum := sum_triEdge Khat
    rw [Fin.sum_univ_three] at hsum
    exact eq_neg_of_add_eq_zero_left
      (by change triEdge Khat 0 + (u₁ + u₂) = 0; rw [← hsum]; abel)
  have hu0_in : ⟪triEdge Khat 0, v⟫_ℝ = -(⟪u₁, v⟫_ℝ + ⟪u₂, v⟫_ℝ) := by
    rw [hu0_eq, inner_neg_left, inner_add_left]
  rw [Fin.sum_univ_three]
  change ⟪triEdge Khat 0, v⟫_ℝ ^ 2 + ⟪u₁, v⟫_ℝ ^ 2 + ⟪u₂, v⟫_ℝ ^ 2 = _
  rw [hu0_in, hu1_in, hu2_in, hv_sq]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

end EquilateralShape

end Papers.arxiv_1201_1632

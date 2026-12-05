module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Branko Ćurgus, Aad Dijksma, "A proof of the
   main theorem on Bezoutians", arXiv:1208.2385, https://arxiv.org/abs/1208.2385. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_1208_2385.NotationAndMatrices

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Equality of Nullities and the Main Theorem on Bezoutians

This module formalizes Sections 3 and 4 of Branko Ćurgus and Aad Dijksma,
*A proof of the main theorem on Bezoutians* (`arXiv:1208.2385`):

* **Section 3**: The nullity `matrixNullity` (`dim ker A`), the block-matrix factorization
  Eq. (9) (`eqaad_block_factorization`), invertibility of `H_f`, `Z H_f`, and the outer
  block factors when `f_n ≠ 0`, and equality of nullities Eq. (10)
  `dim ker R = dim ker B` (`matrixNullity_resultant_eq_bezoutian`).
* **Section 4**: The multiplication operator `M : K^2[z]_{<n} → K[z]_{<2n}` (`multiplicationOp`),
  the kernel characterization Eq. (11) (`mem_ker_multiplicationOp_iff_general`,
  `mem_ker_multiplicationOp_iff`) and dimension formula (`finrank_ker_multiplicationOp_general`,
  `finrank_ker_multiplicationOp`), the matrix representation of `M` as `Rᵀ`
  (`toMatrix_multiplicationOp`), and the **Main Theorem** Eq. (1):
  `dim ker B = dim ker R = deg gcd(f, g)` (`main_theorem_bezoutian`, plus the algebraically closed
  and `ℂ` formulations counting common zeros with multiplicities,
  `main_theorem_bezoutian_complex`).
-/

public section

namespace Papers.arxiv_1208_2385

open Polynomial
open scoped Matrix

/-! ### Section 3: $R$ and $B$ have the same nullity -/

section NullityBasics

variable {K : Type*} [Field K]

/-- The nullity `dim ker A` of a matrix `A`, defined as the `K`-vector-space dimension
`Module.finrank K (LinearMap.ker A.mulVecLin)`. -/
noncomputable def matrixNullity {m n : Type*} [Fintype n]
    (A : Matrix m n K) : ℕ :=
  Module.finrank K (LinearMap.ker A.mulVecLin)

/-- Definitional unfolding of `matrixNullity`. -/
theorem matrixNullity_def {m n : Type*} [Fintype n] (A : Matrix m n K) :
    matrixNullity A = Module.finrank K (LinearMap.ker A.mulVecLin) := by rfl

/-- Left multiplication by an invertible square matrix preserves the kernel and hence nullity. -/
theorem matrixNullity_mul_left_of_isUnit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {P : Matrix m m K} (hP : IsUnit P) (A : Matrix m n K) :
    matrixNullity (P * A) = matrixNullity A := by
  obtain ⟨u, rfl⟩ := hP
  have hker : LinearMap.ker ((u : Matrix m m K) * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      have h1 := congrArg ((↑u⁻¹ : Matrix m m K) *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    · intro h
      rw [h, Matrix.mulVec_zero]
  rw [matrixNullity, matrixNullity, hker]

/-- Right multiplication by an invertible square matrix preserves nullity. -/
theorem matrixNullity_mul_right_of_isUnit {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n K) {Q : Matrix n n K} (hQ : IsUnit Q) :
    matrixNullity (A * Q) = matrixNullity A := by
  obtain ⟨u, rfl⟩ := hQ
  let e : LinearMap.ker (A * (u : Matrix n n K)).mulVecLin ≃ₗ[K] LinearMap.ker A.mulVecLin :=
    { toFun := fun v ↦ ⟨(u : Matrix n n K) *ᵥ v.1, by
        have hv := v.2
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hv ⊢
        exact hv⟩
      map_add' := fun x y ↦ by ext; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext; simp [Matrix.mulVec_smul]
      invFun := fun w ↦ ⟨(↑u⁻¹ : Matrix n n K) *ᵥ w.1, by
        have hw : A *ᵥ w.1 = 0 := w.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Units.mul_inv, Matrix.mul_one]
        exact hw⟩
      left_inv := fun v ↦ by
        ext
        simp [Matrix.mulVec_mulVec]
      right_inv := fun w ↦ by
        ext
        simp [Matrix.mulVec_mulVec] }
  exact e.finrank_eq

/-- Reindexing rows and columns by equivalences preserves matrix nullity. -/
theorem matrixNullity_reindex {m m' n n' : Type*} [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n K) :
    matrixNullity (Matrix.reindex e₁ e₂ A) = matrixNullity A := by
  let e : LinearMap.ker (Matrix.reindex e₁ e₂ A).mulVecLin ≃ₗ[K] LinearMap.ker A.mulVecLin :=
    { toFun := fun v ↦ ⟨v.1 ∘ e₂, by
        have hv := v.2
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.reindex_apply,
          Matrix.submatrix_mulVec_equiv] at hv ⊢
        ext i
        have hi := congrFun hv (e₁ i)
        simpa using hi⟩
      map_add' := fun x y ↦ by ext; rfl
      map_smul' := fun c x ↦ by ext; rfl
      invFun := fun w ↦ ⟨w.1 ∘ e₂.symm, by
        have hw : A *ᵥ w.1 = 0 := w.2
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.reindex_apply,
          Matrix.submatrix_mulVec_equiv]
        ext i
        simp [Function.comp_assoc, hw]⟩
      left_inv := fun v ↦ by ext i; simp
      right_inv := fun w ↦ by ext i; simp }
  exact e.finrank_eq

/-- Rank-nullity identity for a matrix: `A.rank + matrixNullity A = Fintype.card n`. -/
theorem rank_add_matrixNullity {m n : Type*} [Fintype n] (A : Matrix m n K) :
    A.rank + matrixNullity A = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  exact h

/-- A square matrix and its transpose have the same nullity: `dim ker Aᵀ = dim ker A`. -/
theorem matrixNullity_transpose {n : Type*} [Fintype n] (A : Matrix n n K) :
    matrixNullity Aᵀ = matrixNullity A := by
  have h1 := rank_add_matrixNullity Aᵀ
  have h2 := rank_add_matrixNullity A
  rw [Matrix.rank_transpose] at h1
  omega

/-- The nullity of a block-diagonal matrix `[[A, 0], [0, B]]` is `dim ker A + dim ker B`. -/
theorem matrixNullity_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m K) (B : Matrix n n K) :
    matrixNullity (Matrix.fromBlocks A 0 0 B) = matrixNullity A + matrixNullity B := by
  let e : LinearMap.ker (Matrix.fromBlocks A 0 0 B).mulVecLin ≃ₗ[K]
      LinearMap.ker A.mulVecLin × LinearMap.ker B.mulVecLin :=
    { toFun := fun v ↦
        (⟨v.1 ∘ Sum.inl, by
          have hv := v.2
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
            Matrix.zero_mulVec, add_zero, zero_add] at hv ⊢
          ext i
          simpa using congrFun hv (Sum.inl i)⟩,
         ⟨v.1 ∘ Sum.inr, by
          have hv := v.2
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
            Matrix.zero_mulVec, add_zero, zero_add] at hv ⊢
          ext j
          simpa using congrFun hv (Sum.inr j)⟩)
      map_add' := fun x y ↦ by ext <;> rfl
      map_smul' := fun c x ↦ by ext <;> rfl
      invFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1, by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
          Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        have h1 : A *ᵥ p.1.1 = 0 := p.1.2
        have h2 : B *ᵥ p.2.1 = 0 := p.2.2
        rw [h1, h2]
        ext x; cases x <;> rfl⟩
      left_inv := fun v ↦ by ext x; cases x <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [matrixNullity, e.finrank_eq, Module.finrank_prod, matrixNullity, matrixNullity]

/-- The identity matrix has nullity `0`. -/
@[simp]
theorem matrixNullity_one {n : Type*} [Fintype n] [DecidableEq n] :
    matrixNullity (1 : Matrix n n K) = 0 := by
  simp [matrixNullity]

/-- The zero `n × n` matrix has nullity `Fintype.card n`. -/
@[simp]
theorem matrixNullity_zero {n : Type*} [Fintype n] :
    matrixNullity (0 : Matrix n n K) = Fintype.card n := by
  rw [matrixNullity, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top,
    Module.finrank_fintype_fun_eq_card]

end NullityBasics

section EqAadFactorization

variable {R : Type*} [CommRing R]

/-- The lower-triangular block matrix `[[I, 0], [T_f, Z H_f]]` appearing in Eq. (9). -/
def leftFactorBlock (n : ℕ) (f : R[X]) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 1 0 (toeplitzMatrix n f) (reverseIdentity n * hankelMatrix n f)

/-- Definitional unfolding of `leftFactorBlock`. -/
theorem leftFactorBlock_def (n : ℕ) (f : R[X]) :
    leftFactorBlock n f =
      Matrix.fromBlocks 1 0 (toeplitzMatrix n f) (reverseIdentity n * hankelMatrix n f) := by rfl

/-- The invertible block matrix `[[0, I], [Z, T_f + Z H_g]]` appearing in Eq. (9). -/
def midAntidiagBlock (n : ℕ) (f g : R[X]) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 1 (reverseIdentity n)
    (toeplitzMatrix n f + reverseIdentity n * hankelMatrix n g)

/-- Definitional unfolding of `midAntidiagBlock`. -/
theorem midAntidiagBlock_def (n : ℕ) (f g : R[X]) :
    midAntidiagBlock n f g =
      Matrix.fromBlocks 0 1 (reverseIdentity n)
        (toeplitzMatrix n f + reverseIdentity n * hankelMatrix n g) := by rfl

/-- The block-diagonal matrix `[[B, 0], [0, I]]` appearing in Eq. (9). -/
def bezoutianDiagBlock (n : ℕ) (f g : R[X]) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (bezoutianMatrix n f g) 0 0 1

/-- Definitional unfolding of `bezoutianDiagBlock`. -/
theorem bezoutianDiagBlock_def (n : ℕ) (f g : R[X]) :
    bezoutianDiagBlock n f g = Matrix.fromBlocks (bezoutianMatrix n f g) 0 0 1 := by rfl

/-- **Equation (9)**: direct block factorization relating `R` and `[[B, 0], [0, I]]`
via Eq. (4), Eq. (8), and Eq. (3):
`[[I, 0], [T_f, Z H_f]] * R = [[0, I], [Z, T_f + Z H_g]] * [[B, 0], [0, I]] *`
`[[I, 0], [T_f, Z H_f]]`. -/
theorem eqaad_block_factorization {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    leftFactorBlock n f * resultantBlockMatrix n f g =
      midAntidiagBlock n f g * bezoutianDiagBlock n f g * leftFactorBlock n f := by
  rw [leftFactorBlock, resultantBlockMatrix_def, midAntidiagBlock, bezoutianDiagBlock,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  congr 1
  · -- (2, 1) block: T_f^2 + Z H_f T_g = Z B + (T_f + Z H_g) T_f
    rw [bezoutianMatrix_eq_hankel_mul_toeplitz_sub hf hg, Matrix.mul_sub, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    abel
  · -- (2, 2) block: T_f Z H_f + Z H_f Z H_g = (T_f + Z H_g) Z H_f
    rw [Matrix.add_mul, reverseIdentity_mul_hankelMatrix_mul_comm n f g]

/-- The block matrix `[[0, I], [Z, T_f + Z H_g]]` is invertible over any commutative ring. -/
theorem isUnit_midAntidiagBlock (n : ℕ) (f g : R[X]) :
    IsUnit (midAntidiagBlock n f g) := by
  let S : Matrix (Fin n) (Fin n) R := toeplitzMatrix n f + reverseIdentity n * hankelMatrix n g
  let invM : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (-reverseIdentity n * S) (reverseIdentity n) 1 0
  have hmul1 : midAntidiagBlock n f g * invM = 1 := by
    rw [midAntidiagBlock, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      ← Matrix.mul_assoc, reverseIdentity_mul_self]
    congr 1
    · simp
    · rw [neg_mul, Matrix.one_mul, Matrix.mul_one]
      exact neg_add_cancel S
  have hmul2 : invM * midAntidiagBlock n f g = 1 := by
    rw [midAntidiagBlock, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero,
      Matrix.neg_mul, reverseIdentity_mul_self]
    congr 1
    simp [S]
  exact ⟨⟨midAntidiagBlock n f g, invM, hmul1, hmul2⟩, rfl⟩

/-- The determinant of the lower-triangular Toeplitz matrix `Z * H_f` equals `(f.coeff n) ^ n`. -/
theorem det_reverseIdentity_mul_hankelMatrix (n : ℕ) (f : R[X]) :
    ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * hankelMatrix n f).det =
      (f.coeff n) ^ n := by
  have htri : ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * hankelMatrix n f).BlockTriangular
      OrderDual.toDual := by
    intro i j hij
    rw [reverseIdentity_mul_hankelMatrix_apply]
    have hlt : ¬ ((j : ℕ) ≤ (i : ℕ)) := by
      have : (i : ℕ) < (j : ℕ) := hij
      omega
    simp [hlt]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hdiag : ∀ i : Fin n,
      ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * hankelMatrix n f) i i = f.coeff n := by
    intro i
    rw [reverseIdentity_mul_hankelMatrix_apply]
    simp
  simp [hdiag]

/-- If `Z * H_f` is invertible, then the lower-triangular block factor `[[I, 0], [T_f, Z H_f]]`
is invertible. -/
theorem isUnit_leftFactorBlock_of_isUnit {n : ℕ} {f : R[X]}
    (hZH : IsUnit ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * hankelMatrix n f)) :
    IsUnit (leftFactorBlock n f) := by
  obtain ⟨u, hu⟩ := hZH
  let invL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks 1 0 (-(↑u⁻¹ : Matrix (Fin n) (Fin n) R) * toeplitzMatrix n f)
      (↑u⁻¹ : Matrix (Fin n) (Fin n) R)
  have hmul1 : leftFactorBlock n f * invL = 1 := by
    rw [leftFactorBlock, ← hu, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.mul_neg, ← Matrix.mul_assoc, Units.mul_inv]
    congr 1
    · simp
    · rw [neg_mul, Matrix.one_mul, add_neg_cancel]
  have hmul2 : invL * leftFactorBlock n f = 1 := by
    rw [leftFactorBlock, ← hu, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.neg_mul, Units.inv_mul]
    congr 1
    simp
  exact ⟨⟨leftFactorBlock n f, invL, hmul1, hmul2⟩, rfl⟩

end EqAadFactorization

section NullityEquality

variable {K : Type*} [Field K]

/-- Over a field, `Z * H_f` is invertible whenever `n = 0` or `f.coeff n ≠ 0` (in particular,
when `n = deg f` and `f ≠ 0`). -/
theorem isUnit_reverseIdentity_mul_hankelMatrix {n : ℕ} {f : K[X]}
    (hcoeff : n = 0 ∨ f.coeff n ≠ 0) :
    IsUnit ((reverseIdentity n : Matrix (Fin n) (Fin n) K) * hankelMatrix n f) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_reverseIdentity_mul_hankelMatrix, isUnit_iff_ne_zero]
  rcases hcoeff with rfl | hne
  · simp
  · exact pow_ne_zero n hne

/-- Over a field, the Hankel matrix `H_f` is invertible whenever `n = 0` or `f.coeff n ≠ 0`. -/
theorem isUnit_hankelMatrix {n : ℕ} {f : K[X]} (hcoeff : n = 0 ∨ f.coeff n ≠ 0) :
    IsUnit (hankelMatrix n f) := by
  have h : hankelMatrix n f =
      reverseIdentity n * (reverseIdentity n * hankelMatrix n f) := by
    rw [← Matrix.mul_assoc, reverseIdentity_mul_self, Matrix.one_mul]
  rw [h]
  exact (isUnit_reverseIdentity n).mul (isUnit_reverseIdentity_mul_hankelMatrix hcoeff)

/-- **Equation (10)** (assuming `n = 0` or `f_n ≠ 0`):
`dim ker R = dim ker B`. -/
theorem matrixNullity_resultant_eq_bezoutian_of_coeff_ne_zero {n : ℕ} {f g : K[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (hcoeff : n = 0 ∨ f.coeff n ≠ 0) :
    matrixNullity (resultantMatrix n f g) = matrixNullity (bezoutianMatrix n f g) := by
  have hL : IsUnit (leftFactorBlock n f) :=
    isUnit_leftFactorBlock_of_isUnit (isUnit_reverseIdentity_mul_hankelMatrix hcoeff)
  have hQ : IsUnit (midAntidiagBlock n f g) := isUnit_midAntidiagBlock n f g
  have h1 : matrixNullity (resultantMatrix n f g) =
      matrixNullity (resultantBlockMatrix n f g) := by
    rw [resultantMatrix_def]
    exact matrixNullity_reindex (finTwoMulEquiv n) (finTwoMulEquiv n) (resultantBlockMatrix n f g)
  rw [h1, ← matrixNullity_mul_left_of_isUnit hL, eqaad_block_factorization hf hg,
    matrixNullity_mul_right_of_isUnit _ hL, matrixNullity_mul_left_of_isUnit hQ,
    bezoutianDiagBlock, matrixNullity_fromBlocks_diag, matrixNullity_one, add_zero]

private lemma matrixNullity_resultant_swap (n : ℕ) (f g : K[X]) :
    matrixNullity (resultantMatrix n g f) = matrixNullity (resultantMatrix n f g) := by
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 0 1 1 0
  have hS2 : S * S = 1 := by
    rw [← Matrix.fromBlocks_one]
    simp [S, Matrix.fromBlocks_multiply]
  have hS : IsUnit S := ⟨⟨S, S, hS2, hS2⟩, rfl⟩
  have hswap : resultantBlockMatrix n g f = S * resultantBlockMatrix n f g := by
    rw [resultantBlockMatrix_def, resultantBlockMatrix_def]
    simp [S, Matrix.fromBlocks_multiply]
  rw [resultantMatrix_def, resultantMatrix_def, matrixNullity_reindex, matrixNullity_reindex,
    hswap, matrixNullity_mul_left_of_isUnit hS]

private lemma matrixNullity_bezoutian_swap (n : ℕ) (f g : K[X]) :
    matrixNullity (bezoutianMatrix n g f) = matrixNullity (bezoutianMatrix n f g) := by
  have hneg : bezoutianMatrix n g f = (-1 : Matrix (Fin n) (Fin n) K) * bezoutianMatrix n f g := by
    rw [bezoutianMatrix_swap, Matrix.neg_mul, Matrix.one_mul]
  have hu : IsUnit (-1 : Matrix (Fin n) (Fin n) K) :=
    ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
  rw [hneg, matrixNullity_mul_left_of_isUnit hu]

/-- **Equation (10)** (full symmetric form): whenever `n = max (deg f) (deg g)`,
the resultant and Bezoutian matrices have the same nullity: `dim ker R = dim ker B`. -/
theorem matrixNullity_resultant_eq_bezoutian {n : ℕ} {f g : K[X]}
    (hn : n = max f.natDegree g.natDegree) :
    matrixNullity (resultantMatrix n f g) = matrixNullity (bezoutianMatrix n f g) := by
  have hf : f.natDegree ≤ n := hn ▸ le_max_left _ _
  have hg : g.natDegree ≤ n := hn ▸ le_max_right _ _
  by_cases h0 : n = 0
  · exact matrixNullity_resultant_eq_bezoutian_of_coeff_ne_zero hf hg (Or.inl h0)
  · rcases max_choice f.natDegree g.natDegree with hmax | hmax
    · have hfn : f.natDegree = n := by omega
      have hfne : f ≠ 0 := fun h ↦ by simp [h] at hfn; exact h0 hfn.symm
      have hcoeff : f.coeff n ≠ 0 := by
        rw [← hfn]
        exact leadingCoeff_ne_zero.mpr hfne
      exact matrixNullity_resultant_eq_bezoutian_of_coeff_ne_zero hf hg (Or.inr hcoeff)
    · have hgn : g.natDegree = n := by omega
      have hgne : g ≠ 0 := fun h ↦ by simp [h] at hgn; exact h0 hgn.symm
      have hcoeff : g.coeff n ≠ 0 := by
        rw [← hgn]
        exact leadingCoeff_ne_zero.mpr hgne
      rw [← matrixNullity_resultant_swap n f g, ← matrixNullity_bezoutian_swap n f g]
      exact matrixNullity_resultant_eq_bezoutian_of_coeff_ne_zero hg hf (Or.inr hcoeff)

end NullityEquality

/-! ### Section 4: The nullity of $B$ in terms of $f$ and $g$ -/

section MultiplicationOperator

variable {K : Type*} [Field K]

private lemma mul_mem_degreeLT_two_mul {n : ℕ} {f u : K[X]}
    (hf : f.natDegree ≤ n) (hu : u ∈ Polynomial.degreeLT K n) :
    f * u ∈ Polynomial.degreeLT K (2 * n) := by
  rw [Polynomial.mem_degreeLT] at hu ⊢
  by_cases h0 : f * u = 0
  · rw [h0, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hf0 : f ≠ 0 := left_ne_zero_of_mul h0
    have hu0 : u ≠ 0 := right_ne_zero_of_mul h0
    rw [degree_eq_natDegree h0, natDegree_mul hf0 hu0]
    rw [degree_eq_natDegree hu0] at hu
    norm_cast at hu ⊢
    omega

/-- The multiplication operator `M : K^2[z]_{<n} → K[z]_{<2n}` defined by
`M(u, v) = f * u + g * v` (Section 4, lines 346--353). -/
noncomputable def multiplicationOp (n : ℕ) {f g : K[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (Polynomial.degreeLT K n × Polynomial.degreeLT K n) →ₗ[K] Polynomial.degreeLT K (2 * n) where
  toFun uv := ⟨f * uv.1.1 + g * uv.2.1,
    Submodule.add_mem _ (mul_mem_degreeLT_two_mul hf uv.1.2) (mul_mem_degreeLT_two_mul hg uv.2.2)⟩
  map_add' x y := by
    ext
    simp [mul_add]
    ring
  map_smul' c x := by
    ext
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add,
      Algebra.mul_smul_comm]

/-- Evaluation formula for `multiplicationOp`. -/
@[simp]
theorem multiplicationOp_apply (n : ℕ) {f g : K[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (uv : Polynomial.degreeLT K n × Polynomial.degreeLT K n) :
    (multiplicationOp n hf hg uv : K[X]) = f * uv.1.1 + g * uv.2.1 := by rfl

section KernelCharacterization

variable [DecidableEq K]

private lemma gcd_factorization_props {f g : K[X]} (hne : f ≠ 0 ∨ g ≠ 0) :
    let h := EuclideanDomain.gcd f g
    let fhat := f / h
    let ghat := g / h
    h ≠ 0 ∧ f = fhat * h ∧ g = ghat * h ∧ IsCoprime fhat ghat := by
  intro h fhat ghat
  have hh0 : h ≠ 0 := by
    intro hh
    rcases hne with hf | hg
    · exact hf (zero_dvd_iff.mp (hh ▸ EuclideanDomain.gcd_dvd_left f g))
    · exact hg (zero_dvd_iff.mp (hh ▸ EuclideanDomain.gcd_dvd_right f g))
  have hf_eq : f = fhat * h := by
    rw [mul_comm]
    exact (EuclideanDomain.mul_div_cancel' hh0 (EuclideanDomain.gcd_dvd_left f g)).symm
  have hg_eq : g = ghat * h := by
    rw [mul_comm]
    exact (EuclideanDomain.mul_div_cancel' hh0 (EuclideanDomain.gcd_dvd_right f g)).symm
  have hcop : IsCoprime fhat ghat := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    have hbez : h = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
      EuclideanDomain.gcd_eq_gcd_ab f g
    have hmul :
        (EuclideanDomain.gcdA f g * fhat + EuclideanDomain.gcdB f g * ghat) * h = 1 * h := by
      calc (EuclideanDomain.gcdA f g * fhat + EuclideanDomain.gcdB f g * ghat) * h
          = fhat * h * EuclideanDomain.gcdA f g + ghat * h * EuclideanDomain.gcdB f g := by ring
        _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by rw [← hf_eq, ← hg_eq]
        _ = h := hbez.symm
        _ = 1 * h := (one_mul h).symm
    exact mul_right_cancel₀ hh0 hmul
  exact ⟨hh0, hf_eq, hg_eq, hcop⟩

/-- **Equation (11)** (general degree bound `n ≥ m = max (deg f) (deg g)`):
`(u, v) ∈ ker M` if and only if `u = -ĝ * q` and `v = f̂ * q` for some `q ∈ K[z]_{< n - m + k}`,
where `h = gcd(f, g)`, `k = deg h`, `f = f̂ * h`, `g = ĝ * h`. -/
theorem mem_ker_multiplicationOp_iff_general {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (uv : Polynomial.degreeLT K n × Polynomial.degreeLT K n) :
    uv ∈ LinearMap.ker (multiplicationOp n hf hg) ↔
      ∃ q ∈ Polynomial.degreeLT K (n - max f.natDegree g.natDegree +
        (EuclideanDomain.gcd f g).natDegree),
        uv.1.1 = -(g / EuclideanDomain.gcd f g) * q ∧
        uv.2.1 = (f / EuclideanDomain.gcd f g) * q := by
  set h := EuclideanDomain.gcd f g
  set fhat := f / h
  set ghat := g / h
  set m := max f.natDegree g.natDegree
  set k := h.natDegree
  obtain ⟨hh0, hf_eq, hg_eq, hcop⟩ := gcd_factorization_props hne
  change h ≠ 0 at hh0
  change f = fhat * h at hf_eq
  change g = ghat * h at hg_eq
  change IsCoprime fhat ghat at hcop
  have hm_le : m ≤ n := max_le hf hg
  have hfh_deg : fhat ≠ 0 → fhat.natDegree + k = f.natDegree := fun hfhat ↦ by
    rw [hf_eq, natDegree_mul hfhat hh0]
  have hgh_deg : ghat ≠ 0 → ghat.natDegree + k = g.natDegree := fun hghat ↦ by
    rw [hg_eq, natDegree_mul hghat hh0]
  constructor
  · intro huv
    have hzero : f * uv.1.1 + g * uv.2.1 = 0 := by
      have := congrArg Subtype.val huv
      simpa [LinearMap.mem_ker, multiplicationOp_apply] using this
    have hrel : fhat * uv.1.1 = -(ghat * uv.2.1) := by
      have h1 : (fhat * uv.1.1 + ghat * uv.2.1) * h = 0 := by
        calc (fhat * uv.1.1 + ghat * uv.2.1) * h
            = (fhat * h) * uv.1.1 + (ghat * h) * uv.2.1 := by ring
          _ = f * uv.1.1 + g * uv.2.1 := by rw [← hf_eq, ← hg_eq]
          _ = 0 := hzero
      have h2 := (mul_eq_zero.mp h1).resolve_right hh0
      exact eq_neg_of_add_eq_zero_left h2
    have hq_exists : ∃ q : K[X], uv.1.1 = -ghat * q ∧ uv.2.1 = fhat * q := by
      by_cases hfhat0 : fhat = 0
      · have hunit : IsUnit ghat := by
          rcases hcop with ⟨a, b, hab⟩
          rw [hfhat0, mul_zero, zero_add] at hab
          exact ⟨⟨ghat, b, by rw [mul_comm]; exact hab, hab⟩, rfl⟩
        obtain ⟨u, hu⟩ := hunit
        have hv0 : uv.2.1 = 0 := by
          rw [hfhat0, zero_mul] at hrel
          have hgh0 : ghat ≠ 0 := by rw [← hu]; exact u.ne_zero
          have := neg_eq_zero.mp hrel.symm
          exact (mul_eq_zero.mp this).resolve_left hgh0
        refine ⟨-(↑u⁻¹ : K[X]) * uv.1.1, ?_, ?_⟩
        · rw [← hu, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, Units.mul_inv, one_mul]
        · rw [hfhat0, zero_mul, hv0]
      · by_cases hghat0 : ghat = 0
        · have hunit : IsUnit fhat := by
            rcases hcop with ⟨a, b, hab⟩
            rw [hghat0, mul_zero, add_zero] at hab
            exact ⟨⟨fhat, a, by rw [mul_comm]; exact hab, hab⟩, rfl⟩
          obtain ⟨u, hu⟩ := hunit
          have hu0 : uv.1.1 = 0 := by
            rw [hghat0, zero_mul, neg_zero] at hrel
            exact (mul_eq_zero.mp hrel).resolve_left hfhat0
          refine ⟨(↑u⁻¹ : K[X]) * uv.2.1, ?_, ?_⟩
          · rw [hghat0, neg_zero, zero_mul, hu0]
          · rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
        · have hdvd_v : fhat ∣ uv.2.1 :=
            hcop.dvd_of_dvd_mul_left ⟨-uv.1.1, by rw [mul_neg, hrel, neg_neg]⟩
          have hdvd_u : ghat ∣ uv.1.1 :=
            hcop.symm.dvd_of_dvd_mul_left ⟨-uv.2.1, by rw [mul_neg, ← hrel]⟩
          obtain ⟨q, hq⟩ := hdvd_v
          obtain ⟨p, hp⟩ := hdvd_u
          have hpq : (fhat * ghat) * p = (fhat * ghat) * (-q) := by
            calc (fhat * ghat) * p = fhat * (ghat * p) := by ring
              _ = fhat * uv.1.1 := by rw [← hp]
              _ = -(ghat * uv.2.1) := hrel
              _ = -(ghat * (fhat * q)) := by rw [hq]
              _ = (fhat * ghat) * (-q) := by ring
          have hp_eq : p = -q := mul_left_cancel₀ (mul_ne_zero hfhat0 hghat0) hpq
          refine ⟨q, ?_, hq⟩
          rw [hp, hp_eq]; ring
    obtain ⟨q, hu_eq, hv_eq⟩ := hq_exists
    refine ⟨q, ?_, hu_eq, hv_eq⟩
    rw [Polynomial.mem_degreeLT]
    by_cases hq0 : q = 0
    · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hq0]
      norm_cast
      rcases max_choice f.natDegree g.natDegree with hmax | hmax
      · have hfm : f.natDegree = m := hmax.symm
        by_cases hf0 : f = 0
        · have hm0 : m = 0 := by rw [← hfm, hf0, natDegree_zero]
          have hg0 : g.natDegree = 0 := by omega
          have hghat0 : ghat ≠ 0 := by
            intro hgh
            have : g = 0 := by rw [hg_eq, hgh, zero_mul]
            exact hne.elim (fun h ↦ h hf0) (fun h ↦ h this)
          have hdeg_u := Polynomial.mem_degreeLT.mp uv.1.2
          rw [hu_eq] at hdeg_u
          have hne_u : -ghat * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hghat0) hq0
          rw [degree_eq_natDegree hne_u, natDegree_mul (neg_ne_zero.mpr hghat0) hq0,
            natDegree_neg] at hdeg_u
          norm_cast at hdeg_u
          have := hgh_deg hghat0
          omega
        · have hfhat0 : fhat ≠ 0 := fun h0 ↦ hf0 (by rw [hf_eq, h0, zero_mul])
          have hdeg_v := Polynomial.mem_degreeLT.mp uv.2.2
          rw [hv_eq] at hdeg_v
          have hne_v : fhat * q ≠ 0 := mul_ne_zero hfhat0 hq0
          rw [degree_eq_natDegree hne_v, natDegree_mul hfhat0 hq0] at hdeg_v
          norm_cast at hdeg_v
          have := hfh_deg hfhat0
          omega
      · have hgm : g.natDegree = m := hmax.symm
        by_cases hg0 : g = 0
        · have hm0 : m = 0 := by rw [← hgm, hg0, natDegree_zero]
          have hf0 : f.natDegree = 0 := by omega
          have hfhat0 : fhat ≠ 0 := by
            intro hfh
            have : f = 0 := by rw [hf_eq, hfh, zero_mul]
            exact hne.elim (fun h ↦ h this) (fun h ↦ h hg0)
          have hdeg_v := Polynomial.mem_degreeLT.mp uv.2.2
          rw [hv_eq] at hdeg_v
          have hne_v : fhat * q ≠ 0 := mul_ne_zero hfhat0 hq0
          rw [degree_eq_natDegree hne_v, natDegree_mul hfhat0 hq0] at hdeg_v
          norm_cast at hdeg_v
          have := hfh_deg hfhat0
          omega
        · have hghat0 : ghat ≠ 0 := fun h0 ↦ hg0 (by rw [hg_eq, h0, zero_mul])
          have hdeg_u := Polynomial.mem_degreeLT.mp uv.1.2
          rw [hu_eq] at hdeg_u
          have hne_u : -ghat * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hghat0) hq0
          rw [degree_eq_natDegree hne_u, natDegree_mul (neg_ne_zero.mpr hghat0) hq0,
            natDegree_neg] at hdeg_u
          norm_cast at hdeg_u
          have := hgh_deg hghat0
          omega
  · rintro ⟨q, _, hu_eq, hv_eq⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    simp only [multiplicationOp_apply, ZeroMemClass.coe_zero, hu_eq, hv_eq]
    calc f * (-ghat * q) + g * (fhat * q)
        = (fhat * h) * (-ghat * q) + (ghat * h) * (fhat * q) := by rw [← hf_eq, ← hg_eq]
      _ = 0 := by ring

/-- **Equation (11)**: when `n = max (deg f) (deg g)`,
`ker M = { (-ĝ * q, f̂ * q) | q ∈ K[z]_{< deg gcd(f, g)} }`. -/
theorem mem_ker_multiplicationOp_iff {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hn : n = max f.natDegree g.natDegree)
    (uv : Polynomial.degreeLT K n × Polynomial.degreeLT K n) :
    uv ∈ LinearMap.ker (multiplicationOp n (hn ▸ le_max_left _ _) (hn ▸ le_max_right _ _)) ↔
      ∃ q ∈ Polynomial.degreeLT K (EuclideanDomain.gcd f g).natDegree,
        uv.1.1 = -(g / EuclideanDomain.gcd f g) * q ∧
        uv.2.1 = (f / EuclideanDomain.gcd f g) * q := by
  have h := mem_ker_multiplicationOp_iff_general hne
    (hn ▸ le_max_left _ _) (hn ▸ le_max_right _ _) uv
  simpa [← hn] using h

private lemma neg_ghat_mul_mem_degreeLT {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    {q : K[X]} (hq : q ∈ Polynomial.degreeLT K (n - max f.natDegree g.natDegree +
      (EuclideanDomain.gcd f g).natDegree)) :
    -(g / EuclideanDomain.gcd f g) * q ∈ Polynomial.degreeLT K n := by
  obtain ⟨hh0, _, hg_eq, _⟩ := gcd_factorization_props hne
  rw [Polynomial.mem_degreeLT] at hq ⊢
  by_cases h0 : -(g / EuclideanDomain.gcd f g) * q = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
  · have hgh0 : g / EuclideanDomain.gcd f g ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul h0)
    have hq0 : q ≠ 0 := right_ne_zero_of_mul h0
    rw [degree_eq_natDegree h0, natDegree_mul (neg_ne_zero.mpr hgh0) hq0, natDegree_neg]
    rw [degree_eq_natDegree hq0] at hq
    have hdeg : (g / EuclideanDomain.gcd f g).natDegree + (EuclideanDomain.gcd f g).natDegree =
        g.natDegree := by conv_rhs => rw [hg_eq]; rw [natDegree_mul hgh0 hh0]
    have hle : g.natDegree ≤ max f.natDegree g.natDegree := le_max_right _ _
    have hm_le : max f.natDegree g.natDegree ≤ n := max_le hf hg
    norm_cast at hq ⊢
    omega

private lemma fhat_mul_mem_degreeLT {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    {q : K[X]} (hq : q ∈ Polynomial.degreeLT K (n - max f.natDegree g.natDegree +
      (EuclideanDomain.gcd f g).natDegree)) :
    (f / EuclideanDomain.gcd f g) * q ∈ Polynomial.degreeLT K n := by
  obtain ⟨hh0, hf_eq, _, _⟩ := gcd_factorization_props hne
  rw [Polynomial.mem_degreeLT] at hq ⊢
  by_cases h0 : (f / EuclideanDomain.gcd f g) * q = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
  · have hfh0 : f / EuclideanDomain.gcd f g ≠ 0 := left_ne_zero_of_mul h0
    have hq0 : q ≠ 0 := right_ne_zero_of_mul h0
    rw [degree_eq_natDegree h0, natDegree_mul hfh0 hq0]
    rw [degree_eq_natDegree hq0] at hq
    have hdeg : (f / EuclideanDomain.gcd f g).natDegree + (EuclideanDomain.gcd f g).natDegree =
        f.natDegree := by conv_rhs => rw [hf_eq]; rw [natDegree_mul hfh0 hh0]
    have hle : f.natDegree ≤ max f.natDegree g.natDegree := le_max_left _ _
    have hm_le : max f.natDegree g.natDegree ≤ n := max_le hf hg
    norm_cast at hq ⊢
    omega

/-- Linear isomorphism `K[z]_{< n - m + k} ≃ₗ[K] ker M` sending `q ↦ (-ĝ * q, f̂ * q)`. -/
noncomputable def kerMultiplicationOpEquiv {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    Polynomial.degreeLT K (n - max f.natDegree g.natDegree + (EuclideanDomain.gcd f g).natDegree)
      ≃ₗ[K] LinearMap.ker (multiplicationOp n hf hg) := by
  let φ : Polynomial.degreeLT K (n - max f.natDegree g.natDegree +
      (EuclideanDomain.gcd f g).natDegree) →ₗ[K] LinearMap.ker (multiplicationOp n hf hg) :=
    { toFun := fun q ↦
        ⟨(⟨-(g / EuclideanDomain.gcd f g) * q.1, neg_ghat_mul_mem_degreeLT hne hf hg q.2⟩,
          ⟨(f / EuclideanDomain.gcd f g) * q.1, fhat_mul_mem_degreeLT hne hf hg q.2⟩),
          (mem_ker_multiplicationOp_iff_general hne hf hg _).mpr ⟨q.1, q.2, rfl, rfl⟩⟩
      map_add' := fun q₁ q₂ ↦ by
        apply Subtype.ext; ext <;> simp [mul_add]
      map_smul' := fun c q ↦ by
        apply Subtype.ext; ext <;> simp [Algebra.mul_smul_comm] }
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hq
    obtain ⟨_, hf_eq, hg_eq, _⟩ := gcd_factorization_props hne
    have h1 : -(g / EuclideanDomain.gcd f g) * q₁.1 = -(g / EuclideanDomain.gcd f g) * q₂.1 :=
      congrArg (fun x ↦ x.1.1.1) hq
    have h2 : (f / EuclideanDomain.gcd f g) * q₁.1 = (f / EuclideanDomain.gcd f g) * q₂.1 :=
      congrArg (fun x ↦ x.1.2.1) hq
    apply Subtype.ext
    rcases hne with hf0 | hg0
    · have hfh0 : f / EuclideanDomain.gcd f g ≠ 0 := fun h0 ↦ hf0 (by rw [hf_eq, h0, zero_mul])
      exact mul_left_cancel₀ hfh0 h2
    · have hgh0 : -(g / EuclideanDomain.gcd f g) ≠ 0 :=
        neg_ne_zero.mpr (fun h0 ↦ hg0 (by rw [hg_eq, h0, zero_mul]))
      exact mul_left_cancel₀ hgh0 h1
  have hsurj : Function.Surjective φ := by
    intro ⟨uv, huv⟩
    obtain ⟨q, hq, hu, hv⟩ := (mem_ker_multiplicationOp_iff_general hne hf hg uv).mp huv
    refine ⟨⟨q, hq⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact hu.symm
    · exact hv.symm
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Dimension of `ker M` for any degree bound `n ≥ max (deg f) (deg g)`:
`dim ker M = n - max (deg f) (deg g) + deg gcd(f, g)`. -/
theorem finrank_ker_multiplicationOp_general {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    Module.finrank K (LinearMap.ker (multiplicationOp n hf hg)) =
      n - max f.natDegree g.natDegree + (EuclideanDomain.gcd f g).natDegree := by
  rw [← (kerMultiplicationOpEquiv hne hf hg).finrank_eq,
    (Polynomial.degreeLTEquiv K _).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Dimension of `ker M` when `n = max (deg f) (deg g)`:
`dim ker M = deg gcd(f, g)`. -/
theorem finrank_ker_multiplicationOp {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hn : n = max f.natDegree g.natDegree) :
    Module.finrank K
        (LinearMap.ker (multiplicationOp n (hn ▸ le_max_left _ _) (hn ▸ le_max_right _ _))) =
      (EuclideanDomain.gcd f g).natDegree := by
  have h := finrank_ker_multiplicationOp_general hne
    (hn ▸ le_max_left _ _) (hn ▸ le_max_right _ _)
  omega

end KernelCharacterization

/-! ### Standard bases, matrix representation $R^\top$, and the Main Theorem -/

/-- The standard monomial basis `1, z, ..., z^{n-1}` of `K[z]_{<n}`. -/
noncomputable def degreeLTStdBasis (n : ℕ) : Module.Basis (Fin n) K (Polynomial.degreeLT K n) :=
  Module.Basis.ofEquivFun (Polynomial.degreeLTEquiv K n)

/-- The `i`-th standard basis vector of `K[z]_{<n}` is `X^i`. -/
@[simp]
theorem degreeLTStdBasis_apply_val (n : ℕ) (i : Fin n) :
    ((degreeLTStdBasis n i : Polynomial.degreeLT K n) : K[X]) = X ^ (i : ℕ) := by
  rw [degreeLTStdBasis, Module.Basis.coe_ofEquivFun]
  ext d
  have h := (Polynomial.degreeLTEquiv K n).apply_symm_apply (Pi.single i (1 : K))
  by_cases hd : d < n
  · have h' := congrFun h ⟨d, hd⟩
    change ((Polynomial.degreeLTEquiv K n).symm (Pi.single i (1 : K)) : K[X]).coeff d =
      (Pi.single i (1 : K) : Fin n → K) ⟨d, hd⟩ at h'
    rw [h', Pi.single_apply, coeff_X_pow]
    simp [Fin.ext_iff, eq_comm]
  · have hmem := ((Polynomial.degreeLTEquiv K n).symm (Pi.single i (1 : K))).2
    rw [Polynomial.mem_degreeLT] at hmem
    have h0 : ((Polynomial.degreeLTEquiv K n).symm (Pi.single i (1 : K)) : K[X]).coeff d = 0 := by
      by_cases hp : ((Polynomial.degreeLTEquiv K n).symm (Pi.single i (1 : K)) : K[X]) = 0
      · simp [hp]
      · rw [degree_eq_natDegree hp] at hmem
        norm_cast at hmem
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, coeff_X_pow]
    have hne : d ≠ (i : ℕ) := by omega
    simp [hne]

/-- The standard basis `(1, 0), ..., (z^{n-1}, 0), (0, 1), ..., (0, z^{n-1})` of `K^2[z]_{<n}`
indexed by `Fin (2 * n)`. -/
noncomputable def stdBasisDomain (n : ℕ) :
    Module.Basis (Fin (2 * n)) K (Polynomial.degreeLT K n × Polynomial.degreeLT K n) :=
  ((degreeLTStdBasis n).prod (degreeLTStdBasis n)).reindex (finTwoMulEquiv n)

/-- The standard basis `1, z, ..., z^{2n-1}` of `K[z]_{<2n}`. -/
noncomputable def stdBasisCodomain (n : ℕ) :
    Module.Basis (Fin (2 * n)) K (Polynomial.degreeLT K (2 * n)) :=
  degreeLTStdBasis (2 * n)

/-- **Section 4 matrix representation**: with respect to the standard bases of `K^2[z]_{<n}` and
`K[z]_{<2n}`, the matrix of the multiplication operator `M` is `Rᵀ`. -/
theorem toMatrix_multiplicationOp {n : ℕ} {f g : K[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    LinearMap.toMatrix (stdBasisDomain n) (stdBasisCodomain n) (multiplicationOp n hf hg) =
      (resultantMatrix n f g)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.transpose_apply]
  have hrepr : ∀ p : Polynomial.degreeLT K (2 * n),
      (stdBasisCodomain n).repr p i = p.1.coeff (i : ℕ) := fun p ↦ by
    rw [stdBasisCodomain, degreeLTStdBasis, Module.Basis.ofEquivFun_repr_apply]
    rfl
  rw [hrepr]
  obtain ⟨x, rfl⟩ := (finTwoMulEquiv n).surjective i
  obtain ⟨y, rfl⟩ := (finTwoMulEquiv n).surjective j
  have hdom : stdBasisDomain n (finTwoMulEquiv n y) =
      ((degreeLTStdBasis (K := K) n).prod (degreeLTStdBasis (K := K) n)) y := by
    simp [stdBasisDomain]
  rw [hdom, resultantMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_apply_apply]
  cases y with
  | inl j' =>
    have hval : (multiplicationOp n hf hg
        (((degreeLTStdBasis (K := K) n).prod (degreeLTStdBasis (K := K) n)) (Sum.inl j')) : K[X]) =
        f * X ^ (j' : ℕ) := by
      simp [Module.Basis.prod_apply]
    rw [hval, coeff_mul_X_pow']
    cases x with
    | inl i' =>
      rw [resultantBlockMatrix_def]
      simp [toeplitzMatrix_apply]
    | inr i' =>
      rw [resultantBlockMatrix_def]
      simp only [Matrix.fromBlocks_apply₁₂, reverseIdentity_mul_hankelMatrix_apply,
        finTwoMulEquiv_inr_val]
      have hi' : (i' : ℕ) < n := i'.isLt
      have hj' : (j' : ℕ) < n := j'.isLt
      have hle : (j' : ℕ) ≤ n + (i' : ℕ) := by omega
      simp only [hle, ↓reduceIte]
      by_cases hcmp : (i' : ℕ) ≤ (j' : ℕ)
      · simp only [hcmp, ↓reduceIte]
        congr 1; omega
      · simp only [hcmp, ↓reduceIte]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
  | inr j' =>
    have hval : (multiplicationOp n hf hg
        (((degreeLTStdBasis (K := K) n).prod (degreeLTStdBasis (K := K) n)) (Sum.inr j')) : K[X]) =
        g * X ^ (j' : ℕ) := by
      simp [Module.Basis.prod_apply]
    rw [hval, coeff_mul_X_pow']
    cases x with
    | inl i' =>
      rw [resultantBlockMatrix_def]
      simp [toeplitzMatrix_apply]
    | inr i' =>
      rw [resultantBlockMatrix_def]
      simp only [Matrix.fromBlocks_apply₂₂, reverseIdentity_mul_hankelMatrix_apply,
        finTwoMulEquiv_inr_val]
      have hi' : (i' : ℕ) < n := i'.isLt
      have hj' : (j' : ℕ) < n := j'.isLt
      have hle : (j' : ℕ) ≤ n + (i' : ℕ) := by omega
      simp only [hle, ↓reduceIte]
      by_cases hcmp : (i' : ℕ) ≤ (j' : ℕ)
      · simp only [hcmp, ↓reduceIte]
        congr 1; omega
      · simp only [hcmp, ↓reduceIte]
        exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The nullity of `R` equals the nullity of `Rᵀ`, which equals `dim ker M`. -/
theorem matrixNullity_resultant_eq_finrank_ker_multiplicationOp {n : ℕ} {f g : K[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    matrixNullity (resultantMatrix n f g) =
      Module.finrank K (LinearMap.ker (multiplicationOp n hf hg)) := by
  rw [← matrixNullity_transpose, ← toMatrix_multiplicationOp hf hg]
  have hcomp : ∀ v : Fin (2 * n) → K,
      (LinearMap.toMatrix (stdBasisDomain n) (stdBasisCodomain n)
        (multiplicationOp n hf hg)).mulVecLin v =
      (stdBasisCodomain n).equivFun
        (multiplicationOp n hf hg ((stdBasisDomain n).equivFun.symm v)) := by
    intro v
    have h := LinearMap.toMatrix_mulVec_repr (stdBasisDomain n) (stdBasisCodomain n)
      (multiplicationOp n hf hg) ((stdBasisDomain n).equivFun.symm v)
    have hrepr : ⇑((stdBasisDomain n).repr ((stdBasisDomain n).equivFun.symm v)) = v := by
      ext j
      change (stdBasisDomain n).equivFun ((stdBasisDomain n).equivFun.symm v) j = v j
      rw [LinearEquiv.apply_symm_apply]
    rw [hrepr] at h
    exact h
  let e : LinearMap.ker (LinearMap.toMatrix (stdBasisDomain n) (stdBasisCodomain n)
      (multiplicationOp n hf hg)).mulVecLin ≃ₗ[K]
      LinearMap.ker (multiplicationOp n hf hg) :=
    { toFun := fun v ↦ ⟨(stdBasisDomain n).equivFun.symm v.1, by
        have hv : (LinearMap.toMatrix (stdBasisDomain n) (stdBasisCodomain n)
            (multiplicationOp n hf hg)).mulVecLin v.1 = 0 := v.2
        rw [hcomp v.1] at hv
        exact (map_eq_zero_iff _ (stdBasisCodomain n).equivFun.injective).mp hv⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1)
      invFun := fun w ↦ ⟨(stdBasisDomain n).equivFun w.1, by
        rw [LinearMap.mem_ker, hcomp, LinearEquiv.symm_apply_apply]
        have hw : multiplicationOp n hf hg w.1 = 0 := w.2
        rw [hw, map_zero]⟩
      left_inv := fun v ↦ Subtype.ext ((stdBasisDomain n).equivFun.apply_symm_apply v.1)
      right_inv := fun w ↦ Subtype.ext ((stdBasisDomain n).equivFun.symm_apply_apply w.1) }
  exact e.finrank_eq

/-- **Main Theorem — Equation (1)**: for polynomials `f, g : K[X]` (not both
zero) over any field `K` and `n = max (deg f) (deg g)`,
`dim ker B = dim ker R = deg gcd(f, g)`. -/
theorem main_theorem_bezoutian [DecidableEq K] {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hn : n = max f.natDegree g.natDegree) :
    matrixNullity (bezoutianMatrix n f g) = matrixNullity (resultantMatrix n f g) ∧
      matrixNullity (resultantMatrix n f g) = (EuclideanDomain.gcd f g).natDegree := by
  have hRB := (matrixNullity_resultant_eq_bezoutian hn).symm
  have hRM := matrixNullity_resultant_eq_finrank_ker_multiplicationOp
    (hn ▸ le_max_left _ _) (hn ▸ le_max_right _ _)
  have hM := finrank_ker_multiplicationOp hne hn
  exact ⟨hRB, hRM.trans hM⟩

/-- Direct equality `dim ker B = deg gcd(f, g)` from Eq. (1). -/
theorem matrixNullity_bezoutian_eq_natDegree_gcd [DecidableEq K] {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hn : n = max f.natDegree g.natDegree) :
    matrixNullity (bezoutianMatrix n f g) = (EuclideanDomain.gcd f g).natDegree :=
  (main_theorem_bezoutian hne hn).1.trans (main_theorem_bezoutian hne hn).2

/-- Direct equality `dim ker R = deg gcd(f, g)` from Eq. (1). -/
theorem matrixNullity_resultant_eq_natDegree_gcd [DecidableEq K] {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hn : n = max f.natDegree g.natDegree) :
    matrixNullity (resultantMatrix n f g) = (EuclideanDomain.gcd f g).natDegree :=
  (main_theorem_bezoutian hne hn).2

/-- Over an algebraically closed field `K`, for nonzero polynomials `f, g : K[X]`, the degree of
`gcd(f, g)` equals the number of common roots of `f` and `g` counted with multiplicities. -/
theorem natDegree_gcd_eq_card_roots_inter [IsAlgClosed K] [DecidableEq K] {f g : K[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    (EuclideanDomain.gcd f g).natDegree = (f.roots ∩ g.roots).card := by
  set h := EuclideanDomain.gcd f g
  have hh0 : h ≠ 0 := (gcd_factorization_props (Or.inl hf0)).1
  have hroots : h.roots = f.roots ∩ g.roots := by
    ext a
    rw [Multiset.count_inter, Polynomial.count_roots, Polynomial.count_roots,
      Polynomial.count_roots]
    have hle_f : h.rootMultiplicity a ≤ f.rootMultiplicity a :=
      Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hf0
        (EuclideanDomain.gcd_dvd_left f g) a
    have hle_g : h.rootMultiplicity a ≤ g.rootMultiplicity a :=
      Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hg0
        (EuclideanDomain.gcd_dvd_right f g) a
    refine le_antisymm (le_min hle_f hle_g) ?_
    set r := min (f.rootMultiplicity a) (g.rootMultiplicity a)
    have hdvd_f : (X - C a) ^ r ∣ f :=
      (Polynomial.le_rootMultiplicity_iff hf0).mp (min_le_left _ _)
    have hdvd_g : (X - C a) ^ r ∣ g :=
      (Polynomial.le_rootMultiplicity_iff hg0).mp (min_le_right _ _)
    have hdvd_h : (X - C a) ^ r ∣ h := EuclideanDomain.dvd_gcd hdvd_f hdvd_g
    exact (Polynomial.le_rootMultiplicity_iff hh0).mpr hdvd_h
  rw [← hroots]
  exact ((IsAlgClosed.splits h).natDegree_eq_card_roots)

/-- **Main Theorem over `ℂ` (Abstract & Equation (1))**: for nonzero complex polynomials
`f, g : ℂ[X]` with `n = max (deg f) (deg g)`, the nullities of the Bezoutian `B` and resultant `R`
equal `deg gcd(f, g)` and the number of common complex zeros counting multiplicities. -/
theorem main_theorem_bezoutian_complex {n : ℕ} {f g : ℂ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hn : n = max f.natDegree g.natDegree) :
    matrixNullity (bezoutianMatrix n f g) = matrixNullity (resultantMatrix n f g) ∧
      matrixNullity (resultantMatrix n f g) = (EuclideanDomain.gcd f g).natDegree ∧
      (EuclideanDomain.gcd f g).natDegree = (f.roots ∩ g.roots).card := by
  classical
  obtain ⟨h1, h2⟩ := main_theorem_bezoutian (Or.inl hf0) hn
  exact ⟨h1, h2, natDegree_gcd_eq_card_roots_inter hf0 hg0⟩

end MultiplicationOperator

end Papers.arxiv_1208_2385

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Branko Ćurgus, Aad Dijksma, "A proof of the
   main theorem on Bezoutians", arXiv:1208.2385, https://arxiv.org/abs/1208.2385. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.Bezoutian
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Notation, Basic Matrices, and the Connection Between $R$ and $B$

This module formalizes Sections 1 and 2 of Branko Ćurgus and Aad Dijksma,
*A proof of the main theorem on Bezoutians* (`arXiv:1208.2385`):

* **Section 1**: The reverse identity matrix `Z` (`reverseIdentity`), nilpotent Jordan block `N`
  (`nilpotentJordan`), Hankel matrix `H_f` (`hankelMatrix`), Toeplitz matrix `T_f`
  (`toeplitzMatrix`), transpose relation Eq. (2) (`toeplitzMatrix_transpose`),
  commutativity identities Eq. (3) (`toeplitzMatrix_mul_comm`,
  `hankelMatrix_mul_reverseIdentity_mul_comm`), Vandermonde column vector `V_n(z)`
  (`vandermondeVec`), resultant matrix `R` Eq. (4) (`resultantBlockMatrix`,
  `resultantMatrix`), action on `V_{2n}(z)` Eq. (5) (`resultantMatrix_mulVec_vandermonde`),
  and the Bezoutian bilinear form `b(z, w) = V_n(z)ᵀ B V_n(w)` Eq. (6)
  (`bezoutianBilinear`, using the canonical carrier `Polynomial.bezoutianMatrix`).
* **Section 2**: The two bivariate representations of `(z^n - w^n) b(z, w)`, the symplectic
  relation Eq. (7) (`resultantBlockMatrix_symplectic_eq_bezoutian`,
  `resultantMatrix_symplectic_eq_bezoutian`), and the explicit Hankel--Toeplitz formula
  Eq. (8) `B = H_f T_g - H_g T_f = Bᵀ`
  (`bezoutianMatrix_eq_hankel_mul_toeplitz_sub_and_transpose`).
-/

public section

namespace Papers.arxiv_1208_2385

open Polynomial
open scoped Matrix

/-! ### Section 1: Notation and basic notions -/

section BasicMatrices

variable {R : Type*} [CommRing R]

/-- The `n × n` reverse identity (exchange) matrix `Z` with `1`s on the anti-diagonal and `0`s
elsewhere. -/
def reverseIdentity (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

/-- Definitional unfolding of `reverseIdentity`. -/
theorem reverseIdentity_def (n : ℕ) :
    (reverseIdentity n : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j : Fin n ↦ if i.rev = j then 1 else 0 := by rfl

/-- Entrywise evaluation of `reverseIdentity`. -/
@[simp]
theorem reverseIdentity_apply (n : ℕ) (i j : Fin n) :
    (reverseIdentity n : Matrix (Fin n) (Fin n) R) i j = if i.rev = j then 1 else 0 := by rfl

/-- The reverse identity matrix `Z` is symmetric: `Zᵀ = Z`. -/
@[simp]
theorem reverseIdentity_transpose (n : ℕ) :
    (reverseIdentity n : Matrix (Fin n) (Fin n) R)ᵀ = reverseIdentity n := by
  ext i j
  simp only [Matrix.transpose_apply, reverseIdentity_apply]
  have h : j.rev = i ↔ i.rev = j := ⟨fun h ↦ by rw [← h, Fin.rev_rev],
    fun h ↦ by rw [← h, Fin.rev_rev]⟩
  simp [h]

/-- Left multiplication by `Z` reverses the rows of a matrix. -/
@[simp]
theorem reverseIdentity_mul_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    ((reverseIdentity m : Matrix (Fin m) (Fin m) R) * A) i j = A i.rev j := by
  simp only [Matrix.mul_apply, reverseIdentity_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ i.rev) h

/-- Right multiplication by `Z` reverses the columns of a matrix. -/
@[simp]
theorem mul_reverseIdentity_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    (A * (reverseIdentity n : Matrix (Fin n) (Fin n) R)) i j = A i j.rev := by
  simp only [Matrix.mul_apply, reverseIdentity_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro k _ hk
    have hne : k.rev ≠ j := fun h ↦ hk (by rw [← h, Fin.rev_rev])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j.rev) h

/-- The reverse identity matrix `Z` is an involution: `Z * Z = I`. -/
@[simp]
theorem reverseIdentity_mul_self (n : ℕ) :
    (reverseIdentity n : Matrix (Fin n) (Fin n) R) * reverseIdentity n = 1 := by
  ext i j
  rw [reverseIdentity_mul_apply, reverseIdentity_apply, Fin.rev_rev, Matrix.one_apply]

/-- The reverse identity matrix `Z` is invertible over any commutative ring. -/
theorem isUnit_reverseIdentity (n : ℕ) :
    IsUnit (reverseIdentity n : Matrix (Fin n) (Fin n) R) :=
  ⟨⟨reverseIdentity n, reverseIdentity n,
    reverseIdentity_mul_self n, reverseIdentity_mul_self n⟩, rfl⟩

/-- Action of `Z` on a column vector reverses its entries. -/
@[simp]
theorem reverseIdentity_mulVec_apply {n : ℕ} (v : Fin n → R) (i : Fin n) :
    ((reverseIdentity n : Matrix (Fin n) (Fin n) R) *ᵥ v) i = v i.rev := by
  simp only [Matrix.mulVec, dotProduct, reverseIdentity_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ i.rev) h

/-- The `n × n` upper-triangular nilpotent Jordan block `N` with `1`s on the superdiagonal. -/
def nilpotentJordan (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Definitional unfolding of `nilpotentJordan`. -/
theorem nilpotentJordan_def (n : ℕ) :
    (nilpotentJordan n : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j : Fin n ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by rfl

/-- Entrywise evaluation of `nilpotentJordan`. -/
@[simp]
theorem nilpotentJordan_apply (n : ℕ) (i j : Fin n) :
    (nilpotentJordan n : Matrix (Fin n) (Fin n) R) i j =
      if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by rfl

/-- Entrywise formula for powers `N^k` of the nilpotent Jordan block. -/
theorem nilpotentJordan_pow_apply (n k : ℕ) (i j : Fin n) :
    ((nilpotentJordan n : Matrix (Fin n) (Fin n) R) ^ k) i j =
      if (i : ℕ) + k = (j : ℕ) then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, nilpotentJordan_apply]
    by_cases hlt : (i : ℕ) + k < n
    · let l : Fin n := ⟨(i : ℕ) + k, hlt⟩
      rw [Finset.sum_eq_single l]
      · simp [l, Nat.add_assoc]
      · intro r _ hr
        have hne : (i : ℕ) + k ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ l) h
    · have hne : (i : ℕ) + (k + 1) ≠ (j : ℕ) := by omega
      simp only [hne, ↓reduceIte]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have h1 : (i : ℕ) + k ≠ (r : ℕ) := by omega
        simp [h1]

/-- Entrywise formula for powers `(Nᵀ)^k` of the transposed nilpotent Jordan block. -/
theorem nilpotentJordan_transpose_pow_apply (n k : ℕ) (i j : Fin n) :
    (((nilpotentJordan n : Matrix (Fin n) (Fin n) R)ᵀ) ^ k) i j =
      if (j : ℕ) + k = (i : ℕ) then 1 else 0 := by
  rw [← Matrix.transpose_pow, Matrix.transpose_apply, nilpotentJordan_pow_apply]

/-- The `n × n` Hankel matrix `H_f` associated with a polynomial `f`, with `(i, j)`-entry
`f_{i + j + 1}` for `i + j < n` and `0` below the anti-diagonal. -/
def hankelMatrix (n : ℕ) (f : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + (j : ℕ) < n then f.coeff ((i : ℕ) + (j : ℕ) + 1) else 0

/-- Definitional unfolding of `hankelMatrix`. -/
theorem hankelMatrix_def (n : ℕ) (f : R[X]) :
    hankelMatrix n f =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) + (j : ℕ) < n then f.coeff ((i : ℕ) + (j : ℕ) + 1) else 0 := by rfl

/-- Entrywise evaluation of `hankelMatrix`. -/
@[simp]
theorem hankelMatrix_apply (n : ℕ) (f : R[X]) (i j : Fin n) :
    hankelMatrix n f i j =
      if (i : ℕ) + (j : ℕ) < n then f.coeff ((i : ℕ) + (j : ℕ) + 1) else 0 := by rfl

/-- When `f.natDegree ≤ n`, the entries of `H_f` are simply `f.coeff (i + j + 1)`. -/
theorem hankelMatrix_apply_of_natDegree_le {n : ℕ} {f : R[X]} (hf : f.natDegree ≤ n)
    (i j : Fin n) :
    hankelMatrix n f i j = f.coeff ((i : ℕ) + (j : ℕ) + 1) := by
  rw [hankelMatrix_apply]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Every Hankel matrix `H_f` is symmetric: `H_fᵀ = H_f`. -/
@[simp]
theorem hankelMatrix_transpose (n : ℕ) (f : R[X]) :
    (hankelMatrix n f)ᵀ = hankelMatrix n f := by
  ext i j
  simp only [Matrix.transpose_apply, hankelMatrix_apply, Nat.add_comm]

/-- `H_f` satisfies `Matrix.IsSymm`. -/
theorem isSymm_hankelMatrix (n : ℕ) (f : R[X]) : (hankelMatrix n f).IsSymm :=
  hankelMatrix_transpose n f

/-- Entrywise formula for the lower-triangular Toeplitz matrix `Z * H_f`. -/
theorem reverseIdentity_mul_hankelMatrix_apply (n : ℕ) (f : R[X]) (i j : Fin n) :
    ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * hankelMatrix n f) i j =
      if (j : ℕ) ≤ (i : ℕ) then f.coeff (n - ((i : ℕ) - (j : ℕ))) else 0 := by
  rw [reverseIdentity_mul_apply, hankelMatrix_apply, Fin.val_rev]
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · have hlt : n - ((i : ℕ) + 1) + (j : ℕ) < n := by omega
    simp only [hlt, h, ↓reduceIte]
    congr 1; omega
  · have hge : ¬ (n - ((i : ℕ) + 1) + (j : ℕ) < n) := by omega
    simp only [hge, h, ↓reduceIte]

/-- The `n × n` upper-triangular Toeplitz matrix `T_f` associated with a polynomial `f`,
with `(i, j)`-entry `f_{j - i}` for `i ≤ j` and `0` below the diagonal. -/
def toeplitzMatrix (n : ℕ) (f : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then f.coeff ((j : ℕ) - (i : ℕ)) else 0

/-- Definitional unfolding of `toeplitzMatrix`. -/
theorem toeplitzMatrix_def (n : ℕ) (f : R[X]) :
    toeplitzMatrix n f =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) ≤ (j : ℕ) then f.coeff ((j : ℕ) - (i : ℕ)) else 0 := by rfl

/-- Entrywise evaluation of `toeplitzMatrix`. -/
@[simp]
theorem toeplitzMatrix_apply (n : ℕ) (f : R[X]) (i j : Fin n) :
    toeplitzMatrix n f i j =
      if (i : ℕ) ≤ (j : ℕ) then f.coeff ((j : ℕ) - (i : ℕ)) else 0 := by rfl

/-- Entrywise formula for the Hankel matrix `Z * T_f`. -/
theorem reverseIdentity_mul_toeplitzMatrix_apply (n : ℕ) (f : R[X]) (i j : Fin n) :
    ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * toeplitzMatrix n f) i j =
      if n ≤ (i : ℕ) + (j : ℕ) + 1 then f.coeff ((i : ℕ) + (j : ℕ) + 1 - n) else 0 := by
  rw [reverseIdentity_mul_apply, toeplitzMatrix_apply, Fin.val_rev]
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  by_cases h : n ≤ (i : ℕ) + (j : ℕ) + 1
  · have hle : n - ((i : ℕ) + 1) ≤ (j : ℕ) := by omega
    simp only [hle, h, ↓reduceIte]
    congr 1; omega
  · have hgt : ¬ (n - ((i : ℕ) + 1) ≤ (j : ℕ)) := by omega
    simp only [hgt, h, ↓reduceIte]

/-- `Z * T_f` is a Hankel matrix and therefore symmetric: `(Z * T_f)ᵀ = Z * T_f`. -/
theorem reverseIdentity_mul_toeplitzMatrix_transpose (n : ℕ) (f : R[X]) :
    ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * toeplitzMatrix n f)ᵀ =
      reverseIdentity n * toeplitzMatrix n f := by
  ext i j
  rw [Matrix.transpose_apply, reverseIdentity_mul_toeplitzMatrix_apply,
    reverseIdentity_mul_toeplitzMatrix_apply, Nat.add_comm (j : ℕ) (i : ℕ)]

/-- **Equation (2)**: `T_fᵀ = Z * T_f * Z`. -/
theorem toeplitzMatrix_transpose (n : ℕ) (f : R[X]) :
    (toeplitzMatrix n f)ᵀ = reverseIdentity n * toeplitzMatrix n f * reverseIdentity n := by
  have h : (toeplitzMatrix n f)ᵀ * reverseIdentity n = reverseIdentity n * toeplitzMatrix n f := by
    calc (toeplitzMatrix n f)ᵀ * reverseIdentity n
        = (toeplitzMatrix n f)ᵀ * (reverseIdentity n)ᵀ := by rw [reverseIdentity_transpose]
      _ = (reverseIdentity n * toeplitzMatrix n f)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = reverseIdentity n * toeplitzMatrix n f :=
          reverseIdentity_mul_toeplitzMatrix_transpose n f
  calc (toeplitzMatrix n f)ᵀ
      = (toeplitzMatrix n f)ᵀ * (reverseIdentity n * reverseIdentity n) := by
          rw [reverseIdentity_mul_self, Matrix.mul_one]
    _ = ((toeplitzMatrix n f)ᵀ * reverseIdentity n) * reverseIdentity n :=
          (Matrix.mul_assoc _ _ _).symm
    _ = reverseIdentity n * toeplitzMatrix n f * reverseIdentity n := by rw [h]

/-- Upper-triangular Toeplitz matrix `T_f` as a polynomial in the nilpotent Jordan block `N`:
`T_f = ∑_{k=0}^{n-1} f_k N^k`. -/
theorem toeplitzMatrix_eq_sum_pow (n : ℕ) (f : R[X]) :
    toeplitzMatrix n f =
      ∑ k ∈ Finset.range n, f.coeff k • (nilpotentJordan n : Matrix (Fin n) (Fin n) R) ^ k := by
  ext i j
  simp only [toeplitzMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    nilpotentJordan_pow_apply]
  by_cases h : (i : ℕ) ≤ (j : ℕ)
  · simp only [h, ↓reduceIte]
    have hmem : (j : ℕ) - (i : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((j : ℕ) - (i : ℕ))]
    · have heq : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := by omega
      simp [heq]
    · intro k _ hk
      have hne : (i : ℕ) + k ≠ (j : ℕ) := by omega
      simp [hne]
    · intro hnot; exact absurd hmem hnot
  · simp only [h, ↓reduceIte]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      have hne : (i : ℕ) + k ≠ (j : ℕ) := by omega
      simp [hne]).symm

/-- Lower-triangular Toeplitz matrix `Z * H_f` as a polynomial in `Nᵀ`:
`Z * H_f = ∑_{k=0}^{n-1} f_{n-k} (Nᵀ)^k`. -/
theorem reverseIdentity_mul_hankelMatrix_eq_sum_pow (n : ℕ) (f : R[X]) :
    (reverseIdentity n : Matrix (Fin n) (Fin n) R) * hankelMatrix n f =
      ∑ k ∈ Finset.range n,
        f.coeff (n - k) • ((nilpotentJordan n : Matrix (Fin n) (Fin n) R)ᵀ) ^ k := by
  ext i j
  rw [reverseIdentity_mul_hankelMatrix_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    nilpotentJordan_transpose_pow_apply]
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · simp only [h, ↓reduceIte]
    have hmem : (i : ℕ) - (j : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((i : ℕ) - (j : ℕ))]
    · have heq : (j : ℕ) + ((i : ℕ) - (j : ℕ)) = (i : ℕ) := by omega
      simp [heq]
    · intro k _ hk
      have hne : (j : ℕ) + k ≠ (i : ℕ) := by omega
      simp [hne]
    · intro hnot; exact absurd hmem hnot
  · simp only [h, ↓reduceIte]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      have hne : (j : ℕ) + k ≠ (i : ℕ) := by omega
      simp [hne]).symm

private lemma sum_smul_pow_comm {A : Type*} [Ring A] [Algebra R A] (x : A) (n : ℕ)
    (a b : ℕ → R) :
    (∑ k ∈ Finset.range n, a k • x ^ k) * (∑ l ∈ Finset.range n, b l • x ^ l) =
      (∑ l ∈ Finset.range n, b l • x ^ l) * (∑ k ∈ Finset.range n, a k • x ^ k) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← pow_add,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm, Nat.add_comm]

/-- **Equation (3), first part**: upper-triangular Toeplitz matrices commute,
`T_f * T_g = T_g * T_f`. -/
theorem toeplitzMatrix_mul_comm (n : ℕ) (f g : R[X]) :
    toeplitzMatrix n f * toeplitzMatrix n g = toeplitzMatrix n g * toeplitzMatrix n f := by
  rw [toeplitzMatrix_eq_sum_pow n f, toeplitzMatrix_eq_sum_pow n g]
  exact sum_smul_pow_comm (nilpotentJordan n) n (fun k ↦ f.coeff k) (fun k ↦ g.coeff k)

/-- Lower-triangular Toeplitz matrices `Z * H_f` and `Z * H_g` commute:
`(Z * H_f) * (Z * H_g) = (Z * H_g) * (Z * H_f)`. -/
theorem reverseIdentity_mul_hankelMatrix_mul_comm (n : ℕ) (f g : R[X]) :
    (reverseIdentity n * hankelMatrix n f) * (reverseIdentity n * hankelMatrix n g) =
      (reverseIdentity n * hankelMatrix n g) * (reverseIdentity n * hankelMatrix n f) := by
  rw [reverseIdentity_mul_hankelMatrix_eq_sum_pow n f,
    reverseIdentity_mul_hankelMatrix_eq_sum_pow n g]
  exact sum_smul_pow_comm (nilpotentJordan n)ᵀ n
    (fun k ↦ f.coeff (n - k)) (fun k ↦ g.coeff (n - k))

/-- **Equation (3), second part**: `H_f * Z * H_g = H_g * Z * H_f`. -/
theorem hankelMatrix_mul_reverseIdentity_mul_comm (n : ℕ) (f g : R[X]) :
    hankelMatrix n f * reverseIdentity n * hankelMatrix n g =
      hankelMatrix n g * reverseIdentity n * hankelMatrix n f := by
  have h := congrArg (reverseIdentity n * ·) (reverseIdentity_mul_hankelMatrix_mul_comm n f g)
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (reverseIdentity n) (reverseIdentity n),
    reverseIdentity_mul_self, Matrix.one_mul] using h

/-- The Vandermonde column vector `V_n(z) = [1, z, ..., z^{n-1}]ᵀ`. -/
def vandermondeVec (n : ℕ) (z : R) : Fin n → R := fun i ↦ z ^ (i : ℕ)

/-- Definitional unfolding of `vandermondeVec`. -/
theorem vandermondeVec_def (n : ℕ) (z : R) :
    vandermondeVec n z = fun i : Fin n ↦ z ^ (i : ℕ) := by rfl

/-- Entrywise evaluation of `vandermondeVec`. -/
@[simp]
theorem vandermondeVec_apply (n : ℕ) (z : R) (i : Fin n) :
    vandermondeVec n z i = z ^ (i : ℕ) := by rfl

/-- **Equation (4)** (block form): the `2 × 2` block resultant matrix
`R = [[T_f, Z H_f], [T_g, Z H_g]]`. -/
def resultantBlockMatrix (n : ℕ) (f g : R[X]) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (toeplitzMatrix n f) (reverseIdentity n * hankelMatrix n f)
    (toeplitzMatrix n g) (reverseIdentity n * hankelMatrix n g)

/-- Definitional unfolding of `resultantBlockMatrix`. -/
theorem resultantBlockMatrix_def (n : ℕ) (f g : R[X]) :
    resultantBlockMatrix n f g =
      Matrix.fromBlocks (toeplitzMatrix n f) (reverseIdentity n * hankelMatrix n f)
        (toeplitzMatrix n g) (reverseIdentity n * hankelMatrix n g) := by rfl

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` concatenating two blocks of length `n`. -/
def finTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Value of `finTwoMulEquiv` on the left summand. -/
@[simp]
theorem finTwoMulEquiv_inl_val (n : ℕ) (i : Fin n) :
    ((finTwoMulEquiv n (Sum.inl i) : Fin (2 * n)) : ℕ) = (i : ℕ) := by
  simp [finTwoMulEquiv]

/-- Value of `finTwoMulEquiv` on the right summand. -/
@[simp]
theorem finTwoMulEquiv_inr_val (n : ℕ) (i : Fin n) :
    ((finTwoMulEquiv n (Sum.inr i) : Fin (2 * n)) : ℕ) = n + (i : ℕ) := by
  simp [finTwoMulEquiv, Nat.add_comm]

/-- **Equation (4)**: the `2n × 2n` resultant matrix `R` of `f` and `g`,
obtained by reindexing `resultantBlockMatrix` to `Fin (2 * n)`. -/
def resultantMatrix (n : ℕ) (f g : R[X]) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.reindex (finTwoMulEquiv n) (finTwoMulEquiv n) (resultantBlockMatrix n f g)

/-- Definitional unfolding of `resultantMatrix`. -/
theorem resultantMatrix_def (n : ℕ) (f g : R[X]) :
    resultantMatrix n f g =
      Matrix.reindex (finTwoMulEquiv n) (finTwoMulEquiv n) (resultantBlockMatrix n f g) := by rfl

/-- Splitting `V_{2n}(z)` along `finTwoMulEquiv n` gives `[V_n(z); z^n V_n(z)]`. -/
theorem vandermondeVec_two_mul_comp (n : ℕ) (z : R) :
    vandermondeVec (2 * n) z ∘ finTwoMulEquiv n =
      Sum.elim (vandermondeVec n z) (z ^ n • vandermondeVec n z) := by
  ext x
  cases x with
  | inl i => simp [vandermondeVec]
  | inr i => simp [vandermondeVec, pow_add]

private lemma toeplitz_add_reverseIdentity_hankel_mulVec {n : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ n) (z : R) :
    toeplitzMatrix n f *ᵥ vandermondeVec n z +
      ((reverseIdentity n : Matrix (Fin n) (Fin n) R) * hankelMatrix n f) *ᵥ
        (z ^ n • vandermondeVec n z) =
      f.eval z • vandermondeVec n z := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    toeplitzMatrix_apply, reverseIdentity_mul_hankelMatrix_apply, vandermondeVec_apply]
  set k : ℕ := (i : ℕ)
  have hk : k < n := i.isLt
  have hrange : ∀ (F : ℕ → R) (a b : ℕ), a + b = n →
      ∑ j ∈ Finset.range n, F j = (∑ j ∈ Finset.range a, F j) + ∑ j ∈ Finset.range b, F (a + j) :=
    fun F a b hab ↦ hab ▸ Finset.sum_range_add F a b
  have h1 : (∑ j : Fin n, (if k ≤ (j : ℕ) then f.coeff ((j : ℕ) - k) else 0) * z ^ (j : ℕ)) =
      z ^ k * ∑ r ∈ Finset.range (n - k), f.coeff r * z ^ r := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if k ≤ j then f.coeff (j - k) else 0) * z ^ j),
      Finset.mul_sum, hrange _ k (n - k) (by omega)]
    have hzero : (∑ j ∈ Finset.range k,
        (if k ≤ j then f.coeff (j - k) else 0) * z ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hlt : ¬ (k ≤ j) := by rw [Finset.mem_range] at hj; omega
        simp [hlt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hle : k ≤ k + r := Nat.le_add_right k r
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]; ring
  have h2 : (∑ j : Fin n,
      (if (j : ℕ) ≤ k then f.coeff (n - (k - (j : ℕ))) else 0) * (z ^ n * z ^ (j : ℕ))) =
      z ^ k * ∑ r ∈ Finset.range (k + 1), f.coeff (n - k + r) * z ^ (n - k + r) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ (if j ≤ k then f.coeff (n - (k - j)) else 0) * (z ^ n * z ^ j)),
      Finset.mul_sum, hrange _ (k + 1) (n - (k + 1)) (by omega)]
    have hzero : (∑ j ∈ Finset.range (n - (k + 1)),
        (if k + 1 + j ≤ k then f.coeff (n - (k - (k + 1 + j))) else 0) *
          (z ^ n * z ^ (k + 1 + j))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hgt : ¬ (k + 1 + j ≤ k) := by omega
        simp [hgt]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hle : r ≤ k := by omega
    simp only [hle, ↓reduceIte]
    have hidx : n - (k - r) = n - k + r := by omega
    have hpow : z ^ k * z ^ (n - k + r) = z ^ n * z ^ r := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hidx]
    calc f.coeff (n - k + r) * (z ^ n * z ^ r)
        = f.coeff (n - k + r) * (z ^ k * z ^ (n - k + r)) := by rw [hpow]
      _ = z ^ k * (f.coeff (n - k + r) * z ^ (n - k + r)) := by ring
  rw [h1, h2, ← mul_add, ← Finset.sum_range_add (fun r ↦ f.coeff r * z ^ r) (n - k) (k + 1)]
  rw [show n - k + (k + 1) = n + 1 by omega, ← eval_eq_sum_range' (Nat.lt_succ_of_le hf) z,
    mul_comm]

/-- **Equation (5)** (block form):
`R * [V_n(z); z^n V_n(z)] = [f(z) V_n(z); g(z) V_n(z)]`. -/
theorem resultantBlockMatrix_mulVec_vandermonde {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (z : R) :
    resultantBlockMatrix n f g *ᵥ Sum.elim (vandermondeVec n z) (z ^ n • vandermondeVec n z) =
      Sum.elim (f.eval z • vandermondeVec n z) (g.eval z • vandermondeVec n z) := by
  simp only [resultantBlockMatrix, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    toeplitz_add_reverseIdentity_hankel_mulVec hf z,
    toeplitz_add_reverseIdentity_hankel_mulVec hg z]

/-- **Equation (5)**: the action of the `2n × 2n` resultant matrix `R` on
`V_{2n}(z)` is `[f(z) V_n(z); g(z) V_n(z)]`. -/
theorem resultantMatrix_mulVec_vandermonde {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (z : R) :
    (resultantMatrix n f g *ᵥ vandermondeVec (2 * n) z) ∘ finTwoMulEquiv n =
      Sum.elim (f.eval z • vandermondeVec n z) (g.eval z • vandermondeVec n z) := by
  ext x
  rw [Function.comp_apply, resultantMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    ← resultantBlockMatrix_mulVec_vandermonde hf hg z, ← vandermondeVec_two_mul_comp n z]
  simp

/-- **Equation (6)**: the Bezoutian bilinear form
`b(z, w) = V_n(z)ᵀ B V_n(w)` associated with the canonical Bezoutian matrix
`Polynomial.bezoutianMatrix n f g`. -/
def bezoutianBilinear (n : ℕ) (f g : R[X]) (z w : R) : R :=
  vandermondeVec n z ⬝ᵥ (bezoutianMatrix n f g *ᵥ vandermondeVec n w)

/-- Definitional unfolding of `bezoutianBilinear`. -/
theorem bezoutianBilinear_def (n : ℕ) (f g : R[X]) (z w : R) :
    bezoutianBilinear n f g z w =
      vandermondeVec n z ⬝ᵥ (bezoutianMatrix n f g *ᵥ vandermondeVec n w) := by rfl

/-- Fundamental defining relation for `b(z, w)`:
`(z - w) * b(z, w) = f(z) g(w) - f(w) g(z)` for all `z, w ∈ R`. -/
theorem sub_mul_bezoutianBilinear {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (z w : R) :
    (z - w) * bezoutianBilinear n f g z w = f.eval z * g.eval w - f.eval w * g.eval z := by
  rw [bezoutianBilinear_def, vandermondeVec_def, vandermondeVec_def,
    dotProduct_bezoutianMatrix_mulVec_pow_mul_sub hf hg z w, mul_comm (g.eval z) (f.eval w)]

end BasicMatrices

/-! ### Section 2: A connection between $R$ and $B$ -/

section ConnectionRandB

variable {R : Type*} [CommRing R]

private lemma sum_elim_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (u₁ v₁ : m → R) (u₂ v₂ : n → R) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Standard geometric sum identity in Vandermonde form:
`z^n - w^n = (z - w) V_n(z)ᵀ Z V_n(w)`. -/
theorem pow_sub_pow_eq_sub_mul_vandermonde_reverseIdentity (n : ℕ) (z w : R) :
    z ^ n - w ^ n =
      (z - w) * (vandermondeVec n z ⬝ᵥ (reverseIdentity n *ᵥ vandermondeVec n w)) := by
  have hsum : vandermondeVec n z ⬝ᵥ (reverseIdentity n *ᵥ vandermondeVec n w) =
      ∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j) := by
    simp only [dotProduct, reverseIdentity_mulVec_apply, vandermondeVec_apply, Fin.val_rev]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j * w ^ (n - (j + 1))) n]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.sub_add_eq, Nat.sub_right_comm]
  rw [hsum, mul_comm (z - w)]
  exact (geom_sum₂_mul z w n).symm

/-- The `2n × 2n` skew-symmetric reverse-identity block matrix `[[0, Z], [-Z, 0]]`. -/
def symplecticReverseBlock (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 (reverseIdentity n) (-reverseIdentity n) 0

/-- Definitional unfolding of `symplecticReverseBlock`. -/
theorem symplecticReverseBlock_def (n : ℕ) :
    (symplecticReverseBlock n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.fromBlocks 0 (reverseIdentity n) (-reverseIdentity n) 0 := by rfl

/-- The `2n × 2n` skew-symmetric Bezoutian block matrix `[[0, -B], [B, 0]]`. -/
def bezoutianSkewBlock (n : ℕ) (f g : R[X]) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 (-bezoutianMatrix n f g) (bezoutianMatrix n f g) 0

/-- Definitional unfolding of `bezoutianSkewBlock`. -/
theorem bezoutianSkewBlock_def (n : ℕ) (f g : R[X]) :
    bezoutianSkewBlock n f g =
      Matrix.fromBlocks 0 (-bezoutianMatrix n f g) (bezoutianMatrix n f g) 0 := by rfl

/-- Reindexed `2n × 2n` matrix `[[0, Z], [-Z, 0]]`. -/
def symplecticReverseMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.reindex (finTwoMulEquiv n) (finTwoMulEquiv n) (symplecticReverseBlock n)

/-- Reindexed `2n × 2n` matrix `[[0, -B], [B, 0]]`. -/
def bezoutianSkewMatrix (n : ℕ) (f g : R[X]) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.reindex (finTwoMulEquiv n) (finTwoMulEquiv n) (bezoutianSkewBlock n f g)

/-- First bivariate representation of `(z^n - w^n) b(z, w)` via `Rᵀ [[0, Z], [-Z, 0]] R`. -/
theorem pow_sub_pow_mul_bezoutianBilinear_eq_resultant {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (z w : R) :
    (z ^ n - w ^ n) * bezoutianBilinear n f g z w =
      Sum.elim (vandermondeVec n z) (z ^ n • vandermondeVec n z) ⬝ᵥ
        (((resultantBlockMatrix n f g)ᵀ * symplecticReverseBlock n * resultantBlockMatrix n f g) *ᵥ
          Sum.elim (vandermondeVec n w) (w ^ n • vandermondeVec n w)) := by
  have h1 : (z ^ n - w ^ n) * bezoutianBilinear n f g z w =
      (f.eval z * g.eval w - f.eval w * g.eval z) *
        (vandermondeVec n z ⬝ᵥ (reverseIdentity n *ᵥ vandermondeVec n w)) := by
    rw [pow_sub_pow_eq_sub_mul_vandermonde_reverseIdentity n z w,
      mul_right_comm, sub_mul_bezoutianBilinear hf hg z w]
  rw [h1]
  have h2 : Sum.elim (vandermondeVec n z) (z ^ n • vandermondeVec n z) ⬝ᵥ
      (((resultantBlockMatrix n f g)ᵀ * symplecticReverseBlock n * resultantBlockMatrix n f g) *ᵥ
        Sum.elim (vandermondeVec n w) (w ^ n • vandermondeVec n w)) =
      Sum.elim (f.eval z • vandermondeVec n z) (g.eval z • vandermondeVec n z) ⬝ᵥ
        (symplecticReverseBlock n *ᵥ
          Sum.elim (f.eval w • vandermondeVec n w) (g.eval w • vandermondeVec n w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      resultantBlockMatrix_mulVec_vandermonde hf hg z,
      resultantBlockMatrix_mulVec_vandermonde hf hg w]
  rw [h2, symplecticReverseBlock, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, smul_zero, zero_add, add_zero, Matrix.neg_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_neg, smul_eq_mul]
  ring

/-- Second bivariate representation of `(z^n - w^n) b(z, w)` via `[[0, -B], [B, 0]]`. -/
theorem pow_sub_pow_mul_bezoutianBilinear_eq_skewBlock (n : ℕ) (f g : R[X]) (z w : R) :
    (z ^ n - w ^ n) * bezoutianBilinear n f g z w =
      Sum.elim (vandermondeVec n z) (z ^ n • vandermondeVec n z) ⬝ᵥ
        (bezoutianSkewBlock n f g *ᵥ
          Sum.elim (vandermondeVec n w) (w ^ n • vandermondeVec n w)) := by
  rw [bezoutianSkewBlock, Matrix.fromBlocks_mulVec, bezoutianBilinear_def]
  simp only [Matrix.zero_mulVec, smul_zero, zero_add, add_zero, Matrix.neg_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_neg, smul_eq_mul]
  ring

private lemma coeff_of_vandermonde_bilinear_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    ∀ i j : Fin m,
      ((vandermondeVec m (X : R[X][X]) ⬝ᵥ
        (A.map (C.comp C) *ᵥ vandermondeVec m (C (X : R[X])))).coeff (i : ℕ)).coeff (j : ℕ) =
      A i j := by
  intro i j
  simp only [dotProduct, Matrix.mulVec, vandermondeVec_apply, Matrix.map_apply,
    RingHom.comp_apply, Finset.mul_sum]
  change (lcoeff R (j : ℕ)) ((lcoeff R[X] (i : ℕ)) _) = A i j
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · rw [map_sum, map_sum, Finset.sum_eq_single j]
    · simp only [lcoeff_apply, ← C_pow, ← C_mul]
      have h1 : (X ^ (i : ℕ) * C (C (A i j) * X ^ (j : ℕ))).coeff (i : ℕ) =
          C (A i j) * X ^ (j : ℕ) := by
        rw [mul_comm, coeff_C_mul_X_pow]; simp
      rw [h1, coeff_C_mul_X_pow]; simp
    · intro k _ hk
      simp only [lcoeff_apply, ← C_pow, ← C_mul]
      have h1 : (X ^ (i : ℕ) * C (C (A i k) * X ^ (k : ℕ))).coeff (i : ℕ) =
          C (A i k) * X ^ (k : ℕ) := by
        rw [mul_comm, coeff_C_mul_X_pow]; simp
      have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
      rw [h1, coeff_C_mul_X_pow]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro l _ hl
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp only [lcoeff_apply, ← C_pow, ← C_mul]
      have hne : (i : ℕ) ≠ (l : ℕ) := fun h ↦ hl (Fin.ext h.symm)
      have h1 : (X ^ (l : ℕ) * C (C (A l k) * X ^ (k : ℕ))).coeff (i : ℕ) = 0 := by
        rw [mul_comm, coeff_C_mul_X_pow]; simp [hne]
      rw [h1, coeff_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Over any infinite integral domain (such as `ℂ`), a matrix `A` is uniquely determined by its
Vandermonde bilinear form `(z, w) ↦ V_m(z)ᵀ A V_m(w)`. -/
theorem matrix_eq_of_vandermonde_bilinear_eq {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {m : ℕ} {A A' : Matrix (Fin m) (Fin m) K}
    (h : ∀ z w : K, vandermondeVec m z ⬝ᵥ (A *ᵥ vandermondeVec m w) =
      vandermondeVec m z ⬝ᵥ (A' *ᵥ vandermondeVec m w)) :
    A = A' := by
  ext i j
  have hcol : ∀ w : K, (A *ᵥ vandermondeVec m w) i = (A' *ᵥ vandermondeVec m w) i := by
    intro w
    let P : K[X] := ∑ l : Fin m, C ((A *ᵥ vandermondeVec m w) l - (A' *ᵥ vandermondeVec m w) l) *
      X ^ (l : ℕ)
    have hP0 : ∀ z : K, P.eval z = 0 := by
      intro z
      have hz := h z w
      change evalRingHom z P = 0
      simp only [P, map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
      simp only [dotProduct, vandermondeVec_apply] at hz
      have hsub : (∑ l : Fin m, ((A *ᵥ vandermondeVec m w) l - (A' *ᵥ vandermondeVec m w) l) *
          z ^ (l : ℕ)) =
          (∑ l : Fin m, z ^ (l : ℕ) * (A *ᵥ vandermondeVec m w) l) -
            ∑ l : Fin m, z ^ (l : ℕ) * (A' *ᵥ vandermondeVec m w) l := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsub, hz, sub_self]
    have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
      (Set.infinite_univ.mono fun _ _ ↦ hP0 _)
    have hcoeff : lcoeff K (i : ℕ) P = 0 := by rw [hP, map_zero]
    rw [map_sum] at hcoeff
    simp only [lcoeff_apply, coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact sub_eq_zero.mp hcoeff
    · intro l _ hl
      have hne : (i : ℕ) ≠ (l : ℕ) := fun h ↦ hl (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  let Q : K[X] := ∑ k : Fin m, C (A i k - A' i k) * X ^ (k : ℕ)
  have hQ0 : ∀ w : K, Q.eval w = 0 := by
    intro w
    have hw := hcol w
    change evalRingHom w Q = 0
    simp only [Q, map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
    simp only [Matrix.mulVec, dotProduct, vandermondeVec_apply] at hw
    have hsub : (∑ k : Fin m, (A i k - A' i k) * w ^ (k : ℕ)) =
        (∑ k : Fin m, A i k * w ^ (k : ℕ)) - ∑ k : Fin m, A' i k * w ^ (k : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub, hw, sub_self]
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
    (Set.infinite_univ.mono fun _ _ ↦ hQ0 _)
  have hcoeff : lcoeff K (j : ℕ) Q = 0 := by rw [hQ, map_zero]
  rw [map_sum] at hcoeff
  simp only [lcoeff_apply, coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    exact sub_eq_zero.mp hcoeff
  · intro k _ hk
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

private lemma reverseIdentity_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    (reverseIdentity n : Matrix (Fin n) (Fin n) R).map φ = reverseIdentity n := by
  ext i j
  simp only [Matrix.map_apply, reverseIdentity_apply]
  split_ifs <;> simp

private lemma hankelMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X]) :
    (hankelMatrix n f).map φ = hankelMatrix n (f.map φ) := by
  ext i j
  simp only [Matrix.map_apply, hankelMatrix_apply, coeff_map]
  split_ifs <;> simp

private lemma toeplitzMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X]) :
    (toeplitzMatrix n f).map φ = toeplitzMatrix n (f.map φ) := by
  ext i j
  simp only [Matrix.map_apply, toeplitzMatrix_apply, coeff_map]
  split_ifs <;> simp

private lemma resultantBlockMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ)
    (f g : R[X]) :
    (resultantBlockMatrix n f g).map φ = resultantBlockMatrix n (f.map φ) (g.map φ) := by
  rw [resultantBlockMatrix, resultantBlockMatrix, Matrix.fromBlocks_map,
    toeplitzMatrix_map, toeplitzMatrix_map, Matrix.map_mul, Matrix.map_mul,
    reverseIdentity_map, hankelMatrix_map, hankelMatrix_map]

private lemma symplecticReverseBlock_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    (symplecticReverseBlock n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).map φ =
      symplecticReverseBlock n := by
  rw [symplecticReverseBlock, symplecticReverseBlock, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero φ), Matrix.map_neg _ (map_neg φ), reverseIdentity_map]

private lemma bezoutianSkewBlock_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ)
    (f g : R[X]) :
    (bezoutianSkewBlock n f g).map φ = bezoutianSkewBlock n (f.map φ) (g.map φ) := by
  rw [bezoutianSkewBlock, bezoutianSkewBlock, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero φ), Matrix.map_neg _ (map_neg φ), bezoutianMatrix_map]

private lemma reindex_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : Matrix m m R) (u v : n → R) :
    u ⬝ᵥ (Matrix.reindex e e M *ᵥ v) = (u ∘ e) ⬝ᵥ (M *ᵥ (v ∘ e)) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [dotProduct]
  exact (Fintype.sum_equiv e _ _ fun i ↦ by simp).symm

private lemma reindex_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M N : Matrix m m R) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma map_reindex_eq {S : Type*} [CommRing S] {m n : Type*}
    (φ : R →+* S) (e : m ≃ n) (M : Matrix m m R) :
    (Matrix.reindex e e M).map φ = Matrix.reindex e e (M.map φ) := rfl

/-- **Equation (7)** (block form):
`Rᵀ [[0, Z], [-Z, 0]] R = [[0, -B], [B, 0]]` over any commutative ring `R`. -/
theorem resultantBlockMatrix_symplectic_eq_bezoutian {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (resultantBlockMatrix n f g)ᵀ * symplecticReverseBlock n * resultantBlockMatrix n f g =
      bezoutianSkewBlock n f g := by
  let e := finTwoMulEquiv n
  suffices hre : Matrix.reindex e e
      ((resultantBlockMatrix n f g)ᵀ * symplecticReverseBlock n * resultantBlockMatrix n f g) =
      Matrix.reindex e e (bezoutianSkewBlock n f g) by
    exact (Matrix.reindex e e).injective hre
  let φ : R →+* R[X][X] := C.comp C
  set A : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    Matrix.reindex e e
      ((resultantBlockMatrix n f g)ᵀ * symplecticReverseBlock n * resultantBlockMatrix n f g)
  set A' : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    Matrix.reindex e e (bezoutianSkewBlock n f g)
  have hfφ : (f.map φ).natDegree ≤ n := natDegree_map_le.trans hf
  have hgφ : (g.map φ).natDegree ≤ n := natDegree_map_le.trans hg
  have h1 := pow_sub_pow_mul_bezoutianBilinear_eq_resultant hfφ hgφ
    (X : R[X][X]) (C (X : R[X]))
  have h2 := pow_sub_pow_mul_bezoutianBilinear_eq_skewBlock n (f.map φ) (g.map φ)
    (X : R[X][X]) (C (X : R[X]))
  have heq : vandermondeVec (2 * n) (X : R[X][X]) ⬝ᵥ
      (A.map φ *ᵥ vandermondeVec (2 * n) (C (X : R[X]))) =
      vandermondeVec (2 * n) (X : R[X][X]) ⬝ᵥ
      (A'.map φ *ᵥ vandermondeVec (2 * n) (C (X : R[X]))) := by
    have hA : A.map φ = Matrix.reindex e e
        ((resultantBlockMatrix n (f.map φ) (g.map φ))ᵀ * symplecticReverseBlock n *
          resultantBlockMatrix n (f.map φ) (g.map φ)) := by
      rw [show A = Matrix.reindex e e _ from rfl, map_reindex_eq, Matrix.map_mul, Matrix.map_mul,
        Matrix.transpose_map, resultantBlockMatrix_map, symplecticReverseBlock_map]
    have hA' : A'.map φ = Matrix.reindex e e (bezoutianSkewBlock n (f.map φ) (g.map φ)) := by
      rw [show A' = Matrix.reindex e e _ from rfl, map_reindex_eq, bezoutianSkewBlock_map]
    rw [hA, hA', reindex_dotProduct_mulVec, reindex_dotProduct_mulVec,
      vandermondeVec_two_mul_comp, vandermondeVec_two_mul_comp, ← h1, h2]
  ext i j
  rw [← coeff_of_vandermonde_bilinear_eq A i j, ← coeff_of_vandermonde_bilinear_eq A' i j, heq]

/-- **Equation (7)** (`2n × 2n` matrix form):
`Rᵀ [[0, Z], [-Z, 0]] R = [[0, -B], [B, 0]]`. -/
theorem resultantMatrix_symplectic_eq_bezoutian {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (resultantMatrix n f g)ᵀ * symplecticReverseMatrix n * resultantMatrix n f g =
      bezoutianSkewMatrix n f g := by
  simp only [resultantMatrix, symplecticReverseMatrix, bezoutianSkewMatrix]
  rw [Matrix.transpose_reindex, reindex_mul_eq, reindex_mul_eq,
    resultantBlockMatrix_symplectic_eq_bezoutian hf hg]

/-- Direct block expansion of `Rᵀ [[0, Z], [-Z, 0]] R` using Eq. (2) and Eq. (3)
(Section 2, lines 284--305). -/
theorem resultantBlockMatrix_symplectic_eq_hankel_toeplitz (n : ℕ) (f g : R[X]) :
    (resultantBlockMatrix n f g)ᵀ * symplecticReverseBlock n * resultantBlockMatrix n f g =
      Matrix.fromBlocks 0
        (-(hankelMatrix n f * toeplitzMatrix n g - hankelMatrix n g * toeplitzMatrix n f)ᵀ)
        (hankelMatrix n f * toeplitzMatrix n g - hankelMatrix n g * toeplitzMatrix n f) 0 := by
  rw [resultantBlockMatrix, symplecticReverseBlock, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.transpose_mul, hankelMatrix_transpose, reverseIdentity_transpose,
    toeplitzMatrix_transpose]
  have hZZ : ∀ (M : Matrix (Fin n) (Fin n) R),
      reverseIdentity n * (reverseIdentity n * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, reverseIdentity_mul_self, Matrix.one_mul]
  congr 1
  · -- (1, 1) block: Z T_f T_g - Z T_g T_f = 0
    simp only [Matrix.mul_assoc, hZZ]
    rw [toeplitzMatrix_mul_comm n g f, neg_add_cancel]
  · -- (1, 2) block: -(H_f T_g - H_g T_f)ᵀ
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hankelMatrix_transpose, hankelMatrix_transpose,
      toeplitzMatrix_transpose, toeplitzMatrix_transpose]
    simp only [Matrix.mul_assoc, hZZ, sub_eq_add_neg]
    abel
  · -- (2, 1) block: H_f T_g - H_g T_f
    simp only [Matrix.mul_assoc, hZZ, sub_eq_add_neg, add_comm]
  · -- (2, 2) block: H_f Z H_g - H_g Z H_f = 0
    have hcom := hankelMatrix_mul_reverseIdentity_mul_comm n f g
    simp only [Matrix.mul_assoc, hZZ]
    rw [← Matrix.mul_assoc (hankelMatrix n g), ← Matrix.mul_assoc (hankelMatrix n f), hcom,
      neg_add_cancel]

/-- **Equation (8)**: the Bezoutian matrix is given explicitly by
`B = H_f T_g - H_g T_f`. -/
theorem bezoutianMatrix_eq_hankel_mul_toeplitz_sub {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    bezoutianMatrix n f g =
      hankelMatrix n f * toeplitzMatrix n g - hankelMatrix n g * toeplitzMatrix n f := by
  have heq := (resultantBlockMatrix_symplectic_eq_bezoutian hf hg).symm.trans
    (resultantBlockMatrix_symplectic_eq_hankel_toeplitz n f g)
  rw [bezoutianSkewBlock] at heq
  exact (Matrix.fromBlocks_inj.mp heq).2.2.1

/-- **Equation (8)** (full statement): `B = H_f T_g - H_g T_f = Bᵀ`. -/
theorem bezoutianMatrix_eq_hankel_mul_toeplitz_sub_and_transpose {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    bezoutianMatrix n f g =
      hankelMatrix n f * toeplitzMatrix n g - hankelMatrix n g * toeplitzMatrix n f ∧
      hankelMatrix n f * toeplitzMatrix n g - hankelMatrix n g * toeplitzMatrix n f =
        (bezoutianMatrix n f g)ᵀ := by
  have heq := (resultantBlockMatrix_symplectic_eq_bezoutian hf hg).symm.trans
    (resultantBlockMatrix_symplectic_eq_hankel_toeplitz n f g)
  rw [bezoutianSkewBlock] at heq
  have h21 : bezoutianMatrix n f g =
      hankelMatrix n f * toeplitzMatrix n g - hankelMatrix n g * toeplitzMatrix n f :=
    (Matrix.fromBlocks_inj.mp heq).2.2.1
  have h12 : -bezoutianMatrix n f g =
      -(hankelMatrix n f * toeplitzMatrix n g - hankelMatrix n g * toeplitzMatrix n f)ᵀ :=
    (Matrix.fromBlocks_inj.mp heq).2.1
  have hsym := neg_inj.mp h12
  refine ⟨h21, ?_⟩
  rw [← h21] at hsym ⊢
  exact hsym

end ConnectionRandB

end Papers.arxiv_1208_2385

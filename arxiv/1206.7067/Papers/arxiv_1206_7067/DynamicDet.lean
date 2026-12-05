module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vissarion Fisikopoulos, Luis Peñaranda,
   "Faster Geometric Algorithms via Dynamic Determinant Computation", arXiv:1206.7067,
   https://arxiv.org/abs/1206.7067, DOI: https://doi.org/10.1016/j.comgeo.2015.12.001. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.DeterminantDeriv
import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Dynamic Determinant Computations (Section 2 of `arXiv:1206.7067`)

This module formalizes Section 2 of Fisikopoulos–Peñaranda (`arXiv:1206.7067`,
*Faster Geometric Algorithms via Dynamic Determinant Computation*), establishing:

1. **Exact algebraic update identities** for replacing column `i` of a square matrix `A` by `u`:
   - Eq. (1) (`eq:inv`): Sherman–Morrison column-update inverse formula (`inv_updateCol`).
   - Eq. (2) (`eq:detA`): Matrix determinant lemma column update (`det_updateCol_inv`).
   - Eq. (3) (`eq:adj_ring`) & exact division over rings (`det_smul_adjugate_updateCol`,
     `det_dvd_adjugateUpdateNumerator`, `adjugate_updateCol_int_mod_zero`,
     `adjugate_updateCol_int_ediv`, `adjugate_updateCol_field`).
   - Eq. (4) (`eq:detA_ring`): Ring determinant column update via adjugate
     (`det_updateCol_adjugate`, `det_updateCol_adjugate_eq_mulVec`).
2. **Exact arithmetic-query algorithms** (`Cslib.FreeM`) for `dyn_inv`, `dyn_adj`, determinant-only
   queries, and concrete Gauss–Jordan preprocessing (`gaussPreprocProg`), with structural
   operation counts via `Cslib.FreeM.countQueries`.
3. **Proposition 1 (`dynamic_det`)**: dynamic determinant computation in `O(d^ω)` preprocessing
   (parametric in any static `O(d^ω)` solver, and unconditionally with `ω = 3` via Gauss–Jordan)
   and `O(d^2)` arithmetic operations per non-singular one-column update (`O(d)` for
   determinant-only queries), valid across arbitrary finite sequences of non-singular updates.
-/

public section

namespace Papers.arxiv_1206_7067

open Matrix Cslib
open scoped Matrix

/-! ## 1. Algebraic Identities for One-Column Updates (Eqs. 1–4) -/

section ColumnUpdateAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- Replacing column `i` of `A` by `u` equals the rank-one perturbation
`A + (u - col_i(A)) e_i^T`. -/
theorem updateCol_eq_add_vecMulVec {R : Type*} [Ring R]
    (A : Matrix n n R) (i : n) (u : n → R) :
    A.updateCol i u = A + vecMulVec (u - fun r ↦ A r i) (Pi.single i 1) := by
  ext r c
  by_cases h : c = i
  · subst h
    simp [Matrix.updateCol_self, vecMulVec_apply]
  · simp [Matrix.updateCol_ne h, vecMulVec_apply, Pi.single_eq_of_ne h]

/-- Simplification of the Sherman–Morrison denominator for a column update:
`1 + e_i^T A⁻¹ (u - col_i(A)) = (A⁻¹ *ᵥ u) i`. -/
theorem one_add_single_dot_inv_mulVec_sub_col {R : Type*} [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (i : n) (u : n → R) :
    1 + Pi.single i (1 : R) ⬝ᵥ (A⁻¹ *ᵥ (u - fun r ↦ A r i)) = (A⁻¹ *ᵥ u) i := by
  have hinvA : A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA)
  have hcol : (A⁻¹ *ᵥ fun r ↦ A r i) i = 1 := by
    have hmul := congrFun (congrFun hinvA i) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul
  rw [single_dotProduct, one_mul, mulVec_sub, Pi.sub_apply, hcol]
  ring

/-- Simplification of the adjugate determinant update for a column replacement:
`det(A) + e_i^T A^{adj} (u - col_i(A)) = (A^{adj} *ᵥ u) i`. -/
theorem det_add_single_dot_adjugate_mulVec_sub_col {R : Type*} [CommRing R]
    (A : Matrix n n R) (i : n) (u : n → R) :
    A.det + Pi.single i (1 : R) ⬝ᵥ (A.adjugate *ᵥ (u - fun r ↦ A r i)) = (A.adjugate *ᵥ u) i := by
  have hcol : (A.adjugate *ᵥ fun r ↦ A r i) i = A.det := by
    have hmul := congrFun (congrFun (adjugate_mul A) i) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul
  rw [single_dotProduct, one_mul, mulVec_sub, Pi.sub_apply, hcol]
  ring

/-- **Equation (2) (`eq:detA`, Matrix Determinant Lemma for column updates)**:
over any commutative ring `R`, if `A` is invertible then
`det(A') = (1 + e_i^T A⁻¹ (u - (A)_i)) * det(A)`. -/
theorem det_updateCol_inv {R : Type*} [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (i : n) (u : n → R) :
    (A.updateCol i u).det =
      (1 + Pi.single i (1 : R) ⬝ᵥ (A⁻¹ *ᵥ (u - fun r ↦ A r i))) * A.det := by
  rw [updateCol_eq_add_vecMulVec, Matrix.det_add_vecMulVec hA, mul_comm]

/-- Simplified form of Equation (2): `det(A') = (A⁻¹ *ᵥ u) i * det(A)`. -/
private theorem det_updateCol_inv_eq_mulVec {R : Type*} [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (i : n) (u : n → R) :
    (A.updateCol i u).det = (A⁻¹ *ᵥ u) i * A.det := by
  rw [det_updateCol_inv hA, one_add_single_dot_inv_mulVec_sub_col hA]

/-- Invertibility criterion for a column update over a field `K`. -/
private theorem isUnit_updateCol_iff {K : Type*} [Field K]
    {A : Matrix n n K} (hA : IsUnit A) (i : n) (u : n → K) :
    IsUnit (A.updateCol i u) ↔
      1 + Pi.single i (1 : K) ⬝ᵥ (A⁻¹ *ᵥ (u - fun r ↦ A r i)) ≠ 0 := by
  rw [updateCol_eq_add_vecMulVec, Matrix.sherman_morrison_isUnit_iff hA]

/-- Simplified invertibility criterion for a column update over a field `K`:
`A'` is invertible iff `(A⁻¹ *ᵥ u) i ≠ 0`. -/
private theorem isUnit_updateCol_iff_mulVec_ne_zero {K : Type*} [Field K]
    {A : Matrix n n K} (hA : IsUnit A) (i : n) (u : n → K) :
    IsUnit (A.updateCol i u) ↔ (A⁻¹ *ᵥ u) i ≠ 0 := by
  rw [isUnit_updateCol_iff hA, one_add_single_dot_inv_mulVec_sub_col hA]

/-- **Equation (1) (`eq:inv`, Sherman–Morrison formula for column updates)** over a field `K`:
`A'⁻¹ = A⁻¹ - (1 + e_i^T A⁻¹ (u - (A)_i))⁻¹ • (A⁻¹ (u - (A)_i)) (e_i^T A⁻¹)`. -/
theorem inv_updateCol {K : Type*} [Field K]
    {A : Matrix n n K} (hA : IsUnit A) {i : n} {u : n → K}
    (hA' : IsUnit (A.updateCol i u)) :
    (A.updateCol i u)⁻¹ =
      A⁻¹ - (1 + Pi.single i (1 : K) ⬝ᵥ (A⁻¹ *ᵥ (u - fun r ↦ A r i)))⁻¹ •
        vecMulVec (A⁻¹ *ᵥ (u - fun r ↦ A r i)) (Pi.single i (1 : K) ᵥ* A⁻¹) := by
  rw [updateCol_eq_add_vecMulVec] at hA' ⊢
  exact Matrix.sherman_morrison_inv_of_isUnit hA hA'

/-- Simplified form of Equation (1) using `A⁻¹ *ᵥ u - e_i` and denominator `(A⁻¹ *ᵥ u) i`. -/
theorem inv_updateCol_eq_sub_single {K : Type*} [Field K]
    {A : Matrix n n K} (hA : IsUnit A) {i : n} {u : n → K}
    (hA' : IsUnit (A.updateCol i u)) :
    (A.updateCol i u)⁻¹ =
      A⁻¹ - ((A⁻¹ *ᵥ u) i)⁻¹ •
        vecMulVec (A⁻¹ *ᵥ u - Pi.single i 1) (A⁻¹ i) := by
  rw [inv_updateCol hA hA', one_add_single_dot_inv_mulVec_sub_col hA]
  have hinvA : A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA)
  have hcol : A⁻¹ *ᵥ (fun r ↦ A r i) = Pi.single i (1 : K) := by
    ext r
    have hmul := congrFun (congrFun hinvA r) i
    by_cases hri : r = i
    · subst hri
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply_ne hri,
        Pi.single_eq_of_ne hri] using hmul
  have hrow : Pi.single i (1 : K) ᵥ* A⁻¹ = A⁻¹ i := by
    ext c
    simp [vecMul, single_dotProduct]
  rw [mulVec_sub, hcol, hrow]

/-- Relation `A^{adj} = det(A) • A⁻¹` (Section 2, `main.tex:268`) for an invertible matrix over
a field `K`. -/
theorem adjugate_eq_det_smul_inv {K : Type*} [Field K]
    {A : Matrix n n K} (hA : IsUnit A) :
    A.adjugate = A.det • A⁻¹ := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hA)
  rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]

/-- **Equation (4) (`eq:detA_ring`, determinant column update via adjugate)** over any commutative
ring `R` (without invertibility assumptions):
`det(A') = det(A) + e_i^T A^{adj} (u - (A)_i)`. -/
theorem det_updateCol_adjugate {R : Type*} [CommRing R]
    (A : Matrix n n R) (i : n) (u : n → R) :
    (A.updateCol i u).det =
      A.det + Pi.single i (1 : R) ⬝ᵥ (A.adjugate *ᵥ (u - fun r ↦ A r i)) := by
  rw [updateCol_eq_add_vecMulVec, Matrix.det_add_vecMulVec_eq_add_dotProduct_adjugate]

/-- Laplace-expansion simplification of Equation (4): `det(A') = (A^{adj} *ᵥ u) i`. -/
theorem det_updateCol_adjugate_eq_mulVec {R : Type*} [CommRing R]
    (A : Matrix n n R) (i : n) (u : n → R) :
    (A.updateCol i u).det = (A.adjugate *ᵥ u) i := by
  rw [det_updateCol_adjugate, det_add_single_dot_adjugate_mulVec_sub_col]

/-- Core algebraic identity: multiplying the adjugate-update numerator by `A + w v^T` produces
`(det(A) * det(A + w v^T)) • 1` over any commutative ring `R`. -/
private theorem adjugate_update_numerator_mul {R : Type*} [CommRing R]
    (A : Matrix n n R) (w v : n → R) :
    ((A + vecMulVec w v).det • A.adjugate - vecMulVec (A.adjugate *ᵥ w) (v ᵥ* A.adjugate)) *
      (A + vecMulVec w v) =
      (A.det * (A + vecMulVec w v).det) • (1 : Matrix n n R) := by
  have hdet : (A + vecMulVec w v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ w) :=
    Matrix.det_add_vecMulVec_eq_add_dotProduct_adjugate A w v
  have h1 : A.adjugate * vecMulVec w v = vecMulVec (A.adjugate *ᵥ w) v := by
    ext r c; simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have h2 : vecMulVec (A.adjugate *ᵥ w) (v ᵥ* A.adjugate) * A =
      A.det • vecMulVec (A.adjugate *ᵥ w) v := by
    rw [vecMulVec_mul, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, vecMulVec_smul]
  have h3 : vecMulVec (A.adjugate *ᵥ w) (v ᵥ* A.adjugate) * vecMulVec w v =
      (v ⬝ᵥ (A.adjugate *ᵥ w)) • vecMulVec (A.adjugate *ᵥ w) v := by
    ext r c
    simp only [Matrix.mul_apply, vecMulVec_apply, dotProduct, vecMul, mulVec]
    calc
      ∑ k, (∑ l, A.adjugate r l * w l) * (∑ m, v m * A.adjugate m k) * (w k * v c)
          = (∑ l, A.adjugate r l * w l) *
              (∑ k, (∑ m, v m * A.adjugate m k) * w k) * v c := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (∑ l, A.adjugate r l * w l) *
            (∑ m, v m * ∑ k, A.adjugate m k * w k) * v c := by
            congr 2
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      _ = (∑ m, v m * ∑ k, A.adjugate m k * w k) * ((∑ l, A.adjugate r l * w l) * v c) := by
            ring
  rw [sub_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, adjugate_mul, h1, h2, h3,
    smul_smul, mul_comm (A + vecMulVec w v).det A.det]
  rw [hdet, add_smul]
  abel

/-- Adjugate-update identity when `(A + w v^T).det` is cancellative (e.g. nonzero in a domain). -/
private theorem det_smul_adjugate_add_vecMulVec_of_isRegular {R : Type*} [CommRing R]
    (A : Matrix n n R) (w v : n → R)
    (hreg : IsRegular (A + vecMulVec w v).det) :
    A.det • (A + vecMulVec w v).adjugate =
      (A + vecMulVec w v).det • A.adjugate - vecMulVec (A.adjugate *ᵥ w) (v ᵥ* A.adjugate) := by
  set M := A + vecMulVec w v
  set B := M.det • A.adjugate - vecMulVec (A.adjugate *ᵥ w) (v ᵥ* A.adjugate)
  have hmul : B * M = (A.det * M.det) • (1 : Matrix n n R) := adjugate_update_numerator_mul A w v
  have hright := congrArg (· * M.adjugate) hmul
  rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, smul_mul, one_mul] at hright
  ext r c
  have hentry : M.det * B r c = (A.det * M.det) * M.adjugate r c := by
    have h := congrFun (congrFun hright r) c
    simpa [Matrix.smul_apply, smul_eq_mul] using h
  have hentry' : M.det * (A.det * M.adjugate r c) = M.det * B r c := by
    calc
      M.det * (A.det * M.adjugate r c) = A.det * M.det * M.adjugate r c := by ring
      _ = M.det * B r c := hentry.symm
  exact hreg.left hentry'

/-- **Universal rank-one adjugate update identity** over an arbitrary commutative ring `R`
(holding for all `A, w, v` without any invertibility hypotheses):
`det(A) • (A + w v^T)^{adj} = det(A + w v^T) • A^{adj} - (A^{adj} w)(v^T A^{adj})`. -/
theorem det_smul_adjugate_add_vecMulVec {R : Type*} [CommRing R]
    (A : Matrix n n R) (w v : n → R) :
    A.det • (A + vecMulVec w v).adjugate =
      (A + vecMulVec w v).det • A.adjugate - vecMulVec (A.adjugate *ᵥ w) (v ᵥ* A.adjugate) := by
  let σ := (n × n) ⊕ (n ⊕ n)
  let X : Matrix n n (MvPolynomial σ ℤ) :=
    Matrix.of fun r c ↦ MvPolynomial.X (Sum.inl (r, c))
  let W : n → MvPolynomial σ ℤ := fun r ↦ MvPolynomial.X (Sum.inr (Sum.inl r))
  let V : n → MvPolynomial σ ℤ := fun c ↦ MvPolynomial.X (Sum.inr (Sum.inr c))
  have hdet_ne : (X + vecMulVec W V).det ≠ 0 := by
    intro hzero
    let zeroWV : σ → MvPolynomial (n × n) ℤ := fun s ↦ match s with
      | Sum.inl p => MvPolynomial.X p
      | Sum.inr _ => 0
    let φ : MvPolynomial σ ℤ →+* MvPolynomial (n × n) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C zeroWV
    have hmap : φ.mapMatrix (X + vecMulVec W V) = mvPolynomialX n n ℤ := by
      ext r c
      simp [φ, X, W, V, zeroWV, vecMulVec_apply, mvPolynomialX_apply]
    have hdet0 : (mvPolynomialX n n ℤ).det = 0 := by
      rw [← hmap, ← RingHom.map_det, hzero, map_zero]
    exact det_mvPolynomialX_ne_zero (m := n) (R := ℤ) hdet0
  have huniv :
      X.det • (X + vecMulVec W V).adjugate =
        (X + vecMulVec W V).det • X.adjugate - vecMulVec (X.adjugate *ᵥ W) (V ᵥ* X.adjugate) :=
    det_smul_adjugate_add_vecMulVec_of_isRegular X W V (isRegular_iff_ne_zero.mpr hdet_ne)
  let vals : σ → R := fun s ↦ match s with
    | Sum.inl (r, c) => A r c
    | Sum.inr (Sum.inl r) => w r
    | Sum.inr (Sum.inr c) => v c
  let ψ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) vals
  have hX : ψ.mapMatrix X = A := by ext r c; simp [ψ, X, vals]
  have hWV : ψ.mapMatrix (vecMulVec W V) = vecMulVec w v := by
    ext r c; simp [vecMulVec_apply, ψ, W, V, vals]
  have hXWV : ψ.mapMatrix (X + vecMulVec W V) = A + vecMulVec w v := by
    rw [map_add, hX, hWV]
  have hres := congrArg ψ.mapMatrix huniv
  have hdetX : ψ X.det = A.det := by
    rw [← hX, ← RingHom.map_det]
  have hdetXWV : ψ (X + vecMulVec W V).det = (A + vecMulVec w v).det := by
    rw [← hXWV, ← RingHom.map_det]
  have hadjX : ∀ a b, ψ (X.adjugate a b) = A.adjugate a b := fun a b ↦ by
    have h := congrFun (congrFun (RingHom.map_adjugate ψ X) a) b
    simpa [hX] using h
  have hadjXWV : ∀ a b, ψ ((X + vecMulVec W V).adjugate a b) = (A + vecMulVec w v).adjugate a b :=
    fun a b ↦ by
      have h := congrFun (congrFun (RingHom.map_adjugate ψ (X + vecMulVec W V)) a) b
      simpa [hXWV] using h
  have hW' : ∀ k, ψ (W k) = w k := fun k ↦ by simp [ψ, W, vals]
  have hV' : ∀ k, ψ (V k) = v k := fun k ↦ by simp [ψ, V, vals]
  ext r c
  have hentry := congrFun (congrFun hres r) c
  simpa [RingHom.mapMatrix_apply, hdetX, hdetXWV, hadjX, hadjXWV, hW', hV', smul_apply,
    sub_apply, vecMulVec_apply, mulVec, vecMul, dotProduct] using hentry

/-- **Equation (3) (`eq:adj_ring`, ring numerator form)** over any commutative ring `R`:
`det(A) • A'^{adj} = det(A') • A^{adj} - (A^{adj} (u - (A)_i)) (e_i^T A^{adj})`. -/
theorem det_smul_adjugate_updateCol {R : Type*} [CommRing R]
    (A : Matrix n n R) (i : n) (u : n → R) :
    A.det • (A.updateCol i u).adjugate =
      (A.updateCol i u).det • A.adjugate -
        vecMulVec (A.adjugate *ᵥ (u - fun r ↦ A r i)) (Pi.single i (1 : R) ᵥ* A.adjugate) := by
  rw [updateCol_eq_add_vecMulVec]
  exact det_smul_adjugate_add_vecMulVec A (u - fun r ↦ A r i) (Pi.single i 1)

/-- Row `i` of `A'^{adj}` is unchanged when only column `i` of `A` is updated, because
cofactors of column `i` do not depend on column `i`. -/
theorem adjugate_updateCol_row_self {R : Type*} [CommRing R]
    (A : Matrix n n R) (i : n) (u : n → R) :
    (A.updateCol i u).adjugate i = A.adjugate i := by
  ext c
  have h1 : A.adjugate i c = (A.updateCol i (Pi.single c 1)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single]
    simp
  have h2 : (A.updateCol i u).adjugate i c =
      ((A.updateCol i u).updateCol i (Pi.single c 1)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single]
    simp
  rw [h1, h2]
  congr 1
  ext r k
  by_cases hk : k = i
  · subst hk; simp [Matrix.updateCol_self]
  · simp [Matrix.updateCol_ne hk]

/-- **Exact divisibility in Equation (3) (`main.tex:276`)**: over any commutative ring `R`,
`det(A)` divides every entry of the numerator
`det(A') • A^{adj} - (A^{adj} (u - (A)_i)) (e_i^T A^{adj})`. -/
theorem det_dvd_adjugateUpdateNumerator {R : Type*} [CommRing R]
    (A : Matrix n n R) (i : n) (u : n → R) (r c : n) :
    A.det ∣ ((A.updateCol i u).det • A.adjugate -
      vecMulVec (A.adjugate *ᵥ (u - fun k ↦ A k i)) (Pi.single i (1 : R) ᵥ* A.adjugate)) r c := by
  refine ⟨(A.updateCol i u).adjugate r c, ?_⟩
  have h := congrFun (congrFun (det_smul_adjugate_updateCol A i u) r) c
  simpa [smul_apply, smul_eq_mul] using h.symm

/-- **Equation (3) (`eq:adj_ring`) over a field `K`**: when `det(A) ≠ 0`,
`A'^{adj} = det(A)⁻¹ • (det(A') • A^{adj} - (A^{adj} (u - (A)_i)) (e_i^T A^{adj}))`. -/
theorem adjugate_updateCol_field {K : Type*} [Field K]
    {A : Matrix n n K} (hA : A.det ≠ 0) (i : n) (u : n → K) :
    (A.updateCol i u).adjugate =
      A.det⁻¹ • ((A.updateCol i u).det • A.adjugate -
        vecMulVec (A.adjugate *ᵥ (u - fun k ↦ A k i)) (Pi.single i (1 : K) ᵥ* A.adjugate)) := by
  rw [← det_smul_adjugate_updateCol, smul_smul, inv_mul_cancel₀ hA, one_smul]

/-- **Exact zero remainder in Equation (3) over `ℤ` (`main.tex:276`)**: every entry of the
adjugate-update numerator has remainder `0` modulo `det(A)`. -/
theorem adjugate_updateCol_int_mod_zero (A : Matrix n n ℤ) (i : n) (u : n → ℤ) (r c : n) :
    ((A.updateCol i u).det • A.adjugate -
      vecMulVec (A.adjugate *ᵥ (u - fun k ↦ A k i)) (Pi.single i (1 : ℤ) ᵥ* A.adjugate)) r c %
        A.det = 0 :=
  Int.emod_eq_zero_of_dvd (det_dvd_adjugateUpdateNumerator A i u r c)

/-- **Equation (3) (`eq:adj_ring`) over `ℤ` with exact integer division**: when `det(A) ≠ 0`,
exact integer division by `det(A)` recovers every entry of `(A.updateCol i u).adjugate`. -/
theorem adjugate_updateCol_int_ediv {A : Matrix n n ℤ} (hA : A.det ≠ 0)
    (i : n) (u : n → ℤ) (r c : n) :
    ((A.updateCol i u).det • A.adjugate -
      vecMulVec (A.adjugate *ᵥ (u - fun k ↦ A k i)) (Pi.single i (1 : ℤ) ᵥ* A.adjugate)) r c /
        A.det = (A.updateCol i u).adjugate r c := by
  have h : A.det * (A.updateCol i u).adjugate r c =
      ((A.updateCol i u).det • A.adjugate -
        vecMulVec (A.adjugate *ᵥ (u - fun k ↦ A k i)) (Pi.single i (1 : ℤ) ᵥ* A.adjugate)) r c :=
    congrFun (congrFun (det_smul_adjugate_updateCol A i u) r) c
  rw [← h, Int.mul_ediv_cancel_left _ hA]

end ColumnUpdateAlgebra

/-! ## 2. Arithmetic-Query Model (`Cslib.FreeM`) for `dyn_inv` and `dyn_adj` -/

section ArithmeticModel

universe u

/-- Elementary arithmetic operations (addition, subtraction, multiplication, division) as a
`Cslib.FreeM` query functor over a scalar type `R`. Every executed ring/field operation is
structurally counted by `Cslib.FreeM.countQueries`. -/
inductive ArithDivQuery (R : Type u) : Type u → Type u where
  /-- Scalar addition `a + b`. -/
  | add (a b : R) : ArithDivQuery R R
  /-- Scalar subtraction `a - b`. -/
  | sub (a b : R) : ArithDivQuery R R
  /-- Scalar multiplication `a * b`. -/
  | mul (a b : R) : ArithDivQuery R R
  /-- Scalar division `a / b` (field division or exact ring division). -/
  | div (a b : R) : ArithDivQuery R R

namespace ArithDivQuery

/-- Lift addition into `FreeM (ArithDivQuery R)`. -/
def doAdd {R : Type u} (a b : R) : FreeM (ArithDivQuery R) R :=
  FreeM.lift (.add a b)

/-- Lift subtraction into `FreeM (ArithDivQuery R)`. -/
def doSub {R : Type u} (a b : R) : FreeM (ArithDivQuery R) R :=
  FreeM.lift (.sub a b)

/-- Lift multiplication into `FreeM (ArithDivQuery R)`. -/
def doMul {R : Type u} (a b : R) : FreeM (ArithDivQuery R) R :=
  FreeM.lift (.mul a b)

/-- Lift division into `FreeM (ArithDivQuery R)`. -/
def doDiv {R : Type u} (a b : R) : FreeM (ArithDivQuery R) R :=
  FreeM.lift (.div a b)

/-- Honest oracle interpreting `ArithDivQuery` via `[Add] [Sub] [Mul] [Div]` (e.g. a field `K`
or exact integer division `ℤ`). -/
def honest {R : Type u} [Add R] [Sub R] [Mul R] [Div R] : {ι : Type u} → ArithDivQuery R ι → ι
  | _, .add a b => a + b
  | _, .sub a b => a - b
  | _, .mul a b => a * b
  | _, .div a b => a / b

@[simp] theorem eval_doAdd {R : Type u} [Add R] [Sub R] [Mul R] [Div R] (a b : R) :
    (doAdd a b).eval honest = a + b := by simp [doAdd, honest]

@[simp] theorem eval_doSub {R : Type u} [Add R] [Sub R] [Mul R] [Div R] (a b : R) :
    (doSub a b).eval honest = a - b := by simp [doSub, honest]

@[simp] theorem eval_doMul {R : Type u} [Add R] [Sub R] [Mul R] [Div R] (a b : R) :
    (doMul a b).eval honest = a * b := by simp [doMul, honest]

@[simp] theorem eval_doDiv {R : Type u} [Add R] [Sub R] [Mul R] [Div R] (a b : R) :
    (doDiv a b).eval honest = a / b := by simp [doDiv, honest]

@[simp] theorem countQueries_doAdd {R : Type u} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (a b : R) : (doAdd a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.add a b)

@[simp] theorem countQueries_doSub {R : Type u} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (a b : R) : (doSub a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.sub a b)

@[simp] theorem countQueries_doMul {R : Type u} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (a b : R) : (doMul a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.mul a b)

@[simp] theorem countQueries_doDiv {R : Type u} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (a b : R) : (doDiv a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.div a b)

end ArithDivQuery

section Combinators

variable {R : Type u}

/-- Recursive prefix dot product over the first `k` coordinates of `Fin d → R`. -/
def qDotAux [Zero R] {d : ℕ} :
    (k : ℕ) → k ≤ d → (Fin d → R) → (Fin d → R) → FreeM (ArithDivQuery R) R
  | 0, _, _, _ => pure 0
  | 1, hk, a, b => ArithDivQuery.doMul (a ⟨0, hk⟩) (b ⟨0, hk⟩)
  | m + 2, hk, a, b => do
    let acc ← qDotAux (m + 1) (Nat.le_of_succ_le hk) a b
    let prod ← ArithDivQuery.doMul (a ⟨m + 1, hk⟩) (b ⟨m + 1, hk⟩)
    ArithDivQuery.doAdd acc prod

/-- Arithmetic-query program computing the dot product `a ⬝ᵥ b` of two `Fin d → R` vectors. -/
def qDotProg [Zero R] {d : ℕ} (a b : Fin d → R) : FreeM (ArithDivQuery R) R :=
  qDotAux d (le_refl d) a b

private theorem eval_qDotAux [CommRing R] [Div R] {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (a b : Fin d → R) :
    (qDotAux k hk a b).eval ArithDivQuery.honest =
      ∑ j : Fin k, a ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ * b ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  induction k with
  | zero =>
    simp [qDotAux]
  | succ m ih =>
    cases m with
    | zero =>
      simp [qDotAux]
    | succ r =>
      simp only [qDotAux, FreeM.eval_bind, ArithDivQuery.eval_doMul, ArithDivQuery.eval_doAdd,
        ih (Nat.le_of_succ_le hk)]
      symm
      rw [Fin.sum_univ_castSucc]
      rfl

/-- `qDotProg a b` evaluates under the honest oracle to the exact dot product `a ⬝ᵥ b`. -/
theorem eval_qDotProg [CommRing R] [Div R] {d : ℕ} (a b : Fin d → R) :
    (qDotProg a b).eval ArithDivQuery.honest = a ⬝ᵥ b := by
  rw [qDotProg, eval_qDotAux]
  rfl

private theorem countQueries_qDotAux [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι) (k : ℕ) (hk : k ≤ d) (a b : Fin d → R) :
    (qDotAux k hk a b).countQueries oracle = if k = 0 then 0 else 2 * k - 1 := by
  induction k with
  | zero => simp [qDotAux]
  | succ m ih =>
    cases m with
    | zero => simp [qDotAux]
    | succ r =>
      simp only [qDotAux, FreeM.countQueries_bind, ArithDivQuery.countQueries_doMul,
        ArithDivQuery.countQueries_doAdd, ih (Nat.le_of_succ_le hk), Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte]
      omega

/-- Exact arithmetic-operation count for `qDotProg`: `0` when `d = 0`, and `2d - 1` when `d ≥ 1`. -/
theorem countQueries_qDotProg [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι) (a b : Fin d → R) :
    (qDotProg a b).countQueries oracle = if d = 0 then 0 else 2 * d - 1 :=
  countQueries_qDotAux oracle d (le_refl d) a b

/-- `qDotProg` uses at most `2d` arithmetic operations. -/
theorem countQueries_qDotProg_le [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι) (a b : Fin d → R) :
    (qDotProg a b).countQueries oracle ≤ 2 * d := by
  rw [countQueries_qDotProg]
  split <;> omega

/-- Build a vector `Fin d → R` by sequentially running `f j` for `j < k` (filling `0` above). -/
def qVecAux [Zero R] {d : ℕ} :
    (k : ℕ) → k ≤ d → (Fin d → FreeM (ArithDivQuery R) R) → FreeM (ArithDivQuery R) (Fin d → R)
  | 0, _, _ => pure (fun _ ↦ 0)
  | m + 1, hk, f => do
    let v ← qVecAux m (Nat.le_of_succ_le hk) f
    let val ← f ⟨m, hk⟩
    pure (Function.update v ⟨m, hk⟩ val)

/-- Build a vector `Fin d → R` by running `f j` for every `j : Fin d`. -/
def qVecOfFn [Zero R] {d : ℕ} (f : Fin d → FreeM (ArithDivQuery R) R) :
    FreeM (ArithDivQuery R) (Fin d → R) :=
  qVecAux d (le_refl d) f

private theorem eval_qVecAux [Zero R] {d : ℕ} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (k : ℕ) (hk : k ≤ d) (f : Fin d → FreeM (ArithDivQuery R) R) (j : Fin d) :
    (qVecAux k hk f).eval oracle j = if j.val < k then (f j).eval oracle else 0 := by
  induction k with
  | zero => simp [qVecAux]
  | succ m ih =>
    simp only [qVecAux, FreeM.eval_bind, FreeM.eval_pure]
    by_cases hjm : j = ⟨m, hk⟩
    · subst hjm; simp
    · have hne : j.val ≠ m := fun h ↦ hjm (Fin.ext h)
      rw [Function.update_of_ne hjm, ih (Nat.le_of_succ_le hk)]
      by_cases hlt : j.val < m
      · have hlt' : j.val < m + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hlt' : ¬ j.val < m + 1 := by omega
        simp [hlt, hlt']

/-- Evaluation of `qVecOfFn f` computes `fun j ↦ (f j).eval oracle`. -/
theorem eval_qVecOfFn [Zero R] {d : ℕ} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (f : Fin d → FreeM (ArithDivQuery R) R) :
    (qVecOfFn f).eval oracle = fun j ↦ (f j).eval oracle := by
  ext j
  simp [qVecOfFn, eval_qVecAux, j.isLt]

private theorem countQueries_qVecAux [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι) (k : ℕ) (hk : k ≤ d)
    (f : Fin d → FreeM (ArithDivQuery R) R) :
    (qVecAux k hk f).countQueries oracle =
      ∑ j : Fin k, (f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).countQueries oracle := by
  induction k with
  | zero => simp [qVecAux]
  | succ m ih =>
    simp only [qVecAux, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      ih (Nat.le_of_succ_le hk)]
    rw [Fin.sum_univ_castSucc]
    rfl

/-- Query count of `qVecOfFn f` is the exact sum of entry query counts. -/
theorem countQueries_qVecOfFn [Zero R] {d : ℕ} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (f : Fin d → FreeM (ArithDivQuery R) R) :
    (qVecOfFn f).countQueries oracle = ∑ j : Fin d, (f j).countQueries oracle := by
  rw [qVecOfFn, countQueries_qVecAux]

/-- Build a `d × d` matrix row-by-row by running `f r c` for each entry `(r, c)`. -/
def qMatAux [Zero R] {d : ℕ} :
    (m : ℕ) → m ≤ d → (Fin d → Fin d → FreeM (ArithDivQuery R) R) →
      FreeM (ArithDivQuery R) (Matrix (Fin d) (Fin d) R)
  | 0, _, _ => pure 0
  | k + 1, hk, f => do
    let M ← qMatAux k (Nat.le_of_succ_le hk) f
    let row ← qVecOfFn (f ⟨k, hk⟩)
    pure (M.updateRow ⟨k, hk⟩ row)

/-- Build a `d × d` matrix by running `f r c` for every `(r, c)`. -/
def qMatOfFn [Zero R] {d : ℕ} (f : Fin d → Fin d → FreeM (ArithDivQuery R) R) :
    FreeM (ArithDivQuery R) (Matrix (Fin d) (Fin d) R) :=
  qMatAux d (le_refl d) f

private theorem eval_qMatAux [Zero R] {d : ℕ} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (m : ℕ) (hm : m ≤ d) (f : Fin d → Fin d → FreeM (ArithDivQuery R) R) (r c : Fin d) :
    (qMatAux m hm f).eval oracle r c = if r.val < m then (f r c).eval oracle else 0 := by
  induction m with
  | zero => simp [qMatAux]
  | succ k ih =>
    simp only [qMatAux, FreeM.eval_bind, FreeM.eval_pure]
    by_cases hrk : r = ⟨k, hm⟩
    · subst hrk
      simp [Matrix.updateRow_self, eval_qVecOfFn]
    · have hne : r.val ≠ k := fun h ↦ hrk (Fin.ext h)
      rw [Matrix.updateRow_ne hrk, ih (Nat.le_of_succ_le hm)]
      by_cases hlt : r.val < k
      · have hlt' : r.val < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hlt' : ¬ r.val < k + 1 := by omega
        simp [hlt, hlt']

/-- Evaluation of `qMatOfFn f` computes `Matrix.of fun r c ↦ (f r c).eval oracle`. -/
theorem eval_qMatOfFn [Zero R] {d : ℕ} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (f : Fin d → Fin d → FreeM (ArithDivQuery R) R) :
    (qMatOfFn f).eval oracle = Matrix.of fun r c ↦ (f r c).eval oracle := by
  ext r c
  simp [qMatOfFn, eval_qMatAux, r.isLt]

private theorem countQueries_qMatAux [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι) (m : ℕ) (hm : m ≤ d)
    (f : Fin d → Fin d → FreeM (ArithDivQuery R) R) :
    (qMatAux m hm f).countQueries oracle =
      ∑ r : Fin m, ∑ c : Fin d, (f ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ c).countQueries oracle := by
  induction m with
  | zero => simp [qMatAux]
  | succ k ih =>
    simp only [qMatAux, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      countQueries_qVecOfFn, ih (Nat.le_of_succ_le hm)]
    rw [Fin.sum_univ_castSucc]
    rfl

/-- Query count of `qMatOfFn f` is the exact sum of entry query counts. -/
theorem countQueries_qMatOfFn [Zero R] {d : ℕ} (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (f : Fin d → Fin d → FreeM (ArithDivQuery R) R) :
    (qMatOfFn f).countQueries oracle = ∑ r : Fin d, ∑ c : Fin d, (f r c).countQueries oracle := by
  rw [qMatOfFn, countQueries_qMatAux]

end Combinators

/-! ### `dyn_inv` and `dyn_adj` Programs (Eqs. 1–4) -/

section DynamicPrograms

/-- **Determinant-only query for `dyn_inv` (Eq. 2)**: computes `det(A.updateCol i u)` from
`(A⁻¹, det(A), i, u)` in at most `2d + 1` arithmetic operations (`2d` for `d ≥ 1`). -/
def dynInvDetQueryProg {K : Type u} [Zero K] {d : ℕ}
    (Ainv : Matrix (Fin d) (Fin d) K) (detA : K) (i : Fin d) (u : Fin d → K) :
    FreeM (ArithDivQuery K) K := do
  let c ← qDotProg (Ainv i) u
  ArithDivQuery.doMul c detA

/-- Correctness of `dynInvDetQueryProg` over any field `K`. -/
theorem eval_dynInvDetQueryProg {K : Type u} [Field K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (i : Fin d) (u : Fin d → K) :
    (dynInvDetQueryProg A⁻¹ A.det i u).eval ArithDivQuery.honest = (A.updateCol i u).det := by
  simp only [dynInvDetQueryProg, FreeM.eval_bind, eval_qDotProg, ArithDivQuery.eval_doMul]
  exact (det_updateCol_inv_eq_mulVec hA i u).symm

/-- Exact operation count of `dynInvDetQueryProg`: at most `2d` for `d ≥ 1` (and `≤ 2d + 1`
for all `d`). -/
theorem countQueries_dynInvDetQueryProg_le {K : Type u} [Zero K] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery K ι → ι)
    (Ainv : Matrix (Fin d) (Fin d) K) (detA : K) (i : Fin d) (u : Fin d → K) :
    (dynInvDetQueryProg Ainv detA i u).countQueries oracle ≤ 2 * d + 1 := by
  simp only [dynInvDetQueryProg, FreeM.countQueries_bind, ArithDivQuery.countQueries_doMul]
  have h := countQueries_qDotProg_le oracle (Ainv i) u
  omega

/-- **Full column-update program for `dyn_inv` (Eqs. 1–2)**: given `(A⁻¹, det(A), i, u)`, computes
`(A'⁻¹, det(A'))` in at most `4d² + d + 3` arithmetic operations. -/
def dynInvUpdateProg {K : Type u} [Zero K] [One K] {d : ℕ}
    (Ainv : Matrix (Fin d) (Fin d) K) (detA : K) (i : Fin d) (u : Fin d → K) :
    FreeM (ArithDivQuery K) (Matrix (Fin d) (Fin d) K × K) := do
  let y ← qVecOfFn (fun r ↦ qDotProg (Ainv r) u)
  let c := y i
  let detNew ← ArithDivQuery.doMul c detA
  let invC ← ArithDivQuery.doDiv 1 c
  let yScaled ← qVecOfFn (fun r ↦ do
    let wr ← if r = i then ArithDivQuery.doSub (y r) 1 else pure (y r)
    ArithDivQuery.doMul invC wr)
  let AinvNew ← qMatOfFn (fun r k ↦ do
    let prod ← ArithDivQuery.doMul (yScaled r) (Ainv i k)
    ArithDivQuery.doSub (Ainv r k) prod)
  pure (AinvNew, detNew)

/-- Correctness of `dynInvUpdateProg`: evaluates to `((A.updateCol i u)⁻¹, (A.updateCol i u).det)`
for any non-singular update over a field `K`. -/
theorem eval_dynInvUpdateProg {K : Type u} [Field K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) {i : Fin d} {u : Fin d → K}
    (hA' : IsUnit (A.updateCol i u)) :
    (dynInvUpdateProg A⁻¹ A.det i u).eval ArithDivQuery.honest =
      ((A.updateCol i u)⁻¹, (A.updateCol i u).det) := by
  simp only [dynInvUpdateProg, FreeM.eval_bind, FreeM.eval_pure, eval_qVecOfFn, eval_qDotProg,
    eval_qMatOfFn, ArithDivQuery.eval_doMul, ArithDivQuery.eval_doDiv, ArithDivQuery.eval_doSub]
  refine Prod.ext ?_ (det_updateCol_inv_eq_mulVec hA i u).symm
  dsimp only
  rw [inv_updateCol_eq_sub_single hA hA']
  ext r k
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Pi.sub_apply, mulVec, one_div]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, FreeM.eval_bind, ArithDivQuery.eval_doSub, ArithDivQuery.eval_doMul,
      Pi.single_eq_same]
    ring
  · simp only [hri, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, ArithDivQuery.eval_doMul,
      Pi.single_eq_of_ne hri, sub_zero]
    ring

/-- Arithmetic-operation bound for `dynInvUpdateProg`: at most `4d² + 2d + 2` operations. -/
theorem countQueries_dynInvUpdateProg_le {K : Type u} [Zero K] [One K] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery K ι → ι)
    (Ainv : Matrix (Fin d) (Fin d) K) (detA : K) (i : Fin d) (u : Fin d → K) :
    (dynInvUpdateProg Ainv detA i u).countQueries oracle ≤ 4 * d ^ 2 + 2 * d + 2 := by
  simp only [dynInvUpdateProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    countQueries_qVecOfFn, countQueries_qMatOfFn, ArithDivQuery.countQueries_doMul,
    ArithDivQuery.countQueries_doDiv, ArithDivQuery.countQueries_doSub]
  have h1 : ∑ r : Fin d, (qDotProg (Ainv r) u).countQueries oracle ≤ 2 * d ^ 2 := by
    calc
      ∑ r : Fin d, (qDotProg (Ainv r) u).countQueries oracle
          ≤ ∑ _r : Fin d, (2 * d) := Finset.sum_le_sum fun r _ ↦ countQueries_qDotProg_le _ _ _
      _ = d * (2 * d) := by simp
      _ = 2 * d ^ 2 := by ring
  have h2 : ∑ r : Fin d,
      (if r = i then
        (do
          let wr ← ArithDivQuery.doSub
            ((qVecOfFn fun r ↦ qDotProg (Ainv r) u).eval oracle r) 1
          ArithDivQuery.doMul
            ((ArithDivQuery.doDiv 1
              ((qVecOfFn fun r ↦ qDotProg (Ainv r) u).eval oracle i)).eval oracle) wr)
      else
        (do
          let wr ← pure ((qVecOfFn fun r ↦ qDotProg (Ainv r) u).eval oracle r)
          ArithDivQuery.doMul
            ((ArithDivQuery.doDiv 1
              ((qVecOfFn fun r ↦ qDotProg (Ainv r) u).eval oracle i)).eval oracle) wr)).countQueries
          oracle ≤ 2 * d := by
    calc
      _ ≤ ∑ _r : Fin d, 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        split <;> simp
      _ = 2 * d := by simp [mul_comm]
  have h3 : (∑ _r : Fin d, ∑ _c : Fin d, (1 + 1)) = 2 * d ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ]
    ring
  omega

/-- **Determinant-only query for `dyn_adj` (Eq. 4)**: computes `det(A.updateCol i u)` from
`(A^{adj}, i, u)` in at most `2d` arithmetic operations (exact count `2d - 1` for `d ≥ 1`).
Works identically over fields and over `ℤ` with zero divisions. -/
def dynAdjDetQueryProg {R : Type u} [Zero R] {d : ℕ}
    (Aadj : Matrix (Fin d) (Fin d) R) (i : Fin d) (u : Fin d → R) :
    FreeM (ArithDivQuery R) R :=
  qDotProg (Aadj i) u

/-- Correctness of `dynAdjDetQueryProg` over any commutative ring `R` equipped with `Div`. -/
theorem eval_dynAdjDetQueryProg {R : Type u} [CommRing R] [Div R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (i : Fin d) (u : Fin d → R) :
    (dynAdjDetQueryProg A.adjugate i u).eval ArithDivQuery.honest = (A.updateCol i u).det := by
  simp only [dynAdjDetQueryProg, eval_qDotProg]
  exact (det_updateCol_adjugate_eq_mulVec A i u).symm

/-- Arithmetic-operation bound for `dynAdjDetQueryProg`: at most `2d` operations (and zero
divisions). -/
theorem countQueries_dynAdjDetQueryProg_le {R : Type u} [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (Aadj : Matrix (Fin d) (Fin d) R) (i : Fin d) (u : Fin d → R) :
    (dynAdjDetQueryProg Aadj i u).countQueries oracle ≤ 2 * d :=
  countQueries_qDotProg_le oracle (Aadj i) u

/-- **Full column-update program for `dyn_adj` (Eqs. 3–4)**: implements Eqs. (3) and (4) verbatim,
computing `(A'^{adj}, det(A'))` from `(A, A^{adj}, det(A), i, u)` in at most `6d² + d + 1`
arithmetic operations over a field or over `ℤ` (exact division). -/
def dynAdjUpdateProg {R : Type u} [Zero R] {d : ℕ}
    (A Aadj : Matrix (Fin d) (Fin d) R) (detA : R) (i : Fin d) (u : Fin d → R) :
    FreeM (ArithDivQuery R) (Matrix (Fin d) (Fin d) R × R) := do
  let w ← qVecOfFn (fun r ↦ ArithDivQuery.doSub (u r) (A r i))
  let y ← qVecOfFn (fun r ↦ qDotProg (Aadj r) w)
  let detNew ← ArithDivQuery.doAdd detA (y i)
  let AadjNew ← qMatOfFn (fun r k ↦ do
    let t1 ← ArithDivQuery.doMul detNew (Aadj r k)
    let t2 ← ArithDivQuery.doMul (y r) (Aadj i k)
    let num ← ArithDivQuery.doSub t1 t2
    ArithDivQuery.doDiv num detA)
  pure (AadjNew, detNew)

/-- Correctness of `dynAdjUpdateProg` over any field `K` (when `det(A) ≠ 0`). -/
theorem eval_dynAdjUpdateProg_field {K : Type u} [Field K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} (hA : A.det ≠ 0) (i : Fin d) (u : Fin d → K) :
    (dynAdjUpdateProg A A.adjugate A.det i u).eval ArithDivQuery.honest =
      ((A.updateCol i u).adjugate, (A.updateCol i u).det) := by
  have hdet : A.det + (A.adjugate *ᵥ (u - fun k ↦ A k i)) i = (A.updateCol i u).det := by
    rw [det_updateCol_adjugate, single_dotProduct, one_mul]
  simp only [dynAdjUpdateProg, FreeM.eval_bind, FreeM.eval_pure, eval_qVecOfFn, eval_qDotProg,
    eval_qMatOfFn, ArithDivQuery.eval_doSub, ArithDivQuery.eval_doAdd, ArithDivQuery.eval_doMul,
    ArithDivQuery.eval_doDiv]
  refine Prod.ext ?_ (by simpa [mulVec, Pi.sub_def] using hdet)
  dsimp only
  rw [adjugate_updateCol_field hA i u]
  ext r k
  have hdet' : A.det + A.adjugate i ⬝ᵥ (fun r ↦ u r - A r i) = (A.updateCol i u).det := by
    simpa [mulVec, Pi.sub_def] using hdet
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
    hdet', mulVec, vecMul, single_dotProduct, one_mul, Pi.sub_def]
  rw [div_eq_inv_mul]

/-- Correctness of `dynAdjUpdateProg` over `ℤ` using exact integer division (when `det(A) ≠ 0`). -/
theorem eval_dynAdjUpdateProg_int {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0) (i : Fin d) (u : Fin d → ℤ) :
    (dynAdjUpdateProg A A.adjugate A.det i u).eval ArithDivQuery.honest =
      ((A.updateCol i u).adjugate, (A.updateCol i u).det) := by
  have hdet : A.det + (A.adjugate *ᵥ (u - fun k ↦ A k i)) i = (A.updateCol i u).det := by
    rw [det_updateCol_adjugate, single_dotProduct, one_mul]
  simp only [dynAdjUpdateProg, FreeM.eval_bind, FreeM.eval_pure, eval_qVecOfFn, eval_qDotProg,
    eval_qMatOfFn, ArithDivQuery.eval_doSub, ArithDivQuery.eval_doAdd, ArithDivQuery.eval_doMul,
    ArithDivQuery.eval_doDiv]
  refine Prod.ext ?_ (by simpa [mulVec, Pi.sub_def] using hdet)
  dsimp only
  ext r k
  have hdet' : A.det + A.adjugate i ⬝ᵥ (fun r ↦ u r - A r i) = (A.updateCol i u).det := by
    simpa [mulVec, Pi.sub_def] using hdet
  rw [Matrix.of_apply, hdet']
  have hmul : A.det * (A.updateCol i u).adjugate r k =
      (A.updateCol i u).det * A.adjugate r k -
        (A.adjugate r ⬝ᵥ fun j ↦ u j - A j i) * A.adjugate i k := by
    have h : A.det * (A.updateCol i u).adjugate r k =
        (A.updateCol i u).det * A.adjugate r k -
          vecMulVec (A.adjugate *ᵥ (u - fun m ↦ A m i))
            (Pi.single i (1 : ℤ) ᵥ* A.adjugate) r k :=
      congrFun (congrFun (det_smul_adjugate_updateCol A i u) r) k
    simpa [vecMulVec_apply, mulVec, vecMul, single_dotProduct, Pi.sub_def] using h
  rw [← hmul, Int.mul_ediv_cancel_left _ hA]

/-- Arithmetic-operation bound for `dynAdjUpdateProg`: at most `6d² + d + 1` operations. -/
theorem countQueries_dynAdjUpdateProg_le {R : Type u} [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (A Aadj : Matrix (Fin d) (Fin d) R) (detA : R) (i : Fin d) (u : Fin d → R) :
    (dynAdjUpdateProg A Aadj detA i u).countQueries oracle ≤ 6 * d ^ 2 + d + 1 := by
  simp only [dynAdjUpdateProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    countQueries_qVecOfFn, countQueries_qMatOfFn, ArithDivQuery.countQueries_doSub,
    ArithDivQuery.countQueries_doAdd, ArithDivQuery.countQueries_doMul,
    ArithDivQuery.countQueries_doDiv]
  set w := (qVecOfFn fun r ↦ ArithDivQuery.doSub (u r) (A r i)).eval oracle
  have h1 : (∑ _r : Fin d, 1) = d := by simp
  have h2 : ∑ r : Fin d, (qDotProg (Aadj r) w).countQueries oracle ≤ 2 * d ^ 2 := by
    calc
      ∑ r : Fin d, (qDotProg (Aadj r) w).countQueries oracle
          ≤ ∑ _r : Fin d, (2 * d) := Finset.sum_le_sum fun r _ ↦ countQueries_qDotProg_le _ _ _
      _ = d * (2 * d) := by simp
      _ = 2 * d ^ 2 := by ring
  have h3 : (∑ _r : Fin d, ∑ _c : Fin d, (1 + (1 + (1 + 1)))) = 4 * d ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ]
    ring
  omega

end DynamicPrograms

/-! ## 3. Concrete Gauss–Jordan Preprocessing (`O(d³)`) and Proposition 1 -/

section GaussJordan

variable {K : Type u} [Field K] [DecidableEq K]

/-- Search rows `r, r+1, …, d-1` for the first nonzero entry in column `col`. -/
private def findPivotAux {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (col : Fin d) :
    (r : ℕ) → r ≤ d → Option (Fin d)
  | r, _ =>
    if hlt : r < d then
      if M ⟨r, hlt⟩ col ≠ 0 then some ⟨r, hlt⟩
      else findPivotAux M col (r + 1) hlt
    else none
termination_by r _ => d - r

private theorem findPivotAux_some {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (col : Fin d)
    (r : ℕ) (hr : r ≤ d) {p : Fin d} (hp : findPivotAux M col r hr = some p) :
    r ≤ p.val ∧ M p col ≠ 0 := by
  unfold findPivotAux at hp
  split_ifs at hp with hlt hne
  · cases hp
    exact ⟨le_refl r, hne⟩
  · have ih := findPivotAux_some M col (r + 1) hlt hp
    exact ⟨Nat.le_of_succ_le ih.1, ih.2⟩
termination_by d - r

private theorem findPivotAux_none {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (col : Fin d)
    (r : ℕ) (hr : r ≤ d) (hnone : findPivotAux M col r hr = none) :
    ∀ p : Fin d, r ≤ p.val → M p col = 0 := by
  unfold findPivotAux at hnone
  split_ifs at hnone with hlt hne
  · intro p hp
    rcases eq_or_lt_of_le hp with rfl | hgt
    · exact not_not.mp hne
    · exact findPivotAux_none M col (r + 1) hlt hnone p hgt
  · intro p hp
    omega
termination_by d - r

omit [DecidableEq K] in
private theorem exists_pivot_of_det_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) K)
    (hdet : M.det ≠ 0) (k : ℕ) (hk : k < d)
    (hcols : ∀ j : Fin d, j.val < k → ∀ r : Fin d, M r j = if r = j then 1 else 0) :
    ∃ p : Fin d, k ≤ p.val ∧ M p ⟨k, hk⟩ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  let c : Fin d → K := fun j ↦ if j.val < k then M j ⟨k, hk⟩ else 0
  have hcol_eq : (fun r : Fin d ↦ M r ⟨k, hk⟩) = fun r ↦ ∑ j : Fin d, c j • M r j := by
    ext r
    by_cases hr : r.val < k
    · rw [Finset.sum_eq_single r]
      · simp [c, hr, hcols r hr r]
      · intro j _ hjr
        by_cases hj : j.val < k
        · simp [c, hj, hcols j hj r, hjr.symm]
        · simp [c, hj]
      · simp
    · rw [hnone r (by omega)]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.val < k
      · have hne : r ≠ j := fun h ↦ hr (h ▸ hj)
        simp [c, hj, hcols j hj r, hne]
      · simp [c, hj]
  have hupd : M.updateCol ⟨k, hk⟩ (fun r ↦ ∑ j : Fin d, c j • M r j) = M := by
    rw [← hcol_eq]
    ext r j
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp [Matrix.updateCol_self]
    · simp [Matrix.updateCol_ne hjk]
  have h0 : M.det = 0 := by
    have := Matrix.det_updateCol_sum M ⟨k, hk⟩ c
    rw [hupd] at this
    simpa [c] using this
  exact hdet h0

omit [DecidableEq K] in
/-- Core body of a Gauss–Jordan pivot step once a nonzero pivot row `p` has been located. -/
private def gaussStepPivot {d : ℕ} (M1 N1 : Matrix (Fin d) (Fin d) K) (detAcc : K)
    (col p : Fin d) :
    FreeM (ArithDivQuery K) (Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K × K) := do
  let det1 ← if p = col then pure detAcc else ArithDivQuery.doSub 0 detAcc
  let invPiv ← ArithDivQuery.doDiv 1 (M1 col col)
  let det2 ← ArithDivQuery.doMul det1 (M1 col col)
  let rowM ← qVecOfFn (fun c ↦ ArithDivQuery.doMul invPiv (M1 col c))
  let rowN ← qVecOfFn (fun c ↦ ArithDivQuery.doMul invPiv (N1 col c))
  let M3 ← qMatOfFn (fun r c ↦
    if r = col then pure ((M1.updateRow col rowM) r c)
    else do
      let prod ← ArithDivQuery.doMul ((M1.updateRow col rowM) r col)
        ((M1.updateRow col rowM) col c)
      ArithDivQuery.doSub ((M1.updateRow col rowM) r c) prod)
  let N3 ← qMatOfFn (fun r c ↦
    if r = col then pure ((N1.updateRow col rowN) r c)
    else do
      let prod ← ArithDivQuery.doMul ((M1.updateRow col rowM) r col)
        ((N1.updateRow col rowN) col c)
      ArithDivQuery.doSub ((N1.updateRow col rowN) r c) prod)
  pure (M3, N3, det2)

/-- Single Gauss–Jordan elimination step on column `k` in `FreeM (ArithDivQuery K)`. -/
def gaussStepProg {d : ℕ} (k : ℕ) (hk : k < d)
    (state : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K × K) :
    FreeM (ArithDivQuery K) (Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K × K) :=
  match findPivotAux state.1 ⟨k, hk⟩ k (le_of_lt hk) with
  | none => pure (0, 0, 0)
  | some p =>
    gaussStepPivot (state.1.submatrix (Equiv.swap ⟨k, hk⟩ p) id)
      (state.2.1.submatrix (Equiv.swap ⟨k, hk⟩ p) id) state.2.2 ⟨k, hk⟩ p

/-- Iterated Gauss–Jordan elimination over the first `k` columns. -/
def gaussLoopProg {d : ℕ} :
    (k : ℕ) → k ≤ d → Matrix (Fin d) (Fin d) K →
      FreeM (ArithDivQuery K) (Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K × K)
  | 0, _, A => pure (A, 1, 1)
  | k + 1, hk, A => do
    let st ← gaussLoopProg k (Nat.le_of_succ_le hk) A
    gaussStepProg k hk st

/-- Concrete Gauss–Jordan preprocessing program computing `(A⁻¹, A.det)` in `O(d³)` arithmetic
operations over any field `K` with decidable equality. -/
def gaussPreprocProg {d : ℕ} (A : Matrix (Fin d) (Fin d) K) :
    FreeM (ArithDivQuery K) (Matrix (Fin d) (Fin d) K × K) := do
  let (_, N, detAcc) ← gaussLoopProg d (le_refl d) A
  pure (N, detAcc)

omit [DecidableEq K] in
private theorem countQueries_gaussStepPivot_le {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery K ι → ι)
    (M1 N1 : Matrix (Fin d) (Fin d) K) (detAcc : K) (col p : Fin d) :
    (gaussStepPivot M1 N1 detAcc col p).countQueries oracle ≤ 4 * d ^ 2 + 2 * d + 3 := by
  have hmat : ∀ (A B : Matrix (Fin d) (Fin d) K),
      ∑ r : Fin d, ∑ c : Fin d,
        FreeM.countQueries oracle
          (if r = col then pure (B r c) else do
            let prod ← ArithDivQuery.doMul (A r col) (B col c)
            ArithDivQuery.doSub (B r c) prod) ≤ 2 * d ^ 2 := by
    intro A B
    calc
      _ ≤ ∑ _r : Fin d, ∑ _c : Fin d, 2 :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ by split <;> simp
      _ = 2 * d ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]
        ring
  unfold gaussStepPivot
  by_cases hpc : p = col <;>
    simp only [hpc, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      ArithDivQuery.countQueries_doSub, ArithDivQuery.countQueries_doDiv,
      ArithDivQuery.countQueries_doMul, countQueries_qVecOfFn, countQueries_qMatOfFn]
  · set M2 := M1.updateRow col
      ((qVecOfFn fun c ↦ ArithDivQuery.doMul
        ((ArithDivQuery.doDiv 1 (M1 col col)).eval oracle) (M1 col c)).eval oracle)
    set N2 := N1.updateRow col
      ((qVecOfFn fun c ↦ ArithDivQuery.doMul
        ((ArithDivQuery.doDiv 1 (M1 col col)).eval oracle) (N1 col c)).eval oracle)
    have hrow : (∑ _c : Fin d, 1) = d := by simp
    have hM3 := hmat M2 M2
    have hN3 := hmat M2 N2
    omega
  · set M2 := M1.updateRow col
      ((qVecOfFn fun c ↦ ArithDivQuery.doMul
        ((ArithDivQuery.doDiv 1 (M1 col col)).eval oracle) (M1 col c)).eval oracle)
    set N2 := N1.updateRow col
      ((qVecOfFn fun c ↦ ArithDivQuery.doMul
        ((ArithDivQuery.doDiv 1 (M1 col col)).eval oracle) (N1 col c)).eval oracle)
    have hrow : (∑ _c : Fin d, 1) = d := by simp
    have hM3 := hmat M2 M2
    have hN3 := hmat M2 N2
    omega

private theorem countQueries_gaussStepProg_le {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery K ι → ι) (k : ℕ) (hk : k < d)
    (state : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K × K) :
    (gaussStepProg k hk state).countQueries oracle ≤ 4 * d ^ 2 + 2 * d + 3 := by
  unfold gaussStepProg
  cases findPivotAux state.1 ⟨k, hk⟩ k (le_of_lt hk) with
  | none => simp
  | some p => exact countQueries_gaussStepPivot_le oracle _ _ _ _ _

private theorem countQueries_gaussLoopProg_le {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery K ι → ι) (k : ℕ) (hk : k ≤ d)
    (A : Matrix (Fin d) (Fin d) K) :
    (gaussLoopProg k hk A).countQueries oracle ≤ k * (4 * d ^ 2 + 2 * d + 3) := by
  induction k with
  | zero => simp [gaussLoopProg]
  | succ m ih =>
    simp only [gaussLoopProg, FreeM.countQueries_bind]
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := countQueries_gaussStepProg_le oracle m hk
      ((gaussLoopProg m (Nat.le_of_succ_le hk) A).eval oracle)
    have hmul : (m + 1) * (4 * d ^ 2 + 2 * d + 3) =
        m * (4 * d ^ 2 + 2 * d + 3) + (4 * d ^ 2 + 2 * d + 3) := by ring
    omega

/-- Concrete Gauss–Jordan preprocessing uses at most `4d³ + 2d² + 3d` arithmetic operations. -/
theorem countQueries_gaussPreprocProg_le {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery K ι → ι) (A : Matrix (Fin d) (Fin d) K) :
    (gaussPreprocProg A).countQueries oracle ≤ 4 * d ^ 3 + 2 * d ^ 2 + 3 * d := by
  simp only [gaussPreprocProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h := countQueries_gaussLoopProg_le oracle d (le_refl d) A
  have hmul : d * (4 * d ^ 2 + 2 * d + 3) = 4 * d ^ 3 + 2 * d ^ 2 + 3 * d := by ring
  omega

/-- Loop invariant preserved by `gaussLoopProg` on an invertible matrix `A`. -/
private def GaussInv {d : ℕ} (A : Matrix (Fin d) (Fin d) K) (k : ℕ)
    (st : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K × K) : Prop :=
  st.1 = st.2.1 * A ∧
  A.det = st.2.2 * st.1.det ∧
  ∀ j : Fin d, j.val < k → ∀ r : Fin d, st.1 r j = if r = j then 1 else 0

private theorem gaussStepProg_preserves_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : A.det ≠ 0) (k : ℕ) (hk : k < d)
    {st : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K × K}
    (hinv : GaussInv A k st) :
    GaussInv A (k + 1) ((gaussStepProg k hk st).eval ArithDivQuery.honest) := by
  rcases st with ⟨M, N, detAcc⟩
  rcases hinv with ⟨hMN, hdetA, hcols⟩
  dsimp only at hMN hdetA hcols
  have hMdet : M.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdetA; exact hA hdetA
  let col : Fin d := ⟨k, hk⟩
  have hpiv_exists : findPivotAux M col k (le_of_lt hk) ≠ none := by
    intro hnone
    obtain ⟨p, hpk, hpne⟩ := exists_pivot_of_det_ne_zero M hMdet k hk hcols
    exact hpne (findPivotAux_none M col k (le_of_lt hk) hnone p hpk)
  cases hfind : findPivotAux M col k (le_of_lt hk) with
  | none => exact (hpiv_exists hfind).elim
  | some p =>
    obtain ⟨hpk, hpne⟩ := findPivotAux_some M col k (le_of_lt hk) hfind
    -- Analyze the three elementary row operations: swap, scale, eliminate
    set σ := Equiv.swap col p
    set M1 := M.submatrix σ id
    set N1 := N.submatrix σ id
    have hMN1 : M1 = N1 * A := by
      ext r c; simp [M1, N1, hMN, Matrix.mul_apply]
    have hdet1_eq : (if p = col then detAcc else 0 - detAcc) * M1.det = A.det := by
      have hperm : M1.det = Equiv.Perm.sign σ * M.det := Matrix.det_permute σ M
      rw [hperm]
      by_cases hpc : p = col
      · subst hpc
        simp [σ, hdetA]
      · have hcp : col ≠ p := Ne.symm hpc
        simp [σ, hpc, Equiv.Perm.sign_swap hcp, hdetA]
    have hcols1 : ∀ j : Fin d, j.val < k → ∀ r : Fin d, M1 r j = if r = j then 1 else 0 := by
      intro j hj r
      have hσj : σ j = j := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; subst h; exact Nat.lt_irrefl _ hj
        · intro h; subst h; omega
      have hiff : σ r = j ↔ r = j := by
        constructor
        · intro h; rw [← hσj] at h; exact σ.injective h
        · intro h; rw [h, hσj]
      simpa [M1, hiff] using hcols j hj (σ r)
    have hpiv_ne : M1 col col ≠ 0 := by
      simpa [M1, σ] using hpne
    set piv := M1 col col
    set invPiv := (1 : K) / piv
    set M2 := M1.updateRow col (fun c ↦ invPiv * M1 col c)
    set N2 := N1.updateRow col (fun c ↦ invPiv * N1 col c)
    have hMN2 : M2 = N2 * A := by
      ext r c
      by_cases hr : r = col
      · subst hr
        simp only [M2, N2, Matrix.updateRow_self, Matrix.mul_apply, hMN1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · simp [M2, N2, Matrix.updateRow_ne hr, hMN1, Matrix.mul_apply]
    have hdet2_eq : ((if p = col then detAcc else 0 - detAcc) * piv) * M2.det = A.det := by
      have hscale : M2.det = invPiv * M1.det := by
        simpa [M2, Pi.smul_def, smul_eq_mul] using
          Matrix.det_updateRow_smul M1 col invPiv (M1 col)
      rw [hscale]
      calc
        ((if p = col then detAcc else 0 - detAcc) * piv) * (invPiv * M1.det)
            = (if p = col then detAcc else 0 - detAcc) * M1.det * (piv * invPiv) := by ring
        _ = A.det * 1 := by rw [hdet1_eq, mul_one_div_cancel hpiv_ne]
        _ = A.det := mul_one _
    have hcols2 : ∀ j : Fin d, j.val < k → ∀ r : Fin d, M2 r j = if r = j then 1 else 0 := by
      intro j hj r
      by_cases hr : r = col
      · subst hr
        have hne : col ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
        simp [M2, Matrix.updateRow_self, hcols1 j hj col, hne]
      · simp [M2, Matrix.updateRow_ne hr, hcols1 j hj r]
    have hM2_diag : M2 col col = 1 := by
      simp only [M2, Matrix.updateRow_self, invPiv, one_div]
      exact inv_mul_cancel₀ hpiv_ne
    -- Elimination step as left-multiplication by unit transvection E
    let v : Fin d → K := fun r ↦ if r = col then 0 else -(M2 r col)
    let E : Matrix (Fin d) (Fin d) K := 1 + vecMulVec v (Pi.single col 1)
    have hE_det : E.det = 1 := by
      have h1 : IsUnit (1 : Matrix (Fin d) (Fin d) K) := isUnit_one
      rw [Matrix.det_add_vecMulVec h1]
      simp [v, single_dotProduct]
    set M3 := Matrix.of fun r c ↦ if r = col then M2 r c else M2 r c - M2 r col * M2 col c
    set N3 := Matrix.of fun r c ↦ if r = col then N2 r c else N2 r c - M2 r col * N2 col c
    have hM3_eq : M3 = E * M2 := by
      ext r c
      simp only [M3, E, Matrix.of_apply, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul,
        vecMulVec_apply, Matrix.add_apply, v]
      have hrow : Pi.single col (1 : K) ᵥ* M2 = M2 col := by
        ext j; simp [vecMul, single_dotProduct]
      rw [hrow]
      by_cases hr : r = col
      · simp [hr]
      · simp [hr]; ring
    have hN3_eq : N3 = E * N2 := by
      ext r c
      simp only [N3, E, Matrix.of_apply, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul,
        vecMulVec_apply, Matrix.add_apply, v]
      have hrow : Pi.single col (1 : K) ᵥ* N2 = N2 col := by
        ext j; simp [vecMul, single_dotProduct]
      rw [hrow]
      by_cases hr : r = col
      · simp [hr]
      · simp [hr]; ring
    have heval : (gaussStepProg k hk (M, N, detAcc)).eval ArithDivQuery.honest =
        (M3, N3, (if p = col then detAcc else 0 - detAcc) * piv) := by
      have hstep : gaussStepProg k hk (M, N, detAcc) = gaussStepPivot M1 N1 detAcc col p := by
        unfold gaussStepProg
        simpa [M1, N1, σ, col] using congrArg (fun o ↦ match o with
          | none => pure (0, 0, 0)
          | some q => gaussStepPivot (M.submatrix (Equiv.swap col q) id)
              (N.submatrix (Equiv.swap col q) id) detAcc col q) hfind
      rw [hstep]
      unfold gaussStepPivot
      by_cases hpc : p = col <;>
        simp only [hpc, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, ArithDivQuery.eval_doSub,
          ArithDivQuery.eval_doDiv, ArithDivQuery.eval_doMul, eval_qVecOfFn, eval_qMatOfFn] <;>
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
        (ext r c; simp only [M3, N3, M2, N2, piv, invPiv, Matrix.of_apply];
          by_cases hr : r = col <;> simp [hr])
    rw [heval]
    refine ⟨?_, ?_, ?_⟩
    · rw [hM3_eq, hN3_eq, hMN2, Matrix.mul_assoc]
    · rw [hM3_eq, Matrix.det_mul, hE_det, one_mul, hdet2_eq]
    · intro j hj r
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hne : col ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
        simp only [M3, Matrix.of_apply, hcols2 j hlt col, hne, ↓reduceIte, mul_zero, sub_zero]
        split <;> exact hcols2 j hlt r
      · have hjc : j = col := Fin.ext heq
        subst hjc
        simp only [M3, Matrix.of_apply, hM2_diag, mul_one, sub_self]
        by_cases hr : r = col
        · simp [hr, hM2_diag]
        · simp [hr]

private theorem gaussLoopProg_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : A.det ≠ 0)
    (k : ℕ) (hk : k ≤ d) :
    GaussInv A k ((gaussLoopProg k hk A).eval ArithDivQuery.honest) := by
  induction k with
  | zero =>
    refine ⟨by simp [gaussLoopProg], by simp [gaussLoopProg], fun j hj ↦ by omega⟩
  | succ m ih =>
    simp only [gaussLoopProg, FreeM.eval_bind]
    exact gaussStepProg_preserves_inv hA m hk (ih (Nat.le_of_succ_le hk))

/-- Correctness of concrete Gauss–Jordan preprocessing: for every invertible `A`,
`(gaussPreprocProg A).eval ArithDivQuery.honest = (A⁻¹, A.det)`. -/
theorem eval_gaussPreprocProg {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) :
    (gaussPreprocProg A).eval ArithDivQuery.honest = (A⁻¹, A.det) := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hA)
  have hinv := gaussLoopProg_inv hdet d (le_refl d)
  set res := (gaussLoopProg d (le_refl d) A).eval ArithDivQuery.honest
  have hM1 : res.1 = 1 := by
    ext r j
    simpa [Matrix.one_apply] using hinv.2.2 j j.isLt r
  have hNA : res.2.1 * A = 1 := by
    rw [← hinv.1, hM1]
  have hNinv : res.2.1 = A⁻¹ := inv_eq_left_inv hNA |>.symm
  have hdet_eq : res.2.2 = A.det := by
    have h := hinv.2.1
    rw [hM1, Matrix.det_one, mul_one] at h
    exact h.symm
  simp only [gaussPreprocProg, FreeM.eval_bind, FreeM.eval_pure]
  exact Prod.ext hNinv hdet_eq

end GaussJordan

/-! ## 4. Multi-Step Dynamic Execution & Proposition 1 (`dynamic_det`) -/

section Proposition1

/-- Apply a sequence of column updates `[(i₁, u₁), …, (iₘ, uₘ)]` to a matrix `A`. -/
def applyColUpdates {R : Type u} {d : ℕ} (A : Matrix (Fin d) (Fin d) R) :
    List (Fin d × (Fin d → R)) → Matrix (Fin d) (Fin d) R
  | [] => A
  | (i, u) :: rest => applyColUpdates (A.updateCol i u) rest

/-- Predicate that every intermediate matrix along a column-update sequence is non-singular. -/
def AllNonSingularUpdates {R : Type u} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) : List (Fin d × (Fin d → R)) → Prop
  | [] => IsUnit A
  | (i, u) :: rest => IsUnit A ∧ AllNonSingularUpdates (A.updateCol i u) rest

/-- Execute a sequence of `dyn_inv` column updates in `FreeM (ArithDivQuery K)`. -/
def runDynInvUpdates {K : Type u} [Zero K] [One K] {d : ℕ}
    (state : Matrix (Fin d) (Fin d) K × K) :
    List (Fin d × (Fin d → K)) → FreeM (ArithDivQuery K) (Matrix (Fin d) (Fin d) K × K)
  | [] => pure state
  | (i, u) :: rest => do
    let next ← dynInvUpdateProg state.1 state.2 i u
    runDynInvUpdates next rest

/-- Execute a sequence of `dyn_adj` column updates in `FreeM (ArithDivQuery R)`. -/
def runDynAdjUpdates {R : Type u} [Zero R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (state : Matrix (Fin d) (Fin d) R × R) :
    List (Fin d × (Fin d → R)) → FreeM (ArithDivQuery R) (Matrix (Fin d) (Fin d) R × R)
  | [] => pure state
  | (i, u) :: rest => do
    let next ← dynAdjUpdateProg A state.1 state.2 i u
    runDynAdjUpdates (A.updateCol i u) next rest

/-- Multi-step correctness of `dyn_inv`: across any sequence of non-singular column updates,
`runDynInvUpdates` maintains the exact `(A_m⁻¹, det A_m)`. -/
theorem eval_runDynInvUpdates {K : Type u} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (updates : List (Fin d × (Fin d → K)))
    (hns : AllNonSingularUpdates A updates) :
    (runDynInvUpdates (A⁻¹, A.det) updates).eval ArithDivQuery.honest =
      ((applyColUpdates A updates)⁻¹, (applyColUpdates A updates).det) := by
  induction updates generalizing A with
  | nil => simp [runDynInvUpdates, applyColUpdates]
  | cons upd rest ih =>
    rcases upd with ⟨i, u⟩
    rcases hns with ⟨hA, hrest⟩
    have hA' : IsUnit (A.updateCol i u) := by
      cases rest with
      | nil => exact hrest
      | cons _ _ => exact hrest.1
    simp only [runDynInvUpdates, applyColUpdates, FreeM.eval_bind,
      eval_dynInvUpdateProg hA hA']
    exact ih (A.updateCol i u) hrest

/-- Per-sequence operation count of `dyn_inv`: at most `updates.length * (4d² + 2d + 2)`. -/
theorem countQueries_runDynInvUpdates_le {K : Type u} [Zero K] [One K] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery K ι → ι)
    (state : Matrix (Fin d) (Fin d) K × K) (updates : List (Fin d × (Fin d → K))) :
    (runDynInvUpdates state updates).countQueries oracle ≤
      updates.length * (4 * d ^ 2 + 2 * d + 2) := by
  induction updates generalizing state with
  | nil => simp [runDynInvUpdates]
  | cons upd rest ih =>
    rcases upd with ⟨i, u⟩
    simp only [runDynInvUpdates, List.length_cons, FreeM.countQueries_bind]
    have h1 := countQueries_dynInvUpdateProg_le oracle state.1 state.2 i u
    have h2 := ih ((dynInvUpdateProg state.1 state.2 i u).eval oracle)
    have hmul : (rest.length + 1) * (4 * d ^ 2 + 2 * d + 2) =
        (4 * d ^ 2 + 2 * d + 2) + rest.length * (4 * d ^ 2 + 2 * d + 2) := by ring
    omega

/-- Multi-step correctness of `dyn_adj` over `ℤ`: across any sequence of non-singular integer
column updates, `runDynAdjUpdates` maintains the exact `(A_m^{adj}, det A_m)` using exact
integer division. -/
theorem eval_runDynAdjUpdates_int {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (updates : List (Fin d × (Fin d → ℤ)))
    (hns : ∀ k ≤ updates.length, (applyColUpdates A (updates.take k)).det ≠ 0) :
    (runDynAdjUpdates A (A.adjugate, A.det) updates).eval ArithDivQuery.honest =
      ((applyColUpdates A updates).adjugate, (applyColUpdates A updates).det) := by
  induction updates generalizing A with
  | nil => simp [runDynAdjUpdates, applyColUpdates]
  | cons upd rest ih =>
    rcases upd with ⟨i, u⟩
    have hA : A.det ≠ 0 := by simpa [applyColUpdates] using hns 0 (Nat.zero_le _)
    simp only [runDynAdjUpdates, applyColUpdates, FreeM.eval_bind,
      eval_dynAdjUpdateProg_int hA]
    refine ih (A.updateCol i u) fun k hk ↦ ?_
    have hk' := hns (k + 1) (Nat.succ_le_succ hk)
    simpa [applyColUpdates] using hk'

/-- Per-sequence operation count of `dyn_adj`: at most `updates.length * (6d² + d + 1)`. -/
theorem countQueries_runDynAdjUpdates_le {R : Type u} [Zero R] {d : ℕ}
    (oracle : {ι : Type u} → ArithDivQuery R ι → ι)
    (A : Matrix (Fin d) (Fin d) R) (state : Matrix (Fin d) (Fin d) R × R)
    (updates : List (Fin d × (Fin d → R))) :
    (runDynAdjUpdates A state updates).countQueries oracle ≤
      updates.length * (6 * d ^ 2 + d + 1) := by
  induction updates generalizing A state with
  | nil => simp [runDynAdjUpdates]
  | cons upd rest ih =>
    rcases upd with ⟨i, u⟩
    simp only [runDynAdjUpdates, List.length_cons, FreeM.countQueries_bind]
    have h1 := countQueries_dynAdjUpdateProg_le oracle A state.1 state.2 i u
    have h2 := ih (A.updateCol i u) ((dynAdjUpdateProg A state.1 state.2 i u).eval oracle)
    have hmul : (rest.length + 1) * (6 * d ^ 2 + d + 1) =
        (6 * d ^ 2 + d + 1) + rest.length * (6 * d ^ 2 + d + 1) := by ring
    omega

/-- A static `(inv, det)` preprocessing algorithm for `d × d` matrices over `K` in the
`FreeM (ArithDivQuery K)` arithmetic-operation model, with asymptotic arithmetic cost `O(d^ω)`. -/
structure StaticInvDetSolver (K : Type u) [Field K] (ω : ℝ) where
  /-- Preprocessing program computing `(A⁻¹, det(A))`. -/
  preproc : ∀ {d : ℕ}, Matrix (Fin d) (Fin d) K →
    FreeM (ArithDivQuery K) (Matrix (Fin d) (Fin d) K × K)
  /-- Correctness on all invertible matrices. -/
  eval_preproc : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) K}, IsUnit A →
    (preproc A).eval ArithDivQuery.honest = (A⁻¹, A.det)
  /-- Worst-case arithmetic operation bound as a function of dimension `d`. -/
  preprocBound : ℕ → ℕ
  /-- Every matrix of size `d` uses at most `preprocBound d` arithmetic operations. -/
  count_preproc_le : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) K),
    (preproc A).countQueries ArithDivQuery.honest ≤ preprocBound d
  /-- Asymptotic complexity `preprocBound d = O(d^ω)`. -/
  preprocBound_isBigO :
    (fun d : ℕ ↦ (preprocBound d : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ ω)

/-- Concrete `StaticInvDetSolver` with exponent `ω = 3` realized unconditionally by
`gaussPreprocProg`. -/
def gaussStaticSolver (K : Type u) [Field K] [DecidableEq K] : StaticInvDetSolver K 3 where
  preproc := gaussPreprocProg
  eval_preproc := eval_gaussPreprocProg
  preprocBound d := 4 * d ^ 3 + 2 * d ^ 2 + 3 * d
  count_preproc_le A := countQueries_gaussPreprocProg_le ArithDivQuery.honest A
  preprocBound_isBigO := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨9, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hnonneg : 0 ≤ (4 * d ^ 3 + 2 * d ^ 2 + 3 * d : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hpow : (d : ℝ) ^ (3 : ℝ) = (d : ℝ) ^ (3 : ℕ) := Real.rpow_natCast d 3
    rw [hpow]
    push_cast
    have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
    nlinarith

/-- **Proposition 1 (`dynamic_det`, `main.tex:259-264`)**:
Given any static matrix-inversion/determinant algorithm with `O(d^ω)` arithmetic operations,
the dynamic determinant problem is solved using `O(d^ω)` arithmetic operations for preprocessing
and `O(d²)` arithmetic operations for every non-singular one-column update (and `O(d)` for
determinant-only queries), maintaining exact `(A⁻¹, det(A))` across arbitrary sequences of
non-singular column updates. -/
theorem proposition_dynamic_det {K : Type u} [Field K] {ω : ℝ}
    (S : StaticInvDetSolver K ω) :
    ∃ (preprocBound updateBound queryBound : ℕ → ℕ),
      (fun d : ℕ ↦ (preprocBound d : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ ω) ∧
      (fun d : ℕ ↦ (updateBound d : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) ∧
      (fun d : ℕ ↦ (queryBound d : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)) ∧
      (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K) (updates : List (Fin d × (Fin d → K))),
        AllNonSingularUpdates A updates →
        let prog := S.preproc A >>= fun st ↦ runDynInvUpdates st updates
        prog.eval ArithDivQuery.honest =
          ((applyColUpdates A updates)⁻¹, (applyColUpdates A updates).det) ∧
        (S.preproc A).countQueries ArithDivQuery.honest ≤ preprocBound d ∧
        (runDynInvUpdates (A⁻¹, A.det) updates).countQueries ArithDivQuery.honest ≤
          updates.length * updateBound d) ∧
      (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K) (_ : IsUnit A) (i : Fin d) (u : Fin d → K),
        (dynInvDetQueryProg A⁻¹ A.det i u).eval ArithDivQuery.honest = (A.updateCol i u).det ∧
        (dynInvDetQueryProg A⁻¹ A.det i u).countQueries ArithDivQuery.honest ≤ queryBound d) := by
  refine ⟨S.preprocBound, fun d ↦ 4 * d ^ 2 + 2 * d + 2, fun d ↦ 2 * d + 1,
    S.preprocBound_isBigO, ?_, ?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨8, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  · intro d A updates hns
    have hA : IsUnit A := by
      cases updates with
      | nil => exact hns
      | cons _ _ => exact hns.1
    refine ⟨?_, S.count_preproc_le A, countQueries_runDynInvUpdates_le _ _ _⟩
    simp only [FreeM.eval_bind, S.eval_preproc hA]
    exact eval_runDynInvUpdates A updates hns
  · intro d A hA i u
    exact ⟨eval_dynInvDetQueryProg hA i u, countQueries_dynInvDetQueryProg_le _ _ _ _ _⟩

/-- Unconditional instantiation of Proposition 1 with `ω = 3` using concrete Gauss–Jordan
preprocessing (`gaussPreprocProg`). -/
theorem proposition_dynamic_det_concrete (K : Type u) [Field K] [DecidableEq K] :
    ∃ (preprocBound updateBound queryBound : ℕ → ℕ),
      (fun d : ℕ ↦ (preprocBound d : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (3 : ℝ)) ∧
      (fun d : ℕ ↦ (updateBound d : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) ∧
      (fun d : ℕ ↦ (queryBound d : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)) ∧
      (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K) (updates : List (Fin d × (Fin d → K))),
        AllNonSingularUpdates A updates →
        let prog := gaussPreprocProg A >>= fun st ↦ runDynInvUpdates st updates
        prog.eval ArithDivQuery.honest =
          ((applyColUpdates A updates)⁻¹, (applyColUpdates A updates).det) ∧
        (gaussPreprocProg A).countQueries ArithDivQuery.honest ≤ preprocBound d ∧
        (runDynInvUpdates (A⁻¹, A.det) updates).countQueries ArithDivQuery.honest ≤
          updates.length * updateBound d) ∧
      (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K) (_ : IsUnit A) (i : Fin d) (u : Fin d → K),
        (dynInvDetQueryProg A⁻¹ A.det i u).eval ArithDivQuery.honest = (A.updateCol i u).det ∧
        (dynInvDetQueryProg A⁻¹ A.det i u).countQueries ArithDivQuery.honest ≤ queryBound d) :=
  proposition_dynamic_det (gaussStaticSolver K)

end Proposition1

end ArithmeticModel

end Papers.arxiv_1206_7067

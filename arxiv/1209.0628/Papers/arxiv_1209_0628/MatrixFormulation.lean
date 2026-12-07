module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Erdoğan Şen,
   "Some New Identities of Genocchi Numbers and Polynomials involving Bernoulli and Euler
   polynomials", arXiv:1209.0628 (v2), https://arxiv.org/abs/1209.0628, DOI:
   https://doi.org/10.1155/2014/760613. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1209_0628.Basis

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matrix Formulation of Genocchi Polynomials (Section 3)

This module formalizes Section 3 (*Further Remarks*) of Serkan Araci, Mehmet Acikgoz, and
Erdoğan Şen, *Some New Identities of Genocchi Numbers and Polynomials involving Bernoulli and Euler
polynomials* (`arXiv:1209.0628v2`):

* the upper-triangular $(n + 1) \times (n + 1)$ change-of-basis matrix `genocchiMatrix n` from the
  Genocchi basis $\{G_1(X), \dots, G_{n+1}(X)\}$ to the monomial power basis $\{1, X, \dots, X^n\}$
  of $\mathcal{P}_n$;
* upper-triangularity, diagonal entries $g_{i,i} = i + 1$, determinant
  $\det M_n = (n + 1)! \ne 0$, and matrix-vector representation
  $p(x) = (1, x, \dots, x^n)\, M_n\, (C_1, \dots, C_{n+1})^\mathsf{T}$;
* explicit low-degree Genocchi polynomials $G_1(X) = 1$, $G_2(X) = 2X - 1$,
  $G_3(X) = 3X^2 - 3X$, and the repaired $G_4(X) = 4X^3 - 6X^2 + 1$, together with the explicit
  quadratic ($n = 2$) and repaired cubic ($n = 3$) change-of-basis matrices.

## Main declarations

- `genocchiMatrix`, `genocchiMatrix_eq_coeff`: $(n + 1) \times (n + 1)$ change-of-basis matrix
- `genocchiMatrix_upperTriangular`, `genocchiMatrix_diag`, `det_genocchiMatrix`,
  `det_genocchiMatrix_ne_zero`: structural properties and nonsingularity
- `aeval_genocchi_eq_powerRow_mul_genocchiMatrix`,
  `poly_eq_powerRow_mul_genocchiMatrix_mulVec`,
  `degreeLE_eval_eq_powerRow_mul_genocchiMatrix_mulVec`: matrix representation of polynomials in
  $\mathcal{P}_n$
- `genocchi_three`, `genocchi_four`, `genocchiMatrix_two`, `genocchiMatrix_three`,
  `quadratic_matrix_representation`, `cubic_matrix_representation`: explicit low-degree
  polynomials and quadratic/cubic matrix formulations

## Source correspondence

- `main.tex` (`arXiv:1209.0628v2`):
  - Section 3, Eq. (37) and matrix factorization (lines 661–710):
    `genocchiMatrix`, `genocchiMatrix_upperTriangular`, `det_genocchiMatrix`,
    `aeval_genocchi_eq_powerRow_mul_genocchiMatrix`,
    `poly_eq_powerRow_mul_genocchiMatrix_mulVec`,
    `degreeLE_eval_eq_powerRow_mul_genocchiMatrix_mulVec`
  - Low-degree list (lines 713–716): `Polynomial.genocchi_one`, `Polynomial.genocchi_two`
    (imported), `genocchi_three`, `genocchi_four` (repaired)
  - Quadratic case $n = 2$ (lines 718–737): `genocchiMatrix_two`,
    `quadratic_matrix_representation`
  - Cubic case $n = 3$ (lines 739–753): `genocchiMatrix_three`,
    `cubic_matrix_representation` (repaired)

This module proves the repaired $G_4(X) = 4 X^3 - 6 X^2 + 1$ and cubic matrix representation;
compiling counterexamples appear in `ErrataCounterexamples.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1209_0628

open Finset Matrix Polynomial

section GenocchiChangeOfBasisMatrix

/-- The $(n + 1) \times (n + 1)$ change-of-basis matrix $M_n = (g_{i,j})$ expressing the Genocchi
basis $\{G_1(X), \dots, G_{n+1}(X)\}$ in the monomial power basis $\{1, X, \dots, X^n\}$:
$(M_n)_{i,j} = \binom{j + 1}{i} G_{j + 1 - i}$ for $i \le j$, and $0$ for $i > j$. -/
def genocchiMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ (j : ℕ) then
      (((j : ℕ) + 1).choose (i : ℕ) : ℚ) * genocchiNumber ((j : ℕ) + 1 - (i : ℕ))
    else 0

/-- Entry formula for `genocchiMatrix`. -/
theorem genocchiMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    genocchiMatrix n i j =
      if (i : ℕ) ≤ (j : ℕ) then
        (((j : ℕ) + 1).choose (i : ℕ) : ℚ) * genocchiNumber ((j : ℕ) + 1 - (i : ℕ))
      else 0 := rfl

/-- The $(i, j)$ entry of `genocchiMatrix n` is the $X^i$-coefficient of $G_{j+1}(X)$. -/
theorem genocchiMatrix_eq_coeff (n : ℕ) (i j : Fin (n + 1)) :
    genocchiMatrix n i j = (Polynomial.genocchi ((j : ℕ) + 1)).coeff (i : ℕ) := by
  rw [genocchiMatrix_apply, coeff_genocchi]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hij1 : (i : ℕ) ≤ (j : ℕ) + 1 := Nat.le_succ_of_le hij
    rw [ite_eq_left hij, ite_eq_left hij1, Nat.choose_symm hij1]
  · rw [ite_eq_right hij]
    split_ifs with h1
    · have heq : (i : ℕ) = (j : ℕ) + 1 := by omega
      rw [heq, Nat.sub_self, genocchiNumber_zero, mul_zero]
    · rfl

/-- `genocchiMatrix n` is upper triangular: all strictly subdiagonal entries vanish. -/
theorem genocchiMatrix_upperTriangular (n : ℕ) {i j : Fin (n + 1)} (h : j < i) :
    genocchiMatrix n i j = 0 := by
  rw [genocchiMatrix_apply, ite_eq_right (by omega : ¬ (i : ℕ) ≤ (j : ℕ))]

/-- The $i$-th diagonal entry of `genocchiMatrix n` is $i + 1$. -/
theorem genocchiMatrix_diag (n : ℕ) (i : Fin (n + 1)) :
    genocchiMatrix n i i = ((i : ℕ) + 1 : ℚ) := by
  rw [genocchiMatrix_apply, ite_eq_left (le_refl (i : ℕ)), Nat.add_sub_cancel_left,
    genocchiNumber_one, mul_one]
  have hch : ((i : ℕ) + 1).choose (i : ℕ) = (i : ℕ) + 1 := Nat.choose_succ_self_right _
  rw [hch]
  push_cast
  rfl

/-- The determinant of `genocchiMatrix n` equals $(n + 1)!$. -/
theorem det_genocchiMatrix (n : ℕ) :
    (genocchiMatrix n).det = ((n + 1).factorial : ℚ) := by
  have htri : (genocchiMatrix n).BlockTriangular id := fun i j h ↦
    genocchiMatrix_upperTriangular n h
  rw [Matrix.det_of_isUpperTriangular htri]
  simp_rw [genocchiMatrix_diag]
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ ((k : ℚ) + 1))]
  have hfac : ∀ m : ℕ, (∏ k ∈ Finset.range m, ((k : ℚ) + 1)) = (m.factorial : ℚ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
  exact hfac (n + 1)

/-- `genocchiMatrix n` has nonzero determinant and is therefore invertible over $\mathbb{Q}$. -/
theorem det_genocchiMatrix_ne_zero (n : ℕ) : (genocchiMatrix n).det ≠ 0 := by
  rw [det_genocchiMatrix]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))

/-- Column factorization of the Genocchi basis via `genocchiMatrix n`: for any commutative
$\mathbb{Q}$-algebra $R$, $x \in R$, and $j \in \mathrm{Fin}\,(n + 1)$,
$G_{j+1}(x) = \sum_{i=0}^n x^i\, (M_n)_{i,j}$. -/
theorem aeval_genocchi_eq_powerRow_mul_genocchiMatrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) (j : Fin (n + 1)) :
    aeval x (Polynomial.genocchi ((j : ℕ) + 1)) =
      ∑ i : Fin (n + 1), x ^ (i : ℕ) * algebraMap ℚ R (genocchiMatrix n i j) := by
  have hdeg : (Polynomial.genocchi ((j : ℕ) + 1)).natDegree < n + 1 := by
    rw [natDegree_genocchi_add_one]
    exact j.isLt
  rw [Polynomial.aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, genocchiMatrix_eq_coeff, mul_comm]

/-- Matrix representation of a linear combination of Genocchi polynomials:
$\sum_{j=0}^n c_j G_{j+1}(x) = (1, x, \dots, x^n) \cdot (M_n c)$. -/
theorem poly_eq_powerRow_mul_genocchiMatrix_mulVec (n : ℕ) (c : Fin (n + 1) → ℚ) (x : ℚ) :
    (∑ j : Fin (n + 1), c j * (Polynomial.genocchi ((j : ℕ) + 1)).eval x) =
      (fun i : Fin (n + 1) ↦ x ^ (i : ℕ)) ⬝ᵥ (genocchiMatrix n).mulVec c := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol := aeval_genocchi_eq_powerRow_mul_genocchiMatrix (R := ℚ) n x j
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hcol
  rw [hcol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every polynomial $p \in \mathcal{P}_n = \mathrm{degreeLE}\ \mathbb{Q}\ n$ admits the matrix
representation $p(x) = (1, x, \dots, x^n) \cdot M_n \cdot \mathrm{repr}(p)$ in the Genocchi basis.
-/
theorem degreeLE_eval_eq_powerRow_mul_genocchiMatrix_mulVec (n : ℕ)
    (p : Polynomial.degreeLE ℚ n) (x : ℚ) :
    (p : ℚ[X]).eval x =
      (fun i : Fin (n + 1) ↦ x ^ (i : ℕ)) ⬝ᵥ
        (genocchiMatrix n).mulVec (fun j ↦ (genocchiBasis n).repr p j) := by
  rw [← poly_eq_powerRow_mul_genocchiMatrix_mulVec]
  have hlin := (genocchiBasis n).sum_repr p
  have hval : (p : ℚ[X]) =
      ∑ j : Fin (n + 1), C ((genocchiBasis n).repr p j) * Polynomial.genocchi ((j : ℕ) + 1) := by
    conv_lhs => rw [← hlin]
    simp only [Submodule.coe_sum, SetLike.val_smul, smul_eq_C_mul, genocchiBasis_apply]
  rw [hval, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

end GenocchiChangeOfBasisMatrix

section ExplicitLowDegreeExamples

/-- The third Genocchi polynomial is $G_3(X) = 3 X^2 - 3 X$. -/
theorem genocchi_three : Polynomial.genocchi 3 = 3 * X ^ 2 - 3 * X := by
  apply Polynomial.funext
  intro x
  simp [Polynomial.eval_genocchi, Finset.sum_range_succ]
  ring

/-- The fourth Genocchi polynomial is $G_4(X) = 4 X^3 - 6 X^2 + 1$ (repairing the sign of the
constant term printed in Section 3 of `arXiv:1209.0628v2`). -/
theorem genocchi_four : Polynomial.genocchi 4 = 4 * X ^ 3 - 6 * X ^ 2 + 1 := by
  apply Polynomial.funext
  intro x
  have h42 : (Nat.choose 4 2 : ℚ) = 6 := by decide
  simp [Polynomial.eval_genocchi, Finset.sum_range_succ, h42]
  ring

/-- Explicit entries of the quadratic ($n = 2$) Genocchi change-of-basis matrix:
$M_2 = \begin{pmatrix} 1 & -1 & 0 \\ 0 & 2 & -3 \\ 0 & 0 & 3 \end{pmatrix}$. -/
theorem genocchiMatrix_two :
    genocchiMatrix 2 =
      Matrix.of fun (i j : Fin 3) ↦
        match i.val, j.val with
        | 0, 0 => (1 : ℚ)
        | 0, 1 => -1
        | 0, 2 => 0
        | 1, 1 => 2
        | 1, 2 => -3
        | 2, 2 => 3
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [genocchiMatrix_apply]

/-- Explicit entries of the repaired cubic ($n = 3$) Genocchi change-of-basis matrix:
$M_3 = \begin{pmatrix} 1 & -1 & 0 & 1 \\ 0 & 2 & -3 & 0 \\ 0 & 0 & 3 & -6 \\ 0 & 0 & 0 & 4
\end{pmatrix}$. -/
theorem genocchiMatrix_three :
    genocchiMatrix 3 =
      Matrix.of fun (i j : Fin 4) ↦
        match i.val, j.val with
        | 0, 0 => (1 : ℚ)
        | 0, 1 => -1
        | 0, 2 => 0
        | 0, 3 => 1
        | 1, 1 => 2
        | 1, 2 => -3
        | 1, 3 => 0
        | 2, 2 => 3
        | 2, 3 => -6
        | 3, 3 => 4
        | _, _ => 0 := by
  have h42 : (Nat.choose 4 2 : ℚ) = 6 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [genocchiMatrix_apply, h42]

/-- Quadratic ($n = 2$) matrix representation: for any coefficients $c_0, c_1, c_2 \in \mathbb{Q}$,
$c_0 G_1(x) + c_1 G_2(x) + c_2 G_3(x) = (c_0 - c_1) + (2 c_1 - 3 c_2) x + 3 c_2 x^2$. -/
theorem quadratic_matrix_representation (c : Fin 3 → ℚ) (x : ℚ) :
    (∑ j : Fin 3, c j * (Polynomial.genocchi ((j : ℕ) + 1)).eval x) =
      (c 0 - c 1) + (2 * c 1 - 3 * c 2) * x + (3 * c 2) * x ^ 2 := by
  rw [poly_eq_powerRow_mul_genocchiMatrix_mulVec, genocchiMatrix_two]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- Repaired cubic ($n = 3$) matrix representation: for any $c_0, c_1, c_2, c_3 \in \mathbb{Q}$,
$c_0 G_1(x) + c_1 G_2(x) + c_2 G_3(x) + c_3 G_4(x) =
(c_0 - c_1 + c_3) + (2 c_1 - 3 c_2) x + (3 c_2 - 6 c_3) x^2 + 4 c_3 x^3$. -/
theorem cubic_matrix_representation (c : Fin 4 → ℚ) (x : ℚ) :
    (∑ j : Fin 4, c j * (Polynomial.genocchi ((j : ℕ) + 1)).eval x) =
      (c 0 - c 1 + c 3) + (2 * c 1 - 3 * c 2) * x + (3 * c 2 - 6 * c 3) * x ^ 2 +
        (4 * c 3) * x ^ 3 := by
  rw [poly_eq_powerRow_mul_genocchiMatrix_mulVec, genocchiMatrix_three]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

end ExplicitLowDegreeExamples

end Papers.arxiv_1209_0628

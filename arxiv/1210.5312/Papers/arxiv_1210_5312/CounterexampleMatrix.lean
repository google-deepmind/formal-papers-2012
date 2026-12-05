module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, "On the dimension of splines spaces
   over T-meshes with smoothing cofactor-conformality method", arXiv:1210.5312v1,
   https://arxiv.org/abs/1210.5312v1. Original paper copyright (c) 2012 Xin Li, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit `16 × 16` Conformality Matrix and Dimension Instability Counterexample

Formalizes Section 5.1 (`\label{fig:counter}`) of Xin Li (*"On the dimension of splines spaces
over T-meshes with smoothing cofactor-conformality method"*, `arXiv:1210.5312`) under standard
Lean axioms:

* **`counterexampleMatrix s t`**: the explicit `16 × 16` vertex-conformality matrix for the
  spline space `S(3, 3, 2, 2, T)` on a four-edge cycle T-mesh with horizontal knots
  `s 0 .. s 7` (`s₁ .. s₈`) and vertical knots `t 0 .. t 7` (`t₁ .. t₈`), composed of four
  overlapping `4 × 5` Vandermonde blocks.
* **`det_counterexampleMatrix`**: exact closed-form polynomial formula for
  `(counterexampleMatrix s t).det` for arbitrary knots `s t : Fin 8 → ℝ`, expressed both in
  factored `3 × 3` Vandermonde form and as a difference of products of `4 × 4` Vandermonde
  determinants.
* **Rank and nullity instability**: for the uniform knot grid `stdKnots` (`sᵢ = i`, `tⱼ = j`),
  `(counterexampleMatrix stdKnots stdKnots).det = 0` and
  `Module.finrank ℝ (LinearMap.ker (counterexampleLinMap stdKnots stdKnots)) = 1`; for any small
  perturbation `s₃ = 3 + ε` (`0 < ε < 1`),
  `(counterexampleMatrix (perturbedKnots ε) stdKnots).det ≠ 0` and
  `Module.finrank ℝ (LinearMap.ker (counterexampleLinMap (perturbedKnots ε) stdKnots)) = 0`.
  On the 33-cell outer-corner-trimmed mesh (`counterexampleMesh33`, base count `48`) this yields
  the paper's reported drop `49 → 48`, while on the drawn 37-cell Figure 8 mesh
  (`counterexampleMesh37`, base count `52`) it yields `53 → 52` (see `CounterexampleMesh` and
  `README.md#formalization-notes`).
-/

public section

open Matrix

namespace Papers.arxiv_1210_5312

/-! ## Vandermonde Factors and the `16 × 16` Conformality Matrix -/

/-- Closed-form determinant `(b - a) * (c - a) * (c - b)` of a `3 × 3` Vandermonde matrix. -/
@[expose] def vandermonde3 (a b c : ℝ) : ℝ :=
  (b - a) * (c - a) * (c - b)

/-- Closed-form determinant of a `4 × 4` Vandermonde matrix with nodes `(a, b, c, d)`. -/
@[expose] def vandermonde4 (a b c d : ℝ) : ℝ :=
  (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)

/-- Unapplied definition equation for `vandermonde3`. -/
theorem vandermonde3_def :
    vandermonde3 = fun a b c ↦ (b - a) * (c - a) * (c - b) :=
  rfl

/-- Unapplied definition equation for `vandermonde4`. -/
theorem vandermonde4_def :
    vandermonde4 = fun a b c d ↦ (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) :=
  rfl

/-- Explicit `16 × 16` vertex-conformality matrix `M(s, t)` for the T-mesh counterexample of
Section 5.1 (`\label{fig:counter}`). Rows `0..3`, `4..7`, `8..11`, and `12..15` encode `C^2`
conformality along the four interior l-edges `e₁, e₂, e₃, e₄` across the 16 interior vertices
ordered cyclically starting at `v_{2,2}`, with `s 0 .. s 7` representing `s₁ .. s₈` and
`t 0 .. t 7` representing `t₁ .. t₈`. -/
@[expose] def counterexampleMatrix (s t : Fin 8 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < 4 then
      match j.1 with
      | 0 => s 1 ^ i.1
      | 1 => s 2 ^ i.1
      | 2 => s 3 ^ i.1
      | 3 => s 7 ^ i.1
      | 4 => s 6 ^ i.1
      | _ => 0
    else if i.1 < 8 then
      match j.1 with
      | 4 => t 1 ^ (i.1 - 4)
      | 5 => t 2 ^ (i.1 - 4)
      | 6 => t 3 ^ (i.1 - 4)
      | 7 => t 7 ^ (i.1 - 4)
      | 8 => t 6 ^ (i.1 - 4)
      | _ => 0
    else if i.1 < 12 then
      match j.1 with
      | 8 => s 6 ^ (i.1 - 8)
      | 9 => s 5 ^ (i.1 - 8)
      | 10 => s 4 ^ (i.1 - 8)
      | 11 => s 0 ^ (i.1 - 8)
      | 12 => s 1 ^ (i.1 - 8)
      | _ => 0
    else
      match j.1 with
      | 12 => t 6 ^ (i.1 - 12)
      | 13 => t 5 ^ (i.1 - 12)
      | 14 => t 4 ^ (i.1 - 12)
      | 15 => t 0 ^ (i.1 - 12)
      | 0 => t 1 ^ (i.1 - 12)
      | _ => 0

/-- Entry-evaluation equation for `counterexampleMatrix`. -/
@[simp]
theorem counterexampleMatrix_apply (s t : Fin 8 → ℝ) (i j : Fin 16) :
    counterexampleMatrix s t i j =
      if i.1 < 4 then
        match j.1 with
        | 0 => s 1 ^ i.1
        | 1 => s 2 ^ i.1
        | 2 => s 3 ^ i.1
        | 3 => s 7 ^ i.1
        | 4 => s 6 ^ i.1
        | _ => 0
      else if i.1 < 8 then
        match j.1 with
        | 4 => t 1 ^ (i.1 - 4)
        | 5 => t 2 ^ (i.1 - 4)
        | 6 => t 3 ^ (i.1 - 4)
        | 7 => t 7 ^ (i.1 - 4)
        | 8 => t 6 ^ (i.1 - 4)
        | _ => 0
      else if i.1 < 12 then
        match j.1 with
        | 8 => s 6 ^ (i.1 - 8)
        | 9 => s 5 ^ (i.1 - 8)
        | 10 => s 4 ^ (i.1 - 8)
        | 11 => s 0 ^ (i.1 - 8)
        | 12 => s 1 ^ (i.1 - 8)
        | _ => 0
      else
        match j.1 with
        | 12 => t 6 ^ (i.1 - 12)
        | 13 => t 5 ^ (i.1 - 12)
        | 14 => t 4 ^ (i.1 - 12)
        | 15 => t 0 ^ (i.1 - 12)
        | 0 => t 1 ^ (i.1 - 12)
        | _ => 0 :=
  rfl

/-- Linear map `ℝ^{16} →ₗ[ℝ] ℝ^{16}` represented by `counterexampleMatrix s t`. -/
@[expose] def counterexampleLinMap (s t : Fin 8 → ℝ) : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) :=
  Matrix.toLin' (counterexampleMatrix s t)

/-- Unapplied definition equation for `counterexampleLinMap`. -/
theorem counterexampleLinMap_def :
    counterexampleLinMap = fun s t ↦ Matrix.toLin' (counterexampleMatrix s t) :=
  rfl

/-- Application equation for `counterexampleLinMap`. -/
@[simp]
theorem counterexampleLinMap_apply (s t : Fin 8 → ℝ) (v : Fin 16 → ℝ) :
    counterexampleLinMap s t v = counterexampleMatrix s t *ᵥ v :=
  rfl

/-! ## Closed-Form Determinant via Row Reduction and Block Decomposition -/

/-- Monic cubic polynomial `(z - a) * (z - b) * (z - c)` with roots `a, b, c`. -/
private def cubicEval (a b c z : ℝ) : ℝ :=
  (z - a) * (z - b) * (z - c)

private lemma cubicEval_expand (a b c z : ℝ) :
    cubicEval a b c z =
      z ^ 3 - (a + b + c) * z ^ 2 + (a * b + b * c + c * a) * z - a * b * c := by
  unfold cubicEval
  ring

/-- Adding linear combinations of rows `r₀, r₁, r₂` to row `r₃` preserves `det`. -/
private lemma det_reduceCubicRow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r₀ r₁ r₂ r₃ : n)
    (h₀ : r₃ ≠ r₀) (h₁ : r₃ ≠ r₁) (h₂ : r₃ ≠ r₂) (e₁ e₂ e₃ : ℝ) :
    (A.updateRow r₃ (A r₃ + (-e₁) • A r₂ + e₂ • A r₁ + (-e₃) • A r₀)).det = A.det := by
  have step1 := Matrix.det_updateRow_add_smul_self A h₂ (-e₁)
  set A₁ := A.updateRow r₃ (A r₃ + (-e₁) • A r₂)
  have hA₁_r₁ : A₁ r₁ = A r₁ := Matrix.updateRow_ne h₁.symm
  have hA₁_r₀ : A₁ r₀ = A r₀ := Matrix.updateRow_ne h₀.symm
  have step2 := Matrix.det_updateRow_add_smul_self A₁ h₁ e₂
  set A₂ := A₁.updateRow r₃ (A₁ r₃ + e₂ • A₁ r₁)
  have hA₂_r₀ : A₂ r₀ = A r₀ := by
    dsimp [A₂]
    rw [Matrix.updateRow_ne h₀.symm, hA₁_r₀]
  have step3 := Matrix.det_updateRow_add_smul_self A₂ h₀ (-e₃)
  have hrow :
      A₂.updateRow r₃ (A₂ r₃ + (-e₃) • A₂ r₀) =
        A.updateRow r₃ (A r₃ + (-e₁) • A r₂ + e₂ • A r₁ + (-e₃) • A r₀) := by
    ext i j
    by_cases hi : i = r₃
    · subst hi
      rw [Matrix.updateRow_self, Matrix.updateRow_self, hA₂_r₀]
      simp only [A₂, Matrix.updateRow_self, hA₁_r₁, A₁]
    · simp only [Matrix.updateRow_ne hi, A₂, A₁]
  rw [← hrow, step3, step2, step1]

/-- Reduced `16 × 16` matrix obtained by eliminating the three interior columns of each `4 × 5`
block from its fourth row (`3, 7, 11, 15`). -/
private def reducedMatrix (s t : Fin 8 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    if i = 3 then
      if j = 0 then cubicEval (s 2) (s 3) (s 7) (s 1)
      else if j = 4 then cubicEval (s 2) (s 3) (s 7) (s 6)
      else 0
    else if i = 7 then
      if j = 4 then cubicEval (t 2) (t 3) (t 7) (t 1)
      else if j = 8 then cubicEval (t 2) (t 3) (t 7) (t 6)
      else 0
    else if i = 11 then
      if j = 8 then cubicEval (s 5) (s 4) (s 0) (s 6)
      else if j = 12 then cubicEval (s 5) (s 4) (s 0) (s 1)
      else 0
    else if i = 15 then
      if j = 12 then cubicEval (t 5) (t 4) (t 0) (t 6)
      else if j = 0 then cubicEval (t 5) (t 4) (t 0) (t 1)
      else 0
    else
      counterexampleMatrix s t i j

private lemma det_reducedMatrix (s t : Fin 8 → ℝ) :
    (reducedMatrix s t).det = (counterexampleMatrix s t).det := by
  let M₀ := counterexampleMatrix s t
  let e1_0 := s 2 + s 3 + s 7
  let e2_0 := s 2 * s 3 + s 3 * s 7 + s 7 * s 2
  let e3_0 := s 2 * s 3 * s 7
  let M₁ := M₀.updateRow 3 (M₀ 3 + (-e1_0) • M₀ 2 + e2_0 • M₀ 1 + (-e3_0) • M₀ 0)
  let e1_1 := t 2 + t 3 + t 7
  let e2_1 := t 2 * t 3 + t 3 * t 7 + t 7 * t 2
  let e3_1 := t 2 * t 3 * t 7
  let M₂ := M₁.updateRow 7 (M₁ 7 + (-e1_1) • M₁ 6 + e2_1 • M₁ 5 + (-e3_1) • M₁ 4)
  let e1_2 := s 5 + s 4 + s 0
  let e2_2 := s 5 * s 4 + s 4 * s 0 + s 0 * s 5
  let e3_2 := s 5 * s 4 * s 0
  let M₃ := M₂.updateRow 11 (M₂ 11 + (-e1_2) • M₂ 10 + e2_2 • M₂ 9 + (-e3_2) • M₂ 8)
  let e1_3 := t 5 + t 4 + t 0
  let e2_3 := t 5 * t 4 + t 4 * t 0 + t 0 * t 5
  let e3_3 := t 5 * t 4 * t 0
  let M₄ := M₃.updateRow 15 (M₃ 15 + (-e1_3) • M₃ 14 + e2_3 • M₃ 13 + (-e3_3) • M₃ 12)
  have hM₄ : M₄ = reducedMatrix s t := by
    ext i j
    by_cases h15 : i = 15
    · subst h15
      dsimp only [M₄, M₃, M₂, M₁, M₀, reducedMatrix]
      rw [Matrix.updateRow_self]
      have h15_ne : (15 : Fin 16) ≠ 3 ∧ (15 : Fin 16) ≠ 7 ∧ (15 : Fin 16) ≠ 11 := by decide
      simp only [h15_ne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.updateRow_ne (by decide : (15 : Fin 16) ≠ 11),
        Matrix.updateRow_ne (by decide : (15 : Fin 16) ≠ 7),
        Matrix.updateRow_ne (by decide : (15 : Fin 16) ≠ 3),
        Matrix.updateRow_ne (by decide : (14 : Fin 16) ≠ 11),
        Matrix.updateRow_ne (by decide : (14 : Fin 16) ≠ 7),
        Matrix.updateRow_ne (by decide : (14 : Fin 16) ≠ 3),
        Matrix.updateRow_ne (by decide : (13 : Fin 16) ≠ 11),
        Matrix.updateRow_ne (by decide : (13 : Fin 16) ≠ 7),
        Matrix.updateRow_ne (by decide : (13 : Fin 16) ≠ 3),
        Matrix.updateRow_ne (by decide : (12 : Fin 16) ≠ 11),
        Matrix.updateRow_ne (by decide : (12 : Fin 16) ≠ 7),
        Matrix.updateRow_ne (by decide : (12 : Fin 16) ≠ 3),
        Matrix.of_apply, counterexampleMatrix_apply]
      fin_cases j <;> simp [cubicEval_expand, e1_3, e2_3, e3_3] <;> ring
    · by_cases h11 : i = 11
      · subst h11
        dsimp only [M₄, M₃, M₂, M₁, M₀, reducedMatrix]
        rw [Matrix.updateRow_ne (by decide : (11 : Fin 16) ≠ 15), Matrix.updateRow_self]
        have h11_ne : (11 : Fin 16) ≠ 3 ∧ (11 : Fin 16) ≠ 7 := by decide
        simp only [h11_ne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.updateRow_ne (by decide : (11 : Fin 16) ≠ 7),
          Matrix.updateRow_ne (by decide : (11 : Fin 16) ≠ 3),
          Matrix.updateRow_ne (by decide : (10 : Fin 16) ≠ 7),
          Matrix.updateRow_ne (by decide : (10 : Fin 16) ≠ 3),
          Matrix.updateRow_ne (by decide : (9 : Fin 16) ≠ 7),
          Matrix.updateRow_ne (by decide : (9 : Fin 16) ≠ 3),
          Matrix.updateRow_ne (by decide : (8 : Fin 16) ≠ 7),
          Matrix.updateRow_ne (by decide : (8 : Fin 16) ≠ 3),
          Matrix.of_apply, counterexampleMatrix_apply]
        fin_cases j <;> simp [cubicEval_expand, e1_2, e2_2, e3_2] <;> ring
      · by_cases h7 : i = 7
        · subst h7
          dsimp only [M₄, M₃, M₂, M₁, M₀, reducedMatrix]
          rw [Matrix.updateRow_ne (by decide : (7 : Fin 16) ≠ 15),
            Matrix.updateRow_ne (by decide : (7 : Fin 16) ≠ 11), Matrix.updateRow_self]
          have h7_ne : (7 : Fin 16) ≠ 3 := by decide
          simp only [h7_ne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.updateRow_ne (by decide : (7 : Fin 16) ≠ 3),
            Matrix.updateRow_ne (by decide : (6 : Fin 16) ≠ 3),
            Matrix.updateRow_ne (by decide : (5 : Fin 16) ≠ 3),
            Matrix.updateRow_ne (by decide : (4 : Fin 16) ≠ 3),
            Matrix.of_apply, counterexampleMatrix_apply]
          fin_cases j <;> simp [cubicEval_expand, e1_1, e2_1, e3_1] <;> ring
        · by_cases h3 : i = 3
          · subst h3
            dsimp only [M₄, M₃, M₂, M₁, M₀, reducedMatrix]
            rw [Matrix.updateRow_ne (by decide : (3 : Fin 16) ≠ 15),
              Matrix.updateRow_ne (by decide : (3 : Fin 16) ≠ 11),
              Matrix.updateRow_ne (by decide : (3 : Fin 16) ≠ 7), Matrix.updateRow_self]
            simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.of_apply, counterexampleMatrix_apply]
            fin_cases j <;> simp [cubicEval_expand, e1_0, e2_0, e3_0] <;> ring
          · dsimp only [M₄, M₃, M₂, M₁, M₀, reducedMatrix]
            rw [Matrix.updateRow_ne h15, Matrix.updateRow_ne h11,
              Matrix.updateRow_ne h7, Matrix.updateRow_ne h3]
            simp [h3, h7, h11, h15]
  rw [← hM₄]
  have d4 := det_reduceCubicRow M₃ 12 13 14 15 (by decide) (by decide) (by decide) e1_3 e2_3 e3_3
  have d3 := det_reduceCubicRow M₂ 8 9 10 11 (by decide) (by decide) (by decide) e1_2 e2_2 e3_2
  have d2 := det_reduceCubicRow M₁ 4 5 6 7 (by decide) (by decide) (by decide) e1_1 e2_1 e3_1
  have d1 := det_reduceCubicRow M₀ 0 1 2 3 (by decide) (by decide) (by decide) e1_0 e2_0 e3_0
  exact d4.trans (d3.trans (d2.trans d1))

/-- `3 × 3` Vandermonde matrix with columns corresponding to nodes `(a, b, c)`. -/
private def v3Mat (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match j.1 with
    | 0 => a ^ i.1
    | 1 => b ^ i.1
    | _ => c ^ i.1

private lemma det_v3Mat (a b c : ℝ) :
    (v3Mat a b c).det = vandermonde3 a b c := by
  rw [Matrix.det_fin_three]
  simp [v3Mat, vandermonde3]
  ring

/-- `4 × 4` cyclic bidiagonal corner matrix. -/
private def cornerMat (α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => α₀
    | 0, 1 => β₀
    | 1, 1 => α₁
    | 1, 2 => β₁
    | 2, 2 => α₂
    | 2, 3 => β₂
    | 3, 3 => α₃
    | 3, 0 => β₃
    | _, _ => 0

private lemma det_cornerMat (α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃ : ℝ) :
    (cornerMat α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃).det = α₀ * α₁ * α₂ * α₃ - β₀ * β₁ * β₂ * β₃ := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, pow_zero, pow_one, one_mul, neg_one_sq]
  have h1 : cornerMat α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃ 1 0 = 0 := rfl
  have h2 : cornerMat α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃ 2 0 = 0 := rfl
  have h0 : cornerMat α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃ 0 0 = α₀ := rfl
  have h3 : cornerMat α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃ 3 0 = β₃ := rfl
  rw [h0, h1, h2, h3]
  have hsub0 : (cornerMat α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃).submatrix (Fin.succAbove 0) Fin.succ =
      !![α₁, β₁, 0; 0, α₂, β₂; 0, 0, α₃] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub3 : (cornerMat α₀ β₀ α₁ β₁ α₂ β₂ α₃ β₃).submatrix (Fin.succAbove 3) Fin.succ =
      !![β₀, 0, 0; α₁, β₁, 0; 0, α₂, β₂] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd0 : (!![α₁, β₁, 0; 0, α₂, β₂; 0, 0, α₃] : Matrix (Fin 3) (Fin 3) ℝ).det =
      α₁ * α₂ * α₃ := by
    rw [Matrix.det_fin_three]; simp
  have hd3 : (!![β₀, 0, 0; α₁, β₁, 0; 0, α₂, β₂] : Matrix (Fin 3) (Fin 3) ℝ).det =
      β₀ * β₁ * β₂ := by
    rw [Matrix.det_fin_three]; simp
  rw [hsub0, hsub3, hd0, hd3]
  ring

/-- Row permutation grouping the `12` interior rows first and the `4` reduced rows last. -/
private def rowPerm : Equiv.Perm (Fin 16) where
  toFun := ![0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 3, 7, 11, 15]
  invFun := ![0, 1, 2, 12, 3, 4, 5, 13, 6, 7, 8, 14, 9, 10, 11, 15]
  left_inv := by decide
  right_inv := by decide

/-- Column permutation grouping the `12` interior columns first and the `4` corner columns last. -/
private def colPerm : Equiv.Perm (Fin 16) where
  toFun := ![1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 0, 4, 8, 12]
  invFun := ![12, 0, 1, 2, 13, 3, 4, 5, 14, 6, 7, 8, 15, 9, 10, 11]
  left_inv := by decide
  right_inv := by decide

/-- Reindexing equivalence between `((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 4` and `Fin 16`. -/
private def blockIdxEquiv : ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 4 ≃ Fin 16 :=
  (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv

private lemma reducedMatrix_block_eq (s t : Fin 8 → ℝ) :
    let P := (reducedMatrix s t).submatrix rowPerm colPerm
    let V₀ := v3Mat (s 2) (s 3) (s 7)
    let V₁ := v3Mat (t 2) (t 3) (t 7)
    let V₂ := v3Mat (s 5) (s 4) (s 0)
    let V₃ := v3Mat (t 5) (t 4) (t 0)
    let D := cornerMat
      (cubicEval (s 2) (s 3) (s 7) (s 1)) (cubicEval (s 2) (s 3) (s 7) (s 6))
      (cubicEval (t 2) (t 3) (t 7) (t 1)) (cubicEval (t 2) (t 3) (t 7) (t 6))
      (cubicEval (s 5) (s 4) (s 0) (s 6)) (cubicEval (s 5) (s 4) (s 0) (s 1))
      (cubicEval (t 5) (t 4) (t 0) (t 6)) (cubicEval (t 5) (t 4) (t 0) (t 1))
    let B : Matrix ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) (Fin 4) ℝ :=
      Matrix.of fun r c ↦ P (blockIdxEquiv (Sum.inl r)) (blockIdxEquiv (Sum.inr c))
    P.submatrix blockIdxEquiv blockIdxEquiv =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.fromBlocks V₀ 0 0 V₁) 0 0 (Matrix.fromBlocks V₂ 0 0 V₃))
        B 0 D := by
  intro P V₀ V₁ V₂ V₃ D B
  have hrow0 : ∀ r : Fin 3, rowPerm (blockIdxEquiv (.inl (.inl (.inl r)))) = ⟨r.1, by omega⟩ := by
    decide
  have hrow1 : ∀ r : Fin 3, rowPerm (blockIdxEquiv (.inl (.inl (.inr r)))) =
      ⟨r.1 + 4, by omega⟩ := by decide
  have hrow2 : ∀ r : Fin 3, rowPerm (blockIdxEquiv (.inl (.inr (.inl r)))) =
      ⟨r.1 + 8, by omega⟩ := by decide
  have hrow3 : ∀ r : Fin 3, rowPerm (blockIdxEquiv (.inl (.inr (.inr r)))) =
      ⟨r.1 + 12, by omega⟩ := by decide
  have hrow4 : ∀ r : Fin 4, rowPerm (blockIdxEquiv (.inr r)) =
      ⟨4 * r.1 + 3, by omega⟩ := by decide
  have hcol0 : ∀ c : Fin 3, colPerm (blockIdxEquiv (.inl (.inl (.inl c)))) =
      ⟨c.1 + 1, by omega⟩ := by decide
  have hcol1 : ∀ c : Fin 3, colPerm (blockIdxEquiv (.inl (.inl (.inr c)))) =
      ⟨c.1 + 5, by omega⟩ := by decide
  have hcol2 : ∀ c : Fin 3, colPerm (blockIdxEquiv (.inl (.inr (.inl c)))) =
      ⟨c.1 + 9, by omega⟩ := by decide
  have hcol3 : ∀ c : Fin 3, colPerm (blockIdxEquiv (.inl (.inr (.inr c)))) =
      ⟨c.1 + 13, by omega⟩ := by decide
  have hcol4 : ∀ c : Fin 4, colPerm (blockIdxEquiv (.inr c)) = ⟨4 * c.1, by omega⟩ := by decide
  have h00 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1, by omega⟩ ⟨c.1 + 1, by omega⟩ = V₀ r c := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h01 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1, by omega⟩ ⟨c.1 + 5, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h02 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1, by omega⟩ ⟨c.1 + 9, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h03 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1, by omega⟩ ⟨c.1 + 13, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h10 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 4, by omega⟩ ⟨c.1 + 1, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h11 : ∀ r c : Fin 3,
      reducedMatrix s t ⟨r.1 + 4, by omega⟩ ⟨c.1 + 5, by omega⟩ = V₁ r c := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h12 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 4, by omega⟩ ⟨c.1 + 9, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h13 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 4, by omega⟩ ⟨c.1 + 13, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h20 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 8, by omega⟩ ⟨c.1 + 1, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h21 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 8, by omega⟩ ⟨c.1 + 5, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h22 : ∀ r c : Fin 3,
      reducedMatrix s t ⟨r.1 + 8, by omega⟩ ⟨c.1 + 9, by omega⟩ = V₂ r c := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h23 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 8, by omega⟩ ⟨c.1 + 13, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h30 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 12, by omega⟩ ⟨c.1 + 1, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h31 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 12, by omega⟩ ⟨c.1 + 5, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h32 : ∀ r c : Fin 3, reducedMatrix s t ⟨r.1 + 12, by omega⟩ ⟨c.1 + 9, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h33 : ∀ r c : Fin 3,
      reducedMatrix s t ⟨r.1 + 12, by omega⟩ ⟨c.1 + 13, by omega⟩ = V₃ r c := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h40 : ∀ (r : Fin 4) (c : Fin 3),
      reducedMatrix s t ⟨4 * r.1 + 3, by omega⟩ ⟨c.1 + 1, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h41 : ∀ (r : Fin 4) (c : Fin 3),
      reducedMatrix s t ⟨4 * r.1 + 3, by omega⟩ ⟨c.1 + 5, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h42 : ∀ (r : Fin 4) (c : Fin 3),
      reducedMatrix s t ⟨4 * r.1 + 3, by omega⟩ ⟨c.1 + 9, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h43 : ∀ (r : Fin 4) (c : Fin 3),
      reducedMatrix s t ⟨4 * r.1 + 3, by omega⟩ ⟨c.1 + 13, by omega⟩ = 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  have h44 : ∀ r c : Fin 4,
      reducedMatrix s t ⟨4 * r.1 + 3, by omega⟩ ⟨4 * c.1, by omega⟩ = D r c := by
    intro r c; fin_cases r <;> fin_cases c <;> rfl
  ext r c
  rcases r with ((r | r) | (r | r)) | r <;> rcases c with ((c | c) | (c | c)) | c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inl c))))) = V₀ r c
    rw [hrow0, hcol0]; exact h00 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inr c))))) = 0
    rw [hrow0, hcol1]; exact h01 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inl c))))) = 0
    rw [hrow0, hcol2]; exact h02 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inr c))))) = 0
    rw [hrow0, hcol3]; exact h03 r c
  · rfl
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inl c))))) = 0
    rw [hrow1, hcol0]; exact h10 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inr c))))) = V₁ r c
    rw [hrow1, hcol1]; exact h11 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inl c))))) = 0
    rw [hrow1, hcol2]; exact h12 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inl (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inr c))))) = 0
    rw [hrow1, hcol3]; exact h13 r c
  · rfl
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inl c))))) = 0
    rw [hrow2, hcol0]; exact h20 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inr c))))) = 0
    rw [hrow2, hcol1]; exact h21 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inl c))))) = V₂ r c
    rw [hrow2, hcol2]; exact h22 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inl r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inr c))))) = 0
    rw [hrow2, hcol3]; exact h23 r c
  · rfl
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inl c))))) = 0
    rw [hrow3, hcol0]; exact h30 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inl (.inr c))))) = 0
    rw [hrow3, hcol1]; exact h31 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inl c))))) = 0
    rw [hrow3, hcol2]; exact h32 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inl (.inr (.inr r)))))
      (colPerm (blockIdxEquiv (.inl (.inr (.inr c))))) = V₃ r c
    rw [hrow3, hcol3]; exact h33 r c
  · rfl
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inr r)))
      (colPerm (blockIdxEquiv (.inl (.inl (.inl c))))) = 0
    rw [hrow4, hcol0]; exact h40 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inr r)))
      (colPerm (blockIdxEquiv (.inl (.inl (.inr c))))) = 0
    rw [hrow4, hcol1]; exact h41 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inr r)))
      (colPerm (blockIdxEquiv (.inl (.inr (.inl c))))) = 0
    rw [hrow4, hcol2]; exact h42 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inr r)))
      (colPerm (blockIdxEquiv (.inl (.inr (.inr c))))) = 0
    rw [hrow4, hcol3]; exact h43 r c
  · change reducedMatrix s t (rowPerm (blockIdxEquiv (.inr r)))
      (colPerm (blockIdxEquiv (.inr c))) = D r c
    rw [hrow4, hcol4]; exact h44 r c

private lemma det_reducedMatrix_formula (s t : Fin 8 → ℝ) :
    (reducedMatrix s t).det =
      vandermonde3 (s 2) (s 3) (s 7) * vandermonde3 (t 2) (t 3) (t 7) *
        vandermonde3 (s 5) (s 4) (s 0) * vandermonde3 (t 5) (t 4) (t 0) *
        (cubicEval (s 2) (s 3) (s 7) (s 1) * cubicEval (t 2) (t 3) (t 7) (t 1) *
            cubicEval (s 5) (s 4) (s 0) (s 6) * cubicEval (t 5) (t 4) (t 0) (t 6) -
          cubicEval (s 2) (s 3) (s 7) (s 6) * cubicEval (t 2) (t 3) (t 7) (t 6) *
            cubicEval (s 5) (s 4) (s 0) (s 1) * cubicEval (t 5) (t 4) (t 0) (t 1)) := by
  let P := (reducedMatrix s t).submatrix rowPerm colPerm
  have hP_det : P.det = (reducedMatrix s t).det := by
    have h1 := Matrix.det_permute rowPerm ((reducedMatrix s t).submatrix id colPerm)
    have h2 := Matrix.det_permute' colPerm (reducedMatrix s t)
    have hs1 : Equiv.Perm.sign rowPerm = 1 := by decide
    have hs2 : Equiv.Perm.sign colPerm = 1 := by decide
    simpa [P, Matrix.submatrix_submatrix, hs1, hs2] using h1.trans (congrArg _ h2)
  rw [← hP_det, ← Matrix.det_submatrix_equiv_self blockIdxEquiv P, reducedMatrix_block_eq]
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  rw [det_v3Mat, det_v3Mat, det_v3Mat, det_v3Mat, det_cornerMat]
  ring

/-- Exact closed-form determinant formula for `counterexampleMatrix s t` in factored `3 × 3`
Vandermonde form, valid for arbitrary knot vectors `s t : Fin 8 → ℝ`. -/
theorem det_counterexampleMatrix_factored (s t : Fin 8 → ℝ) :
    (counterexampleMatrix s t).det =
      vandermonde3 (s 2) (s 3) (s 7) * vandermonde3 (t 2) (t 3) (t 7) *
        vandermonde3 (s 5) (s 4) (s 0) * vandermonde3 (t 5) (t 4) (t 0) *
        ((s 1 - s 2) * (s 1 - s 3) * (s 1 - s 7) *
            (t 1 - t 2) * (t 1 - t 3) * (t 1 - t 7) *
            (s 6 - s 5) * (s 6 - s 4) * (s 6 - s 0) *
            (t 6 - t 5) * (t 6 - t 4) * (t 6 - t 0) -
          (s 6 - s 2) * (s 6 - s 3) * (s 6 - s 7) *
            (t 6 - t 2) * (t 6 - t 3) * (t 6 - t 7) *
            (s 1 - s 5) * (s 1 - s 4) * (s 1 - s 0) *
            (t 1 - t 5) * (t 1 - t 4) * (t 1 - t 0)) := by
  rw [← det_reducedMatrix, det_reducedMatrix_formula]
  simp only [cubicEval, mul_assoc]

private lemma vandermonde3_mul_cubic (z a b c : ℝ) :
    vandermonde3 a b c * ((z - a) * (z - b) * (z - c)) = -vandermonde4 z a b c := by
  simp only [vandermonde3, vandermonde4]; ring

private lemma factor_four_diff (v₀ v₁ v₂ v₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    v₀ * v₁ * v₂ * v₃ * (a₀ * a₁ * a₂ * a₃ - b₀ * b₁ * b₂ * b₃) =
      (v₀ * a₀) * (v₁ * a₁) * (v₂ * a₂) * (v₃ * a₃) -
      (v₀ * b₀) * (v₁ * b₁) * (v₂ * b₂) * (v₃ * b₃) := by
  ring

/-- Exact closed-form determinant formula for `counterexampleMatrix s t` expressed as the
difference of two products of four `4 × 4` Vandermonde determinants. -/
theorem det_counterexampleMatrix (s t : Fin 8 → ℝ) :
    (counterexampleMatrix s t).det =
      vandermonde4 (s 1) (s 2) (s 3) (s 7) * vandermonde4 (t 1) (t 2) (t 3) (t 7) *
        vandermonde4 (s 6) (s 5) (s 4) (s 0) * vandermonde4 (t 6) (t 5) (t 4) (t 0) -
      vandermonde4 (s 6) (s 2) (s 3) (s 7) * vandermonde4 (t 6) (t 2) (t 3) (t 7) *
        vandermonde4 (s 1) (s 5) (s 4) (s 0) * vandermonde4 (t 1) (t 5) (t 4) (t 0) := by
  rw [← det_reducedMatrix, det_reducedMatrix_formula]
  rw [factor_four_diff]
  simp only [cubicEval, vandermonde3_mul_cubic]
  ring

/-! ## Uniform Knot Grid (`sᵢ = i`, `tⱼ = j`): Singularity and Kernel Dimension `1` -/

/-- Standard uniform knot vector `1, 2, 3, 4, 5, 6, 7, 8` (`sᵢ = i`, `tⱼ = j` in 1-based
indexing). -/
@[expose] def stdKnots : Fin 8 → ℝ :=
  fun i ↦ (i.1 : ℝ) + 1

/-- Unapplied definition equation for `stdKnots`. -/
theorem stdKnots_def :
    stdKnots = fun i : Fin 8 ↦ (i.1 : ℝ) + 1 :=
  rfl

/-- Evaluation equation for `stdKnots`. -/
@[simp]
theorem stdKnots_apply (i : Fin 8) :
    stdKnots i = (i.1 : ℝ) + 1 :=
  rfl

/-- At the uniform knot grid `stdKnots`, the `16 × 16` conformality matrix is singular. -/
theorem det_counterexampleMatrix_stdKnots :
    (counterexampleMatrix stdKnots stdKnots).det = 0 := by
  rw [det_counterexampleMatrix]
  norm_num [vandermonde4, stdKnots]

/-- Explicit nonzero kernel vector `(2, -6, 5, 1, -2, 6, -5, -1, 2, -6, 5, 1, -2, 6, -5, -1)`
of `counterexampleMatrix stdKnots stdKnots`. -/
@[expose] def stdKnotsKernelVec : Fin 16 → ℝ :=
  ![2, -6, 5, 1, -2, 6, -5, -1, 2, -6, 5, 1, -2, 6, -5, -1]

/-- Unapplied definition equation for `stdKnotsKernelVec`. -/
theorem stdKnotsKernelVec_def :
    stdKnotsKernelVec = ![2, -6, 5, 1, -2, 6, -5, -1, 2, -6, 5, 1, -2, 6, -5, -1] :=
  rfl

/-- `stdKnotsKernelVec` is nonzero. -/
theorem stdKnotsKernelVec_ne_zero : stdKnotsKernelVec ≠ 0 := by
  intro h
  have h0 : stdKnotsKernelVec 0 = 0 := congrFun h 0
  norm_num [stdKnotsKernelVec] at h0

/-- Helper expanding a `Fin 16` sum into 16 explicit terms. -/
private lemma sum_fin16 (f : Fin 16 → ℝ) :
    ∑ i : Fin 16, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- `stdKnotsKernelVec` lies in the kernel of `counterexampleLinMap stdKnots stdKnots`. -/
theorem stdKnotsKernelVec_mem_ker :
    stdKnotsKernelVec ∈ LinearMap.ker (counterexampleLinMap stdKnots stdKnots) := by
  rw [LinearMap.mem_ker, counterexampleLinMap_apply]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_fin16, stdKnotsKernelVec, stdKnots] <;>
    norm_num

/-- Any kernel vector `x` of `counterexampleLinMap stdKnots stdKnots` with `x 0 = 0` vanishes
identically (the `15 × 15` minor obtained by deleting row `15` and column `0` is nonsingular). -/
theorem eq_zero_of_mem_ker_stdKnots_of_zero {x : Fin 16 → ℝ}
    (hx : x ∈ LinearMap.ker (counterexampleLinMap stdKnots stdKnots)) (hx0 : x 0 = 0) :
    x = 0 := by
  rw [LinearMap.mem_ker, counterexampleLinMap_apply] at hx
  have row (i : Fin 16) : (counterexampleMatrix stdKnots stdKnots *ᵥ x) i = 0 := congrFun hx i
  have r0 := row 0; have r1 := row 1; have r2 := row 2; have r3 := row 3
  have r4 := row 4; have r5 := row 5; have r6 := row 6; have r7 := row 7
  have r8 := row 8; have r9 := row 9; have r10 := row 10; have r11 := row 11
  have r12 := row 12; have r13 := row 13; have r14 := row 14
  simp only [Matrix.mulVec, dotProduct, sum_fin16, counterexampleMatrix_apply,
    stdKnots_apply] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  norm_num at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx3 : x 3 = 0 := by linarith
  have hx4 : x 4 = 0 := by linarith
  have hx5 : x 5 = 0 := by linarith
  have hx6 : x 6 = 0 := by linarith
  have hx7 : x 7 = 0 := by linarith
  have hx8 : x 8 = 0 := by linarith
  have hx9 : x 9 = 0 := by linarith
  have hx10 : x 10 = 0 := by linarith
  have hx11 : x 11 = 0 := by linarith
  have hx12 : x 12 = 0 := by linarith
  have hx13 : x 13 = 0 := by linarith
  have hx14 : x 14 = 0 := by linarith
  have hx15 : x 15 = 0 := by linarith
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11,
    hx12, hx13, hx14, hx15]

/-- At the uniform knot grid `stdKnots`, the kernel of `counterexampleLinMap stdKnots stdKnots`
has dimension `1` (so the matrix has rank `16 - 1 = 15`). -/
theorem finrank_ker_counterexampleLinMap_stdKnots :
    Module.finrank ℝ (LinearMap.ker (counterexampleLinMap stdKnots stdKnots)) = 1 := by
  apply le_antisymm
  · let proj0 : LinearMap.ker (counterexampleLinMap stdKnots stdKnots) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj0 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      exact Subtype.ext (eq_zero_of_mem_ker_stdKnots_of_zero x.2 hx)
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  · rw [Submodule.one_le_finrank_iff]
    intro hbot
    have hmem : stdKnotsKernelVec ∈ (⊥ : Submodule ℝ (Fin 16 → ℝ)) :=
      hbot ▸ stdKnotsKernelVec_mem_ker
    rw [Submodule.mem_bot] at hmem
    exact stdKnotsKernelVec_ne_zero hmem

/-- At the uniform knot grid `stdKnots`, the total spline dimension `48 + nullity(M)` equals
`49`. -/
theorem splineDim_stdKnots :
    48 + Module.finrank ℝ (LinearMap.ker (counterexampleLinMap stdKnots stdKnots)) = 49 := by
  rw [finrank_ker_counterexampleLinMap_stdKnots]

/-! ## Perturbed Knot Grid (`s₃ = 3 + ε`): Nonsingularity and Kernel Dimension `0` -/

/-- Perturbed horizontal knot vector obtained from `stdKnots` by shifting `s₃ = 3` (index `2`) to
`3 + ε`. -/
@[expose] def perturbedKnots (ε : ℝ) : Fin 8 → ℝ :=
  fun i ↦ if i = 2 then 3 + ε else (i.1 : ℝ) + 1

/-- Unapplied definition equation for `perturbedKnots`. -/
theorem perturbedKnots_def :
    perturbedKnots = fun (ε : ℝ) (i : Fin 8) ↦ if i = 2 then 3 + ε else (i.1 : ℝ) + 1 :=
  rfl

/-- Evaluation equation for `perturbedKnots`. -/
@[simp]
theorem perturbedKnots_apply (ε : ℝ) (i : Fin 8) :
    perturbedKnots ε i = if i = 2 then 3 + ε else (i.1 : ℝ) + 1 :=
  rfl

/-- Exact determinant of `counterexampleMatrix (perturbedKnots ε) stdKnots` as a cubic
polynomial in the perturbation parameter `ε`. -/
theorem det_counterexampleMatrix_perturbedKnots (ε : ℝ) :
    (counterexampleMatrix (perturbedKnots ε) stdKnots).det =
      829440000 * ε * (1 - ε) * (5 - ε) := by
  rw [det_counterexampleMatrix]
  simp only [vandermonde4, perturbedKnots_apply, stdKnots_apply]
  norm_num
  ring

/-- For any `ε ∉ {0, 1, 5}` (so `s₃ = 3 + ε` remains distinct from `{3, 4, 8}`), the perturbed
conformality matrix has nonzero determinant. -/
theorem det_counterexampleMatrix_perturbedKnots_ne_zero {ε : ℝ}
    (hε₀ : ε ≠ 0) (hε₁ : ε ≠ 1) (hε₅ : ε ≠ 5) :
    (counterexampleMatrix (perturbedKnots ε) stdKnots).det ≠ 0 := by
  rw [det_counterexampleMatrix_perturbedKnots]
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε₁.symm
  have h5 : 5 - ε ≠ 0 := sub_ne_zero.mpr hε₅.symm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε₀) h1) h5

/-- For any small positive perturbation `0 < ε < 1`, the perturbed conformality matrix has
nonzero determinant. -/
theorem det_counterexampleMatrix_perturbedKnots_ne_zero_of_Ioo {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (counterexampleMatrix (perturbedKnots ε) stdKnots).det ≠ 0 :=
  det_counterexampleMatrix_perturbedKnots_ne_zero hε₀.ne' hε₁.ne (by linarith)

/-- For any `ε ∉ {0, 1, 5}`, `counterexampleLinMap (perturbedKnots ε) stdKnots` has trivial
kernel. -/
theorem ker_counterexampleLinMap_perturbedKnots {ε : ℝ}
    (hε₀ : ε ≠ 0) (hε₁ : ε ≠ 1) (hε₅ : ε ≠ 5) :
    LinearMap.ker (counterexampleLinMap (perturbedKnots ε) stdKnots) = ⊥ := by
  have hdet : IsUnit (counterexampleMatrix (perturbedKnots ε) stdKnots).det :=
    (det_counterexampleMatrix_perturbedKnots_ne_zero hε₀ hε₁ hε₅).isUnit
  have hinv : (counterexampleMatrix (perturbedKnots ε) stdKnots)⁻¹ *
      counterexampleMatrix (perturbedKnots ε) stdKnots = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, counterexampleLinMap_apply] at hv
  calc
    v = (1 : Matrix (Fin 16) (Fin 16) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((counterexampleMatrix (perturbedKnots ε) stdKnots)⁻¹ *
          counterexampleMatrix (perturbedKnots ε) stdKnots) *ᵥ v := by rw [hinv]
    _ = (counterexampleMatrix (perturbedKnots ε) stdKnots)⁻¹ *ᵥ
          (counterexampleMatrix (perturbedKnots ε) stdKnots *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- For any small positive perturbation `0 < ε < 1`, the kernel of
`counterexampleLinMap (perturbedKnots ε) stdKnots` has dimension `0` (so the matrix has full
rank `16`). -/
theorem finrank_ker_counterexampleLinMap_perturbedKnots {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Module.finrank ℝ (LinearMap.ker (counterexampleLinMap (perturbedKnots ε) stdKnots)) = 0 := by
  rw [ker_counterexampleLinMap_perturbedKnots hε₀.ne' hε₁.ne (by linarith), finrank_bot]

/-- For any small positive perturbation `0 < ε < 1`, the total spline dimension
`48 + nullity(M)` drops from `49` to `48`. -/
theorem splineDim_perturbedKnots {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    48 + Module.finrank ℝ (LinearMap.ker (counterexampleLinMap (perturbedKnots ε) stdKnots)) =
      48 := by
  rw [finrank_ker_counterexampleLinMap_perturbedKnots hε₀ hε₁, add_zero]

end Papers.arxiv_1210_5312

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Yamaleev, "Difference between
   three quantities", arXiv:1209.5012 (v1), https://arxiv.org/abs/1209.5012. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binary and Ternary Differences via Vandermonde Determinants

This module formalizes the binary and ternary difference constructions and identities from the
Introduction, Section 1, and Concluding Remarks of Robert M. Yamaleev, *Difference between three
quantities*, `arXiv:1209.5012v1`.

## Main declarations

- `Papers.arxiv_1209_5012.binaryDiff`: Binary difference `[a, b] = a - b`, together with
  Chasles decomposition `[a, b] = [a, c] + [c, b]` and translation invariance.
- `Papers.arxiv_1209_5012.complexCubeDiff`: Prior complex cube-root-of-unity ternary expression
  `a + b * θ + c * θ ^ 2`, together with the exact algebraic formula and counterexample for the
  introductory identity claimed in the source text, and the corrected identity when
  `θ ^ 2 + θ + 1 = 0`.
- `Papers.arxiv_1209_5012.cubicPoly`: Cubic polynomial
  `X ^ 3 - 3 * p₁ * X ^ 2 + 2 * p₂ * X - p ^ 2` and its Vieta root factorization
  `(X - C x₃) * (X - C x₂) * (X - C x₁)`.
- `Papers.arxiv_1209_5012.ternaryDiff`: Ternary difference `[x₁, x₂, x₃]` defined as the
  determinant of the `3 × 3` Vandermonde matrix, with its product formula
  `(x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)`.
- `Papers.arxiv_1209_5012.partial_fraction_cubic`: Partial fraction expansion of
  `((x - x₃) * (x - x₂) * (x - x₁))⁻¹` in terms of `ternaryDiff x₁ x₂ x₃`.
- `Papers.arxiv_1209_5012.repaired_eq16`: Repaired numerator expansion for the partial fraction
  sum, alongside `printed_eq16_expansion` and `printed_eq16_counterexample`.
- `Papers.arxiv_1209_5012.auxMatrix3`, `det_auxMatrix3_row_expansion`,
  `det_auxMatrix3_col_expansion`, and `ternaryDiff_decomposition`: The `3 × 3` auxiliary matrix
  `AV`, its row and column determinant expansions `det(AV) = 2 * V` and
  `det(AV) = V + [x, x₂, x₃] + [x₁, x, x₃] + [x₁, x₂, x]`, and the resulting ternary
  decomposition `[x₁, x₂, x₃] = [x, x₂, x₃] + [x₁, x, x₃] + [x₁, x₂, x]`.
- `Papers.arxiv_1209_5012.ternaryDiff_dist_invariant`: Translation invariance of the ternary
  difference of straight-line distances from an origin `o ≤ a, b, c`.

## Source correspondence

- Introduction (`main.tex`, lines 50–93): `binaryDiff`,
  `binaryDiff_decomposition`, `complexCubeDiff`, `ternaryDiff_decomposition`.
- Section 1 (`main.tex`, lines 102–268): equations `(1.1)`–`(1.9)` and `(1.20)`–`(1.22)`.
- Concluding remarks (`main.tex`, lines 419–435): `binaryDiff_dist_invariant` and
  `ternaryDiff_dist_invariant`.
-/

public section

namespace Papers.arxiv_1209_5012

open Matrix Polynomial

section BinaryAndComplex

variable {R : Type*} [CommRing R]

/-- The binary difference `[a, b] := a - b` between two quantities in a commutative ring. -/
def binaryDiff (a b : R) : R := a - b

@[simp]
theorem binaryDiff_def (a b : R) : binaryDiff a b = a - b := by
  delta binaryDiff
  rfl

/-- Chasles decomposition of the binary difference with respect to an intermediate quantity `c`:
`[a, b] = [a, c] + [c, b]`. -/
theorem binaryDiff_decomposition (a b c : R) :
    binaryDiff a b = binaryDiff a c + binaryDiff c b := by
  simp only [binaryDiff_def]
  ring

/-- Translation invariance of the binary difference: `[a + t, b + t] = [a, b]`. -/
theorem binaryDiff_add_const (a b t : R) :
    binaryDiff (a + t) (b + t) = binaryDiff a b := by
  simp only [binaryDiff_def]
  ring

/-- The prior complex cube-root-of-unity ternary expression `a + b * θ + c * θ ^ 2` recalled in
the Introduction. -/
def complexCubeDiff (θ a b c : R) : R := a + b * θ + c * θ ^ 2

@[simp]
theorem complexCubeDiff_def (θ a b c : R) :
    complexCubeDiff θ a b c = a + b * θ + c * θ ^ 2 := by
  delta complexCubeDiff
  rfl

/-- Exact discrepancy between the introductory identity
`[a, d, f] + [d, a, f] + [d, f, c]` and `[a, b, c]` for `complexCubeDiff`. -/
theorem complexCubeDiff_printed_identity_discrepancy (θ a b c d f : R) :
    complexCubeDiff θ a d f + complexCubeDiff θ d a f + complexCubeDiff θ d f c -
      complexCubeDiff θ a b c =
    a * θ + d * (2 + θ) + f * (θ + 2 * θ ^ 2) - b * θ := by
  simp only [complexCubeDiff_def]
  ring

/-- Counterexample in any ring with `θ ^ 2 + θ + 1 = 0` and `(1 : R) ≠ 0` showing that the
introductory identity `[a, d, f] + [d, a, f] + [d, f, c] = [a, b, c]` fails at
`(a, b, c, d, f) = (1, 0, 0, 0, 0)`. -/
theorem complexCubeDiff_printed_identity_counterexample {θ : R}
    (hθ : θ ^ 2 + θ + 1 = 0) (h1 : (1 : R) ≠ 0) :
    complexCubeDiff θ 1 0 0 + complexCubeDiff θ 0 1 0 + complexCubeDiff θ 0 0 0 ≠
      complexCubeDiff θ 1 0 0 := by
  simp only [complexCubeDiff_def, zero_mul, add_zero, zero_add, one_mul]
  intro h
  have hθ0 : θ = 0 := by linear_combination h
  apply h1
  linear_combination hθ - (θ + 1) * hθ0

/-- Corrected identities for `complexCubeDiff` when `θ ^ 2 + θ + 1 = 0`:
1. Single-point replacement sums to twice the ternary expression:
   `[d, b, c] + [a, d, c] + [a, b, d] = 2 * [a, b, c]`.
2. Two-point replacement satisfies `[a, d, f] + [d, b, c] - [d, d, f] = [a, b, c]`. -/
theorem complexCubeDiff_true_decomposition {θ : R} (hθ : θ ^ 2 + θ + 1 = 0) (a b c d f : R) :
    (complexCubeDiff θ d b c + complexCubeDiff θ a d c + complexCubeDiff θ a b d =
      2 * complexCubeDiff θ a b c) ∧
    (complexCubeDiff θ a d f + complexCubeDiff θ d b c - complexCubeDiff θ d d f =
      complexCubeDiff θ a b c) := by
  simp only [complexCubeDiff_def]
  constructor
  · linear_combination d * hθ
  · ring

end BinaryAndComplex

section CubicAndTernary

variable {R : Type*} [CommRing R]

/-- The cubic polynomial `P₃(X) = X ^ 3 - 3 * p₁ * X ^ 2 + 2 * p₂ * X - p ^ 2` with parameters
`p₁, p₂, p`. -/
noncomputable def cubicPoly (p₁ p₂ p : R) : R[X] :=
  X ^ 3 - C (3 * p₁) * X ^ 2 + C (2 * p₂) * X - C (p ^ 2)

@[simp]
theorem cubicPoly_eval (p₁ p₂ p x : R) :
    (cubicPoly p₁ p₂ p).eval x = x ^ 3 - 3 * p₁ * x ^ 2 + 2 * p₂ * x - p ^ 2 := by
  simp [cubicPoly]

/-- When `p₁, p₂, p` satisfy Vieta's elementary symmetric relations for roots `x₁, x₂, x₃`,
`cubicPoly p₁ p₂ p` factors as `(X - C x₃) * (X - C x₂) * (X - C x₁)` and evaluates at `x` to
`(x - x₃) * (x - x₂) * (x - x₁)`. -/
theorem cubicPoly_eq_prod_roots {p₁ p₂ p x₁ x₂ x₃ : R}
    (hp₁ : 3 * p₁ = x₁ + x₂ + x₃)
    (hp₂ : 2 * p₂ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (hp : p ^ 2 = x₁ * x₂ * x₃) :
    cubicPoly p₁ p₂ p = (X - C x₃) * (X - C x₂) * (X - C x₁) ∧
    ∀ x : R, (cubicPoly p₁ p₂ p).eval x = (x - x₃) * (x - x₂) * (x - x₁) := by
  have hpoly : cubicPoly p₁ p₂ p = (X - C x₃) * (X - C x₂) * (X - C x₁) := by
    rw [cubicPoly, hp₁, hp₂, hp]
    simp only [map_add, map_mul]
    ring
  refine ⟨hpoly, fun x ↦ ?_⟩
  rw [hpoly]
  simp only [eval_mul, eval_sub, eval_X, eval_C]

/-- The `3 × 3` Vandermonde matrix with rows `(1, 1, 1)`, `(x₁, x₂, x₃)`, and
`(x₁ ^ 2, x₂ ^ 2, x₃ ^ 2)`. -/
def vandermondeMatrix3 (x₁ x₂ x₃ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, 1, 1], ![x₁, x₂, x₃], ![x₁ ^ 2, x₂ ^ 2, x₃ ^ 2]]

@[simp]
theorem vandermondeMatrix3_apply (x₁ x₂ x₃ : R) (i j : Fin 3) :
    vandermondeMatrix3 x₁ x₂ x₃ i j = (![x₁, x₂, x₃] j) ^ (i : ℕ) := by
  fin_cases i <;> fin_cases j <;> simp [vandermondeMatrix3]

/-- Transposing `vandermondeMatrix3 x₁ x₂ x₃` yields Mathlib's canonical
`Matrix.vandermonde ![x₁, x₂, x₃]`. -/
theorem vandermondeMatrix3_transpose_eq_vandermonde (x₁ x₂ x₃ : R) :
    (vandermondeMatrix3 x₁ x₂ x₃)ᵀ = Matrix.vandermonde ![x₁, x₂, x₃] := by
  ext i j
  simp

/-- The ternary difference `[x₁, x₂, x₃]` defined as the determinant of the `3 × 3` Vandermonde
matrix `vandermondeMatrix3 x₁ x₂ x₃`. -/
def ternaryDiff (x₁ x₂ x₃ : R) : R :=
  (vandermondeMatrix3 x₁ x₂ x₃).det

theorem ternaryDiff_def (x₁ x₂ x₃ : R) :
    ternaryDiff x₁ x₂ x₃ = (vandermondeMatrix3 x₁ x₂ x₃).det := by
  delta ternaryDiff
  rfl

/-- Bridge expressing `ternaryDiff x₁ x₂ x₃` as the determinant of Mathlib's canonical
`Matrix.vandermonde ![x₁, x₂, x₃]`. -/
theorem ternaryDiff_eq_det_vandermonde (x₁ x₂ x₃ : R) :
    ternaryDiff x₁ x₂ x₃ = (Matrix.vandermonde ![x₁, x₂, x₃]).det := by
  rw [ternaryDiff_def, ← det_transpose, vandermondeMatrix3_transpose_eq_vandermonde]

/-- Product formula for the ternary difference:
`[x₁, x₂, x₃] = (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)`. -/
@[simp]
theorem ternaryDiff_eq_prod (x₁ x₂ x₃ : R) :
    ternaryDiff x₁ x₂ x₃ = (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) := by
  rw [ternaryDiff_eq_det_vandermonde, Matrix.det_vandermonde]
  simp only [Fin.prod_univ_three, Fin.isValue]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [h0, h1, h2]
  simp only [Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, Finset.prod_empty, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- Partial fraction decomposition of `((x - x₃) * (x - x₂) * (x - x₁))⁻¹` over a field `K`
when `ternaryDiff x₁ x₂ x₃ ≠ 0` and `x` is distinct from `x₁, x₂, x₃`. -/
theorem partial_fraction_cubic {K : Type*} [Field K] {x₁ x₂ x₃ x : K}
    (hV : ternaryDiff x₁ x₂ x₃ ≠ 0)
    (hx₁ : x ≠ x₁) (hx₂ : x ≠ x₂) (hx₃ : x ≠ x₃) :
    ((x - x₃) * (x - x₂) * (x - x₁))⁻¹ =
      ((x₃ - x₂) / ternaryDiff x₁ x₂ x₃) * (x - x₁)⁻¹ +
      ((x₁ - x₃) / ternaryDiff x₁ x₂ x₃) * (x - x₂)⁻¹ +
      ((x₂ - x₁) / ternaryDiff x₁ x₂ x₃) * (x - x₃)⁻¹ := by
  have hd₁ : x - x₁ ≠ 0 := sub_ne_zero.mpr hx₁
  have hd₂ : x - x₂ ≠ 0 := sub_ne_zero.mpr hx₂
  have hd₃ : x - x₃ ≠ 0 := sub_ne_zero.mpr hx₃
  set V := ternaryDiff x₁ x₂ x₃
  set P := (x - x₃) * (x - x₂) * (x - x₁)
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero hd₃ hd₂) hd₁
  apply mul_left_cancel₀ (mul_ne_zero hP hV)
  have h1 : P * V * P⁻¹ = V := by
    rw [mul_right_comm, mul_inv_cancel₀ hP, one_mul]
  have h2 : P * V * (((x₃ - x₂) / V) * (x - x₁)⁻¹) = (x₃ - x₂) * (x - x₂) * (x - x₃) := by
    calc
      P * V * (((x₃ - x₂) / V) * (x - x₁)⁻¹)
        = (x - x₃) * (x - x₂) * ((x - x₁) * (x - x₁)⁻¹) * (V * ((x₃ - x₂) / V)) := by ring
      _ = (x - x₃) * (x - x₂) * 1 * (x₃ - x₂) := by
        rw [mul_inv_cancel₀ hd₁, mul_div_cancel₀ _ hV]
      _ = (x₃ - x₂) * (x - x₂) * (x - x₃) := by ring
  have h3 : P * V * (((x₁ - x₃) / V) * (x - x₂)⁻¹) = (x₁ - x₃) * (x - x₁) * (x - x₃) := by
    calc
      P * V * (((x₁ - x₃) / V) * (x - x₂)⁻¹)
        = (x - x₃) * (x - x₁) * ((x - x₂) * (x - x₂)⁻¹) * (V * ((x₁ - x₃) / V)) := by ring
      _ = (x - x₃) * (x - x₁) * 1 * (x₁ - x₃) := by
        rw [mul_inv_cancel₀ hd₂, mul_div_cancel₀ _ hV]
      _ = (x₁ - x₃) * (x - x₁) * (x - x₃) := by ring
  have h4 : P * V * (((x₂ - x₁) / V) * (x - x₃)⁻¹) = (x₂ - x₁) * (x - x₁) * (x - x₂) := by
    calc
      P * V * (((x₂ - x₁) / V) * (x - x₃)⁻¹)
        = (x - x₂) * (x - x₁) * ((x - x₃) * (x - x₃)⁻¹) * (V * ((x₂ - x₁) / V)) := by ring
      _ = (x - x₂) * (x - x₁) * 1 * (x₂ - x₁) := by
        rw [mul_inv_cancel₀ hd₃, mul_div_cancel₀ _ hV]
      _ = (x₂ - x₁) * (x - x₁) * (x - x₂) := by ring
  rw [mul_add, mul_add, h1, h2, h3, h4]
  simp only [V, ternaryDiff_eq_prod]
  ring

/-- Exact algebraic expansion of the numerator printed in the cleared cubic partial-fraction
identity, showing it equals `2 * ternaryDiff x x₂ x₃ - ternaryDiff x₁ x₂ x₃`. -/
theorem printed_eq16_expansion (x₁ x₂ x₃ x : R) :
    (x₃ - x₂) * (x - x₂) * (x - x₃) +
    (x - x₂) * (x - x₁) * (x₁ - x₂) +
    (x - x₃) * (x - x₁) * (x₃ - x₁) =
      2 * ternaryDiff x x₂ x₃ - ternaryDiff x₁ x₂ x₃ := by
  simp only [ternaryDiff_eq_prod]
  ring

/-- Concrete real counterexample at `(x₁, x₂, x₃, x) = (0, 1, 3, 2)` showing that the printed
cleared numerator evaluates to `-10` whereas `ternaryDiff 0 1 3 = 6`. -/
theorem printed_eq16_counterexample :
    ((3 : ℝ) - 1) * (2 - 1) * (2 - 3) +
    (2 - 1) * (2 - 0) * (0 - 1) +
    (2 - 3) * (2 - 0) * (3 - 0) ≠ ternaryDiff (0 : ℝ) 1 3 := by
  rw [ternaryDiff_eq_prod]
  norm_num

/-- Repaired numerator expansion for the cubic partial fraction identity, matching the three
substituted ternary differences `[x, x₂, x₃]`, `[x₁, x, x₃]`, and `[x₁, x₂, x]` and summing to
`ternaryDiff x₁ x₂ x₃`. -/
theorem repaired_eq16 (x₁ x₂ x₃ x : R) :
    ((x₃ - x₂) * (x - x₂) * (x - x₃) = ternaryDiff x x₂ x₃) ∧
    ((x₁ - x₃) * (x - x₁) * (x - x₃) = ternaryDiff x₁ x x₃) ∧
    ((x₂ - x₁) * (x - x₁) * (x - x₂) = ternaryDiff x₁ x₂ x) ∧
    ((x₃ - x₂) * (x - x₂) * (x - x₃) +
     (x₁ - x₃) * (x - x₁) * (x - x₃) +
     (x₂ - x₁) * (x - x₁) * (x - x₂) = ternaryDiff x₁ x₂ x₃) := by
  simp only [ternaryDiff_eq_prod]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The `3 × 3` auxiliary matrix `AV` used in the source text's determinant proof of the ternary
decomposition, with `(i, j)` entry `xⱼ ^ i + x ^ i`. -/
def auxMatrix3 (x₁ x₂ x₃ x : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![1 + 1, 1 + 1, 1 + 1],
      ![x₁ + x, x₂ + x, x₃ + x],
      ![x₁ ^ 2 + x ^ 2, x₂ ^ 2 + x ^ 2, x₃ ^ 2 + x ^ 2]]

@[simp]
theorem auxMatrix3_apply (x₁ x₂ x₃ x : R) (i j : Fin 3) :
    auxMatrix3 x₁ x₂ x₃ x i j = (![x₁, x₂, x₃] j) ^ (i : ℕ) + x ^ (i : ℕ) := by
  fin_cases i <;> fin_cases j <;> simp [auxMatrix3]

private lemma det_zero_of_row0_const_two (M : Matrix (Fin 3) (Fin 3) R)
    (h0 : M 0 = fun _ ↦ (2 : R)) {i : Fin 3} (hi : i ≠ 0) (c : R) (hrow : M i = fun _ ↦ c) :
    M.det = 0 := by
  let B := (M.updateRow 0 (fun _ ↦ (1 : R))).updateRow i (fun _ ↦ (1 : R))
  have hM : M = (B.updateRow i (c • fun _ ↦ (1 : R))).updateRow 0 ((2 : R) • fun _ ↦ (1 : R)) := by
    ext r col
    by_cases hr0 : r = 0
    · subst hr0
      simp [h0]
    · by_cases hri : r = i
      · subst hri
        rw [Matrix.updateRow_ne hr0, Matrix.updateRow_self]
        simp [hrow]
      · rw [Matrix.updateRow_ne hr0, Matrix.updateRow_ne hri]
        simp [B, hr0, hri]
  have hB_row0 : B 0 = fun _ ↦ (1 : R) := by
    ext col
    dsimp [B]
    rw [Matrix.updateRow_ne (Ne.symm hi), Matrix.updateRow_self]
  calc
    M.det =
        ((B.updateRow i (c • fun _ ↦ (1 : R))).updateRow 0 ((2 : R) • fun _ ↦ (1 : R))).det := by
      rw [← hM]
    _ = 2 * (B.updateRow i (c • fun _ ↦ (1 : R))).det := by
      rw [Matrix.det_updateRow_smul]
      congr 1
      have hB0 : B.updateRow i (c • fun _ ↦ (1 : R)) =
          (B.updateRow i (c • fun _ ↦ (1 : R))).updateRow 0 (fun _ ↦ (1 : R)) := by
        ext r col
        by_cases hr0 : r = 0
        · subst hr0
          rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hi), hB_row0]
        · rw [Matrix.updateRow_ne hr0]
      rw [← hB0]
    _ = 2 * (c * B.det) := by
      congr 1
      have hBi : B = B.updateRow i (fun _ ↦ (1 : R)) := by
        ext r col
        by_cases hri : r = i
        · subst hri
          simp [B]
        · rw [Matrix.updateRow_ne hri]
      calc
        (B.updateRow i (c • fun _ ↦ (1 : R))).det
          = c * (B.updateRow i (fun _ ↦ (1 : R))).det := Matrix.det_updateRow_smul _ _ _ _
        _ = c * B.det := by rw [← hBi]
    _ = 2 * (c * 0) := by
      rw [Matrix.det_zero_of_row_eq hi]
      rw [hB_row0]
      ext col
      simp [B]
    _ = 0 := by ring

/-- Row-expansion identity for `auxMatrix3`: expanding along the second and third rows cancels the
constant-row determinants and yields `det(auxMatrix3 x₁ x₂ x₃ x) = 2 * ternaryDiff x₁ x₂ x₃`. -/
theorem det_auxMatrix3_row_expansion (x₁ x₂ x₃ x : R) :
    (auxMatrix3 x₁ x₂ x₃ x).det = 2 * ternaryDiff x₁ x₂ x₃ := by
  let A := auxMatrix3 x₁ x₂ x₃ x
  have hrow1 : A 1 = (![x₁, x₂, x₃]) + (fun _ ↦ x) := by
    ext j
    simp [A]
  have hA1 : A = A.updateRow 1 ((![x₁, x₂, x₃]) + (fun _ ↦ x)) := by
    rw [← hrow1, updateRow_eq_self]
  have hzero1 : (A.updateRow 1 (fun _ ↦ x)).det = 0 := by
    refine det_zero_of_row0_const_two _ ?_ (by decide : (1 : Fin 3) ≠ 0) x ?_
    · ext j
      simp [A, one_add_one_eq_two]
    · simp
  have hstep1 : A.det = (A.updateRow 1 (![x₁, x₂, x₃])).det := by
    calc
      A.det = (A.updateRow 1 ((![x₁, x₂, x₃]) + (fun _ ↦ x))).det := by
        rw [← hA1]
      _ = (A.updateRow 1 (![x₁, x₂, x₃])).det + (A.updateRow 1 (fun _ ↦ x)).det := by
        rw [Matrix.det_updateRow_add]
      _ = (A.updateRow 1 (![x₁, x₂, x₃])).det := by
        rw [hzero1, add_zero]
  let B := A.updateRow 1 (![x₁, x₂, x₃])
  have hrow2 : B 2 = (fun j ↦ (![x₁, x₂, x₃] j) ^ 2) + (fun _ ↦ x ^ 2) := by
    ext j
    simp [B, A]
  have hB2 : B = B.updateRow 2 ((fun j ↦ (![x₁, x₂, x₃] j) ^ 2) + (fun _ ↦ x ^ 2)) := by
    rw [← hrow2, updateRow_eq_self]
  have hzero2 : (B.updateRow 2 (fun _ ↦ x ^ 2)).det = 0 := by
    refine det_zero_of_row0_const_two _ ?_ (by decide : (2 : Fin 3) ≠ 0) (x ^ 2) ?_
    · ext j
      simp [B, A, one_add_one_eq_two]
    · simp
  have hstep2 : B.det = (B.updateRow 2 (fun j ↦ (![x₁, x₂, x₃] j) ^ 2)).det := by
    calc
      B.det = (B.updateRow 2 ((fun j ↦ (![x₁, x₂, x₃] j) ^ 2) + (fun _ ↦ x ^ 2))).det := by
        rw [← hB2]
      _ = (B.updateRow 2 (fun j ↦ (![x₁, x₂, x₃] j) ^ 2)).det +
            (B.updateRow 2 (fun _ ↦ x ^ 2)).det := by
        rw [Matrix.det_updateRow_add]
      _ = (B.updateRow 2 (fun j ↦ (![x₁, x₂, x₃] j) ^ 2)).det := by
        rw [hzero2, add_zero]
  let C := B.updateRow 2 (fun j ↦ (![x₁, x₂, x₃] j) ^ 2)
  have hC : C = (vandermondeMatrix3 x₁ x₂ x₃).updateRow 0 ((2 : R) • fun _ ↦ (1 : R)) := by
    ext i j
    fin_cases i <;> simp [C, B, A, one_add_one_eq_two]
  have hV0 : (vandermondeMatrix3 x₁ x₂ x₃).updateRow 0 (fun _ ↦ (1 : R)) =
      vandermondeMatrix3 x₁ x₂ x₃ := by
    ext i j
    fin_cases i <;> simp
  rw [hstep1, show (A.updateRow 1 (![x₁, x₂, x₃])).det = B.det from rfl, hstep2,
    show (B.updateRow 2 (fun j ↦ (![x₁, x₂, x₃] j) ^ 2)).det = C.det from rfl, hC,
    Matrix.det_updateRow_smul, hV0, ternaryDiff_def]

private lemma det_col_repeat_zero {a b c : R} (hab : a = b ∨ b = c ∨ a = c) :
    (vandermondeMatrix3 a b c).det = 0 := by
  rcases hab with rfl | rfl | rfl
  · exact Matrix.det_zero_of_column_eq (by decide : (0 : Fin 3) ≠ 1)
      (fun k ↦ by fin_cases k <;> rfl)
  · exact Matrix.det_zero_of_column_eq (by decide : (1 : Fin 3) ≠ 2)
      (fun k ↦ by fin_cases k <;> rfl)
  · exact Matrix.det_zero_of_column_eq (by decide : (0 : Fin 3) ≠ 2)
      (fun k ↦ by fin_cases k <;> rfl)

/-- Column-expansion identity for `auxMatrix3`: splitting each column `j` into
`(1, xⱼ, xⱼ ^ 2)ᵀ + (1, x, x ^ 2)ᵀ` and eliminating determinants with repeated columns yields
`det(auxMatrix3 x₁ x₂ x₃ x) = [x₁, x₂, x₃] + [x, x₂, x₃] + [x₁, x, x₃] + [x₁, x₂, x]`. -/
theorem det_auxMatrix3_col_expansion (x₁ x₂ x₃ x : R) :
    (auxMatrix3 x₁ x₂ x₃ x).det =
      ternaryDiff x₁ x₂ x₃ + ternaryDiff x x₂ x₃ +
      ternaryDiff x₁ x x₃ + ternaryDiff x₁ x₂ x := by
  let colVec : R → Fin 3 → R := fun y i ↦ y ^ (i : ℕ)
  have hcol : ∀ a b c : R,
      (vandermondeMatrix3 a b c)ᵀ = Matrix.of ![(colVec a), (colVec b), (colVec c)] := by
    intro a b c
    ext j i
    fin_cases j <;> fin_cases i <;> simp [colVec]
  have hdet_v : ∀ a b c : R,
      (Matrix.of ![(colVec a), (colVec b), (colVec c)]).det = ternaryDiff a b c := by
    intro a b c
    rw [← hcol, det_transpose, ternaryDiff_def]
  have hAT : (auxMatrix3 x₁ x₂ x₃ x)ᵀ =
      Matrix.of ![colVec x₁ + colVec x, colVec x₂ + colVec x, colVec x₃ + colVec x] := by
    ext j i
    fin_cases j <;> fin_cases i <;> simp [colVec]
  have hsplit0 : ∀ u v : Fin 3 → R,
      (Matrix.of ![colVec x₁ + colVec x, u, v]).det =
        (Matrix.of ![colVec x₁, u, v]).det + (Matrix.of ![colVec x, u, v]).det := by
    intro u v
    have h0 : Matrix.of ![colVec x₁ + colVec x, u, v] =
        (Matrix.of ![colVec x₁, u, v]).updateRow 0 (colVec x₁ + colVec x) := by
      ext j i; fin_cases j <;> rfl
    have h1 : Matrix.of ![colVec x, u, v] =
        (Matrix.of ![colVec x₁, u, v]).updateRow 0 (colVec x) := by
      ext j i; fin_cases j <;> rfl
    have h2 : (Matrix.of ![colVec x₁, u, v]).updateRow 0 (colVec x₁) =
        Matrix.of ![colVec x₁, u, v] := by
      ext j i; fin_cases j <;> rfl
    rw [h0, Matrix.det_updateRow_add, h2, ← h1]
  have hsplit1 : ∀ a : R, ∀ v : Fin 3 → R,
      (Matrix.of ![colVec a, colVec x₂ + colVec x, v]).det =
        (Matrix.of ![colVec a, colVec x₂, v]).det + (Matrix.of ![colVec a, colVec x, v]).det := by
    intro a v
    have h0 : Matrix.of ![colVec a, colVec x₂ + colVec x, v] =
        (Matrix.of ![colVec a, colVec x₂, v]).updateRow 1 (colVec x₂ + colVec x) := by
      ext j i; fin_cases j <;> rfl
    have h1 : Matrix.of ![colVec a, colVec x, v] =
        (Matrix.of ![colVec a, colVec x₂, v]).updateRow 1 (colVec x) := by
      ext j i; fin_cases j <;> rfl
    have h2 : (Matrix.of ![colVec a, colVec x₂, v]).updateRow 1 (colVec x₂) =
        Matrix.of ![colVec a, colVec x₂, v] := by
      ext j i; fin_cases j <;> rfl
    rw [h0, Matrix.det_updateRow_add, h2, ← h1]
  have hsplit2 : ∀ a b : R,
      (Matrix.of ![colVec a, colVec b, colVec x₃ + colVec x]).det =
        (Matrix.of ![colVec a, colVec b, colVec x₃]).det +
        (Matrix.of ![colVec a, colVec b, colVec x]).det := by
    intro a b
    have h0 : Matrix.of ![colVec a, colVec b, colVec x₃ + colVec x] =
        (Matrix.of ![colVec a, colVec b, colVec x₃]).updateRow 2 (colVec x₃ + colVec x) := by
      ext j i; fin_cases j <;> rfl
    have h1 : Matrix.of ![colVec a, colVec b, colVec x] =
        (Matrix.of ![colVec a, colVec b, colVec x₃]).updateRow 2 (colVec x) := by
      ext j i; fin_cases j <;> rfl
    have h2 : (Matrix.of ![colVec a, colVec b, colVec x₃]).updateRow 2 (colVec x₃) =
        Matrix.of ![colVec a, colVec b, colVec x₃] := by
      ext j i; fin_cases j <;> rfl
    rw [h0, Matrix.det_updateRow_add, h2, ← h1]
  rw [← det_transpose, hAT, hsplit0, hsplit1, hsplit1, hsplit2, hsplit2, hsplit2, hsplit2]
  simp only [hdet_v]
  have hz1 : ternaryDiff x₁ x x = 0 := det_col_repeat_zero (Or.inr (Or.inl rfl))
  have hz2 : ternaryDiff x x₂ x = 0 := det_col_repeat_zero (Or.inr (Or.inr rfl))
  have hz3 : ternaryDiff x x x₃ = 0 := det_col_repeat_zero (Or.inl rfl)
  have hz4 : ternaryDiff x x x = 0 := det_col_repeat_zero (Or.inl rfl)
  rw [hz1, hz2, hz3, hz4]
  ring

/-- Fundamental ternary difference decomposition with respect to an arbitrary fourth quantity `x`:
`[x₁, x₂, x₃] = [x, x₂, x₃] + [x₁, x, x₃] + [x₁, x₂, x]`.
Proved by equating the row and column determinant expansions of `auxMatrix3 x₁ x₂ x₃ x`. -/
theorem ternaryDiff_decomposition (x₁ x₂ x₃ x : R) :
    ternaryDiff x₁ x₂ x₃ =
      ternaryDiff x x₂ x₃ + ternaryDiff x₁ x x₃ + ternaryDiff x₁ x₂ x := by
  have hrow := det_auxMatrix3_row_expansion x₁ x₂ x₃ x
  have hcol := det_auxMatrix3_col_expansion x₁ x₂ x₃ x
  calc
    ternaryDiff x₁ x₂ x₃ = 2 * ternaryDiff x₁ x₂ x₃ - ternaryDiff x₁ x₂ x₃ := by ring
    _ = (auxMatrix3 x₁ x₂ x₃ x).det - ternaryDiff x₁ x₂ x₃ := by rw [hrow]
    _ = ternaryDiff x x₂ x₃ + ternaryDiff x₁ x x₃ + ternaryDiff x₁ x₂ x := by
      rw [hcol]
      ring

/-- Translation invariance of the ternary difference:
`[x₁ + t, x₂ + t, x₃ + t] = [x₁, x₂, x₃]`. -/
theorem ternaryDiff_add_const (x₁ x₂ x₃ t : R) :
    ternaryDiff (x₁ + t) (x₂ + t) (x₃ + t) = ternaryDiff x₁ x₂ x₃ := by
  simp only [ternaryDiff_eq_prod]
  ring

end CubicAndTernary

section StraightLineGeometry

/-- Straight-line geometric invariance of the binary difference: for points `o, a, b` on `ℝ` with
`o ≤ a` and `o ≤ b`, the binary difference of distances `[dist o a, dist o b]` equals
`binaryDiff a b` and is independent of `o`. -/
theorem binaryDiff_dist_invariant {o a b : ℝ} (hoa : o ≤ a) (hob : o ≤ b) :
    binaryDiff (dist o a) (dist o b) = binaryDiff a b := by
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hoa),
    abs_of_nonpos (sub_nonpos.mpr hob)]
  simp only [binaryDiff_def]
  ring

/-- Straight-line geometric invariance of the ternary difference: for points `o, a, b, c` on `ℝ`
with `o ≤ a`, `o ≤ b`, and `o ≤ c`, the ternary difference `[dist o a, dist o b, dist o c]`
equals `ternaryDiff a b c` and is independent of the motion of `o` to the left of `a, b, c`. -/
theorem ternaryDiff_dist_invariant {o a b c : ℝ}
    (hoa : o ≤ a) (hob : o ≤ b) (hoc : o ≤ c) :
    ternaryDiff (dist o a) (dist o b) (dist o c) = ternaryDiff a b c := by
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hoa),
    abs_of_nonpos (sub_nonpos.mpr hob),
    abs_of_nonpos (sub_nonpos.mpr hoc)]
  simp only [ternaryDiff_eq_prod]
  ring

end StraightLineGeometry

end Papers.arxiv_1209_5012

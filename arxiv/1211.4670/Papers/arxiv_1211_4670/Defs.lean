module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Qin Bai, Chuan-Hao Guo, "Doubly
   nonnegative relaxation method for solving multiple objective quadratic programming problems",
   arXiv:1211.4670 (v1), https://arxiv.org/abs/1211.4670. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Objective Quadratic Programming, Pareto Optimality, and Scalarization

This module formalizes the foundational definitions and optimality conditions of Sections 1–3 of
Yan-Qin Bai and Chuan-Hao Guo, *Doubly nonnegative relaxation method for solving multiple objective
quadratic programming problems* (`arXiv:1211.4670v1`):

1. **Notation and matrix/vector operations (§1.1)**: entrywise Hadamard product `hadamardVec`,
   Frobenius inner product `frobInner`, and the lifted `(1 + n) × (1 + n)` symmetric block matrix
   `liftedBlockMatrix x X`.
2. **Multi-objective quadratic programming `(MOQP)` (§1, §2.1)**: linear-orthant feasible set
   `moqpFeasibleSet A b`, quadratic objectives `moqpQuadObj`, vector objective `moqpObjVec`,
   Pareto optimality `IsParetoOptimal`, weak Pareto optimality `IsWeaklyParetoOptimal`, and
   exact bridges to `Multiobjective.IsEfficient` and `Multiobjective.IsWeaklyEfficient`.
3. **Linear weighted sum `(SOQP)` and optimality conditions (§2.2, §3)**: normalized, positive,
   and nonnegative nonzero weight predicates (`IsNormalizedWeight`, `IsPosWeight`,
   `IsNonnegNonzeroWeight`), weighted-sum objective `soqpObj`, single-objective quadratic program
   optimality `IsSOQPOptimal`, sufficiency for Pareto and weak Pareto optimality, the convex
   inclusion condition `SatisfiesConvexInclusionCondition`, and necessity of weighted-sum
   optimality for weakly Pareto optimal solutions under the convex inclusion condition as well as
   for convex `(MOQP)`.

## Main declarations

- `Papers.arxiv_1211_4670.hadamardVec`, `Papers.arxiv_1211_4670.frobInner`,
  `Papers.arxiv_1211_4670.liftedBlockMatrix`.
- `Papers.arxiv_1211_4670.moqpFeasibleSet`, `Papers.arxiv_1211_4670.moqpQuadObj`,
  `Papers.arxiv_1211_4670.moqpObjVec`.
- `Papers.arxiv_1211_4670.IsParetoOptimal`, `Papers.arxiv_1211_4670.IsWeaklyParetoOptimal`,
  `Papers.arxiv_1211_4670.IsParetoOptimal.isWeaklyParetoOptimal`.
- `Papers.arxiv_1211_4670.soqpObj`, `Papers.arxiv_1211_4670.IsSOQPOptimal`,
  `Papers.arxiv_1211_4670.isParetoOptimal_of_isSOQPOptimal_of_pos`,
  `Papers.arxiv_1211_4670.isWeaklyParetoOptimal_of_isSOQPOptimal_of_nonneg_ne_zero`,
  `Papers.arxiv_1211_4670.SatisfiesConvexInclusionCondition`,
  `Papers.arxiv_1211_4670.exists_weight_isSOQPOptimal_of_isWeaklyParetoOptimal`,
  `Papers.arxiv_1211_4670.exists_weight_isSOQPOptimal_of_convex_moqp`.

## Source correspondence

Compiled TeX source `MOQP_JIMO_v1.tex` (`arXiv:1211.4670v1`):
- Section 1 & Subsection 1.1:
  `(MOQP)`, `moqpFeasibleSet`, `moqpQuadObj`, `moqpObjVec`, `hadamardVec`, `frobInner`,
  `liftedBlockMatrix`.
- Subsection 2.1:
  `IsParetoOptimal`, `IsWeaklyParetoOptimal`, `IsParetoOptimal.isWeaklyParetoOptimal`.
- Subsection 2.2: `IsNormalizedWeight`, `soqpObj`.
- Section 3: `IsSOQPOptimal`,
  `isParetoOptimal_of_isSOQPOptimal_of_pos`,
  `isWeaklyParetoOptimal_of_isSOQPOptimal_of_nonneg_ne_zero`,
  `SatisfiesConvexInclusionCondition`,
  `exists_weight_isSOQPOptimal_of_isWeaklyParetoOptimal`,
  `exists_weight_isSOQPOptimal_of_convex_moqp`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1211_4670

/-! ### Notation and matrix/vector operations (§1.1) -/

section NotationOps

/-- Entrywise Hadamard product `x ∘ y` of two real vectors in `Fin n → ℝ`. -/
def hadamardVec {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i ↦ x i * y i

/-- Evaluation lemma for `hadamardVec`. -/
@[simp, grind =]
theorem hadamardVec_apply {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    hadamardVec x y i = x i * y i := rfl

/-- Frobenius inner product `A • B = trace(Aᵀ * B)` of two conformal real matrices. -/
def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := (Aᵀ * B).trace

/-- Definitional equality for `frobInner`. -/
theorem frobInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = (Aᵀ * B).trace := rfl

/-- Coordinate sum expansion of `frobInner`. -/
theorem frobInner_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Symmetry of `frobInner`. -/
theorem frobInner_symm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

/-- Right scalar homogeneity of `frobInner`. -/
theorem frobInner_smul_right {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Frobenius pairing of `Q` with a rank-one outer product `vecMulVec x x` equals
`x ⬝ᵥ (Q *ᵥ x)`. -/
@[simp]
theorem frobInner_vecMulVec_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    frobInner Q (Matrix.vecMulVec x x) = x ⬝ᵥ (Q *ᵥ x) := by
  simp only [frobInner_eq_sum, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Frobenius pairing of `Q` with a finite sum of rank-one outer products. -/
theorem frobInner_sum_vecMulVec {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin m → Fin n → ℝ) :
    frobInner Q (∑ k : Fin m, Matrix.vecMulVec (z k) (z k)) =
      ∑ k : Fin m, z k ⬝ᵥ (Q *ᵥ z k) := by
  induction m with
  | zero => simp [frobInner]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, frobInner_add_right, ih, Fin.sum_univ_castSucc,
      frobInner_vecMulVec_self]

/-- The lifted symmetric block matrix `[[1, xᵀ], [x, X]]` on `Unit ⊕ Fin n`. -/
def liftedBlockMatrix {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (fun _ _ ↦ 1) (fun _ j ↦ x j) (fun i _ ↦ x i) X

/-- Top-left entry of `liftedBlockMatrix x X`. -/
@[simp]
theorem liftedBlockMatrix_inl_inl {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (u v : Unit) : liftedBlockMatrix x X (Sum.inl u) (Sum.inl v) = 1 := rfl

/-- Top-right row entry of `liftedBlockMatrix x X`. -/
@[simp]
theorem liftedBlockMatrix_inl_inr {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (u : Unit) (j : Fin n) : liftedBlockMatrix x X (Sum.inl u) (Sum.inr j) = x j := rfl

/-- Bottom-left column entry of `liftedBlockMatrix x X`. -/
@[simp]
theorem liftedBlockMatrix_inr_inl {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (v : Unit) : liftedBlockMatrix x X (Sum.inr i) (Sum.inl v) = x i := rfl

/-- Bottom-right matrix block of `liftedBlockMatrix x X`. -/
@[simp]
theorem liftedBlockMatrix_inr_inr {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : liftedBlockMatrix x X (Sum.inr i) (Sum.inr j) = X i j := rfl

/-- When `X = vecMulVec x x`, `liftedBlockMatrix x X` factors as the rank-one outer product of
`Sum.elim (fun _ ↦ 1) x` with itself. -/
theorem liftedBlockMatrix_vecMulVec_self {n : ℕ} (x : Fin n → ℝ) :
    liftedBlockMatrix x (Matrix.vecMulVec x x) =
      Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) x) (Sum.elim (fun _ ↦ 1) x) := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.vecMulVec_apply]

end NotationOps

/-! ### Multi-objective quadratic programming problem `(MOQP)` and Pareto optimality (§1, §2) -/

section MOQPDefs

/-- Feasible set `Ω = {x ∈ ℝⁿ : A x = b, x ≥ 0}` of problem `(MOQP)`. -/
def moqpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A *ᵥ x = b ∧ ∀ j, 0 ≤ x j}

/-- Membership characterization for `moqpFeasibleSet`. -/
@[simp, grind =]
theorem mem_moqpFeasibleSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} : x ∈ moqpFeasibleSet A b ↔ A *ᵥ x = b ∧ ∀ j, 0 ≤ x j := Iff.rfl

/-- `moqpFeasibleSet A b` is convex. -/
theorem convex_moqpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (moqpFeasibleSet A b) := by
  intro x hx y hy a b₀ ha hb₀ hab
  refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb₀ (hy.2 j))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx.1, hy.1, ← add_smul, hab,
    one_smul]

/-- Single quadratic objective `Fᵢ(x) = xᵀ Qᵢ x + 2 cᵢᵀ x`. -/
def moqpQuadObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + 2 * (c ⬝ᵥ x)

/-- Definitional equality for `moqpQuadObj`. -/
theorem moqpQuadObj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    moqpQuadObj Q c x = x ⬝ᵥ (Q *ᵥ x) + 2 * (c ⬝ᵥ x) := rfl

/-- When `Q` is positive semidefinite, `moqpQuadObj Q c` is convex on `Set.univ`. -/
theorem convexOn_moqpQuadObj_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : Fin n → ℝ) : ConvexOn ℝ Set.univ (moqpQuadObj Q c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hquad : 0 ≤ (x - y) ⬝ᵥ (Q *ᵥ (x - y)) := hQ.dotProduct_mulVec_nonneg (x - y)
  have hsym : ∀ u v : Fin n → ℝ, u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
    intro u v
    calc u ⬝ᵥ (Q *ᵥ v) = (u ᵥ* Q) ⬝ᵥ v := Matrix.dotProduct_mulVec u Q v
      _ = (Qᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Q *ᵥ u) := by rw [hQ.1.isSymm, dotProduct_comm]
  have hid : a * moqpQuadObj Q c x + b * moqpQuadObj Q c y -
      moqpQuadObj Q c (a • x + b • y) = a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := by
    have ha1 : a = 1 - b := by linarith
    simp only [moqpQuadObj_def, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hsym y x]
    subst ha1
    ring
  have hnonneg : 0 ≤ a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) :=
    mul_nonneg (mul_nonneg ha hb) hquad
  simp only [smul_eq_mul]
  linarith

/-- Vector-valued objective `F(x) = (F₁(x), ..., Fₚ(x))ᵀ` of problem `(MOQP)`. -/
def moqpObjVec {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (x : Fin n → ℝ) : Fin p → ℝ :=
  fun i ↦ moqpQuadObj (Q i) (c i) x

/-- Evaluation lemma for `moqpObjVec`. -/
@[simp, grind =]
theorem moqpObjVec_apply {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin p) :
    moqpObjVec Q c x i = moqpQuadObj (Q i) (c i) x := rfl

/-- **Definition 2.1 (`def: Pareto optimal solution`)**: `x*` is a Pareto optimal solution of
problem `(MOQP)` iff `x* ∈ Ω` and there does not exist `x ∈ Ω` such that `Fᵢ(x) ≤ Fᵢ(x*)` for all
`i` and `Fᵢ(x) < Fᵢ(x*)` for at least one `i`. -/
def IsParetoOptimal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ moqpFeasibleSet A b ∧
    ¬ ∃ x ∈ moqpFeasibleSet A b,
      (∀ i, moqpQuadObj (Q i) (c i) x ≤ moqpQuadObj (Q i) (c i) xStar) ∧
      ∃ i, moqpQuadObj (Q i) (c i) x < moqpQuadObj (Q i) (c i) xStar

/-- Bridge identifying `IsParetoOptimal` with `Multiobjective.IsEfficient`. -/
@[simp]
theorem isParetoOptimal_iff_isEfficient {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (xStar : Fin n → ℝ) :
    IsParetoOptimal Q c A b xStar ↔
      Multiobjective.IsEfficient (moqpFeasibleSet A b) (moqpObjVec Q c) xStar := by
  simp only [IsParetoOptimal, Multiobjective.isEfficient_iff, Pi.lt_def, Pi.le_def,
    moqpObjVec_apply, not_exists, not_and]

/-- **Definition 2.2 (`def: weakly Pareto optimal solution`)**: `x*` is a weakly Pareto optimal
solution of problem `(MOQP)` iff `x* ∈ Ω` and there does not exist `x ∈ Ω` such that
`Fᵢ(x) < Fᵢ(x*)` for all `i`. -/
def IsWeaklyParetoOptimal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ moqpFeasibleSet A b ∧
    ¬ ∃ x ∈ moqpFeasibleSet A b, ∀ i, moqpQuadObj (Q i) (c i) x < moqpQuadObj (Q i) (c i) xStar

/-- Bridge identifying `IsWeaklyParetoOptimal` with `Multiobjective.IsWeaklyEfficient`. -/
@[simp]
theorem isWeaklyParetoOptimal_iff_isWeaklyEfficient {m n p : ℕ}
    (Q : Fin p → Matrix (Fin n) (Fin n) ℝ) (c : Fin p → Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar : Fin n → ℝ) :
    IsWeaklyParetoOptimal Q c A b xStar ↔
      Multiobjective.IsWeaklyEfficient (moqpFeasibleSet A b) (moqpObjVec Q c) xStar := by
  simp only [IsWeaklyParetoOptimal, Multiobjective.isWeaklyEfficient_iff,
    Multiobjective.stronglyDominates_iff, moqpObjVec_apply, not_exists, not_and]

/-- **Remark 1 (`rem: relations for Pareto optimal solution and weakly Pareto optimal solution`)**:
when `p ≥ 1` (`[NeZero p]`), every Pareto optimal solution of `(MOQP)` is weakly Pareto optimal. -/
theorem IsParetoOptimal.isWeaklyParetoOptimal {m n p : ℕ} [NeZero p]
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xStar : Fin n → ℝ}
    (h : IsParetoOptimal Q c A b xStar) : IsWeaklyParetoOptimal Q c A b xStar := by
  rw [isWeaklyParetoOptimal_iff_isWeaklyEfficient]
  exact ((isParetoOptimal_iff_isEfficient Q c A b xStar).mp h).isWeaklyEfficient

end MOQPDefs

/-! ### Linear weighted sum `(SOQP)` and Section 3 optimality conditions -/

section OptimalityConditions

/-- Normalized simplex weight condition `∑ i, λᵢ = 1` and `λᵢ ≥ 0` (`eq: 2`). -/
def IsNormalizedWeight {p : ℕ} (lam : Fin p → ℝ) : Prop :=
  (∑ i : Fin p, lam i = 1) ∧ ∀ i, 0 ≤ lam i

/-- Strictly positive weight condition `λ > 0` (`∀ i, 0 < λᵢ`). -/
def IsPosWeight {p : ℕ} (lam : Fin p → ℝ) : Prop :=
  ∀ i : Fin p, 0 < lam i

/-- Nonnegative nonzero weight condition `λ ≥ 0` and `λ ≠ 0`. -/
def IsNonnegNonzeroWeight {p : ℕ} (lam : Fin p → ℝ) : Prop :=
  (∀ i : Fin p, 0 ≤ lam i) ∧ lam ≠ 0

/-- Every normalized simplex weight is nonnegative and nonzero. -/
theorem IsNormalizedWeight.isNonnegNonzeroWeight {p : ℕ} {lam : Fin p → ℝ}
    (h : IsNormalizedWeight lam) : IsNonnegNonzeroWeight lam := by
  refine ⟨h.2, fun h0 ↦ ?_⟩
  have hs := h.1
  simp [h0] at hs

/-- Nonnegative nonzero weights admit at least one strictly positive coordinate. -/
theorem IsNonnegNonzeroWeight.exists_pos {p : ℕ} {lam : Fin p → ℝ}
    (h : IsNonnegNonzeroWeight lam) : ∃ i : Fin p, 0 < lam i := by
  by_contra hall
  push Not at hall
  exact h.2 (funext fun i ↦ le_antisymm (hall i) (h.1 i))

/-- Single-objective weighted-sum objective `∑ i, λᵢ (xᵀ Qᵢ x + 2 cᵢᵀ x)` of `(SOQP)`. -/
def soqpObj {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin p, lam i * moqpQuadObj (Q i) (c i) x

/-- Definitional equality for `soqpObj`. -/
theorem soqpObj_def {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ) :
    soqpObj Q c lam x = ∑ i : Fin p, lam i * moqpQuadObj (Q i) (c i) x := rfl

/-- Identification of `soqpObj` with `Multiobjective.weightedObj`. -/
theorem soqpObj_eq_weightedObj {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ) :
    soqpObj Q c lam x = Multiobjective.weightedObj lam (moqpObjVec Q c) x := rfl

/-- Algebraic condensation of `soqpObj` into a single quadratic objective
`moqpQuadObj (∑ i, λᵢ • Qᵢ) (∑ i, λᵢ • cᵢ) x`. -/
theorem soqpObj_eq_moqpQuadObj {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ) :
    soqpObj Q c lam x =
      moqpQuadObj (∑ i : Fin p, lam i • Q i) (∑ i : Fin p, lam i • c i) x := by
  simp only [soqpObj_def, moqpQuadObj_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Optimality predicate for `(SOQP)`: `x* ∈ Ω` minimizes `soqpObj Q c lam` over `Ω`. -/
def IsSOQPOptimal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ moqpFeasibleSet A b ∧ IsMinOn (soqpObj Q c lam) (moqpFeasibleSet A b) xStar

/-- **Theorem 3.1 (`theo: Pareto optimal solution`, strict-weight case)**: if `x*` is an optimal
solution of `(SOQP)` with strictly positive weights `λ > 0`, then `x*` is Pareto optimal for
`(MOQP)`. -/
theorem isParetoOptimal_of_isSOQPOptimal_of_pos {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ} {xStar : Fin n → ℝ}
    (hlam : IsPosWeight lam) (hopt : IsSOQPOptimal Q c A b lam xStar) :
    IsParetoOptimal Q c A b xStar := by
  rw [isParetoOptimal_iff_isEfficient]
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hopt.1 hlam hopt.2

/-- **Theorem 3.1 (`theo: Pareto optimal solution`, nonnegative nonzero case)**: if `x*` is an
optimal solution of `(SOQP)` with `λ ≥ 0` and `λ ≠ 0`, then `x*` is weakly Pareto optimal for
`(MOQP)`. -/
theorem isWeaklyParetoOptimal_of_isSOQPOptimal_of_nonneg_ne_zero {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ} {xStar : Fin n → ℝ}
    (hlam : IsNonnegNonzeroWeight lam) (hopt : IsSOQPOptimal Q c A b lam xStar) :
    IsWeaklyParetoOptimal Q c A b xStar := by
  rw [isWeaklyParetoOptimal_iff_isWeaklyEfficient]
  exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hopt.1 hlam.1 hlam.exists_pos hopt.2

/-- **Definition 3.2 (`def: convex inclusion condition`)**: `Y = F(Ω)` satisfies the convex
inclusion condition at `F(x̄)` if there exists a convex set `H ⊆ ℝᵖ` such that `F '' Ω ⊆ H` and
`H ∩ (F(x̄) - ℝᵖ₊₊) = ∅`. -/
def SatisfiesConvexInclusionCondition {n p : ℕ} (S : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin p → ℝ)) (xBar : Fin n → ℝ) : Prop :=
  ∃ H : Set (Fin p → ℝ), Convex ℝ H ∧ F '' S ⊆ H ∧ Disjoint H {y : Fin p → ℝ | ∀ i, y i < F xBar i}

/-- **Theorem 3.3 (`theo: weakly Pareto optimal solution`)**: if `x* ∈ Ω` is weakly Pareto optimal
for `(MOQP)`, and `F(Ω)` satisfies the convex inclusion condition at `F(x*)`, then there exists
a normalized weight `λ̄ ≥ 0`, `λ̄ ≠ 0` (`∑ i, λ̄ᵢ = 1`) such that `x*` is an optimal solution
of `(SOQP)` with weight `λ̄`. -/
theorem exists_weight_isSOQPOptimal_of_isWeaklyParetoOptimal {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ moqpFeasibleSet A b)
    (hconv_inc : SatisfiesConvexInclusionCondition (moqpFeasibleSet A b) (moqpObjVec Q c) xStar) :
    ∃ lam : Fin p → ℝ, IsNormalizedWeight lam ∧ IsNonnegNonzeroWeight lam ∧
      IsSOQPOptimal Q c A b lam xStar := by
  rcases hconv_inc with ⟨H, hH_conv, hH_sub, hH_disj⟩
  let F : (Fin n → ℝ) → (Fin p → ℝ) := moqpObjVec Q c
  let K : Set (Fin p → ℝ) := {y | ∀ i : Fin p, y i < F xStar i}
  have hK_conv : Convex ℝ K := by
    intro y₁ hy₁ y₂ hy₂ a b₀ ha hb₀ hab i
    simp only [K, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    by_cases ha0 : a = 0
    · have hb1 : b₀ = 1 := by linarith
      simpa [ha0, hb1] using hy₂ i
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc a * y₁ i + b₀ * y₂ i < a * F xStar i + b₀ * F xStar i :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hy₁ i) ha_pos)
              (mul_le_mul_of_nonneg_left (hy₂ i).le hb₀)
        _ = (a + b₀) * F xStar i := by ring
        _ = F xStar i := by rw [hab, one_mul]
  have hK_open : IsOpen K := by
    have hK_eq : K = ⋂ i : Fin p, {y : Fin p → ℝ | y i < F xStar i} := by
      ext y; simp [K]
    rw [hK_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
  obtain ⟨f, u, hfK, hfH⟩ := geometric_hahn_banach_open hK_conv hK_open hH_conv hH_disj.symm
  let w : Fin p → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ y : Fin p → ℝ, f y = ∑ i : Fin p, w i * y i := by
    intro y
    have hy_decomp : y = ∑ i : Fin p, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hy_decomp]
    simp [map_sum, map_smul, w, smul_eq_mul, mul_comm]
  have hw_nonneg : ∀ i : Fin p, 0 ≤ w i := by
    intro i
    by_contra hlt
    push Not at hlt
    have hw_neg : w i < 0 := hlt
    set base : ℝ := ∑ j : Fin p, w j * (F xStar j - 1)
    set t : ℝ := max 1 ((u - base + 1) / (-w i))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let y : Fin p → ℝ := fun j ↦ F xStar j - 1 - if j = i then t else 0
    have hyK : y ∈ K := by
      intro j
      dsimp only [y]
      split_ifs with hji
      · linarith
      · linarith
    have hfy_lt : f y < u := hfK y hyK
    have hfy_eq : f y = base - t * w i := by
      rw [hf_eq]
      have hterm : ∀ j : Fin p, w j * y j =
          w j * (F xStar j - 1) - (if j = i then t * w i else 0) := by
        intro j
        dsimp only [y]
        split_ifs with hji
        · subst hji; ring
        · ring
      simp [hterm, Finset.sum_sub_distrib, base]
    have ht_ge : (u - base + 1) / (-w i) ≤ t := le_max_right _ _
    have hmul : u - base + 1 ≤ t * (-w i) := (div_le_iff₀ (neg_pos.mpr hw_neg)).mp ht_ge
    linarith
  have hw_sum_pos : 0 < ∑ i : Fin p, w i := by
    by_contra hle
    push Not at hle
    have hw0 : ∀ i : Fin p, w i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw_nonneg j).mp
        (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hw_nonneg j)) i (Finset.mem_univ i)
    have hy0 : (fun i : Fin p ↦ F xStar i - 1) ∈ K := fun i ↦ by simp
    have hf0_lt : 0 < u := by
      have := hfK _ hy0
      simpa only [hf_eq, hw0, zero_mul, Finset.sum_const_zero] using this
    have hu_le0 : u ≤ 0 := by
      have := hfH (F xStar) (hH_sub ⟨xStar, hxStar, rfl⟩)
      simpa only [hf_eq, hw0, zero_mul, Finset.sum_const_zero] using this
    linarith
  let S_w : ℝ := ∑ i : Fin p, w i
  let lam : Fin p → ℝ := fun i ↦ w i / S_w
  have hlam_norm : IsNormalizedWeight lam := by
    refine ⟨?_, fun i ↦ div_nonneg (hw_nonneg i) hw_sum_pos.le⟩
    simp only [lam, ← Finset.sum_div]
    exact div_self hw_sum_pos.ne'
  refine ⟨lam, hlam_norm, hlam_norm.isNonnegNonzeroWeight, hxStar, fun x hx ↦ ?_⟩
  have hfx_ge : u ≤ f (F x) := hfH (F x) (hH_sub ⟨x, hx, rfl⟩)
  have hfStar_le : f (F xStar) ≤ u := by
    by_contra hgt
    push Not at hgt
    set δ : ℝ := (f (F xStar) - u) / (2 * S_w)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hgt) (mul_pos two_pos hw_sum_pos)
    have hyδ : (fun i : Fin p ↦ F xStar i - δ) ∈ K := fun i ↦ by simp [hδ_pos]
    have hlt := hfK _ hyδ
    have hval : f (fun i : Fin p ↦ F xStar i - δ) = f (F xStar) - δ * S_w := by
      rw [hf_eq, hf_eq]
      simp only [mul_sub, Finset.sum_sub_distrib, S_w, mul_comm _ δ]
      rw [← Finset.mul_sum]
    have hcancel : δ * S_w = (f (F xStar) - u) / 2 := by
      dsimp only [δ]
      have hS_ne : S_w ≠ 0 := hw_sum_pos.ne'
      field_simp
    linarith
  have hsum_le : ∑ i : Fin p, w i * F xStar i ≤ ∑ i : Fin p, w i * F x i := by
    rw [← hf_eq, ← hf_eq]
    exact le_trans hfStar_le hfx_ge
  simp only [soqpObj_def, lam, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hsum_le hw_sum_pos.le

/-- **Theorem 3.3 (Convex `(MOQP)` case)**: when `p ≥ 1` (`[NeZero p]`) and every objective
matrix `Qᵢ` is positive semidefinite, every weakly Pareto optimal solution `x*` of `(MOQP)` is
an optimal solution of `(SOQP)` for some normalized weight `λ̄ ≥ 0`, `λ̄ ≠ 0`. -/
theorem exists_weight_isSOQPOptimal_of_convex_moqp {m n p : ℕ} [NeZero p]
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xStar : Fin n → ℝ}
    (hQ : ∀ i : Fin p, (Q i).PosSemidef)
    (hweak : IsWeaklyParetoOptimal Q c A b xStar) :
    ∃ lam : Fin p → ℝ, IsNormalizedWeight lam ∧ IsNonnegNonzeroWeight lam ∧
      IsSOQPOptimal Q c A b lam xStar := by
  have hweak_eff := (isWeaklyParetoOptimal_iff_isWeaklyEfficient Q c A b xStar).mp hweak
  obtain ⟨_, lam, hlam_nn, hlam_sum, hmin⟩ :=
    (Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn
      (convex_moqpFeasibleSet A b)
      (fun i ↦ (convexOn_moqpQuadObj_of_posSemidef (hQ i) (c i)).subset
        (Set.subset_univ _) (convex_moqpFeasibleSet A b))).mp hweak_eff
  have hnorm : IsNormalizedWeight lam := ⟨hlam_sum, hlam_nn⟩
  exact ⟨lam, hnorm, hnorm.isNonnegNonzeroWeight, hweak.1, hmin⟩

end OptimalityConditions

end Papers.arxiv_1211_4670

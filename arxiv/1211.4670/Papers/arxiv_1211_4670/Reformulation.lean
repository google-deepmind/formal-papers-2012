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

public import PaperLib.LinearAlgebra.Matrix.CompletelyPositive
public import PaperLib.LinearAlgebra.Matrix.Diananda
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_1211_4670.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completely Positive Reformulation and Doubly Nonnegative Relaxation

This module formalizes Section 4 of Yan-Qin Bai and Chuan-Hao Guo, *Doubly nonnegative relaxation
method for solving multiple objective quadratic programming problems* (`arXiv:1211.4670v1`):

1. **Completely positive reformulation `(CP)` (§4.1)**: lifted conic objective `cpObj`,
   completely positive feasibility `IsCPFeasible`, optimality `IsCPOptimal`, and optimal values
   `soqpERealVal`, `cpERealVal`, `soqpOptVal`, `cpOptVal`.
2. **Equivalence of `(SOQP)` and `(CP)` (Theorem 4.2 / Burer 2009)**: rank-one embedding
   `rankOne_mem_cpFeasibleSet`, column-wise affine feasibility extraction via sum-of-squares
   collapse (`cp_feasible_decomposition`), recession-cone quadratic nonnegativity, exact optimal
   value equality (`soqpERealVal_eq_cpERealVal`, `soqpOptVal_eq_cpOptVal`), and convex-hull
   recovery of `(SOQP)` optimal solutions (`mem_convexHull_soqpOptimalSet_of_isCPOptimal`).
3. **Doubly nonnegative relaxation `(DNNP)` and rank-one exactness (§4.2, Theorem 4.5, Remark 2)**:
   doubly nonnegative feasibility `IsDNNPFeasible`, relaxation inclusion
   `IsCPFeasible.isDNNPFeasible`, lower-bound inequalities `dnnpERealVal_le_cpERealVal` and
   `dnnpOptVal_le_cpOptVal`, exactness of `(DNNP)` when `X* = x* (x*)ᵀ`
   (`isCPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`, `dnnpOptVal_eq_cpOptVal_of_eq_vecMulVec`), and
   recovery of `(SOQP)` optimality and (weak) Pareto optimality for `(MOQP)`
   (`isSOQPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`,
   `isParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`,
   `isWeaklyParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`).

## Main declarations

- `Papers.arxiv_1211_4670.cpObj`, `Papers.arxiv_1211_4670.IsCPFeasible`,
  `Papers.arxiv_1211_4670.IsCPOptimal`.
- `Papers.arxiv_1211_4670.soqpERealVal_eq_cpERealVal`,
  `Papers.arxiv_1211_4670.soqpOptVal_eq_cpOptVal`,
  `Papers.arxiv_1211_4670.mem_convexHull_soqpOptimalSet_of_isCPOptimal`.
- `Papers.arxiv_1211_4670.IsDNNPFeasible`, `Papers.arxiv_1211_4670.IsDNNPOptimal`,
  `Papers.arxiv_1211_4670.IsCPFeasible.isDNNPFeasible`,
  `Papers.arxiv_1211_4670.dnnpOptVal_le_cpOptVal`.
- `Papers.arxiv_1211_4670.isCPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`,
  `Papers.arxiv_1211_4670.dnnpOptVal_eq_cpOptVal_of_eq_vecMulVec`,
  `Papers.arxiv_1211_4670.isSOQPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`,
  `Papers.arxiv_1211_4670.isParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`,
  `Papers.arxiv_1211_4670.isWeaklyParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`.

## Source correspondence

Compiled TeX source `MOQP_JIMO_v1.tex` (`arXiv:1211.4670v1`):
- Subsection 4.1: `(CP)`, `cpObj`, `IsCPFeasible`,
  `IsCPOptimal`, `soqpERealVal_eq_cpERealVal`, `soqpOptVal_eq_cpOptVal`,
  `mem_convexHull_soqpOptimalSet_of_isCPOptimal`.
- Subsection 4.2: `(DNNP)`, `IsDNNPFeasible`,
  `IsDNNPOptimal`, `IsCPFeasible.isDNNPFeasible`, `dnnpOptVal_le_cpOptVal`,
  `isCPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`, `dnnpOptVal_eq_cpOptVal_of_eq_vecMulVec`,
  `isSOQPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`,
  `isParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`,
  `isWeaklyParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1211_4670

/-! ### Completely positive reformulation `(CP)` and Burer equivalence (§4.1) -/

section CompletelyPositiveReformulation

/-- Objective function `∑ i, λᵢ (Qᵢ • X + 2 cᵢᵀ x)` of problems `(CP)` and `(DNNP)`. -/
def cpObj {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin p, lam i * (frobInner (Q i) X + 2 * (c i ⬝ᵥ x))

/-- Definitional equality for `cpObj`. -/
theorem cpObj_def {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    cpObj Q c lam x X = ∑ i : Fin p, lam i * (frobInner (Q i) X + 2 * (c i ⬝ᵥ x)) := rfl

/-- Condensed form of `cpObj` using `Q(λ) = ∑ i, λᵢ • Qᵢ` and `c(λ) = ∑ i, λᵢ • cᵢ`. -/
theorem cpObj_eq_condense {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    cpObj Q c lam x X =
      frobInner (∑ i : Fin p, lam i • Q i) X + 2 * ((∑ i : Fin p, lam i • c i) ⬝ᵥ x) := by
  simp only [cpObj_def, frobInner_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_apply, Pi.smul_apply, mul_add, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- On rank-one matrices `X = vecMulVec x x`, `cpObj` reduces identically to `soqpObj`. -/
@[simp]
theorem cpObj_vecMulVec_self {n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin n → ℝ) :
    cpObj Q c lam x (Matrix.vecMulVec x x) = soqpObj Q c lam x := by
  simp [cpObj_def, soqpObj_def, moqpQuadObj_def]

/-- Feasibility predicate for the completely positive program `(CP)`:
`A x = b`, `diag(A X Aᵀ) = b ∘ b`, and `[[1, xᵀ], [x, X]] ∈ C*_{1+n}`. -/
def IsCPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A *ᵥ x = b ∧ (A * X * Aᵀ).diag = hadamardVec b b ∧
    (liftedBlockMatrix x X).IsCompletelyPositiveMatrix

/-- Optimality predicate for `(CP)`. -/
def IsCPOptimal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) (xStar : Fin n → ℝ) (XStar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCPFeasible A b xStar XStar ∧
    ∀ x X, IsCPFeasible A b x X → cpObj Q c lam xStar XStar ≤ cpObj Q c lam x X

/-- Extended-real optimal objective value `Opt(SOQP)` in `EReal` (`⊤` when infeasible, `⊥` when
unbounded below). -/
noncomputable def soqpERealVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) : EReal :=
  sInf ((fun x ↦ (soqpObj Q c lam x : EReal)) '' moqpFeasibleSet A b)

/-- Extended-real optimal objective value `Opt(CP)` in `EReal`. -/
noncomputable def cpERealVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) : EReal :=
  sInf {v : EReal | ∃ x X, IsCPFeasible A b x X ∧ v = (cpObj Q c lam x X : EReal)}

/-- Real-valued optimal objective value `Opt(SOQP)` (meaningful when feasible and bounded
below). -/
noncomputable def soqpOptVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) : ℝ :=
  sInf (soqpObj Q c lam '' moqpFeasibleSet A b)

/-- Real-valued optimal objective value `Opt(CP)` (meaningful when feasible and bounded below). -/
noncomputable def cpOptVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x X, IsCPFeasible A b x X ∧ v = cpObj Q c lam x X}

/-- Every `(MOQP)` feasible point `x ∈ Ω` lifts to a `(CP)` feasible pair `(x, x xᵀ)`. -/
theorem rankOne_mem_cpFeasibleSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ moqpFeasibleSet A b) :
    IsCPFeasible A b x (Matrix.vecMulVec x x) := by
  refine ⟨hx.1, ?_, ?_⟩
  · ext j
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.transpose_apply, hadamardVec_apply]
    have hxj : ∑ k : Fin n, A j k * x k = b j := congrFun hx.1 j
    calc ∑ l : Fin n, (∑ k : Fin n, A j k * (x k * x l)) * A j l
        = (∑ k : Fin n, A j k * x k) * (∑ l : Fin n, A j l * x l) := by
          symm
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = b j * b j := by rw [hxj]
  · rw [liftedBlockMatrix_vecMulVec_self]
    refine Matrix.isCompletelyPositiveMatrix_vecMulVec_self fun a ↦ ?_
    cases a with
    | inl _ => exact zero_le_one
    | inr j => exact hx.2 j

/-- Column-wise decomposition of any `(CP)` feasible pair `(x, X)`: extracting the columns of a
completely positive factorization `[[1, xᵀ], [x, X]] = V * Vᵀ` yields nonnegative weights `α k`
with `∑ k, α k ^ 2 = 1` and nonnegative vectors `u k` satisfying `A *ᵥ u k = α k • b`. -/
theorem cp_feasible_decomposition {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} (hcp : IsCPFeasible A b x X) :
    ∃ (r : ℕ) (α : Fin r → ℝ) (u : Fin r → Fin n → ℝ),
      (∀ k, 0 ≤ α k) ∧ (∀ k j, 0 ≤ u k j) ∧
      (∑ k : Fin r, α k ^ 2 = 1) ∧
      (x = ∑ k : Fin r, α k • u k) ∧
      (X = ∑ k : Fin r, Matrix.vecMulVec (u k) (u k)) ∧
      (∀ k : Fin r, A *ᵥ u k = α k • b) := by
  rcases hcp.2.2 with ⟨r, V, hV, hblock⟩
  let α : Fin r → ℝ := fun k ↦ V (Sum.inl ()) k
  let u : Fin r → Fin n → ℝ := fun k j ↦ V (Sum.inr j) k
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ hV (Sum.inl ()) k
  have hu_nn : ∀ k j, 0 ≤ u k j := fun k j ↦ hV (Sum.inr j) k
  have hα_sq : ∑ k : Fin r, α k ^ 2 = 1 := by
    have h00 := congrFun (congrFun hblock (Sum.inl ())) (Sum.inl ())
    simp only [liftedBlockMatrix_inl_inl, Matrix.mul_apply, Matrix.transpose_apply] at h00
    simpa only [α, sq] using h00.symm
  have hx_eq : x = ∑ k : Fin r, α k • u k := by
    ext j
    have hj := congrFun (congrFun hblock (Sum.inr j)) (Sum.inl ())
    simp only [liftedBlockMatrix_inr_inl, Matrix.mul_apply, Matrix.transpose_apply] at hj
    simpa only [α, u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  have hX_eq : X = ∑ k : Fin r, Matrix.vecMulVec (u k) (u k) := by
    ext i j
    have hij := congrFun (congrFun hblock (Sum.inr i)) (Sum.inr j)
    simp only [liftedBlockMatrix_inr_inr, Matrix.mul_apply, Matrix.transpose_apply] at hij
    simpa only [u, Matrix.sum_apply, Matrix.vecMulVec_apply] using hij
  have hcol_aff : ∀ k : Fin r, A *ᵥ u k = α k • b := by
    have hrow_zero : ∀ j : Fin m, ∑ k : Fin r, ((A *ᵥ u k) j - α k * b j) ^ 2 = 0 := by
      intro j
      have hdiag_j : ∑ k : Fin r, (A *ᵥ u k) j ^ 2 = b j ^ 2 := by
        have hdj := congrFun hcp.2.1 j
        simp only [Matrix.diag_apply, hadamardVec_apply, hX_eq, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, sq] at hdj ⊢
        calc ∑ k : Fin r, (∑ i : Fin n, A j i * u k i) * ∑ l : Fin n, A j l * u k l
            = ∑ k : Fin r, ∑ i : Fin n, ∑ l : Fin n, A j i * (u k i * u k l) * A j l := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ∑ k : Fin r, ∑ l : Fin n, (∑ i : Fin n, A j i * (u k i * u k l)) * A j l := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul]
          _ = b j * b j := hdj
      have hlin_j : ∑ k : Fin r, α k * (A *ᵥ u k) j = b j := by
        have hxj := congrFun hcp.1 j
        rw [hx_eq, Matrix.mulVec_sum] at hxj
        simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hxj
        exact hxj
      have hexp : ∀ k : Fin r, ((A *ᵥ u k) j - α k * b j) ^ 2 =
          (A *ᵥ u k) j ^ 2 - 2 * b j * (α k * (A *ᵥ u k) j) + b j ^ 2 * α k ^ 2 := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hdiag_j, hlin_j, hα_sq]
      ring
    intro k
    ext j
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ sq_nonneg _).mp
      (hrow_zero j) k (Finset.mem_univ k)
    have hdiff0 : (A *ᵥ u k) j - α k * b j = 0 := sq_eq_zero_iff.mp hsq0
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  exact ⟨r, α, u, hα_nn, hu_nn, hα_sq, hx_eq, hX_eq, hcol_aff⟩

/-- If `(SOQP)` is feasible at `x₀` and bounded below by `L`, then the combined Hessian
`Q(λ) = ∑ i, λᵢ • Qᵢ` is nonnegative on every recession direction `d ≥ 0` with `A *ᵥ d = 0`. -/
theorem recession_quad_nonneg_of_bddBelow {m n p : ℕ} {Q : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {c : Fin p → Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {lam : Fin p → ℝ} {x₀ d : Fin n → ℝ} (hx₀ : x₀ ∈ moqpFeasibleSet A b)
    (hbdd : BddBelow (soqpObj Q c lam '' moqpFeasibleSet A b))
    (hd_nn : ∀ j, 0 ≤ d j) (hd_ker : A *ᵥ d = 0) :
    0 ≤ d ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ d) := by
  set Qlam : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin p, lam i • Q i
  set clam : Fin n → ℝ := ∑ i : Fin p, lam i • c i
  set q : ℝ := d ⬝ᵥ (Qlam *ᵥ d)
  by_contra hlt
  push Not at hlt
  have hq_neg : q < 0 := hlt
  rcases hbdd with ⟨L, hL⟩
  set lin : ℝ := x₀ ⬝ᵥ (Qlam *ᵥ d) + d ⬝ᵥ (Qlam *ᵥ x₀) + 2 * (clam ⬝ᵥ d)
  set c₀ : ℝ := soqpObj Q c lam x₀
  set t : ℝ := max 1 ((|lin| + |c₀ - L| + 1) / (-q))
  have ht_one : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
  have hx_ray : x₀ + t • d ∈ moqpFeasibleSet A b := by
    refine ⟨?_, fun j ↦ add_nonneg (hx₀.2 j) (mul_nonneg ht_pos.le (hd_nn j))⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx₀.1, hd_ker, smul_zero, add_zero]
  have hge_L : L ≤ soqpObj Q c lam (x₀ + t • d) := hL ⟨x₀ + t • d, hx_ray, rfl⟩
  have hexp : soqpObj Q c lam (x₀ + t • d) = c₀ + t * lin + t ^ 2 * q := by
    rw [soqpObj_eq_moqpQuadObj, moqpQuadObj_def]
    have hc₀_eq : c₀ = x₀ ⬝ᵥ (Qlam *ᵥ x₀) + 2 * (clam ⬝ᵥ x₀) := by
      dsimp only [c₀, Qlam, clam]
      exact (soqpObj_eq_moqpQuadObj Q c lam x₀).trans (moqpQuadObj_def _ _ _)
    simp only [dotProduct_add, add_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hc₀_eq, lin, q]
    ring
  rw [hexp] at hge_L
  have ht_ge : (|lin| + |c₀ - L| + 1) / (-q) ≤ t := le_max_right _ _
  have hmul : |lin| + |c₀ - L| + 1 ≤ t * (-q) := (div_le_iff₀ (neg_pos.mpr hq_neg)).mp ht_ge
  have hmul_t : t * |lin| + t * |c₀ - L| + t ≤ -(t ^ 2 * q) := by
    have := mul_le_mul_of_nonneg_left hmul ht_pos.le
    linarith [show t * (|lin| + |c₀ - L| + 1) = t * |lin| + t * |c₀ - L| + t by ring,
      show t * (t * -q) = -(t ^ 2 * q) by ring]
  have hlin_bound : lin ≤ |lin| := le_abs_self lin
  have hcL_bound : L - c₀ ≤ |c₀ - L| := by simpa only [neg_sub] using neg_le_abs (c₀ - L)
  have hlin_t : t * lin ≤ t * |lin| := by nlinarith
  have hcL_t : |c₀ - L| ≤ t * |c₀ - L| := by nlinarith [abs_nonneg (c₀ - L)]
  have hlt_L : c₀ + t * lin + t ^ 2 * q < L := by
    calc c₀ + t * lin + t ^ 2 * q
        ≤ c₀ + t * |lin| + t ^ 2 * q := by linarith
      _ ≤ c₀ - (t * |c₀ - L| + t) := by linarith
      _ ≤ c₀ - (|c₀ - L| + 1) := by linarith
      _ < L := by
        rw [sub_add_eq_sub_sub]
        exact lt_of_lt_of_le (sub_one_lt _) (sub_le_comm.mp (le_abs_self (c₀ - L)))
  linarith

private lemma cp_decomposition_obj_identity {n p r : ℕ}
    (Q : Fin p → Matrix (Fin n) (Fin n) ℝ) (c : Fin p → Fin n → ℝ) (lam : Fin p → ℝ)
    (α : Fin r → ℝ) (u : Fin r → Fin n → ℝ) :
    cpObj Q c lam (∑ k : Fin r, α k • u k) (∑ k : Fin r, Matrix.vecMulVec (u k) (u k)) =
      ∑ k : Fin r,
        (u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) +
          2 * α k * ((∑ i : Fin p, lam i • c i) ⬝ᵥ u k)) := by
  rw [cpObj_eq_condense, frobInner_sum_vecMulVec, dotProduct_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

/-- **Theorem 4.2 (`theo: problem (SOQP) and problem (CP)`, Part 1 — extended-real value)**:
`Opt(SOQP) = Opt(CP)` unconditionally in `EReal`. -/
theorem soqpERealVal_eq_cpERealVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) :
    soqpERealVal Q c A b lam = cpERealVal Q c A b lam := by
  refine le_antisymm ?_ ?_
  · refine le_sInf fun v hv ↦ ?_
    rcases hv with ⟨x, X, hcp, rfl⟩
    obtain ⟨r, α, u, hα_nn, hu_nn, hα_sq, hx_eq, hX_eq, hcol_aff⟩ :=
      cp_feasible_decomposition hcp
    let Kpos : Finset (Fin r) := Finset.univ.filter fun k ↦ 0 < α k
    have hKpos_ne : Kpos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hα0 : ∀ k : Fin r, α k = 0 := fun k ↦ by
        have hk : k ∉ Kpos := hempty ▸ Finset.notMem_empty k
        simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        exact le_antisymm hk (hα_nn k)
      simp [hα0] at hα_sq
    let v_sol : Fin r → Fin n → ℝ := fun k ↦ (α k)⁻¹ • u k
    have hv_feas : ∀ k ∈ Kpos, v_sol k ∈ moqpFeasibleSet A b := by
      intro k hk
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨?_, fun j ↦ mul_nonneg (inv_nonneg.mpr hk.le) (hu_nn k j)⟩
      rw [Matrix.mulVec_smul, hcol_aff k, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    obtain ⟨k₀, hk₀⟩ := hKpos_ne
    have hsoqp_nonempty : (moqpFeasibleSet A b).Nonempty := ⟨v_sol k₀, hv_feas k₀ hk₀⟩
    by_cases hbdd : BddBelow (soqpObj Q c lam '' moqpFeasibleSet A b)
    · have hsum_α_pos : ∑ k ∈ Kpos, α k ^ 2 = 1 := by
        rw [← hα_sq, ← Finset.sum_subset (Finset.subset_univ Kpos)]
        intro k _ hk
        simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        have hk0 : α k = 0 := le_antisymm hk (hα_nn k)
        simp [hk0]
      have hobj_ge : soqpERealVal Q c A b lam ≤ (cpObj Q c lam x X : EReal) := by
        have hreal : ∀ y ∈ moqpFeasibleSet A b,
            soqpERealVal Q c A b lam ≤ (soqpObj Q c lam y : EReal) := fun y hy ↦
          sInf_le ⟨y, hy, rfl⟩
        have hdecomp : cpObj Q c lam x X =
            ∑ k ∈ Kpos, α k ^ 2 * soqpObj Q c lam (v_sol k) +
            ∑ k ∈ Finset.univ \ Kpos, u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) := by
          rw [hx_eq, hX_eq, cp_decomposition_obj_identity,
            ← Finset.sum_sdiff (Finset.subset_univ Kpos), add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hinv : α k * (α k)⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
            have hv_obj : soqpObj Q c lam (v_sol k) =
                moqpQuadObj (∑ i : Fin p, lam i • Q i) (∑ i : Fin p, lam i • c i)
                  ((α k)⁻¹ • u k) := soqpObj_eq_moqpQuadObj Q c lam (v_sol k)
            rw [hv_obj, moqpQuadObj_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
              dotProduct_smul]
            simp only [smul_eq_mul]
            symm
            calc α k ^ 2 * ((α k)⁻¹ * ((α k)⁻¹ * (u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k))) +
                  2 * ((α k)⁻¹ * ((∑ i : Fin p, lam i • c i) ⬝ᵥ u k)))
                = (α k * (α k)⁻¹) * (α k * (α k)⁻¹) *
                    (u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k)) +
                  2 * α k * (α k * (α k)⁻¹) * ((∑ i : Fin p, lam i • c i) ⬝ᵥ u k) := by ring
              _ = u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) +
                  2 * α k * ((∑ i : Fin p, lam i • c i) ⬝ᵥ u k) := by rw [hinv]; ring
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Kpos, Finset.mem_filter,
              not_lt] at hk
            have hk0 : α k = 0 := le_antisymm hk (hα_nn k)
            simp [hk0]
        have hrec_nonneg : 0 ≤ ∑ k ∈ Finset.univ \ Kpos,
            u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) := by
          refine Finset.sum_nonneg fun k hk ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Kpos, Finset.mem_filter,
            not_lt] at hk
          have hk0 : α k = 0 := le_antisymm hk (hα_nn k)
          refine recession_quad_nonneg_of_bddBelow (hv_feas k₀ hk₀) hbdd (hu_nn k) ?_
          rw [hcol_aff k, hk0, zero_smul]
        have hcomb_ge : soqpERealVal Q c A b lam ≤
            ((∑ k ∈ Kpos, α k ^ 2 * soqpObj Q c lam (v_sol k) : ℝ) : EReal) := by
          have h1 : ∀ k ∈ Kpos, soqpERealVal Q c A b lam ≤ (soqpObj Q c lam (v_sol k) : EReal) :=
            fun k hk ↦ hreal (v_sol k) (hv_feas k hk)
          by_cases hbot : soqpERealVal Q c A b lam = ⊥
          · simp [hbot]
          · have htop : soqpERealVal Q c A b lam ≠ ⊤ := by
              intro htop
              have := hreal (v_sol k₀) (hv_feas k₀ hk₀)
              simp [htop] at this
            set s : ℝ := (soqpERealVal Q c A b lam).toReal
            have hs_eq : (s : EReal) = soqpERealVal Q c A b lam := EReal.coe_toReal htop hbot
            rw [← hs_eq, EReal.coe_le_coe_iff]
            have hle_k : ∀ k ∈ Kpos, s ≤ soqpObj Q c lam (v_sol k) := fun k hk ↦ by
              have := h1 k hk
              rw [← hs_eq, EReal.coe_le_coe_iff] at this
              exact this
            calc s = (∑ k ∈ Kpos, α k ^ 2) * s := by rw [hsum_α_pos, one_mul]
              _ = ∑ k ∈ Kpos, α k ^ 2 * s := Finset.sum_mul _ _ _
              _ ≤ ∑ k ∈ Kpos, α k ^ 2 * soqpObj Q c lam (v_sol k) :=
                Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hle_k k hk) (sq_nonneg _)
        rw [hdecomp]
        exact le_trans hcomb_ge (EReal.coe_le_coe_iff.mpr (by linarith))
      exact hobj_ge
    · have hbot : soqpERealVal Q c A b lam = ⊥ := by
        cases h : soqpERealVal Q c A b lam using EReal.rec with
        | bot => rfl
        | coe r_val =>
          have hnot_lb : ¬ ∀ y ∈ soqpObj Q c lam '' moqpFeasibleSet A b, r_val ≤ y :=
            fun hlb ↦ hbdd ⟨r_val, hlb⟩
          push Not at hnot_lb
          rcases hnot_lb with ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩
          have hle : soqpERealVal Q c A b lam ≤ (soqpObj Q c lam y : EReal) :=
            sInf_le ⟨y, hy, rfl⟩
          rw [h, EReal.coe_le_coe_iff] at hle
          linarith
        | top =>
          have hle : soqpERealVal Q c A b lam ≤ (soqpObj Q c lam (v_sol k₀) : EReal) :=
            sInf_le ⟨v_sol k₀, hv_feas k₀ hk₀, rfl⟩
          simp [h] at hle
      simp [hbot]
  · refine le_sInf fun v hv ↦ ?_
    rcases hv with ⟨x, hx, rfl⟩
    exact sInf_le ⟨x, Matrix.vecMulVec x x, rankOne_mem_cpFeasibleSet hx,
      by simp [cpObj_vecMulVec_self]⟩

/-- **Theorem 4.2 (`theo: problem (SOQP) and problem (CP)`, Part 1 — real-valued equality)**:
when `(SOQP)` is feasible and bounded below, `Opt(SOQP) = Opt(CP)` in `ℝ`. -/
theorem soqpOptVal_eq_cpOptVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) (hne : (moqpFeasibleSet A b).Nonempty)
    (hbdd : BddBelow (soqpObj Q c lam '' moqpFeasibleSet A b)) :
    soqpOptVal Q c A b lam = cpOptVal Q c A b lam := by
  have hcp_ne : {v : ℝ | ∃ x X, IsCPFeasible A b x X ∧ v = cpObj Q c lam x X}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨cpObj Q c lam x₀ (Matrix.vecMulVec x₀ x₀), x₀, Matrix.vecMulVec x₀ x₀,
      rankOne_mem_cpFeasibleSet hx₀, rfl⟩
  have hcp_bdd : BddBelow {v : ℝ | ∃ x X, IsCPFeasible A b x X ∧ v = cpObj Q c lam x X} := by
    rcases hbdd with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rintro v ⟨x, X, hcp, rfl⟩
    have hereal := soqpERealVal_eq_cpERealVal Q c A b lam
    have hle1 : (L : EReal) ≤ soqpERealVal Q c A b lam := by
      refine le_sInf fun z hz ↦ ?_
      rcases hz with ⟨y, hy, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hL ⟨y, hy, rfl⟩)
    have hle2 : cpERealVal Q c A b lam ≤ (cpObj Q c lam x X : EReal) :=
      sInf_le ⟨x, X, hcp, rfl⟩
    exact EReal.coe_le_coe_iff.mp (le_trans hle1 (hereal ▸ hle2))
  refine le_antisymm ?_ ?_
  · refine le_csInf hcp_ne ?_
    rintro v ⟨x, X, hcp, rfl⟩
    have hereal := soqpERealVal_eq_cpERealVal Q c A b lam
    have hle : soqpERealVal Q c A b lam ≤ (cpObj Q c lam x X : EReal) :=
      hereal ▸ sInf_le ⟨x, X, hcp, rfl⟩
    have hsoqp_le : (soqpOptVal Q c A b lam : EReal) ≤ soqpERealVal Q c A b lam := by
      refine le_sInf fun z hz ↦ ?_
      rcases hz with ⟨y, hy, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨y, hy, rfl⟩)
    exact EReal.coe_le_coe_iff.mp (le_trans hsoqp_le hle)
  · refine le_csInf (hne.image _) ?_
    rintro v ⟨x, hx, rfl⟩
    exact csInf_le hcp_bdd ⟨x, Matrix.vecMulVec x x, rankOne_mem_cpFeasibleSet hx,
      by simp [cpObj_vecMulVec_self]⟩

/-- **Theorem 4.2 (`theo: problem (SOQP) and problem (CP)`, Part 2 — convex-hull recovery)**:
if `(x*, X*)` is an optimal solution of problem `(CP)`, then `x*` lies in the convex hull of
optimal solutions of problem `(SOQP)`. -/
theorem mem_convexHull_soqpOptimalSet_of_isCPOptimal {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ}
    {xStar : Fin n → ℝ} {XStar : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsCPOptimal Q c A b lam xStar XStar) :
    xStar ∈ convexHull ℝ {x | IsSOQPOptimal Q c A b lam x} := by
  obtain ⟨r, α, u, hα_nn, hu_nn, hα_sq, hx_eq, hX_eq, hcol_aff⟩ :=
    cp_feasible_decomposition hopt.1
  let Kpos : Finset (Fin r) := Finset.univ.filter fun k ↦ 0 < α k
  have hKpos_ne : Kpos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hα0 : ∀ k : Fin r, α k = 0 := fun k ↦ by
      have hk : k ∉ Kpos := hempty ▸ Finset.notMem_empty k
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact le_antisymm hk (hα_nn k)
    simp [hα0] at hα_sq
  let v_sol : Fin r → Fin n → ℝ := fun k ↦ (α k)⁻¹ • u k
  have hv_feas : ∀ k ∈ Kpos, v_sol k ∈ moqpFeasibleSet A b := by
    intro k hk
    simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨?_, fun j ↦ mul_nonneg (inv_nonneg.mpr hk.le) (hu_nn k j)⟩
    rw [Matrix.mulVec_smul, hcol_aff k, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  obtain ⟨k₀, hk₀⟩ := hKpos_ne
  have hbdd : BddBelow (soqpObj Q c lam '' moqpFeasibleSet A b) := by
    refine ⟨cpObj Q c lam xStar XStar, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    have hle := hopt.2 y (Matrix.vecMulVec y y) (rankOne_mem_cpFeasibleSet hy)
    simpa [cpObj_vecMulVec_self] using hle
  have hsum_α_pos : ∑ k ∈ Kpos, α k ^ 2 = 1 := by
    rw [← hα_sq, ← Finset.sum_subset (Finset.subset_univ Kpos)]
    intro k _ hk
    simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    have hk0 : α k = 0 := le_antisymm hk (hα_nn k)
    simp [hk0]
  have hobj_ge_star : ∀ k ∈ Kpos, cpObj Q c lam xStar XStar ≤ soqpObj Q c lam (v_sol k) := by
    intro k hk
    have hle := hopt.2 (v_sol k) (Matrix.vecMulVec (v_sol k) (v_sol k))
      (rankOne_mem_cpFeasibleSet (hv_feas k hk))
    simpa [cpObj_vecMulVec_self] using hle
  have hdecomp : cpObj Q c lam xStar XStar =
      ∑ k ∈ Kpos, α k ^ 2 * soqpObj Q c lam (v_sol k) +
      ∑ k ∈ Finset.univ \ Kpos, u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) := by
    rw [hx_eq, hX_eq, cp_decomposition_obj_identity, ← Finset.sum_sdiff (Finset.subset_univ Kpos)]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hinv : α k * (α k)⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
      have hv_obj : soqpObj Q c lam (v_sol k) =
          moqpQuadObj (∑ i : Fin p, lam i • Q i) (∑ i : Fin p, lam i • c i)
            ((α k)⁻¹ • u k) := soqpObj_eq_moqpQuadObj Q c lam (v_sol k)
      rw [hv_obj, moqpQuadObj_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        dotProduct_smul]
      simp only [smul_eq_mul]
      symm
      calc α k ^ 2 * ((α k)⁻¹ * ((α k)⁻¹ * (u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k))) +
            2 * ((α k)⁻¹ * ((∑ i : Fin p, lam i • c i) ⬝ᵥ u k)))
          = (α k * (α k)⁻¹) * (α k * (α k)⁻¹) *
              (u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k)) +
            2 * α k * (α k * (α k)⁻¹) * ((∑ i : Fin p, lam i • c i) ⬝ᵥ u k) := by ring
        _ = u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) +
            2 * α k * ((∑ i : Fin p, lam i • c i) ⬝ᵥ u k) := by rw [hinv]; ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Kpos, Finset.mem_filter,
        not_lt] at hk
      have hk0 : α k = 0 := le_antisymm hk (hα_nn k)
      simp [hk0]
  have hrec_nonneg : 0 ≤ ∑ k ∈ Finset.univ \ Kpos,
      u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Kpos, Finset.mem_filter,
      not_lt] at hk
    have hk0 : α k = 0 := le_antisymm hk (hα_nn k)
    refine recession_quad_nonneg_of_bddBelow (hv_feas k₀ hk₀) hbdd (hu_nn k) ?_
    rw [hcol_aff k, hk0, zero_smul]
  have hcomb_eq : ∑ k ∈ Kpos, α k ^ 2 * (soqpObj Q c lam (v_sol k) - cpObj Q c lam xStar XStar) +
      ∑ k ∈ Finset.univ \ Kpos, u k ⬝ᵥ ((∑ i : Fin p, lam i • Q i) *ᵥ u k) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_α_pos, one_mul]
    linarith
  have hterm_zero : ∀ k ∈ Kpos,
      α k ^ 2 * (soqpObj Q c lam (v_sol k) - cpObj Q c lam xStar XStar) = 0 := by
    have hsum1_nn :
        0 ≤ ∑ k ∈ Kpos, α k ^ 2 * (soqpObj Q c lam (v_sol k) - cpObj Q c lam xStar XStar) :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hobj_ge_star k hk))
    have hsum1_zero :
        ∑ k ∈ Kpos, α k ^ 2 * (soqpObj Q c lam (v_sol k) - cpObj Q c lam xStar XStar) = 0 :=
      le_antisymm (by linarith) hsum1_nn
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hobj_ge_star k hk))).mp hsum1_zero
  have hv_opt : ∀ k ∈ Kpos, v_sol k ∈ {x | IsSOQPOptimal Q c A b lam x} := by
    intro k hk
    have hk_pos : 0 < α k := by
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk
    have hdiff0 : soqpObj Q c lam (v_sol k) - cpObj Q c lam xStar XStar = 0 :=
      (mul_eq_zero.mp (hterm_zero k hk)).resolve_left (pow_ne_zero 2 hk_pos.ne')
    refine ⟨hv_feas k hk, fun y hy ↦ ?_⟩
    have hle := hopt.2 y (Matrix.vecMulVec y y) (rankOne_mem_cpFeasibleSet hy)
    simp only [cpObj_vecMulVec_self] at hle
    have heq : soqpObj Q c lam (v_sol k) = cpObj Q c lam xStar XStar := sub_eq_zero.mp hdiff0
    exact heq.le.trans hle
  have hxStar_comb : xStar = ∑ k ∈ Kpos, (α k ^ 2) • v_sol k := by
    rw [hx_eq, ← Finset.sum_subset (Finset.subset_univ Kpos)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [v_sol, smul_smul, sq, mul_assoc, mul_inv_cancel₀ hk.ne', mul_one]
    · intro k _ hk
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hk0 : α k = 0 := le_antisymm hk (hα_nn k)
      simp [hk0]
  rw [hxStar_comb]
  exact (convex_convexHull ℝ {x | IsSOQPOptimal Q c A b lam x}).sum_mem
    (fun _ _ ↦ sq_nonneg _) hsum_α_pos fun k hk ↦ subset_convexHull ℝ _ (hv_opt k hk)

end CompletelyPositiveReformulation

/-! ### Doubly nonnegative relaxation `(DNNP)` and exactness (§4.2) -/

section DoublyNonnegativeRelaxation

/-- Feasibility predicate for the doubly nonnegative relaxation `(DNNP)`:
`A x = b`, `diag(A X Aᵀ) = b ∘ b`, and `[[1, xᵀ], [x, X]] ∈ S⁺_{1+n} ∩ (S_{1+n})⁺`. -/
def IsDNNPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A *ᵥ x = b ∧ (A * X * Aᵀ).diag = hadamardVec b b ∧
    (liftedBlockMatrix x X).IsDoublyNonnegative

/-- Optimality predicate for `(DNNP)`. -/
def IsDNNPOptimal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) (xStar : Fin n → ℝ) (XStar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsDNNPFeasible A b xStar XStar ∧
    ∀ x X, IsDNNPFeasible A b x X → cpObj Q c lam xStar XStar ≤ cpObj Q c lam x X

/-- Extended-real optimal objective value `Opt(DNNP)` in `EReal`. -/
noncomputable def dnnpERealVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) : EReal :=
  sInf {v : EReal | ∃ x X, IsDNNPFeasible A b x X ∧ v = (cpObj Q c lam x X : EReal)}

/-- Real-valued optimal objective value `Opt(DNNP)` (meaningful when feasible and bounded
below). -/
noncomputable def dnnpOptVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x X, IsDNNPFeasible A b x X ∧ v = cpObj Q c lam x X}

/-- By Diananda's inclusion `C*_{1+n} ⊆ S⁺_{1+n} ∩ (S_{1+n})⁺`, every feasible solution of `(CP)`
is feasible for `(DNNP)`. -/
theorem IsCPFeasible.isDNNPFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} (hcp : IsCPFeasible A b x X) :
    IsDNNPFeasible A b x X :=
  ⟨hcp.1, hcp.2.1, hcp.2.2.isDoublyNonnegative⟩

/-- Relaxation bound `Opt(DNNP) ≤ Opt(CP)` in `EReal`. -/
theorem dnnpERealVal_le_cpERealVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) :
    dnnpERealVal Q c A b lam ≤ cpERealVal Q c A b lam := by
  refine le_sInf fun v hv ↦ ?_
  rcases hv with ⟨x, X, hcp, rfl⟩
  exact sInf_le ⟨x, X, hcp.isDNNPFeasible, rfl⟩

/-- Relaxation bound `Opt(DNNP) ≤ Opt(CP)` in `ℝ` when `(CP)` is feasible and `(DNNP)` is bounded
below. -/
theorem dnnpOptVal_le_cpOptVal {m n p : ℕ} (Q : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin p → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : Fin p → ℝ) (hcp_ne : ∃ x X, IsCPFeasible A b x X)
    (hdnnp_bdd : BddBelow {v : ℝ | ∃ x X, IsDNNPFeasible A b x X ∧ v = cpObj Q c lam x X}) :
    dnnpOptVal Q c A b lam ≤ cpOptVal Q c A b lam := by
  rcases hcp_ne with ⟨x₀, X₀, hcp₀⟩
  refine le_csInf ⟨cpObj Q c lam x₀ X₀, x₀, X₀, hcp₀, rfl⟩ ?_
  rintro v ⟨x, X, hcp, rfl⟩
  exact csInf_le hdnnp_bdd ⟨x, X, hcp.isDNNPFeasible, rfl⟩

/-- If `(x*, X*)` is feasible for `(DNNP)` and satisfies the rank-one condition `X* = x* (x*)ᵀ`,
then `(x*, X*)` is feasible for `(CP)` (and `x* ∈ Ω`). -/
theorem isCPFeasible_of_isDNNPFeasible_of_eq_vecMulVec {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {xStar : Fin n → ℝ} {XStar : Matrix (Fin n) (Fin n) ℝ}
    (hdnnp : IsDNNPFeasible A b xStar XStar) (hrank : XStar = Matrix.vecMulVec xStar xStar) :
    IsCPFeasible A b xStar XStar := by
  refine ⟨hdnnp.1, hdnnp.2.1, ?_⟩
  rw [hrank, liftedBlockMatrix_vecMulVec_self]
  refine Matrix.isCompletelyPositiveMatrix_vecMulVec_self fun a ↦ ?_
  cases a with
  | inl _ => exact zero_le_one
  | inr j =>
    have hnn := hdnnp.2.2.nonneg (Sum.inr j) (Sum.inl ())
    simpa using hnn

/-- **Theorem 4.5 (`theo: optimal solution between problems`, Part 1 — `(CP)` optimality)**:
if `(x*, X*)` is an optimal solution for `(DNNP)` and `X* = x* (x*)ᵀ`, then `(x*, X*)` is an
optimal solution for `(CP)`. -/
theorem isCPOptimal_of_isDNNPOptimal_of_eq_vecMulVec {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ}
    {xStar : Fin n → ℝ} {XStar : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsDNNPOptimal Q c A b lam xStar XStar)
    (hrank : XStar = Matrix.vecMulVec xStar xStar) :
    IsCPOptimal Q c A b lam xStar XStar :=
  ⟨isCPFeasible_of_isDNNPFeasible_of_eq_vecMulVec hopt.1 hrank,
    fun x X hcp ↦ hopt.2 x X hcp.isDNNPFeasible⟩

/-- **Theorem 4.5 (`theo: optimal solution between problems`, Part 2 — optimal value equality)**:
if `(x*, X*)` is an optimal solution for `(DNNP)` and `X* = x* (x*)ᵀ`, then
`Opt(DNNP) = Opt(CP)` (both in `EReal` and in `ℝ`). -/
theorem dnnpOptVal_eq_cpOptVal_of_eq_vecMulVec {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ}
    {xStar : Fin n → ℝ} {XStar : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsDNNPOptimal Q c A b lam xStar XStar)
    (hrank : XStar = Matrix.vecMulVec xStar xStar) :
    dnnpERealVal Q c A b lam = cpERealVal Q c A b lam ∧
      dnnpOptVal Q c A b lam = cpOptVal Q c A b lam := by
  have hcp_opt := isCPOptimal_of_isDNNPOptimal_of_eq_vecMulVec hopt hrank
  have hdnnp_bdd : BddBelow {v : ℝ | ∃ x X, IsDNNPFeasible A b x X ∧ v = cpObj Q c lam x X} := by
    refine ⟨cpObj Q c lam xStar XStar, ?_⟩
    rintro v ⟨x, X, hd, rfl⟩
    exact hopt.2 x X hd
  have hcp_bdd : BddBelow {v : ℝ | ∃ x X, IsCPFeasible A b x X ∧ v = cpObj Q c lam x X} := by
    refine ⟨cpObj Q c lam xStar XStar, ?_⟩
    rintro v ⟨x, X, hc, rfl⟩
    exact hcp_opt.2 x X hc
  have hdnnp_real : dnnpOptVal Q c A b lam = cpObj Q c lam xStar XStar :=
    le_antisymm (csInf_le hdnnp_bdd ⟨xStar, XStar, hopt.1, rfl⟩)
      (le_csInf ⟨cpObj Q c lam xStar XStar, xStar, XStar, hopt.1, rfl⟩ fun v hv ↦ by
        rcases hv with ⟨x, X, hd, rfl⟩; exact hopt.2 x X hd)
  have hcp_real : cpOptVal Q c A b lam = cpObj Q c lam xStar XStar :=
    le_antisymm (csInf_le hcp_bdd ⟨xStar, XStar, hcp_opt.1, rfl⟩)
      (le_csInf ⟨cpObj Q c lam xStar XStar, xStar, XStar, hcp_opt.1, rfl⟩ fun v hv ↦ by
        rcases hv with ⟨x, X, hc, rfl⟩; exact hcp_opt.2 x X hc)
  have hdnnp_ereal : dnnpERealVal Q c A b lam = (cpObj Q c lam xStar XStar : EReal) :=
    le_antisymm (sInf_le ⟨xStar, XStar, hopt.1, rfl⟩)
      (le_sInf fun v hv ↦ by
        rcases hv with ⟨x, X, hd, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hopt.2 x X hd))
  have hcp_ereal : cpERealVal Q c A b lam = (cpObj Q c lam xStar XStar : EReal) :=
    le_antisymm (sInf_le ⟨xStar, XStar, hcp_opt.1, rfl⟩)
      (le_sInf fun v hv ↦ by
        rcases hv with ⟨x, X, hc, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hcp_opt.2 x X hc))
  exact ⟨hdnnp_ereal.trans hcp_ereal.symm, hdnnp_real.trans hcp_real.symm⟩

/-- **Remark 2 (`rem: optimal solution between problems`, `(SOQP)` optimality)**:
if `(x*, X*)` is an optimal solution for `(DNNP)` and `X* = x* (x*)ᵀ`, then `x*` is an optimal
solution for `(SOQP)`. -/
theorem isSOQPOptimal_of_isDNNPOptimal_of_eq_vecMulVec {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ}
    {xStar : Fin n → ℝ} {XStar : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsDNNPOptimal Q c A b lam xStar XStar)
    (hrank : XStar = Matrix.vecMulVec xStar xStar) :
    IsSOQPOptimal Q c A b lam xStar := by
  have hx_feas : xStar ∈ moqpFeasibleSet A b := by
    refine ⟨hopt.1.1, fun j ↦ ?_⟩
    have hnn := hopt.1.2.2.nonneg (Sum.inr j) (Sum.inl ())
    simpa using hnn
  refine ⟨hx_feas, fun x hx ↦ ?_⟩
  have hle := hopt.2 x (Matrix.vecMulVec x x) (rankOne_mem_cpFeasibleSet hx).isDNNPFeasible
  rw [hrank, cpObj_vecMulVec_self, cpObj_vecMulVec_self] at hle
  exact hle

/-- **Remark 2 (`rem: optimal solution between problems`, Pareto optimality)**:
if `(x*, X*)` is an optimal solution for `(DNNP)` with strictly positive weights `λ > 0` and
`X* = x* (x*)ᵀ`, then `x*` is a Pareto optimal solution of `(MOQP)`. -/
theorem isParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ}
    {xStar : Fin n → ℝ} {XStar : Matrix (Fin n) (Fin n) ℝ}
    (hlam : IsPosWeight lam) (hopt : IsDNNPOptimal Q c A b lam xStar XStar)
    (hrank : XStar = Matrix.vecMulVec xStar xStar) :
    IsParetoOptimal Q c A b xStar :=
  isParetoOptimal_of_isSOQPOptimal_of_pos hlam
    (isSOQPOptimal_of_isDNNPOptimal_of_eq_vecMulVec hopt hrank)

/-- **Remark 2 (`rem: optimal solution between problems`, weak Pareto optimality)**:
if `(x*, X*)` is an optimal solution for `(DNNP)` with nonnegative nonzero weights `λ ≥ 0, λ ≠ 0`
and `X* = x* (x*)ᵀ`, then `x*` is a weakly Pareto optimal solution of `(MOQP)`. -/
theorem isWeaklyParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec {m n p : ℕ}
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} {c : Fin p → Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ}
    {xStar : Fin n → ℝ} {XStar : Matrix (Fin n) (Fin n) ℝ}
    (hlam : IsNonnegNonzeroWeight lam) (hopt : IsDNNPOptimal Q c A b lam xStar XStar)
    (hrank : XStar = Matrix.vecMulVec xStar xStar) :
    IsWeaklyParetoOptimal Q c A b xStar :=
  isWeaklyParetoOptimal_of_isSOQPOptimal_of_nonneg_ne_zero hlam
    (isSOQPOptimal_of_isDNNPOptimal_of_eq_vecMulVec hopt hrank)

end DoublyNonnegativeRelaxation

end Papers.arxiv_1211_4670

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Zhou, Kenneth Lange, "Path Following in
   the Exact Penalty Method of Convex Programming", arXiv:1201.3593 (v1),
   https://arxiv.org/abs/1201.3593. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1201_3593.ExactPenalty
public import Papers.arxiv_1201_3593.ExamplesPart1
public import Papers.arxiv_1201_3593.PathODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Path Following Examples Part 1B: Nonnegative Least Squares and Nonnegative Matrix Factorization

Formalization under standard Lean axioms of Section 4, Example 4.2 (lines 434–462) of Hua Zhou
and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`).

## Main declarations

- **NNMF and NNLS objectives**: `nnmfObj`, `nnmfObj_eq_frobenius_sq`, `nnmfObj_eq_sum_cols`,
  `nnmfObj_eq_sum_rows`, `nnlsSubproblemObj`, `nnlsSubproblemObj_eq_qpObj`,
  `isMinOn_nnlsSubproblemObj_iff_isQPPrimalOpt`, `not_convexOn_nnmfObj`,
  `isMinOn_nnmfObj_univ_matrix`.
- **Exact penalty path following for NNLS**: `nnlsConvProgram`, `isConvexProgram_nnlsConvProgram`,
  `nnlsConvProgram_piecewise_linear_segment`.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4, Example 4.2
(lines 434–462; compiled text only).

-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_1201_3593

/-! ### Nonnegative Least Squares (NNLS) and Nonnegative Matrix Factorization (NNMF) -/

section NNLSandNNMF

/-- NNMF Frobenius-squared objective `‖X - V * W‖_F² = ∑ i, ∑ j, (X i j - (V * W) i j)²`. -/
def nnmfObj {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (X : Matrix m n ℝ) (V : Matrix m r ℝ) (W : Matrix r n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (X i j - (V * W) i j) ^ 2

theorem nnmfObj_def {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (X : Matrix m n ℝ) (V : Matrix m r ℝ) (W : Matrix r n ℝ) :
    nnmfObj X V W = ∑ i : m, ∑ j : n, (X i j - (V * W) i j) ^ 2 := rfl

theorem nnmfObj_eq_frobenius_sq {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (X : Matrix m n ℝ) (V : Matrix m r ℝ) (W : Matrix r n ℝ) :
    nnmfObj X V W = ‖X - V * W‖ ^ 2 := by
  rw [nnmfObj_def, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem nnmfObj_eq_sum_cols {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (X : Matrix m n ℝ) (V : Matrix m r ℝ) (W : Matrix r n ℝ) :
    nnmfObj X V W = ∑ j : n, ∑ i : m, (X i j - (V *ᵥ fun k ↦ W k j) i) ^ 2 := by
  rw [nnmfObj_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem nnmfObj_eq_sum_cols_norm_sq {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (X : Matrix m n ℝ) (V : Matrix m r ℝ) (W : Matrix r n ℝ) :
    nnmfObj X V W = ∑ j : n, ‖WithLp.toLp 2 (fun i ↦ X i j) -
      WithLp.toLp 2 (V *ᵥ fun k ↦ W k j)‖ ^ 2 := by
  rw [nnmfObj_eq_sum_cols]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]

theorem nnmfObj_eq_sum_rows {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (X : Matrix m n ℝ) (V : Matrix m r ℝ) (W : Matrix r n ℝ) :
    nnmfObj X V W = ∑ i : m, ∑ j : n, ((Xᵀ) j i - (Wᵀ *ᵥ fun k ↦ V i k) j) ^ 2 := by
  rw [nnmfObj_def]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Single-column NNLS subproblem objective `‖x - V *ᵥ w‖₂²`. -/
def nnlsSubproblemObj {m r : Type*} [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) (w : r → ℝ) : ℝ :=
  ∑ i : m, (x i - (V *ᵥ w) i) ^ 2

theorem nnlsSubproblemObj_def {m r : Type*} [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) (w : r → ℝ) :
    nnlsSubproblemObj V x w = ∑ i : m, (x i - (V *ᵥ w) i) ^ 2 := rfl

theorem nnlsSubproblemObj_eq_qpObj {m r : Type*} [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) (w : r → ℝ) :
    nnlsSubproblemObj V x w =
      x ⬝ᵥ x + 2 * Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ x)) w := by
  have h1 : x ⬝ᵥ (V *ᵥ w) = (Vᵀ *ᵥ x) ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (V *ᵥ w) ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ ((Vᵀ * V) *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [nnlsSubproblemObj_def, Optimization.qpObj_def]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs0 : (∑ i : m, x i ^ 2) = x ⬝ᵥ x := by simp [dotProduct, sq]
  have hs1 : (∑ i : m, 2 * x i * (V *ᵥ w) i) = 2 * (x ⬝ᵥ (V *ᵥ w)) := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  have hs2 : (∑ i : m, (V *ᵥ w) i ^ 2) = (V *ᵥ w) ⬝ᵥ (V *ᵥ w) := by simp [dotProduct, sq]
  rw [hs0, hs1, hs2, h1, h2, neg_dotProduct]; ring

/-- Reduction of NNLS `min_{w ≥ 0} ‖x - V w‖₂²` to `Optimization.IsQPPrimalOpt`. -/
theorem isMinOn_nnlsSubproblemObj_iff_isQPPrimalOpt {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] (V : Matrix m r ℝ) (wStar : r → ℝ) (hx : m → ℝ) :
    (∀ k, 0 ≤ wStar k) ∧
        IsMinOn (nnlsSubproblemObj V hx) {w : r → ℝ | ∀ k, 0 ≤ w k} wStar ↔
      Optimization.IsQPPrimalOpt (Vᵀ * V) (-(Vᵀ *ᵥ hx)) (-1 : Matrix r r ℝ) 0 wStar := by
  have hfeas : ∀ w : r → ℝ, w ∈ {w : r → ℝ | ∀ k, 0 ≤ w k} ↔
      Optimization.IsQPFeasible (-1 : Matrix r r ℝ) 0 w := fun w ↦ by
    simp [Optimization.isQPFeasible_iff, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [Optimization.isQPPrimalOpt_iff]
  refine ⟨fun ⟨hw, h⟩ ↦ ⟨(hfeas wStar).1 hw, fun q hq ↦ ?_⟩,
    fun ⟨hw, h⟩ ↦ ⟨(hfeas wStar).2 hw, fun q hq ↦ ?_⟩⟩
  · have hle : nnlsSubproblemObj V hx wStar ≤ nnlsSubproblemObj V hx q := h ((hfeas q).2 hq)
    rw [nnlsSubproblemObj_eq_qpObj, nnlsSubproblemObj_eq_qpObj] at hle; linarith
  · have hle : Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ hx)) wStar ≤
        Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ hx)) q := h q ((hfeas q).1 hq)
    change nnlsSubproblemObj V hx wStar ≤ nnlsSubproblemObj V hx q
    rw [nnlsSubproblemObj_eq_qpObj, nnlsSubproblemObj_eq_qpObj]; linarith

/-- Non-joint convexity of the NNMF objective `f(V, W) = ‖X - V W‖_F²`. -/
theorem not_convexOn_nnmfObj :
    ¬ ConvexOn ℝ {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ |
        (∀ i k, 0 ≤ p.1 i k) ∧ (∀ k j, 0 ≤ p.2 k j)}
      (fun p ↦ nnmfObj !![1] p.1 p.2) := by
  intro hconv
  let p₁ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (!![2], !![1 / 2])
  let p₂ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (!![1 / 2], !![2])
  have hp : ∀ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      (0 ≤ p.1 0 0) → (0 ≤ p.2 0 0) →
      p ∈ {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ |
        (∀ i k, 0 ≤ p.1 i k) ∧ (∀ k j, 0 ≤ p.2 k j)} := fun p h1 h2 ↦
    ⟨fun i k ↦ by fin_cases i; fin_cases k; exact h1,
      fun k j ↦ by fin_cases k; fin_cases j; exact h2⟩
  have hineq := hconv.2 (hp p₁ (by norm_num [p₁]) (by norm_num [p₁]))
    (hp p₂ (by norm_num [p₂]) (by norm_num [p₂])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 : nnmfObj !![1] p₁.1 p₁.2 = 0 := by simp [nnmfObj, p₁]
  have h2 : nnmfObj !![1] p₂.1 p₂.2 = 0 := by simp [nnmfObj, p₂]
  have hm : nnmfObj !![1] ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 81 / 256 := by
    simp only [nnmfObj, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_fin_one, p₁, p₂]; norm_num
  simp only [smul_eq_mul] at hineq; rw [h1, h2, hm] at hineq; norm_num at hineq

/-- **Unconstrained global minimizer for NNMF/ALS**: when `Vᵀ * V` is positive definite,
`W(0) = (Vᵀ * V)⁻¹ * Vᵀ * X` is the unique global minimizer of `W ↦ nnmfObj X V W`. -/
theorem isMinOn_nnmfObj_univ_matrix {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    [DecidableEq r] (X : Matrix m n ℝ) {V : Matrix m r ℝ} (hV : (Vᵀ * V).PosDef) :
    let W₀ : Matrix r n ℝ := (Vᵀ * V)⁻¹ * Vᵀ * X
    IsMinOn (fun W ↦ nnmfObj X V W) Set.univ W₀ ∧
      ∀ W : Matrix r n ℝ, IsMinOn (fun W ↦ nnmfObj X V W) Set.univ W → W = W₀ := by
  intro W₀
  have hcol : ∀ j : n, (fun k ↦ W₀ k j) =
      Optimization.qpUnconstrainedMin (Vᵀ * V) (-(Vᵀ *ᵥ fun i ↦ X i j)) := fun j ↦ by
    ext k
    simp only [W₀, Matrix.mul_assoc, Optimization.qpUnconstrainedMin_apply, Matrix.mulVec_neg,
      Pi.neg_apply, neg_neg]
    calc ((Vᵀ * V)⁻¹ * (Vᵀ * X)) k j = ∑ s, (Vᵀ * V)⁻¹ k s * (Vᵀ * X) s j := Matrix.mul_apply
      _ = ∑ s, (Vᵀ * V)⁻¹ k s * ∑ i, Vᵀ s i * X i j := by simp_rw [Matrix.mul_apply]
      _ = ((Vᵀ * V)⁻¹ *ᵥ Vᵀ *ᵥ fun i ↦ X i j) k := by simp [Matrix.mulVec, dotProduct]
  have hmin : IsMinOn (fun W ↦ nnmfObj X V W) Set.univ W₀ := fun W _ ↦ by
    change nnmfObj X V W₀ ≤ nnmfObj X V W
    rw [nnmfObj_eq_sum_cols, nnmfObj_eq_sum_cols]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change nnlsSubproblemObj V (fun i ↦ X i j) (fun k ↦ W₀ k j) ≤
      nnlsSubproblemObj V (fun i ↦ X i j) (fun k ↦ W k j)
    rw [nnlsSubproblemObj_eq_qpObj, nnlsSubproblemObj_eq_qpObj, hcol j]
    have hq := Optimization.isMin_qpUnconstrainedMin hV (-(Vᵀ *ᵥ fun i ↦ X i j))
      (Set.mem_univ (fun k ↦ W k j))
    change Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ fun i ↦ X i j))
        (Optimization.qpUnconstrainedMin (Vᵀ * V) (-(Vᵀ *ᵥ fun i ↦ X i j))) ≤
      Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ fun i ↦ X i j)) (fun k ↦ W k j) at hq
    linarith
  refine ⟨hmin, fun W hW ↦ ?_⟩
  classical
  ext k j
  let W' : Matrix r n ℝ := fun r' j' ↦ if j' = j then W₀ r' j' else W r' j'
  have hle : nnmfObj X V W ≤ nnmfObj X V W' := hW (Set.mem_univ W')
  rw [nnmfObj_eq_sum_cols, nnmfObj_eq_sum_cols] at hle
  have hsingle : (∑ i : m, (X i j - (V *ᵥ fun r' ↦ W r' j) i) ^ 2) ≤
      ∑ i : m, (X i j - (V *ᵥ fun r' ↦ W₀ r' j) i) ^ 2 := by
    have hsplit : ∀ M : Matrix r n ℝ,
        (∑ j' : n, ∑ i : m, (X i j' - (V *ᵥ fun r' ↦ M r' j') i) ^ 2) =
          (∑ i : m, (X i j - (V *ᵥ fun r' ↦ M r' j) i) ^ 2) +
            ∑ j' ∈ Finset.univ.erase j, ∑ i : m, (X i j' - (V *ᵥ fun r' ↦ M r' j') i) ^ 2 :=
      fun M ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit W, hsplit W'] at hle
    have heq_rest : (∑ j' ∈ Finset.univ.erase j,
          ∑ i : m, (X i j' - (V *ᵥ fun r' ↦ W' r' j') i) ^ 2) =
        ∑ j' ∈ Finset.univ.erase j, ∑ i : m, (X i j' - (V *ᵥ fun r' ↦ W r' j') i) ^ 2 :=
      Finset.sum_congr rfl fun j' hj' ↦ by simp [W', (Finset.mem_erase.mp hj').1]
    rw [heq_rest, show (fun r' ↦ W' r' j) = fun r' ↦ W₀ r' j from funext fun r' ↦ by
      simp [W']] at hle; linarith
  have hqp : Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ fun i ↦ X i j)) (fun r' ↦ W r' j) ≤
      Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ fun i ↦ X i j)) (fun r' ↦ W₀ r' j) := by
    have hsub : nnlsSubproblemObj V (fun i ↦ X i j) (fun r' ↦ W r' j) ≤
        nnlsSubproblemObj V (fun i ↦ X i j) (fun r' ↦ W₀ r' j) := hsingle
    rw [nnlsSubproblemObj_eq_qpObj, nnlsSubproblemObj_eq_qpObj] at hsub; linarith
  have heq := Optimization.eq_qpUnconstrainedMin_of_isMin hV (fun u _ ↦
    hqp.trans (by rw [hcol j]; exact Optimization.isMin_qpUnconstrainedMin hV _ (Set.mem_univ u)))
  rw [← hcol j] at heq; exact congr_fun heq k

private lemma transpose_mul_self_posSemidef {m r : Type*} [Fintype m] [Finite r]
    (V : Matrix m r ℝ) : (Vᵀ * V).PosSemidef := by
  have := Fintype.ofFinite r; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.mul_apply, mul_comm], fun w ↦ ?_⟩
  have heq : star w ⬝ᵥ ((Vᵀ * V) *ᵥ w) = (V *ᵥ w) ⬝ᵥ (V *ᵥ w) := by
    simp only [star_trivial]
    calc w ⬝ᵥ ((Vᵀ * V) *ᵥ w) = w ⬝ᵥ (Vᵀ *ᵥ (V *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
      _ = (w ᵥ* Vᵀ) ⬝ᵥ (V *ᵥ w) := Matrix.dotProduct_mulVec w Vᵀ (V *ᵥ w)
      _ = (V *ᵥ w) ⬝ᵥ (V *ᵥ w) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [heq]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Exact penalty convex program for single-column NNLS `min_{w ≥ 0} (1 / 2) ‖x - V w‖₂²`. -/
def nnlsConvProgram {m r : Type*} [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) : ConvProgram (EuclideanSpace ℝ r) Empty r where
  obj w := (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ ((Vᵀ * V) *ᵥ w.ofLp)) + (-(Vᵀ *ᵥ x)) ⬝ᵥ w.ofLp +
    (1 / 2 : ℝ) * (x ⬝ᵥ x)
  eqCon := isEmptyElim
  ineqCon k w := -w.ofLp k

theorem nnlsConvProgram_def {m r : Type*} [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) :
    nnlsConvProgram V x =
      ⟨fun w ↦ (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ ((Vᵀ * V) *ᵥ w.ofLp)) + (-(Vᵀ *ᵥ x)) ⬝ᵥ w.ofLp +
          (1 / 2 : ℝ) * (x ⬝ᵥ x), isEmptyElim, fun k w ↦ -w.ofLp k⟩ := rfl

/-- `nnlsConvProgram V x` equals `(1 / 2) ‖x - V w‖₂²` and is a convex program (strictly convex
when `(Vᵀ * V).PosDef`). -/
theorem isConvexProgram_nnlsConvProgram {m r : Type*} [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) :
    (∀ w, (nnlsConvProgram V x).obj w = (1 / 2 : ℝ) * nnlsSubproblemObj V x w.ofLp) ∧
      (nnlsConvProgram V x).IsConvexProgram ∧
      ((Vᵀ * V).PosDef → StrictConvexOn ℝ Set.univ (nnlsConvProgram V x).obj) := by
  have heq : ∀ w : EuclideanSpace ℝ r,
      (nnlsConvProgram V x).obj w = (1 / 2 : ℝ) * nnlsSubproblemObj V x w.ofLp := fun w ↦ by
    rw [nnlsSubproblemObj_eq_qpObj]; simp [nnlsConvProgram, Optimization.qpObj_def]; ring
  have hobj_eq : (nnlsConvProgram V x).obj =
      fun w ↦ Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ x)) w.ofLp + (1 / 2 : ℝ) * (x ⬝ᵥ x) := by
    ext w; simp [nnlsConvProgram, Optimization.qpObj_def]; ring
  have hconv : ConvexOn ℝ Set.univ (nnlsConvProgram V x).obj := by
    rw [hobj_eq]
    have hq := Optimization.convexOn_qpObj_of_posSemidef (transpose_mul_self_posSemidef V)
      (-(Vᵀ *ᵥ x))
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    have hc := hq.2 (mem_univ w₁.ofLp) (mem_univ w₂.ofLp) ha hb hab
    have hC : a * ((1 / 2 : ℝ) * (x ⬝ᵥ x)) + b * ((1 / 2 : ℝ) * (x ⬝ᵥ x)) =
        (1 / 2 : ℝ) * (x ⬝ᵥ x) := by rw [← add_mul, hab, one_mul]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] at hc ⊢; linarith [hC]
  have hineq : ∀ k : r, ConvexOn ℝ Set.univ ((nnlsConvProgram V x).ineqCon k) := fun k ↦
    ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ _ ↦ by
      change -((a • w₁ + b • w₂).ofLp k) ≤ a * (-w₁.ofLp k) + b * (-w₂.ofLp k)
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith⟩
  refine ⟨heq, ⟨hconv, isEmptyElim, hineq⟩, fun hV ↦ ?_⟩
  rw [hobj_eq]
  have hsc := Optimization.strictConvexOn_qpObj_of_posDef hV (-(Vᵀ *ᵥ x))
  refine ⟨convex_univ, fun w₁ _ w₂ _ hne a b ha hb hab ↦ ?_⟩
  have hc := hsc.2 (mem_univ w₁.ofLp) (mem_univ w₂.ofLp)
    (fun h ↦ hne (WithLp.ofLp_injective _ h)) ha hb hab
  have hC : a * ((1 / 2 : ℝ) * (x ⬝ᵥ x)) + b * ((1 / 2 : ℝ) * (x ⬝ᵥ x)) =
      (1 / 2 : ℝ) * (x ⬝ᵥ x) := by rw [← add_mul, hab, one_mul]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] at hc ⊢; linarith [hC]

private lemma nnlsConvProgram_piecewise_linear_of_differentiable {m r : Type*}
    [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) (hV : (Vᵀ * V).PosDef)
    {ρ₁ ρ₂ ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo ρ₁ ρ₂) (Z P : Finset r)
    {w : ℝ → EuclideanSpace ℝ r} {om : ℝ → r → ℝ}
    {dw : ℝ → EuclideanSpace ℝ r} {dom : ℝ → r → ℝ}
    (hw_diff : ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, HasDerivAt w (dw ρ) ρ)
    (hom_diff : ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, ∀ j, HasDerivAt (fun r' ↦ om r' j) (dom ρ j) ρ)
    (hZ : ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ) = Z)
    (hP : ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, posIneqSet (nnlsConvProgram V x).ineqCon (w ρ) = P)
    (hstat : ∀ ρ ∈ Set.Ioo ρ₁ ρ₂,
      gradient (nnlsConvProgram V x).obj (w ρ) +
        ρ • inactiveGradSumOn ∅ ∅ P (nnlsConvProgram V x).eqCon
          (nnlsConvProgram V x).ineqCon (w ρ) +
        ∑ j ∈ Z, om ρ j • gradient ((nnlsConvProgram V x).ineqCon j) (w ρ) = 0)
    (hact : ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, ∀ j ∈ Z, (nnlsConvProgram V x).ineqCon j (w ρ) = 0) :
    ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, w ρ = w ρ₀ + (ρ - ρ₀) • dw ρ₀ := by
  classical
  have hsymm : (Vᵀ * V).IsSymm := (transpose_mul_self_posSemidef V).isHermitian.eq
  have hineq_eq : ∀ j, (nnlsConvProgram V x).ineqCon j = fun z : EuclideanSpace ℝ r ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((0 : Matrix r r ℝ) *ᵥ z.ofLp)) +
        (-(EuclideanSpace.single j (1 : ℝ)).ofLp) ⬝ᵥ z.ofLp + 0 := fun j ↦ funext fun z ↦ by
    simp [nnlsConvProgram, dotProduct, EuclideanSpace.single, Pi.single_apply]
  have hineq_grad : ∀ j z, gradient ((nnlsConvProgram V x).ineqCon j) z =
      -EuclideanSpace.single j (1 : ℝ) := fun j z ↦ by
    have h := hineq_eq j ▸ quadForm_hasGradientAt (M := (0 : Matrix r r ℝ)) Matrix.isSymm_zero
      (-(EuclideanSpace.single j (1 : ℝ)).ofLp) 0 z
    rw [h.gradient]; ext k; simp [EuclideanSpace.single, Pi.single_apply]
  have hineq_hess : ∀ j z, Optimization.hessianMatrix ((nnlsConvProgram V x).ineqCon j) z = 0 :=
    fun j z ↦ hineq_eq j ▸ quadForm_hessianMatrix Matrix.isSymm_zero _ 0 z
  have hobj_hess : ∀ z, Optimization.hessianMatrix (nnlsConvProgram V x).obj z = Vᵀ * V :=
    fun z ↦ quadForm_hessianMatrix hsymm (-(Vᵀ *ᵥ x)) ((1 / 2 : ℝ) * (x ⬝ᵥ x)) z
  have hunit : ∀ r' ∈ Set.Ioo ρ₁ ρ₂,
      IsUnit (saddleJacobianMatrix (nnlsConvProgram V x) r' (om r') (w r')) := fun r' _ ↦ by
    rw [saddleJacobianMatrix_def]
    refine Matrix.isUnit_stabilizedSaddleMatrix_of_posDef ?_ Matrix.PosSemidef.zero fun q hBq _ ↦ ?_
    · simp only [saddleHessianBlock_def, hobj_hess, hineq_hess, Finset.sum_const_zero, smul_zero,
        add_zero]; exact hV
    · ext (i | j); · exact i.1.elim
      have h0 := congr_fun hBq j.1
      have hcol : ((activeJacMatrix (nnlsConvProgram V x).eqCon (nnlsConvProgram V x).ineqCon
          (w r'))ᵀ *ᵥ q) j.1 = -q (Sum.inr j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, activeJacMatrix_def,
          activeJacMatrixOn_def, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          hineq_grad, WithLp.ofLp_neg, Pi.neg_apply, EuclideanSpace.single, PiLp.ofLp_single,
          Pi.single_apply]
        rw [Finset.univ.sum_eq_single j (fun b _ hb ↦ by
          simp [show (j.1 : r) ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)]) (by simp)]; simp
      rw [hcol, Pi.zero_apply, neg_eq_zero] at h0; exact h0
  have hRHS_const : ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, dw ρ = dw ρ₀ := fun ρ hρ ↦ by
    have hode : ∀ r' ∈ Set.Ioo ρ₁ ρ₂,
        Sum.elim (dw r').ofLp (Sum.elim (fun i : ↥(zeroEqSet (nnlsConvProgram V x).eqCon (w r')) ↦
          (Empty.elim i.1 : ℝ)) (fun j : ↥(zeroIneqSet (nnlsConvProgram V x).ineqCon (w r')) ↦
          dom r' j.1)) = saddlePathRHS (nnlsConvProgram V x) r' (om r') (w r') := fun r' hr' ↦ by
      have hnhds : Set.Ioo ρ₁ ρ₂ ∈ 𝓝 r' := isOpen_Ioo.mem_nhds hr'
      refine hasDerivAt_eq_saddlePathRHS_of_stationarity (nnlsConvProgram V x)
        (lam := fun _ ↦ isEmptyElim) (dlam := Empty.elim)
        (hw_diff r' hr') (fun i _ ↦ i.elim) (fun j _ ↦ hom_diff r' hr' j)
        ((quadForm_contDiff (Vᵀ * V) _ _).contDiffAt.of_le le_top)
        (fun i ↦ i.elim) (fun i ↦ i.elim)
        (fun j ↦ (hineq_eq j ▸ quadForm_contDiff (0 : Matrix r r ℝ)
          (-(EuclideanSpace.single j (1 : ℝ)).ofLp) 0).contDiffAt.of_le le_top)
        (hunit r' hr') ?_ (Eventually.of_forall fun _ i _ ↦ i.elim) ?_
      · filter_upwards [hnhds] with s hs
        rw [Finset.eq_empty_of_forall_notMem
          (s := zeroEqSet (nnlsConvProgram V x).eqCon (w r')) fun i _ ↦ i.elim,
          Finset.sum_empty, add_zero, hZ r' hr', hP r' hr']
        simpa [negEqSet_empty, posEqSet_empty] using hstat s hs
      · filter_upwards [hnhds] with s hs; rw [hZ r' hr']; exact hact s hs
    have hZ_eq : zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ) =
        zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀) := by rw [hZ ρ hρ, hZ ρ₀ hρ₀]
    have hP_eq : posIneqSet (nnlsConvProgram V x).ineqCon (w ρ) =
        posIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀) := by rw [hP ρ hρ, hP ρ₀ hρ₀]
    have hM0_inv : (saddleJacobianMatrix (nnlsConvProgram V x) ρ₀ (om ρ₀) (w ρ₀)) *ᵥ
        Sum.elim (dw ρ₀).ofLp (Sum.elim (fun i ↦ Empty.elim i.1)
          (fun j : ↥(zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀)) ↦ dom ρ₀ j.1)) =
        -Sum.elim (inactiveGradSum (nnlsConvProgram V x).eqCon
          (nnlsConvProgram V x).ineqCon (w ρ₀)).ofLp 0 := by
      have h0 := hode ρ₀ hρ₀; rw [saddlePathRHS_def] at h0
      rw [h0, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit ρ₀ hρ₀)),
        Matrix.one_mulVec]
    have hM_eq : (saddleJacobianMatrix (nnlsConvProgram V x) ρ (om ρ) (w ρ)) *ᵥ
        (Sum.elim (dw ρ₀).ofLp (Sum.elim (fun i ↦ Empty.elim i.1)
          (fun j : ↥(zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ)) ↦ dom ρ₀ j.1))) =
        -Sum.elim (inactiveGradSum (nnlsConvProgram V x).eqCon
          (nnlsConvProgram V x).ineqCon (w ρ)).ofLp 0 := by
      have hinact :
          inactiveGradSum (nnlsConvProgram V x).eqCon (nnlsConvProgram V x).ineqCon (w ρ) =
          inactiveGradSum (nnlsConvProgram V x).eqCon (nnlsConvProgram V x).ineqCon (w ρ₀) := by
        simp [inactiveGradSum_def, inactiveGradSumOn_def, negEqSet_empty, posEqSet_empty, hP_eq,
          hineq_grad]
      rw [hinact]; ext (k | (i | j))
      · have hk0 := congr_fun hM0_inv (Sum.inl k)
        simp only [saddleJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim,
          Sum.elim_inl, saddleHessianBlock_def, hobj_hess, hineq_hess, Finset.sum_const_zero,
          smul_zero, add_zero] at hk0 ⊢
        have hBT : ((activeJacMatrix (nnlsConvProgram V x).eqCon (nnlsConvProgram V x).ineqCon
            (w ρ))ᵀ *ᵥ Sum.elim (fun i ↦ Empty.elim i.1)
            (fun j : ↥(zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ)) ↦ dom ρ₀ j.1)) k =
            ((activeJacMatrix (nnlsConvProgram V x).eqCon (nnlsConvProgram V x).ineqCon
              (w ρ₀))ᵀ *ᵥ Sum.elim (fun i ↦ Empty.elim i.1)
              (fun j : ↥(zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀)) ↦ dom ρ₀ j.1)) k := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, activeJacMatrix_def,
            activeJacMatrixOn_def, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
            Sum.elim_inr, hineq_grad]; congr 1
          refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hZ_eq ▸ j.2⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun b _ ↦ ⟨⟨b.1, hZ_eq.symm ▸ b.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        simpa [hBT] using hk0
      · exact i.1.elim
      · have hj0 := congr_fun hM0_inv (Sum.inr (Sum.inr ⟨j.1, hZ_eq ▸ j.2⟩))
        have hrow : ∀ w' (hj : j.1 ∈ zeroIneqSet (nnlsConvProgram V x).ineqCon w'),
            (saddleJacobianMatrix (nnlsConvProgram V x) ρ (om ρ) w' *ᵥ
              Sum.elim (dw ρ₀).ofLp (Sum.elim (fun i ↦ Empty.elim i.1)
                (fun j' : ↥(zeroIneqSet (nnlsConvProgram V x).ineqCon w') ↦ dom ρ₀ j'.1)))
              (Sum.inr (Sum.inr ⟨j.1, hj⟩)) = -((dw ρ₀).ofLp j.1) := fun w' hj ↦ by
          simp [saddleJacobianMatrix_def, activeJacMatrix_def, activeJacMatrixOn_def,
            Matrix.mulVec, dotProduct, hineq_grad, EuclideanSpace.single, Pi.single_apply]
        have hrow0 : (saddleJacobianMatrix (nnlsConvProgram V x) ρ₀ (om ρ₀) (w ρ₀) *ᵥ
            Sum.elim (dw ρ₀).ofLp (Sum.elim (fun i ↦ Empty.elim i.1)
              (fun j' : ↥(zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀)) ↦ dom ρ₀ j'.1)))
            (Sum.inr (Sum.inr ⟨j.1, hZ_eq ▸ j.2⟩)) = -((dw ρ₀).ofLp j.1) := by
          simp [saddleJacobianMatrix_def, activeJacMatrix_def, activeJacMatrixOn_def,
            Matrix.mulVec, dotProduct, hineq_grad, EuclideanSpace.single, Pi.single_apply]
        rw [hrow (w ρ) j.2, ← hrow0]; exact hj0
    have hρ_sol := hode ρ hρ; rw [saddlePathRHS_def] at hρ_sol
    have huniq := congrArg
      ((saddleJacobianMatrix (nnlsConvProgram V x) ρ (om ρ) (w ρ))⁻¹ *ᵥ ·) hM_eq
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit ρ hρ)),
      Matrix.one_mulVec, Matrix.mulVec_neg, ← hρ_sol] at huniq
    exact WithLp.ofLp_injective _ (funext fun k ↦ (congr_fun huniq (Sum.inl k)).symm)
  intro ρ hρ
  let g : ℝ → EuclideanSpace ℝ r := fun s ↦ w s - (s - ρ₀) • dw ρ₀
  have hg_diff : ∀ s ∈ Set.Ioo ρ₁ ρ₂, HasDerivAt g 0 s := fun s hs ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - ρ₀) • dw ρ₀) ((1 : ℝ) • dw ρ₀) s :=
      ((hasDerivAt_id s).sub_const ρ₀).smul_const (dw ρ₀)
    exact ((hw_diff s hs).sub hlin).congr_deriv (by simp [hRHS_const s hs])
  have hdiff : g ρ = g ρ₀ := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hg_diff s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hg_diff s hs).hasFDerivAt.fderiv]; simp) hρ hρ₀
  simp only [g, sub_self, zero_smul, sub_zero] at hdiff; rw [← hdiff]; module

/-- **Piecewise linearity of the NNLS exact penalty path**: when `(Vᵀ * V).PosDef`, for any
solution path `w : ℝ → EuclideanSpace ℝ r` minimizing `(nnlsConvProgram V x).exactPenalty ρ` for
all `ρ > 0` and any `ρ₀ > 0` with stationary multipliers `t₀ : r → ℝ` whose active multipliers lie
in `(0, 1)`, there exist an open neighborhood `U ⊆ (0, ∞)` of `ρ₀` and a direction
`dw₀ : EuclideanSpace ℝ r` such that `w` is `C¹` on `U`, the active and violated constraint sets
stay constant on `U`, and `w ρ = w ρ₀ + (ρ - ρ₀) • dw₀` on every open interval `Ioo ρ₁ ρ₂ ⊆ U`
containing `ρ₀`. -/
theorem nnlsConvProgram_piecewise_linear_segment {m r : Type*} [Fintype m] [Fintype r]
    (V : Matrix m r ℝ) (x : m → ℝ) (hV : (Vᵀ * V).PosDef)
    {w : ℝ → EuclideanSpace ℝ r}
    (hw_min : ∀ ρ > 0, IsMinOn ((nnlsConvProgram V x).exactPenalty ρ) Set.univ (w ρ))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {t₀ : r → ℝ}
    (hstat₀ : IsPathStationary (nnlsConvProgram V x).obj
      (nnlsConvProgram V x).eqCon (nnlsConvProgram V x).ineqCon ρ₀ (w ρ₀) isEmptyElim t₀)
    (ht₀_int : ∀ j ∈ zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀), t₀ j ∈ Set.Ioo 0 1) :
    ∃ (U : Set ℝ) (dw₀ : EuclideanSpace ℝ r),
      IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ContDiffOn ℝ 1 w U ∧
      (∀ ρ ∈ U,
        zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ) =
          zeroIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀) ∧
        posIneqSet (nnlsConvProgram V x).ineqCon (w ρ) =
          posIneqSet (nnlsConvProgram V x).ineqCon (w ρ₀)) ∧
      (∀ {ρ₁ ρ₂ : ℝ}, ρ₀ ∈ Set.Ioo ρ₁ ρ₂ → Set.Ioo ρ₁ ρ₂ ⊆ U →
        ∀ ρ ∈ Set.Ioo ρ₁ ρ₂, w ρ = w ρ₀ + (ρ - ρ₀) • dw₀) := by
  classical
  let P := nnlsConvProgram V x
  have hsymm : (Vᵀ * V).IsSymm := (transpose_mul_self_posSemidef V).isHermitian.eq
  obtain ⟨_, hP_conv, hP_strict_fn⟩ := isConvexProgram_nnlsConvProgram V x
  have hobj_strict : StrictConvexOn ℝ Set.univ P.obj := hP_strict_fn hV
  have hobj_eq : P.obj =
      fun z ↦ Optimization.qpObj (Vᵀ * V) (-(Vᵀ *ᵥ x)) z.ofLp + (1 / 2 : ℝ) * (x ⬝ᵥ x) := by
    ext z; simp [P, nnlsConvProgram, Optimization.qpObj_def]; ring
  have hobj_coerc : Tendsto P.obj (cocompact (EuclideanSpace ℝ r)) atTop := by
    obtain ⟨μ, hμ, hlb⟩ :=
      Optimization.exists_quadratic_lower_bound_qpObj_of_posDef hV (-(Vᵀ *ᵥ x))
    have hnorm_sq : Tendsto (fun z : EuclideanSpace ℝ r ↦
        -((-(Vᵀ *ᵥ x)) ⬝ᵥ (-(Vᵀ *ᵥ x))) / μ + (μ / 4) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ x))
        (cocompact (EuclideanSpace ℝ r)) atTop :=
      (tendsto_const_nhds.add_atTop (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ r))).const_mul_atTop
          (by positivity))).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun z ↦ ?_) hnorm_sq
    have hsq : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsq, hobj_eq]; dsimp only; linarith [hlb z.ofLp]
  have hineq_eq : ∀ j, P.ineqCon j = fun z : EuclideanSpace ℝ r ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((0 : Matrix r r ℝ) *ᵥ z.ofLp)) +
        (-(EuclideanSpace.single j (1 : ℝ)).ofLp) ⬝ᵥ z.ofLp + 0 := fun j ↦ funext fun z ↦ by
    simp [P, nnlsConvProgram, dotProduct, EuclideanSpace.single, Pi.single_apply]
  have hineq_grad : ∀ j z, gradient (P.ineqCon j) z = -EuclideanSpace.single j (1 : ℝ) :=
    fun j z ↦ by
      have h := hineq_eq j ▸ quadForm_hasGradientAt (M := (0 : Matrix r r ℝ)) Matrix.isSymm_zero
        (-(EuclideanSpace.single j (1 : ℝ)).ofLp) 0 z
      rw [h.gradient]; ext k; simp [EuclideanSpace.single, Pi.single_apply]
  have hineq_hess : ∀ j z, Optimization.hessianMatrix (P.ineqCon j) z = 0 :=
    fun j z ↦ hineq_eq j ▸ quadForm_hessianMatrix Matrix.isSymm_zero _ 0 z
  have hobj_hess : ∀ z, Optimization.hessianMatrix P.obj z = Vᵀ * V :=
    fun z ↦ quadForm_hessianMatrix hsymm (-(Vᵀ *ᵥ x)) ((1 / 2 : ℝ) * (x ⬝ᵥ x)) z
  have hJ₀ : IsUnit (pathJacobianMatrix (zeroEqSet P.eqCon (w ρ₀)) (zeroIneqSet P.ineqCon (w ρ₀))
      (posIneqSet P.ineqCon (w ρ₀)) P.obj P.eqCon P.ineqCon ρ₀ (w ρ₀)
      (fun j : ↥(zeroIneqSet P.ineqCon (w ρ₀)) ↦ ρ₀ * t₀ j.1)) := by
    rw [pathJacobianMatrix_def]
    refine Matrix.isUnit_stabilizedSaddleMatrix_of_posDef ?_ Matrix.PosSemidef.zero fun q hBq _ ↦ ?_
    · simp only [pathHessianMatrix_def, hobj_hess, hineq_hess, Finset.sum_const_zero, smul_zero,
        add_zero]; exact hV
    · ext (i | j); · exact i.1.elim
      have h0 := congr_fun hBq j.1
      have hcol : ((activeJacMatrixOn (zeroEqSet P.eqCon (w ρ₀)) (zeroIneqSet P.ineqCon (w ρ₀))
          P.eqCon P.ineqCon (w ρ₀))ᵀ *ᵥ q) j.1 = -q (Sum.inr j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, activeJacMatrixOn_def,
          Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hineq_grad,
          WithLp.ofLp_neg, Pi.neg_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
        rw [Finset.univ.sum_eq_single j (fun b _ hb ↦ by
          simp [show (j.1 : r) ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)]) (by simp)]; simp
      rw [hcol, Pi.zero_apply, neg_eq_zero] at h0; exact h0
  obtain ⟨U, hU_open, hρ₀_U, hU_pos, s, t, hU_prop, hΦ_c1⟩ :=
    solutionPath_hasDerivAt_ode hρ₀ hP_conv.1 (fun i ↦ i.elim) (fun i ↦ i.elim) hP_conv.2.2
      ((quadForm_contDiff (Vᵀ * V) _ _).contDiffAt.of_le le_top)
      (fun i ↦ i.elim)
      (fun j ↦ (hineq_eq j ▸ quadForm_contDiff (0 : Matrix r r ℝ)
        (-(EuclideanSpace.single j (1 : ℝ)).ofLp) 0).contDiffAt.of_le le_top)
      (fun ρ hρ ↦ by
        have hc := P.isCoercive_exactPenalty_of_isCoercive_obj hρ.le hobj_coerc
        rwa [ConvProgram.exactPenalty_def] at hc)
      (fun ρ hρ ↦ by
        have hs := P.strictConvexOn_exactPenalty_of_strictConvexOn hobj_strict hP_conv.2.1
          hP_conv.2.2 hρ.le
        rwa [ConvProgram.exactPenalty_def] at hs)
      (fun ρ hρ ↦ by
        have hm := hw_min ρ hρ
        rwa [ConvProgram.exactPenalty_def] at hm)
      hstat₀ (fun i _ ↦ i.elim) (by convert ht₀_int) hJ₀
  let projX : (EuclideanSpace ℝ r × (↥(zeroEqSet P.eqCon (w ρ₀)) → ℝ) ×
      (↥(zeroIneqSet P.ineqCon (w ρ₀)) → ℝ)) →L[ℝ] EuclideanSpace ℝ r :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ r) _
  have hw_c1 : ContDiffOn ℝ 1 w U := projX.contDiff.comp_contDiffOn hΦ_c1
  have hNI : ∀ u ∈ U, negIneqSet P.ineqCon (w u) = negIneqSet P.ineqCon (w ρ₀) :=
    fun u hu ↦ (hU_prop u hu).2.2.2.2.2.1
  have hZI : ∀ u ∈ U, zeroIneqSet P.ineqCon (w u) = zeroIneqSet P.ineqCon (w ρ₀) :=
    fun u hu ↦ (hU_prop u hu).2.2.2.2.2.2.1
  have hPI : ∀ u ∈ U, posIneqSet P.ineqCon (w u) = posIneqSet P.ineqCon (w ρ₀) :=
    fun u hu ↦ (hU_prop u hu).2.2.2.2.2.2.2.1
  refine ⟨U, deriv w ρ₀, hU_open, hρ₀_U, hU_pos, hw_c1,
    fun ρ hρ ↦ ⟨by convert hZI ρ hρ, by convert hPI ρ hρ⟩,
    fun {ρ₁ ρ₂} hρ₀_I hI_sub ρ hρ ↦ ?_⟩
  let om : ℝ → r → ℝ := fun r' j ↦ r' * t r' j
  let dom : ℝ → r → ℝ := fun r' j ↦ deriv (fun u ↦ u * t u j) r'
  have hom_diff : ∀ r' ∈ Set.Ioo ρ₁ ρ₂, ∀ j, HasDerivAt (fun u ↦ om u j) (dom r' j) r' := by
    intro r' hr' j
    have hr'U : r' ∈ U := hI_sub hr'
    by_cases hj : j ∈ zeroIneqSet P.ineqCon (w ρ₀)
    · have h1 := (hU_prop r' hr'U).2.2.2.2.2.2.2.2.2.2.2
      have h23 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt r' h1
      have h3 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt r' h23
      let projJ : (↥(zeroIneqSet P.ineqCon (w ρ₀)) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj ⟨j, hj⟩
      have h2 := projJ.hasFDerivAt.comp_hasDerivAt r' h3
      exact h2.differentiableAt.hasDerivAt
    · have hj_t : ∀ u ∈ U, t u j = 0 ∨ t u j = 1 := fun u hu ↦ by
        rcases (isPathStationary_iff _ _ _ _ _ _ _).1 (hU_prop u hu).1 with
          ⟨_, _, _, htN, _, htP, _⟩
        rcases lt_trichotomy (P.ineqCon j (w ρ₀)) 0 with hlt | heq | hgt
        · left; apply htN; rw [← mem_negIneqSet_iff, hNI u hu]
          exact mem_negIneqSet_iff.2 hlt
        · exact absurd (mem_zeroIneqSet_iff.2 heq) hj
        · right; apply htP; rw [← mem_posIneqSet_iff, hPI u hu]
          exact mem_posIneqSet_iff.2 hgt
      have hconst_ev : (fun u ↦ om u j) =ᶠ[𝓝 r'] fun u ↦ u * t r' j := by
        filter_upwards [hU_open.mem_nhds hr'U] with u hu
        dsimp only [om]
        rcases hj_t r' hr'U with h0 | h1 <;> rcases hj_t u hu with hu0 | hu1
        · simp [h0, hu0]
        · exfalso
          rcases (isPathStationary_iff _ _ _ _ _ _ _).1 (hU_prop r' hr'U).1 with
            ⟨_, _, _, htN, _, htP, _⟩
          rcases (isPathStationary_iff _ _ _ _ _ _ _).1 (hU_prop u hu).1 with
            ⟨_, _, _, htN', _, htP', _⟩
          by_cases hneg : P.ineqCon j (w ρ₀) < 0
          · have : t u j = 0 := htN' j (by
              rw [← mem_negIneqSet_iff, hNI u hu]
              exact mem_negIneqSet_iff.2 hneg)
            linarith [hu1]
          · have hpos : 0 < P.ineqCon j (w ρ₀) :=
              lt_of_le_of_ne (not_lt.1 hneg) fun heq ↦ hj (mem_zeroIneqSet_iff.2 heq.symm)
            have : t r' j = 1 := htP j (by
              rw [← mem_posIneqSet_iff, hPI r' hr'U]
              exact mem_posIneqSet_iff.2 hpos)
            linarith [h0]
        · exfalso
          rcases (isPathStationary_iff _ _ _ _ _ _ _).1 (hU_prop r' hr'U).1 with
            ⟨_, _, _, htN, _, htP, _⟩
          rcases (isPathStationary_iff _ _ _ _ _ _ _).1 (hU_prop u hu).1 with
            ⟨_, _, _, htN', _, htP', _⟩
          by_cases hneg : P.ineqCon j (w ρ₀) < 0
          · have : t r' j = 0 := htN j (by
              rw [← mem_negIneqSet_iff, hNI r' hr'U]
              exact mem_negIneqSet_iff.2 hneg)
            linarith [h1]
          · have hpos : 0 < P.ineqCon j (w ρ₀) :=
              lt_of_le_of_ne (not_lt.1 hneg) fun heq ↦ hj (mem_zeroIneqSet_iff.2 heq.symm)
            have : t u j = 1 := htP' j (by
              rw [← mem_posIneqSet_iff, hPI u hu]
              exact mem_posIneqSet_iff.2 hpos)
            linarith [hu0]
        · simp [h1, hu1]
      have hd : HasDerivAt (fun u : ℝ ↦ u * t r' j) (t r' j) r' := by
        simpa using (hasDerivAt_id r').mul_const (t r' j)
      exact (hd.congr_of_eventuallyEq hconst_ev).differentiableAt.hasDerivAt
  refine nnlsConvProgram_piecewise_linear_of_differentiable V x hV hρ₀_I
    (zeroIneqSet P.ineqCon (w ρ₀)) (posIneqSet P.ineqCon (w ρ₀))
    (fun r' hr' ↦ ((hw_c1.differentiableOn one_ne_zero r' (hI_sub hr')).differentiableAt
      (hU_open.mem_nhds (hI_sub hr'))).hasDerivAt)
    hom_diff
    (fun r' hr' ↦ hZI r' (hI_sub hr'))
    (fun r' hr' ↦ hPI r' (hI_sub hr'))
    (fun r' hr' ↦ ?_)
    (fun r' hr' j hj ↦ mem_zeroIneqSet_iff.1 ((hZI r' (hI_sub hr')).symm ▸ hj))
    ρ hρ
  rcases (isPathStationary_iff _ _ _ _ _ _ _).1 (hU_prop r' (hI_sub hr')).1 with
    ⟨_, _, _, htN, _, htP, hgrad0⟩
  have hpartIn : Disjoint (negIneqSet P.ineqCon (w r')) (zeroIneqSet P.ineqCon (w r')) ∧
      Disjoint (negIneqSet P.ineqCon (w r') ∪ zeroIneqSet P.ineqCon (w r'))
        (posIneqSet P.ineqCon (w r')) ∧
      (negIneqSet P.ineqCon (w r') ∪ zeroIneqSet P.ineqCon (w r')) ∪
        posIneqSet P.ineqCon (w r') = Finset.univ := by
    refine ⟨Finset.disjoint_left.2 fun j h1 h2 ↦ by
        have := mem_negIneqSet_iff.1 h1; have := mem_zeroIneqSet_iff.1 h2; linarith,
      Finset.disjoint_left.2 fun j h1 h2 ↦ ?_, ?_⟩
    · rw [Finset.mem_union] at h1
      have hgt := mem_posIneqSet_iff.1 h2
      rcases h1 with h1 | h1
      · have := mem_negIneqSet_iff.1 h1; linarith
      · have := mem_zeroIneqSet_iff.1 h1; linarith
    · ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases lt_trichotomy (P.ineqCon j (w r')) 0 with hj | hj | hj
      · exact Or.inl (Or.inl (mem_negIneqSet_iff.2 hj))
      · exact Or.inl (Or.inr (mem_zeroIneqSet_iff.2 hj))
      · exact Or.inr (mem_posIneqSet_iff.2 hj)
  have hsum_split : r' • ∑ j : r, t r' j • gradient (P.ineqCon j) (w r') =
      r' • ∑ j ∈ posIneqSet P.ineqCon (w ρ₀), gradient (P.ineqCon j) (w r') +
        ∑ j ∈ zeroIneqSet P.ineqCon (w ρ₀), om r' j • gradient (P.ineqCon j) (w r') := by
    have h1 : ∑ j ∈ negIneqSet P.ineqCon (w r'), t r' j • gradient (P.ineqCon j) (w r') = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [htN j (mem_negIneqSet_iff.1 hj), zero_smul]
    have h2 : ∑ j ∈ posIneqSet P.ineqCon (w r'), t r' j • gradient (P.ineqCon j) (w r') =
        ∑ j ∈ posIneqSet P.ineqCon (w r'), gradient (P.ineqCon j) (w r') :=
      Finset.sum_congr rfl fun j hj ↦ by rw [htP j (mem_posIneqSet_iff.1 hj), one_smul]
    conv_lhs => rw [← hpartIn.2.2, Finset.sum_union hpartIn.2.1, Finset.sum_union hpartIn.1,
      h1, h2, zero_add, smul_add, Finset.smul_sum]
    simp_rw [smul_smul, hZI r' (hI_sub hr'), hPI r' (hI_sub hr')]
    rw [add_comm]
  simp only [Fintype.sum_empty, smul_zero, add_zero] at hgrad0
  change gradient P.obj (w r') + r' • ∑ j : r, t r' j • gradient (P.ineqCon j) (w r') = 0 at hgrad0
  rw [hsum_split, ← add_assoc] at hgrad0
  simpa [P, inactiveGradSumOn_def] using hgrad0

end NNLSandNNMF

end arxiv_1201_3593

end Papers

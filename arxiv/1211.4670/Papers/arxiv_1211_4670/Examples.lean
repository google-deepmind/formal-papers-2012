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

public import PaperLib.LinearAlgebra.Matrix.DianandaCounterexample
public import Papers.arxiv_1211_4670.Reformulation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples, Diananda Counterexample, and Numerical Test Instances

This module formalizes the concrete mathematical examples and test instances of Sections 2.1, 4.2,
and 5 of Yan-Qin Bai and Chuan-Hao Guo, *Doubly nonnegative relaxation method for solving multiple
objective quadratic programming problems* (`arXiv:1211.4670v1`):

1. **Example 1 (`example1 for Pareto optimal solution`, §2.1, Fig. 1)**: bi-objective problem on
   `Ω = [0, 3]` with `F₁(x) = x² / 2 + 1` and piecewise-linear `F₂(x)`, proving that the Pareto
   optimal set is `[0, 1]` and the weakly Pareto optimal set is `[0, 2]`.
2. **Example 2 (`example2 for Pareto optimal solution`, §2.1, Fig. 2)**: three-objective problem on
   `Ω = [0, 4]` with `F₁(x) = (x - 1)² + 2`, `F₂(x) = (x - 2)² + 1`, and `F₃(x) = |x|`, proving
   that both the Pareto optimal set and the weakly Pareto optimal set equal `[0, 2]`.
3. **Diananda's `5 × 5` counterexample (§4.2)**: verification that `Matrix.dianandaMatrix` is
   doubly nonnegative yet not completely positive.
4. **Example 3 (`constructed problem`, §5, Tables 1–3)**: two-variable, four-objective nonconvex
   `(MOQP)` with exact rational data, nonconvexity of all four quadratic forms `Q₁, …, Q₄`,
   exact single-objective minimizers `(2/3, 1/3)ᵀ`, `(0, 1)ᵀ`, and `(1, 0)ᵀ`, their weak Pareto
   and Pareto optimality, and an end-to-end rank-one `(DNNP)` optimality certificate recovering
   Pareto optimality via Theorem 4.5 and Remark 2.

## Main declarations

- `Papers.arxiv_1211_4670.ex1Obj`, `Papers.arxiv_1211_4670.ex1_paretoOptimal_iff`,
  `Papers.arxiv_1211_4670.ex1_weaklyParetoOptimal_iff`.
- `Papers.arxiv_1211_4670.ex2Obj`, `Papers.arxiv_1211_4670.ex2_paretoOptimal_iff`,
  `Papers.arxiv_1211_4670.ex2_weaklyParetoOptimal_iff`.
- `Papers.arxiv_1211_4670.ex_diananda_dnn_not_cp`.
- `Papers.arxiv_1211_4670.ex3Q`, `Papers.arxiv_1211_4670.ex3c`,
  `Papers.arxiv_1211_4670.ex3A`, `Papers.arxiv_1211_4670.ex3b`,
  `Papers.arxiv_1211_4670.ex3_not_posSemidef`,
  `Papers.arxiv_1211_4670.ex3_single_min_F1`,
  `Papers.arxiv_1211_4670.ex3_single_min_F2`,
  `Papers.arxiv_1211_4670.ex3_single_min_F3`,
  `Papers.arxiv_1211_4670.ex3_single_min_F4`,
  `Papers.arxiv_1211_4670.ex3_dnnp_rankOne_paretoOptimal`.

## Source correspondence

Compiled TeX source `MOQP_JIMO_v1.tex` (`arXiv:1211.4670v1`):
- Subsection 2.1: `ex1Obj`, `ex1_paretoOptimal_iff`,
  `ex1_weaklyParetoOptimal_iff`, `ex2Obj`, `ex2_paretoOptimal_iff`,
  `ex2_weaklyParetoOptimal_iff`.
- Subsection 4.2 (Diananda counterexample): `ex_diananda_dnn_not_cp`.
- Section 5 (`\label{constructed problem}`, Tables 1–3): `ex3Q`, `ex3c`, `ex3A`, `ex3b`,
  `ex3_not_posSemidef`, `ex3_single_min_F1`, `ex3_single_min_F2`, `ex3_single_min_F3`,
  `ex3_single_min_F4`, `ex3_dnnp_rankOne_paretoOptimal`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1211_4670

/-! ### Example 1: Bi-objective problem on `[0, 3]` (§2.1, Fig. 1) -/

section Example1

/-- Objective map `F(x) = (F₁(x), F₂(x))` of Example 1 (`example1 for Pareto optimal solution`). -/
noncomputable def ex1Obj (x : ℝ) : Fin 2 → ℝ :=
  ![x ^ 2 / 2 + 1, if x ≤ 1 then -x + 2 else if x ≤ 2 then 1 else x - 1]

/-- Exact characterization of the Pareto optimal solution set `[0, 1]` of Example 1. -/
theorem ex1_paretoOptimal_iff (xStar : ℝ) :
    Multiobjective.IsEfficient (Set.Icc (0 : ℝ) 3) ex1Obj xStar ↔ xStar ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  constructor
  · rintro ⟨⟨hx0, hx3⟩, hnd⟩
    refine ⟨hx0, ?_⟩
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) ∈ Set.Icc 0 3 := by norm_num
    have hle : ∀ i : Fin 2, ex1Obj 1 i ≤ ex1Obj xStar i := by
      intro i
      fin_cases i
      · simp [ex1Obj]
        nlinarith
      · simp [ex1Obj]
        split_ifs <;> linarith
    have hlt0 : ex1Obj 1 0 < ex1Obj xStar 0 := by
      simp [ex1Obj]
      nlinarith
    exact hnd 1 h1 hle 0 hlt0
  · rintro ⟨hx0, hx1⟩
    refine ⟨⟨hx0, by linarith⟩, fun x ⟨hx_ge0, hx_le3⟩ hle i hlt ↦ ?_⟩
    fin_cases i
    · simp [ex1Obj] at hlt
      have hx_lt : x < xStar := by nlinarith
      have hle1 := hle 1
      simp [ex1Obj, hx1, show x ≤ 1 by linarith] at hle1
      linarith
    · have hlt' : (if x ≤ 1 then -x + 2 else if x ≤ 2 then 1 else x - 1) < -xStar + 2 := by
        simpa [ex1Obj, hx1] using hlt
      have hx_gt : xStar < x := by
        split_ifs at hlt' <;> linarith
      have hle0 := hle 0
      simp [ex1Obj] at hle0
      nlinarith

/-- Exact characterization of the weakly Pareto optimal solution set `[0, 2]` of Example 1. -/
theorem ex1_weaklyParetoOptimal_iff (xStar : ℝ) :
    Multiobjective.IsWeaklyEfficient (Set.Icc (0 : ℝ) 3) ex1Obj xStar ↔
      xStar ∈ Set.Icc (0 : ℝ) 2 := by
  rw [Multiobjective.isWeaklyEfficient_iff_exists_not_lt]
  constructor
  · rintro ⟨⟨hx0, hx3⟩, hnd⟩
    refine ⟨hx0, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨i, hi⟩ := hnd 1 (by norm_num)
    fin_cases i
    · simp [ex1Obj] at hi
      nlinarith
    · simp [ex1Obj, show ¬ xStar ≤ 1 by linarith, show ¬ xStar ≤ 2 by linarith] at hi
  · rintro ⟨hx0, hx2⟩
    refine ⟨⟨hx0, by linarith⟩, fun x ⟨hx_ge0, _⟩ ↦ ?_⟩
    rcases le_or_gt xStar x with hle | hgt
    · refine ⟨0, ?_⟩
      simp [ex1Obj]
      nlinarith
    · refine ⟨1, ?_⟩
      simp [ex1Obj]
      split_ifs <;> linarith

end Example1

/-! ### Example 2: Three-objective problem on `[0, 4]` (§2.1, Fig. 2) -/

section Example2

/-- Objective map `F(x) = ((x - 1)² + 2, (x - 2)² + 1, |x|)` of Example 2
(`example2 for Pareto optimal solution`). -/
def ex2Obj (x : ℝ) : Fin 3 → ℝ :=
  ![(x - 1) ^ 2 + 2, (x - 2) ^ 2 + 1, |x|]

/-- Exact characterization of the Pareto optimal solution set `[0, 2]` of Example 2. -/
theorem ex2_paretoOptimal_iff (xStar : ℝ) :
    Multiobjective.IsEfficient (Set.Icc (0 : ℝ) 4) ex2Obj xStar ↔ xStar ∈ Set.Icc (0 : ℝ) 2 := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  constructor
  · rintro ⟨⟨hx0, hx4⟩, hnd⟩
    refine ⟨hx0, ?_⟩
    by_contra hgt
    push Not at hgt
    have h2 : (2 : ℝ) ∈ Set.Icc 0 4 := by norm_num
    have hle : ∀ i : Fin 3, ex2Obj 2 i ≤ ex2Obj xStar i := by
      intro i
      fin_cases i
      · simp [ex2Obj]
        nlinarith
      · simp [ex2Obj]
        nlinarith
      · simp [ex2Obj, abs_of_nonneg hx0]
        linarith
    have hlt2 : ex2Obj 2 2 < ex2Obj xStar 2 := by
      simp [ex2Obj, abs_of_nonneg hx0]
      linarith
    exact hnd 2 h2 hle 2 hlt2
  · rintro ⟨hx0, hx2⟩
    refine ⟨⟨hx0, by linarith⟩, fun x ⟨hx_ge0, _⟩ hle i hlt ↦ ?_⟩
    have hle2 := hle 2
    simp [ex2Obj, abs_of_nonneg hx_ge0, abs_of_nonneg hx0] at hle2
    have hle1 := hle 1
    simp [ex2Obj] at hle1
    have heq : x = xStar := by nlinarith
    subst heq
    exact lt_irrefl _ hlt

/-- Exact characterization of the weakly Pareto optimal solution set `[0, 2]` of Example 2. -/
theorem ex2_weaklyParetoOptimal_iff (xStar : ℝ) :
    Multiobjective.IsWeaklyEfficient (Set.Icc (0 : ℝ) 4) ex2Obj xStar ↔
      xStar ∈ Set.Icc (0 : ℝ) 2 := by
  constructor
  · rw [Multiobjective.isWeaklyEfficient_iff_exists_not_lt]
    rintro ⟨⟨hx0, _⟩, hnd⟩
    refine ⟨hx0, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨i, hi⟩ := hnd 2 (by norm_num)
    fin_cases i
    · simp [ex2Obj] at hi
      nlinarith
    · simp [ex2Obj] at hi
      nlinarith
    · simp [ex2Obj, abs_of_nonneg hx0] at hi
      linarith
  · intro hx
    exact ((ex2_paretoOptimal_iff xStar).mpr hx).isWeaklyEfficient

end Example2

/-! ### Diananda's `5 × 5` counterexample (§4.2) -/

section DianandaCounterexample

/-- **Subsection 4.2 counterexample**: Diananda's `5 × 5` matrix is doubly nonnegative yet not
completely positive, showing that the relaxation from `(CP)` to `(DNNP)` is strict once
`1 + n ≥ 5`. -/
theorem ex_diananda_dnn_not_cp :
    Matrix.dianandaMatrix.IsDoublyNonnegative ∧
      ¬ Matrix.dianandaMatrix.IsCompletelyPositiveMatrix :=
  ⟨Matrix.isDoublyNonnegative_dianandaMatrix, Matrix.not_isCompletelyPositiveMatrix_dianandaMatrix⟩

end DianandaCounterexample

/-! ### Example 3: Four-objective nonconvex `(MOQP)` in two variables (§5, Tables 1–3) -/

section Example3

/-- Quadratic coefficient matrices `Q₁, Q₂, Q₃, Q₄` of Example 3 (`constructed problem`,
Table 1). -/
def ex3Q : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => !![1, 3; 3, 8]
  | ⟨1, _⟩ => !![2, 0; 0, -2]
  | ⟨2, _⟩ => !![0, 2; 2, 0]
  | ⟨3, _⟩ => !![-1, 0; 0, 0]

/-- Linear coefficient vectors `c₁, c₂, c₃, c₄` of Example 3 (`constructed problem`, Table 1). -/
noncomputable def ex3c : Fin 4 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![5 / 2, -1 / 2]
  | ⟨1, _⟩ => ![-1, -3 / 2]
  | ⟨2, _⟩ => ![1, 1 / 2]
  | ⟨3, _⟩ => ![1, 3 / 2]

/-- Equality constraint matrix `A = [1, 1]` of Example 3 (Table 1). -/
def ex3A : Matrix (Fin 1) (Fin 2) ℝ :=
  !![1, 1]

/-- Right-hand side vector `b = [1]` of Example 3 (Table 1). -/
def ex3b : Fin 1 → ℝ :=
  ![1]

/-- Every quadratic matrix `Qᵢ` (`i = 0, 1, 2, 3`) of Example 3 fails to be positive semidefinite,
so all four objective functions are nonconvex. -/
theorem ex3_not_posSemidef (i : Fin 4) : ¬ (ex3Q i).PosSemidef := by
  intro hpsd
  fin_cases i
  · have h := hpsd.dotProduct_mulVec_nonneg ![3, -1]
    simp [ex3Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    linarith
  · have h := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    simp [ex3Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    linarith
  · have h := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp [ex3Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    linarith
  · have h := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [ex3Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    linarith

private lemma ex3_mem_feasibleSet_iff (x : Fin 2 → ℝ) :
    x ∈ moqpFeasibleSet ex3A ex3b ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  constructor
  · rintro ⟨hAx, hx⟩
    have h0 := congrFun hAx 0
    suffices h0' : x 0 + x 1 = 1 from ⟨hx 0, hx 1, h0'⟩
    simpa [ex3A, ex3b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · rintro ⟨hx0, hx1, hsum⟩
    refine ⟨?_, fun j ↦ ?_⟩
    · ext k; fin_cases k
      simp [ex3A, ex3b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsum]
    · fin_cases j <;> assumption

private lemma ex3_F1_eval (x : Fin 2 → ℝ) (hsum : x 0 + x 1 = 1) :
    moqpObjVec ex3Q ex3c x 0 = 3 * (x 0 - 2 / 3) ^ 2 + 17 / 3 := by
  have hx1 : x 1 = 1 - x 0 := by linarith
  suffices h : x 0 * (x 0 + 3 * x 1) + x 1 * (3 * x 0 + 8 * x 1) +
      2 * ((5 / 2) * x 0 + (-1 / 2) * x 1) = 3 * (x 0 - 2 / 3) ^ 2 + 17 / 3 by
    simpa [moqpQuadObj_def, ex3Q, ex3c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      using h
  rw [hx1]
  ring

private lemma ex3_F2_eval (x : Fin 2 → ℝ) (hsum : x 0 + x 1 = 1) :
    moqpObjVec ex3Q ex3c x 1 = 5 * x 0 - 5 := by
  have hx1 : x 1 = 1 - x 0 := by linarith
  suffices h : x 0 * (2 * x 0) + x 1 * (-(2 * x 1)) +
      2 * (-x 0 + (-3 / 2) * x 1) = 5 * x 0 - 5 by
    simpa [moqpQuadObj_def, ex3Q, ex3c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      using h
  rw [hx1]
  ring

private lemma ex3_F3_eval (x : Fin 2 → ℝ) (hsum : x 0 + x 1 = 1) :
    moqpObjVec ex3Q ex3c x 2 = -4 * x 0 ^ 2 + 5 * x 0 + 1 := by
  have hx1 : x 1 = 1 - x 0 := by linarith
  suffices h : x 0 * (2 * x 1) + x 1 * (2 * x 0) +
      2 * (x 0 + 2⁻¹ * x 1) = -4 * x 0 ^ 2 + 5 * x 0 + 1 by
    simpa [moqpQuadObj_def, ex3Q, ex3c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      using h
  rw [hx1]
  ring

private lemma ex3_F4_eval (x : Fin 2 → ℝ) (hsum : x 0 + x 1 = 1) :
    moqpObjVec ex3Q ex3c x 3 = -x 0 ^ 2 - x 0 + 3 := by
  have hx1 : x 1 = 1 - x 0 := by linarith
  suffices h : x 0 * -x 0 + 2 * (x 0 + 3 / 2 * x 1) = -x 0 ^ 2 - x 0 + 3 by
    simpa [moqpQuadObj_def, ex3Q, ex3c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      using h
  rw [hx1]
  ring

/-- Single-objective optimality of `x* = (2/3, 1/3)ᵀ` with optimal value `17/3` for `F₁`
in Example 3 (Table 2). -/
theorem ex3_single_min_F1 :
    let xStar : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    xStar ∈ moqpFeasibleSet ex3A ex3b ∧
      moqpObjVec ex3Q ex3c xStar 0 = 17 / 3 ∧
      IsMinOn (fun x ↦ moqpObjVec ex3Q ex3c x 0) (moqpFeasibleSet ex3A ex3b) xStar := by
  intro xStar
  have hfeas : xStar ∈ moqpFeasibleSet ex3A ex3b :=
    (ex3_mem_feasibleSet_iff xStar).mpr
      ⟨by norm_num [xStar], by norm_num [xStar], by norm_num [xStar]⟩
  have hval : moqpObjVec ex3Q ex3c xStar 0 = 17 / 3 := by
    rw [ex3_F1_eval xStar (by norm_num [xStar])]
    norm_num [xStar]
  refine ⟨hfeas, hval, fun x hx ↦ ?_⟩
  obtain ⟨_, _, hsum⟩ := (ex3_mem_feasibleSet_iff x).mp hx
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [ex3_F1_eval x hsum]
  nlinarith [sq_nonneg (x 0 - 2 / 3)]

/-- Single-objective optimality of `x* = (0, 1)ᵀ` with optimal value `-5` for `F₂`
in Example 3 (Table 2). -/
theorem ex3_single_min_F2 :
    let xStar : Fin 2 → ℝ := ![0, 1]
    xStar ∈ moqpFeasibleSet ex3A ex3b ∧
      moqpObjVec ex3Q ex3c xStar 1 = -5 ∧
      IsMinOn (fun x ↦ moqpObjVec ex3Q ex3c x 1) (moqpFeasibleSet ex3A ex3b) xStar := by
  intro xStar
  have hfeas : xStar ∈ moqpFeasibleSet ex3A ex3b :=
    (ex3_mem_feasibleSet_iff xStar).mpr
      ⟨by norm_num [xStar], by norm_num [xStar], by norm_num [xStar]⟩
  have hval : moqpObjVec ex3Q ex3c xStar 1 = -5 := by
    rw [ex3_F2_eval xStar (by norm_num [xStar])]
    norm_num [xStar]
  refine ⟨hfeas, hval, fun x hx ↦ ?_⟩
  obtain ⟨hx0, _, hsum⟩ := (ex3_mem_feasibleSet_iff x).mp hx
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [ex3_F2_eval x hsum]
  linarith

/-- Single-objective optimality of `x* = (0, 1)ᵀ` with optimal value `1` for `F₃`
in Example 3 (Table 2). -/
theorem ex3_single_min_F3 :
    let xStar : Fin 2 → ℝ := ![0, 1]
    xStar ∈ moqpFeasibleSet ex3A ex3b ∧
      moqpObjVec ex3Q ex3c xStar 2 = 1 ∧
      IsMinOn (fun x ↦ moqpObjVec ex3Q ex3c x 2) (moqpFeasibleSet ex3A ex3b) xStar := by
  intro xStar
  have hfeas : xStar ∈ moqpFeasibleSet ex3A ex3b :=
    (ex3_mem_feasibleSet_iff xStar).mpr
      ⟨by norm_num [xStar], by norm_num [xStar], by norm_num [xStar]⟩
  have hval : moqpObjVec ex3Q ex3c xStar 2 = 1 := by
    rw [ex3_F3_eval xStar (by norm_num [xStar])]
    norm_num [xStar]
  refine ⟨hfeas, hval, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1, hsum⟩ := (ex3_mem_feasibleSet_iff x).mp hx
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [ex3_F3_eval x hsum]
  have hprod : 0 ≤ x 0 * (5 - 4 * x 0) := mul_nonneg hx0 (by linarith)
  linarith

/-- Single-objective optimality of `x* = (1, 0)ᵀ` with optimal value `1` for `F₄`
in Example 3 (Table 2). -/
theorem ex3_single_min_F4 :
    let xStar : Fin 2 → ℝ := ![1, 0]
    xStar ∈ moqpFeasibleSet ex3A ex3b ∧
      moqpObjVec ex3Q ex3c xStar 3 = 1 ∧
      IsMinOn (fun x ↦ moqpObjVec ex3Q ex3c x 3) (moqpFeasibleSet ex3A ex3b) xStar := by
  intro xStar
  have hfeas : xStar ∈ moqpFeasibleSet ex3A ex3b :=
    (ex3_mem_feasibleSet_iff xStar).mpr
      ⟨by norm_num [xStar], by norm_num [xStar], by norm_num [xStar]⟩
  have hval : moqpObjVec ex3Q ex3c xStar 3 = 1 := by
    rw [ex3_F4_eval xStar (by norm_num [xStar])]
    norm_num [xStar]
  refine ⟨hfeas, hval, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1, hsum⟩ := (ex3_mem_feasibleSet_iff x).mp hx
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [ex3_F4_eval x hsum]
  have hprod : 0 ≤ (1 - x 0) * (x 0 + 2) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- **End-to-end `(DNNP)` rank-one Pareto optimality certificate for Example 3**:
with strictly positive normalized weight `λ = (5/20, 9/20, 1/20, 5/20)`, the lifted rank-one point
`(x*, X*) = ((0, 1)ᵀ, diag(0, 1))` is globally optimal for `(DNNP)` with `X* = x* (x*)ᵀ` and
optimal value `3/10`, certifying via Theorem 4.5
(`isParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`) that `x* = (0, 1)ᵀ` is a Pareto optimal
solution of Example 3. -/
theorem ex3_dnnp_rankOne_paretoOptimal :
    let lam : Fin 4 → ℝ := ![5 / 20, 9 / 20, 1 / 20, 5 / 20]
    let xStar : Fin 2 → ℝ := ![0, 1]
    let XStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec xStar xStar
    IsNormalizedWeight lam ∧ IsPosWeight lam ∧
      IsDNNPOptimal ex3Q ex3c ex3A ex3b lam xStar XStar ∧
      cpObj ex3Q ex3c lam xStar XStar = 3 / 10 ∧
      IsParetoOptimal ex3Q ex3c ex3A ex3b xStar := by
  intro lam xStar XStar
  have hnorm : IsNormalizedWeight lam := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp [lam, Fin.sum_univ_four]; norm_num
    · fin_cases i <;> norm_num [lam]
  have hpos : IsPosWeight lam := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hfeasStar : IsCPFeasible ex3A ex3b xStar XStar :=
    rankOne_mem_cpFeasibleSet
      ((ex3_mem_feasibleSet_iff xStar).mpr
        ⟨by norm_num [xStar], by norm_num [xStar], by norm_num [xStar]⟩)
  have hvalStar : cpObj ex3Q ex3c lam xStar XStar = 3 / 10 := by
    rw [show XStar = Matrix.vecMulVec xStar xStar from rfl, cpObj_vecMulVec_self]
    simp [soqpObj_def, moqpQuadObj_def, lam, xStar, ex3Q, ex3c, Fin.sum_univ_four,
      Fin.sum_univ_two, dotProduct, Matrix.mulVec]
    norm_num
  have hdnnp : IsDNNPOptimal ex3Q ex3c ex3A ex3b lam xStar XStar := by
    refine ⟨hfeasStar.isDNNPFeasible, fun x X ⟨hAx, hdiag, hdnn⟩ ↦ ?_⟩
    have hsum_x : x 0 + x 1 = 1 := by
      have h0 := congrFun hAx 0
      simpa [ex3A, ex3b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hx0_nn : 0 ≤ x 0 := by
      simpa only [liftedBlockMatrix_inl_inr] using hdnn.nonneg (Sum.inl ()) (Sum.inr 0)
    have hX_symm : X 1 0 = X 0 1 := by
      have h := congrFun (congrFun hdnn.isSymm (Sum.inr 1)) (Sum.inr 0)
      simpa only [Matrix.transpose_apply, liftedBlockMatrix_inr_inr] using h.symm
    have hdiag_X : X 0 0 + 2 * X 0 1 + X 1 1 = 1 := by
      have h0 := congrFun hdiag 0
      simp [ex3A, ex3b, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMul,
        Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, hX_symm] at h0
      linarith
    have hschur0 : 0 ≤ X 0 0 - x 0 ^ 2 := by
      have h := hdnn.posSemidef.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Unit ↦ -x 0) ![1, 0])
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two] at h
      linarith
    have hschur1 : 0 ≤ X 1 1 - x 1 ^ 2 := by
      have h := hdnn.posSemidef.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Unit ↦ -x 1) ![0, 1])
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two] at h
      linarith
    have h20obj : 20 * cpObj ex3Q ex3c lam x X =
        (6 * x 0 ^ 2 + 25 * x 0 + 6) + (X 0 0 - x 0 ^ 2) + 5 * (X 1 1 - x 1 ^ 2) := by
      have hx1 : x 1 = 1 - x 0 := by linarith
      have h2X01 : 2 * X 0 1 = 1 - X 0 0 - X 1 1 := by linarith
      suffices h : 20 * ((5 / 20) * ((X 0 0 + 3 * X 0 1 + (3 * X 0 1 + 8 * X 1 1)) +
              2 * ((5 / 2) * x 0 + (-1 / 2) * x 1)) +
            (9 / 20) * ((2 * X 0 0 + -(2 * X 1 1)) +
              2 * (-x 0 + (-3 / 2) * x 1)) +
            20⁻¹ * ((2 * X 0 1 + 2 * X 0 1) +
              2 * (x 0 + 2⁻¹ * x 1)) +
            (5 / 20) * (-X 0 0 + 2 * (x 0 + 3 / 2 * x 1))) =
          (6 * x 0 ^ 2 + 25 * x 0 + 6) + (X 0 0 - x 0 ^ 2) + 5 * (X 1 1 - x 1 ^ 2) by
        simpa [cpObj_def, frobInner_eq_sum, lam, ex3Q, ex3c, Fin.sum_univ_four, Fin.sum_univ_two,
          dotProduct, hX_symm] using h
      calc 20 * ((5 / 20) * ((X 0 0 + 3 * X 0 1 + (3 * X 0 1 + 8 * X 1 1)) +
              2 * ((5 / 2) * x 0 + (-1 / 2) * x 1)) +
            (9 / 20) * ((2 * X 0 0 + -(2 * X 1 1)) +
              2 * (-x 0 + (-3 / 2) * x 1)) +
            20⁻¹ * ((2 * X 0 1 + 2 * X 0 1) +
              2 * (x 0 + 2⁻¹ * x 1)) +
            (5 / 20) * (-X 0 0 + 2 * (x 0 + 3 / 2 * x 1)))
          = 18 * X 0 0 + 17 * (2 * X 0 1) + 22 * X 1 1 + 19 * x 0 - 16 * x 1 := by ring
        _ = 18 * X 0 0 + 17 * (1 - X 0 0 - X 1 1) + 22 * X 1 1 + 19 * x 0 - 16 * (1 - x 0) := by
            rw [h2X01, hx1]
        _ = (6 * x 0 ^ 2 + 25 * x 0 + 6) + (X 0 0 - x 0 ^ 2) +
              5 * (X 1 1 - (1 - x 0) ^ 2) := by ring
        _ = (6 * x 0 ^ 2 + 25 * x 0 + 6) + (X 0 0 - x 0 ^ 2) + 5 * (X 1 1 - x 1 ^ 2) := by
            rw [hx1]
    rw [hvalStar]
    have hsq0 : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
    linarith
  exact ⟨hnorm, hpos, hdnnp, hvalStar,
    isParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec hpos hdnnp rfl⟩

end Example3

end Papers.arxiv_1211_4670

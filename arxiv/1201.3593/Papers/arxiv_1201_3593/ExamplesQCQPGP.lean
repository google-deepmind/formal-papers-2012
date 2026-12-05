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

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import PaperLib.Optimization.GeometricProgramming.Basic
public import PaperLib.Optimization.GeometricProgramming.Coercivity
public import PaperLib.Optimization.GeometricProgramming.LogTransform
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1201_3593.ExactPenalty
public import Papers.arxiv_1201_3593.PathAlgorithm
public import Papers.arxiv_1201_3593.PathODE
public import Papers.arxiv_1201_3593.ExamplesPart1

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Path Following Examples Part 1B: QCQP and Geometric Programming

Formalization under standard Lean axioms of Section 4, Examples 4.3–4.4 and Proposition 4.5
(lines 464–560) of Hua Zhou and Kenneth Lange, *Path Following in the Exact Penalty Method of
Convex Programming* (`arXiv:1201.3593`).

## Main declarations

- **Quadratically constrained quadratic programming (Example 4.3)**: `ConvexQCQP`,
  `ConvexQCQP.toConvProgram`, `ConvexQCQP.strictConvexOn_obj`, `ConvexQCQP.isConvexProgram`,
  `ConvexQCQP.tendsto_obj_cocompact`, `ConvexQCQP.existsUnique_isMinOn_exactPenalty`,
  `ConvexQCQP.continuousOn_solutionPath_Ici`, `ConvexQCQP.isMinOn_exactPenalty_zero`,
  `ConvexQCQP.saddleHessianBlock_eq`, `ConvexQCQP.posDef_saddleHessianBlock`,
  `ConvexQCQP.isUnit_saddleJacobianMatrix`, `ConvexQCQP.inactiveGradSum_eq`,
  `ConvexQCQP.hasDerivAt_eq_saddlePathRHS`.
- **Three-disk QCQP toy (Eq. (15))**: `qcqp3Disk`, `qcqp3Disk_formulas`,
  `qcqp3Disk_hasSlaterCondition`, `qcqp3Disk_unconstrainedMin`,
  `qcqp3Disk_existsUnique_constrainedMin`, `qcqp3Disk_exists_threshold_exactPenalty`,
  `qcqp3Disk_constrainedMin_approx`.
- **Geometric programming (Example 4.4 & Proposition 4.5)**:
  `posynomial_eval_eq_eval_coordExp`, `posynomial_gradient_eval_coordExp`,
  `posynomial_hessianMatrix_eval_coordExp`, `gpLogConvProgram`,
  `isConvexProgram_gpLogConvProgram`, `gpLogConvProgram_isFeasible_iff`,
  `isMinOn_gpLogConvProgram_iff_isPrimalOpt`, `gp_strictConvexOn_iff_span_eq_top`,
  `gp_coercive_tfae`, `strictConvexOn_log_eval_coordExp_of_zero_mem_interior_convexHull`,
  `hasDerivAt_coordExp_path`, `continuousOn_coordExp_path`.
- **Two-variable GP toy (Eq. (18))**: `gpToy`, `gpToy_formulas`,
  `gpToy_strictConvex_and_coercive`, `gpToy_unconstrainedMin`, `gpToy_hasSlaterCondition`,
  `gpToy_existsUnique_solutionPath_and_constrainedMin`.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4 (lines 464–560):
Example 4.3 (lines 464–492, Eq. (15), and Figure 3 on lines 498–506) and Example 4.4 /
Proposition 4.5 (lines 494–560, Eqs. (16)–(18)).

## Formalization notes

In Example 4.3 (line 492), `(0.059, 0.829)` is a three-decimal numerical approximation to the
exact constrained minimizer of `qcqp3Disk`, verified within `10⁻³` by
`qcqp3Disk_constrainedMin_approx`; in Example 4.4 (line 548), `(\ln 6/5, \ln 6/5)` denotes
`(\frac{1}{5} \ln 6, \frac{1}{5} \ln 6) = \ln(6^{1/5}, 6^{1/5})`.
-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_1201_3593

/-! ### 0. Private Quadratic-Form and Euclidean Helpers -/

section Helpers

private lemma euclideanSpace_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]

private lemma euclideanSpace_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [euclideanSpace_norm_sq_eq, dotProduct, Fin.sum_univ_two]; ring

end Helpers

/-! ### 1. Quadratically Constrained Quadratic Programming (Example 4.3) -/

section QCQP

/-- A convex quadratically constrained quadratic program (QCQP):
`min (1/2) xᵀ P₀ x + b₀ᵀ x + c₀` subject to `a_iᵀ x - d_i = 0` (`i ∈ ιEq`) and
`(1/2) xᵀ P_j x + b_jᵀ x + c_j ≤ 0` (`j ∈ ιIneq`), with `P₀` positive definite and each `P_j`
positive semidefinite. -/
structure ConvexQCQP (ι ιEq ιIneq : Type*) [Fintype ι] where
  /-- Objective quadratic-form matrix `P₀`. -/
  P₀ : Matrix ι ι ℝ
  /-- Objective linear-term vector `b₀`. -/
  b₀ : EuclideanSpace ℝ ι
  /-- Objective constant offset `c₀`. -/
  c₀ : ℝ
  /-- Positive definiteness of `P₀`. -/
  P₀_posDef : P₀.PosDef
  /-- Equality-constraint normal vectors `a_i`. -/
  aEq : ιEq → EuclideanSpace ℝ ι
  /-- Equality-constraint right-hand sides `d_i`. -/
  dEq : ιEq → ℝ
  /-- Inequality-constraint quadratic-form matrices `P_j`. -/
  P : ιIneq → Matrix ι ι ℝ
  /-- Inequality-constraint linear-term vectors `b_j`. -/
  b : ιIneq → EuclideanSpace ℝ ι
  /-- Inequality-constraint constant offsets `c_j`. -/
  c : ιIneq → ℝ
  /-- Positive semidefiniteness of each `P_j`. -/
  P_posSemidef : ∀ j, (P j).PosSemidef

namespace ConvexQCQP

variable {ι ιEq ιIneq : Type*} [Fintype ι]

/-- Conversion of a `ConvexQCQP` into a `ConvProgram` on `EuclideanSpace ℝ ι`. -/
def toConvProgram (Q : ConvexQCQP ι ιEq ιIneq) : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq where
  obj x := (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q.P₀ *ᵥ x.ofLp)) + Q.b₀.ofLp ⬝ᵥ x.ofLp + Q.c₀
  eqCon i x := (Q.aEq i).ofLp ⬝ᵥ x.ofLp - Q.dEq i
  ineqCon j x := (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q.P j *ᵥ x.ofLp)) + (Q.b j).ofLp ⬝ᵥ x.ofLp + Q.c j

theorem toConvProgram_def (Q : ConvexQCQP ι ιEq ιIneq) :
    Q.toConvProgram =
      ⟨fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q.P₀ *ᵥ x.ofLp)) + Q.b₀.ofLp ⬝ᵥ x.ofLp + Q.c₀,
       fun i x ↦ (Q.aEq i).ofLp ⬝ᵥ x.ofLp - Q.dEq i,
       fun j x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q.P j *ᵥ x.ofLp)) + (Q.b j).ofLp ⬝ᵥ x.ofLp + Q.c j⟩ :=
  rfl

@[simp, grind =]
theorem toConvProgram_obj (Q : ConvexQCQP ι ιEq ιIneq) (x : EuclideanSpace ℝ ι) :
    Q.toConvProgram.obj x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q.P₀ *ᵥ x.ofLp)) + Q.b₀.ofLp ⬝ᵥ x.ofLp + Q.c₀ := rfl

@[simp, grind =]
theorem toConvProgram_eqCon (Q : ConvexQCQP ι ιEq ιIneq) (i : ιEq) (x : EuclideanSpace ℝ ι) :
    Q.toConvProgram.eqCon i x = (Q.aEq i).ofLp ⬝ᵥ x.ofLp - Q.dEq i := rfl

@[simp, grind =]
theorem toConvProgram_ineqCon (Q : ConvexQCQP ι ιEq ιIneq) (j : ιIneq) (x : EuclideanSpace ℝ ι) :
    Q.toConvProgram.ineqCon j x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q.P j *ᵥ x.ofLp)) + (Q.b j).ofLp ⬝ᵥ x.ofLp + Q.c j := rfl

private lemma obj_eq_qpObj_add (Q : ConvexQCQP ι ιEq ιIneq) (x : EuclideanSpace ℝ ι) :
    Q.toConvProgram.obj x = Optimization.qpObj Q.P₀ Q.b₀.ofLp x.ofLp + Q.c₀ := by
  simp only [toConvProgram_obj, Optimization.qpObj_def]; ring

private lemma ineqCon_eq_qpObj_add (Q : ConvexQCQP ι ιEq ιIneq) (j : ιIneq)
    (x : EuclideanSpace ℝ ι) :
    Q.toConvProgram.ineqCon j x = Optimization.qpObj (Q.P j) (Q.b j).ofLp x.ofLp + Q.c j := by
  simp only [toConvProgram_ineqCon, Optimization.qpObj_def]; ring

/-- Strict convexity of the QCQP objective `Q.toConvProgram.obj`. -/
theorem strictConvexOn_obj (Q : ConvexQCQP ι ιEq ιIneq) :
    StrictConvexOn ℝ Set.univ Q.toConvProgram.obj := by
  have hsc := Optimization.strictConvexOn_qpObj_of_posDef Q.P₀_posDef Q.b₀.ofLp
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hc := hsc.2 (mem_univ x.ofLp) (mem_univ y.ofLp)
    (fun h ↦ hxy (WithLp.ofLp_injective _ h)) ha hb hab
  rw [obj_eq_qpObj_add, obj_eq_qpObj_add, obj_eq_qpObj_add]
  have hC : a * Q.c₀ + b * Q.c₀ = Q.c₀ := by rw [← add_mul, hab, one_mul]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] at hc ⊢; linarith

/-- Every `ConvexQCQP` defines a `ConvProgram.IsConvexProgram`. -/
theorem isConvexProgram (Q : ConvexQCQP ι ιEq ιIneq) : Q.toConvProgram.IsConvexProgram := by
  refine ⟨Q.strictConvexOn_obj.convexOn, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩,
      ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
    · simp only [toConvProgram_eqCon, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith [show a * Q.dEq i + b * Q.dEq i = Q.dEq i by rw [← add_mul, hab, one_mul]]
    · simp only [toConvProgram_eqCon, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith [show a * Q.dEq i + b * Q.dEq i = Q.dEq i by rw [← add_mul, hab, one_mul]]
  · have hq := Optimization.convexOn_qpObj_of_posSemidef (Q.P_posSemidef j) (Q.b j).ofLp
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hc := hq.2 (mem_univ x.ofLp) (mem_univ y.ofLp) ha hb hab
    rw [ineqCon_eq_qpObj_add, ineqCon_eq_qpObj_add, ineqCon_eq_qpObj_add]
    have hC : a * Q.c j + b * Q.c j = Q.c j := by rw [← add_mul, hab, one_mul]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] at hc ⊢; linarith

/-- Coercivity of `Q.toConvProgram.obj` along `cocompact`. -/
theorem tendsto_obj_cocompact (Q : ConvexQCQP ι ιEq ιIneq) :
    Tendsto Q.toConvProgram.obj (cocompact (EuclideanSpace ℝ ι)) atTop := by
  obtain ⟨μ, hμ, hlb⟩ :=
    Optimization.exists_quadratic_lower_bound_qpObj_of_posDef Q.P₀_posDef Q.b₀.ofLp
  have hnorm_sq : Tendsto (fun x : EuclideanSpace ℝ ι ↦
      -(Q.b₀.ofLp ⬝ᵥ Q.b₀.ofLp) / μ + (μ / 4) * ‖x‖ ^ 2 + Q.c₀)
      (cocompact (EuclideanSpace ℝ ι)) atTop :=
    (tendsto_const_nhds.add_atTop (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ ι))).const_mul_atTop
        (by positivity))).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun x ↦ ?_) hnorm_sq
  rw [euclideanSpace_norm_sq_eq, obj_eq_qpObj_add]; linarith [hlb x.ofLp]

/-- Coercivity of `Q.toConvProgram.exactPenalty ρ` for all `ρ ≥ 0` (when `ιEq`, `ιIneq` finite). -/
theorem tendsto_exactPenalty_cocompact [Fintype ιEq] [Fintype ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (Q.toConvProgram.exactPenalty ρ) (cocompact (EuclideanSpace ℝ ι)) atTop :=
  ConvProgram.isCoercive_exactPenalty_of_isCoercive_obj _ hρ Q.tendsto_obj_cocompact

/-- Strict convexity of `Q.toConvProgram.exactPenalty ρ` for all `ρ ≥ 0`. -/
theorem strictConvexOn_exactPenalty [Fintype ιEq] [Fintype ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : StrictConvexOn ℝ Set.univ (Q.toConvProgram.exactPenalty ρ) :=
  ConvProgram.strictConvexOn_exactPenalty_of_strictConvexOn _ Q.strictConvexOn_obj
    Q.isConvexProgram.2.1 (fun j ↦ Q.isConvexProgram.2.2 j) hρ

/-- Existence and uniqueness of the exact penalty minimizer `x(ρ)` for all `ρ ≥ 0`. -/
theorem existsUnique_isMinOn_exactPenalty [Fintype ιEq] [Fintype ιIneq]
    (Q : ConvexQCQP ι ιEq ιIneq) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃! x : EuclideanSpace ℝ ι, IsMinOn (Q.toConvProgram.exactPenalty ρ) Set.univ x := by
  have hP := Q.isConvexProgram
  simpa only [ConvProgram.exactPenalty_def] using
    existsUnique_isMinOn_penalized (g := Q.toConvProgram.eqCon) (h := Q.toConvProgram.ineqCon)
      (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ))
      (fun i ↦ continuousOn_univ.mp ((hP.2.1 i).1.continuousOn isOpen_univ))
      (fun j ↦ continuousOn_univ.mp ((hP.2.2 j).continuousOn isOpen_univ))
      (by simpa only [ConvProgram.exactPenalty_def] using Q.strictConvexOn_exactPenalty hρ)
      (by simpa only [ConvProgram.exactPenalty_def] using Q.tendsto_exactPenalty_cocompact hρ)

/-- Continuity on `[0, ∞)` of the QCQP exact penalty solution path `x(ρ)`. -/
theorem continuousOn_solutionPath_Ici [Fintype ιEq] [Fintype ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    {x : ℝ → EuclideanSpace ℝ ι}
    (hmin : ∀ ρ ≥ 0, IsMinOn (Q.toConvProgram.exactPenalty ρ) Set.univ (x ρ)) :
    ContinuousOn x (Set.Ici (0 : ℝ)) := by
  have hP := Q.isConvexProgram
  exact Papers.arxiv_1201_3593.continuousOn_solutionPath_Ici
    (g := Q.toConvProgram.eqCon) (h := Q.toConvProgram.ineqCon)
    (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ))
    (fun i ↦ continuousOn_univ.mp ((hP.2.1 i).1.continuousOn isOpen_univ))
    (fun j ↦ continuousOn_univ.mp ((hP.2.2 j).continuousOn isOpen_univ))
    Q.tendsto_obj_cocompact
    (fun ρ hρ ↦ by simpa only [ConvProgram.exactPenalty_def] using Q.strictConvexOn_exactPenalty hρ)
    (fun ρ hρ ↦ by simpa only [ConvProgram.exactPenalty_def] using hmin ρ hρ)

/-- Unconstrained starting point at `ρ = 0`: `x(0) = -P₀⁻¹ b₀`. -/
theorem isMinOn_exactPenalty_zero [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]
    (Q : ConvexQCQP ι ιEq ιIneq) :
    IsMinOn (Q.toConvProgram.exactPenalty 0) Set.univ
      (WithLp.toLp 2 (-(Q.P₀⁻¹ *ᵥ Q.b₀.ofLp))) := by
  intro y _
  change Q.toConvProgram.exactPenalty 0 (WithLp.toLp 2 (-(Q.P₀⁻¹ *ᵥ Q.b₀.ofLp))) ≤
    Q.toConvProgram.exactPenalty 0 y
  rw [ConvProgram.exactPenalty_zero, ConvProgram.exactPenalty_zero, obj_eq_qpObj_add,
    obj_eq_qpObj_add]
  have hq := Optimization.isMin_qpUnconstrainedMin Q.P₀_posDef Q.b₀.ofLp (Set.mem_univ y.ofLp)
  rw [Optimization.qpUnconstrainedMin_def] at hq
  change Optimization.qpObj Q.P₀ Q.b₀.ofLp (-(Q.P₀⁻¹ *ᵥ Q.b₀.ofLp)) ≤
    Optimization.qpObj Q.P₀ Q.b₀.ofLp y.ofLp at hq
  linarith

/-- Uniqueness of the unconstrained starting point `x(0) = -P₀⁻¹ b₀`. -/
theorem eq_of_isMinOn_exactPenalty_zero [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]
    (Q : ConvexQCQP ι ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    (hx : IsMinOn (Q.toConvProgram.exactPenalty 0) Set.univ x) :
    x = WithLp.toLp 2 (-(Q.P₀⁻¹ *ᵥ Q.b₀.ofLp)) :=
  (Q.strictConvexOn_exactPenalty le_rfl).eq_of_isMinOn hx Q.isMinOn_exactPenalty_zero
    (mem_univ x) (mem_univ _)

theorem contDiff_obj (Q : ConvexQCQP ι ιEq ιIneq) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) Q.toConvProgram.obj := by
  simpa only [toConvProgram_def] using quadForm_contDiff Q.P₀ Q.b₀.ofLp Q.c₀

theorem contDiff_eqCon (Q : ConvexQCQP ι ιEq ιIneq) (i : ιEq) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (Q.toConvProgram.eqCon i) := by
  have heq : Q.toConvProgram.eqCon i = fun z ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((0 : Matrix ι ι ℝ) *ᵥ z.ofLp)) +
        (Q.aEq i).ofLp ⬝ᵥ z.ofLp + (-Q.dEq i) := funext fun z ↦ by
    simp [toConvProgram_eqCon, Matrix.zero_mulVec, sub_eq_add_neg]
  exact heq ▸ quadForm_contDiff 0 (Q.aEq i).ofLp (-Q.dEq i)

theorem contDiff_ineqCon (Q : ConvexQCQP ι ιEq ιIneq) (j : ιIneq) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (Q.toConvProgram.ineqCon j) := by
  simpa only [toConvProgram_def] using quadForm_contDiff (Q.P j) (Q.b j).ofLp (Q.c j)

theorem gradient_obj (Q : ConvexQCQP ι ιEq ιIneq) (x : EuclideanSpace ℝ ι) :
    gradient Q.toConvProgram.obj x = WithLp.toLp 2 (Q.P₀ *ᵥ x.ofLp) + Q.b₀ := by
  have hg := quadForm_hasGradientAt Q.P₀_posDef.isHermitian.eq Q.b₀.ofLp Q.c₀ x
  change HasGradientAt Q.toConvProgram.obj (WithLp.toLp 2 (Q.P₀ *ᵥ x.ofLp + Q.b₀.ofLp)) x at hg
  rw [hg.gradient]; ext k; simp

theorem gradient_eqCon (Q : ConvexQCQP ι ιEq ιIneq) (i : ιEq) (x : EuclideanSpace ℝ ι) :
    gradient (Q.toConvProgram.eqCon i) x = Q.aEq i := by
  have heq : Q.toConvProgram.eqCon i = fun z ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((0 : Matrix ι ι ℝ) *ᵥ z.ofLp)) +
        (Q.aEq i).ofLp ⬝ᵥ z.ofLp + (-Q.dEq i) := funext fun z ↦ by
    simp [toConvProgram_eqCon, Matrix.zero_mulVec, sub_eq_add_neg]
  have hg := heq ▸ quadForm_hasGradientAt Matrix.isSymm_zero (Q.aEq i).ofLp (-Q.dEq i) x
  rw [hg.gradient]; ext k; simp

theorem gradient_ineqCon (Q : ConvexQCQP ι ιEq ιIneq) (j : ιIneq) (x : EuclideanSpace ℝ ι) :
    gradient (Q.toConvProgram.ineqCon j) x = WithLp.toLp 2 (Q.P j *ᵥ x.ofLp) + Q.b j := by
  have hg := quadForm_hasGradientAt (Q.P_posSemidef j).isHermitian.eq (Q.b j).ofLp (Q.c j) x
  change HasGradientAt (Q.toConvProgram.ineqCon j)
    (WithLp.toLp 2 (Q.P j *ᵥ x.ofLp + (Q.b j).ofLp)) x at hg
  rw [hg.gradient]; ext k; simp

theorem hessianMatrix_obj [DecidableEq ι] (Q : ConvexQCQP ι ιEq ιIneq) (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix Q.toConvProgram.obj x = Q.P₀ :=
  quadForm_hessianMatrix Q.P₀_posDef.isHermitian.eq Q.b₀.ofLp Q.c₀ x

theorem hessianMatrix_eqCon [DecidableEq ι] (Q : ConvexQCQP ι ιEq ιIneq) (i : ιEq)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (Q.toConvProgram.eqCon i) x = 0 := by
  have heq : Q.toConvProgram.eqCon i = fun z ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((0 : Matrix ι ι ℝ) *ᵥ z.ofLp)) +
        (Q.aEq i).ofLp ⬝ᵥ z.ofLp + (-Q.dEq i) := funext fun z ↦ by
    simp [toConvProgram_eqCon, Matrix.zero_mulVec, sub_eq_add_neg]
  exact heq ▸ quadForm_hessianMatrix Matrix.isSymm_zero (Q.aEq i).ofLp (-Q.dEq i) x

theorem hessianMatrix_ineqCon [DecidableEq ι] (Q : ConvexQCQP ι ιEq ιIneq) (j : ιIneq)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (Q.toConvProgram.ineqCon j) x = Q.P j :=
  quadForm_hessianMatrix (Q.P_posSemidef j).isHermitian.eq (Q.b j).ofLp (Q.c j) x

/-- Explicit formula `P₀ + ρ ∑_{j ∈ P_I} P_j + ∑_{j ∈ Z_I} ω_j P_j` for `saddleHessianBlock`. -/
theorem saddleHessianBlock_eq [DecidableEq ι] [Fintype ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    (ρ : ℝ) (om : ιIneq → ℝ) (x : EuclideanSpace ℝ ι) :
    saddleHessianBlock Q.toConvProgram ρ om x =
      Q.P₀ + ρ • ∑ j ∈ posIneqSet Q.toConvProgram.ineqCon x, Q.P j +
        ∑ j ∈ zeroIneqSet Q.toConvProgram.ineqCon x, om j • Q.P j := by
  rw [saddleHessianBlock_def, Q.hessianMatrix_obj]
  simp_rw [Q.hessianMatrix_ineqCon]

/-- Positive definiteness of `saddleHessianBlock` whenever `0 ≤ ρ` and `∀ j ∈ Z_I(x), 0 ≤ ω_j`. -/
theorem posDef_saddleHessianBlock [DecidableEq ι] [Fintype ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {om : ιIneq → ℝ} {x : EuclideanSpace ℝ ι}
    (hom : ∀ j ∈ zeroIneqSet Q.toConvProgram.ineqCon x, 0 ≤ om j) :
    (saddleHessianBlock Q.toConvProgram ρ om x).PosDef := by
  classical
  have hsum : ∀ (s : Finset ιIneq) (f : ιIneq → Matrix ι ι ℝ),
      (∀ j ∈ s, (f j).PosSemidef) → (∑ j ∈ s, f j).PosSemidef := fun s f hf ↦
    Finset.sum_induction f (fun M : Matrix ι ι ℝ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero hf
  rw [Q.saddleHessianBlock_eq]
  have h1 : (ρ • ∑ j ∈ posIneqSet Q.toConvProgram.ineqCon x, Q.P j).PosSemidef :=
    (hsum _ _ fun j _ ↦ Q.P_posSemidef j).smul hρ
  have h2 : (∑ j ∈ zeroIneqSet Q.toConvProgram.ineqCon x, om j • Q.P j).PosSemidef :=
    hsum _ _ fun j hj ↦ (Q.P_posSemidef j).smul (hom j hj)
  exact (Q.P₀_posDef.add_posSemidef h1).add_posSemidef h2

/-- Invertibility of `saddleJacobianMatrix` for a convex QCQP when `0 ≤ ρ`, `0 ≤ ω_{Z_I}`,
and the active constraint gradients are linearly independent. -/
theorem isUnit_saddleJacobianMatrix [DecidableEq ι] [Fintype ιEq] [DecidableEq ιEq]
    [Fintype ιIneq] [DecidableEq ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {om : ιIneq → ℝ} {x : EuclideanSpace ℝ ι}
    (hom : ∀ j ∈ zeroIneqSet Q.toConvProgram.ineqCon x, 0 ≤ om j)
    (hU : (activeJacMatrix Q.toConvProgram.eqCon Q.toConvProgram.ineqCon x).HasFullRowRank) :
    IsUnit (saddleJacobianMatrix Q.toConvProgram ρ om x) :=
  isUnit_saddleJacobianMatrix_of_posDef Q.toConvProgram (Q.posDef_saddleHessianBlock hρ hom) hU

/-- Explicit QCQP inactive-constraint gradient sum
`u_{\bar Z}(x) = -∑_{i ∈ N_E} a_i + ∑_{i ∈ P_E} a_i + ∑_{j ∈ P_I} (P_j x + b_j)`. -/
theorem inactiveGradSum_eq [Fintype ιEq] [Fintype ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    (x : EuclideanSpace ℝ ι) :
    inactiveGradSum Q.toConvProgram.eqCon Q.toConvProgram.ineqCon x =
      -(∑ i ∈ negEqSet Q.toConvProgram.eqCon x, Q.aEq i) +
        (∑ i ∈ posEqSet Q.toConvProgram.eqCon x, Q.aEq i) +
        ∑ j ∈ posIneqSet Q.toConvProgram.ineqCon x, (WithLp.toLp 2 (Q.P j *ᵥ x.ofLp) + Q.b j) := by
  rw [inactiveGradSum_def, inactiveGradSumOn_def]
  simp_rw [Q.gradient_eqCon, Q.gradient_ineqCon]

private lemma hasDerivAt_eq_saddlePathRHS_of_differentiable [DecidableEq ι] [Fintype ιEq]
    [DecidableEq ιEq] [Fintype ιIneq] [DecidableEq ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    {x : ℝ → EuclideanSpace ℝ ι} {lam : ℝ → ιEq → ℝ} {om : ℝ → ιIneq → ℝ}
    {dx : EuclideanSpace ℝ ι} {dlam : ιEq → ℝ} {dom : ιIneq → ℝ} {ρ₀ : ℝ}
    (hx : HasDerivAt x dx ρ₀)
    (hlam : ∀ i ∈ zeroEqSet Q.toConvProgram.eqCon (x ρ₀), HasDerivAt (fun ρ ↦ lam ρ i) (dlam i) ρ₀)
    (hom : ∀ j ∈ zeroIneqSet Q.toConvProgram.ineqCon (x ρ₀),
      HasDerivAt (fun ρ ↦ om ρ j) (dom j) ρ₀)
    (hUnit : IsUnit (saddleJacobianMatrix Q.toConvProgram ρ₀ (om ρ₀) (x ρ₀)))
    (hstat_ev : ∀ᶠ ρ in 𝓝 ρ₀,
      gradient Q.toConvProgram.obj (x ρ) +
        ρ • inactiveGradSumOn (negEqSet Q.toConvProgram.eqCon (x ρ₀))
          (posEqSet Q.toConvProgram.eqCon (x ρ₀)) (posIneqSet Q.toConvProgram.ineqCon (x ρ₀))
          Q.toConvProgram.eqCon Q.toConvProgram.ineqCon (x ρ) +
        ∑ i ∈ zeroEqSet Q.toConvProgram.eqCon (x ρ₀),
          lam ρ i • gradient (Q.toConvProgram.eqCon i) (x ρ) +
        ∑ j ∈ zeroIneqSet Q.toConvProgram.ineqCon (x ρ₀),
          om ρ j • gradient (Q.toConvProgram.ineqCon j) (x ρ) = 0)
    (hactEq_ev : ∀ᶠ ρ in 𝓝 ρ₀,
      ∀ i ∈ zeroEqSet Q.toConvProgram.eqCon (x ρ₀), Q.toConvProgram.eqCon i (x ρ) = 0)
    (hactIn_ev : ∀ᶠ ρ in 𝓝 ρ₀,
      ∀ j ∈ zeroIneqSet Q.toConvProgram.ineqCon (x ρ₀), Q.toConvProgram.ineqCon j (x ρ) = 0) :
    Sum.elim dx.ofLp
        (Sum.elim (fun i : ↥(zeroEqSet Q.toConvProgram.eqCon (x ρ₀)) ↦ dlam i.1)
          (fun j : ↥(zeroIneqSet Q.toConvProgram.ineqCon (x ρ₀)) ↦ dom j.1)) =
      saddlePathRHS Q.toConvProgram ρ₀ (om ρ₀) (x ρ₀) :=
  hasDerivAt_eq_saddlePathRHS_of_stationarity Q.toConvProgram hx hlam hom
    (Q.contDiff_obj.contDiffAt.of_le le_top) Q.isConvexProgram.2.1
    (fun i ↦ (Q.contDiff_eqCon i).contDiffAt.differentiableAt (by simp))
    (fun j ↦ (Q.contDiff_ineqCon j).contDiffAt.of_le le_top) hUnit hstat_ev hactEq_ev hactIn_ev

/-- **Local `C¹` smoothness, active-set persistence, and exact saddle-point path ODE for a convex
QCQP**: along any primal solution path `x : ℝ → EuclideanSpace ℝ ι` minimizing
`Q.toConvProgram.exactPenalty ρ` for all `ρ > 0`, near any `ρ₀ > 0` with stationary multipliers
`(s₀, t₀)` whose active entries lie in `(-1, 1)` and `(0, 1)` and linearly independent active
constraint gradients (`HasFullRowRank`), there exists an open neighborhood `U ⊆ (0, ∞)` of `ρ₀` on
which all six active/inactive constraint sets stay constant, the multipliers stay unique and
interior, `(x, λ_{Z_E}, ω_{Z_I})` is `C¹`, and `(dx, dλ, dω)` equals `saddlePathRHS` with explicit
Hessian block `P₀ + ρ ∑_{j ∈ P_I} P_j + ∑_{j ∈ Z_I} ω_j P_j`. -/
theorem hasDerivAt_eq_saddlePathRHS [DecidableEq ι] [Fintype ιEq] [DecidableEq ιEq]
    [Fintype ιIneq] [DecidableEq ιIneq] (Q : ConvexQCQP ι ιEq ιIneq)
    {x : ℝ → EuclideanSpace ℝ ι}
    (hx_min : ∀ ρ > 0, IsMinOn (Q.toConvProgram.exactPenalty ρ) Set.univ (x ρ))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {s₀ : ιEq → ℝ} {t₀ : ιIneq → ℝ}
    (hstat₀ : IsPathStationary Q.toConvProgram.obj Q.toConvProgram.eqCon Q.toConvProgram.ineqCon
      ρ₀ (x ρ₀) s₀ t₀)
    (hs₀_int : ∀ i ∈ zeroEqSet Q.toConvProgram.eqCon (x ρ₀), s₀ i ∈ Set.Ioo (-1) 1)
    (ht₀_int : ∀ j ∈ zeroIneqSet Q.toConvProgram.ineqCon (x ρ₀), t₀ j ∈ Set.Ioo 0 1)
    (hU_rank :
      (activeJacMatrix Q.toConvProgram.eqCon Q.toConvProgram.ineqCon (x ρ₀)).HasFullRowRank) :
    let P := Q.toConvProgram
    let N_E := negEqSet P.eqCon (x ρ₀)
    let Z_E := zeroEqSet P.eqCon (x ρ₀)
    let P_E := posEqSet P.eqCon (x ρ₀)
    let N_I := negIneqSet P.ineqCon (x ρ₀)
    let Z_I := zeroIneqSet P.ineqCon (x ρ₀)
    let P_I := posIneqSet P.ineqCon (x ρ₀)
    ∃ U : Set ℝ, IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ∃ (s : ℝ → ιEq → ℝ) (t : ℝ → ιIneq → ℝ),
        (∀ ρ ∈ U, IsPathStationary P.obj P.eqCon P.ineqCon ρ (x ρ) (s ρ) (t ρ) ∧
          (∀ s' t', IsPathStationary P.obj P.eqCon P.ineqCon ρ (x ρ) s' t' →
            s' = s ρ ∧ t' = t ρ) ∧
          negEqSet P.eqCon (x ρ) = N_E ∧ zeroEqSet P.eqCon (x ρ) = Z_E ∧
          posEqSet P.eqCon (x ρ) = P_E ∧ negIneqSet P.ineqCon (x ρ) = N_I ∧
          zeroIneqSet P.ineqCon (x ρ) = Z_I ∧ posIneqSet P.ineqCon (x ρ) = P_I ∧
          (∀ i : ↥Z_E, s ρ i.1 ∈ Set.Ioo (-1) 1) ∧
          (∀ j : ↥Z_I, t ρ j.1 ∈ Set.Ioo 0 1)) ∧
        ContDiffOn ℝ 1
          (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1)) U ∧
        ∃ (dx : EuclideanSpace ℝ ι) (dlam : ιEq → ℝ) (dom : ιIneq → ℝ),
          HasDerivAt x dx ρ₀ ∧
          (∀ i ∈ Z_E, HasDerivAt (fun r ↦ r * s r i) (dlam i) ρ₀) ∧
          (∀ j ∈ Z_I, HasDerivAt (fun r ↦ r * t r j) (dom j) ρ₀) ∧
          Sum.elim dx.ofLp
              (Sum.elim (fun i : ↥Z_E ↦ dlam i.1) (fun j : ↥Z_I ↦ dom j.1)) =
            saddlePathRHS P ρ₀ (fun j ↦ ρ₀ * t₀ j) (x ρ₀) := by
  intro P N_E Z_E P_E N_I Z_I P_I
  have hP_conv := Q.isConvexProgram
  have hom₀_nn : ∀ j ∈ Z_I, 0 ≤ ρ₀ * t₀ j :=
    fun j hj ↦ mul_nonneg hρ₀.le (ht₀_int j hj).1.le
  have hUnit_sad : IsUnit (saddleJacobianMatrix P ρ₀ (fun j ↦ ρ₀ * t₀ j) (x ρ₀)) :=
    Q.isUnit_saddleJacobianMatrix hρ₀.le hom₀_nn hU_rank
  have hJ_eq : pathJacobianMatrix Z_E Z_I P_I P.obj P.eqCon P.ineqCon ρ₀ (x ρ₀)
      (fun j : ↥Z_I ↦ ρ₀ * t₀ j.1) =
      saddleJacobianMatrix P ρ₀ (fun j ↦ ρ₀ * t₀ j) (x ρ₀) := by
    rw [pathJacobianMatrix_def, saddleJacobianMatrix_def]
    congr 1
    rw [pathHessianMatrix_def, saddleHessianBlock_def]
    congr 1
    exact Finset.sum_attach Z_I fun j ↦
      (ρ₀ * t₀ j) • Optimization.hessianMatrix (P.ineqCon j) (x ρ₀)
  have hJ₀ : IsUnit (pathJacobianMatrix Z_E Z_I P_I P.obj P.eqCon P.ineqCon ρ₀ (x ρ₀)
      (fun j : ↥Z_I ↦ ρ₀ * t₀ j.1)) := hJ_eq.symm ▸ hUnit_sad
  obtain ⟨U, hU_open, hρ₀_U, hU_pos, s, t, hU_prop, hΦ_c1⟩ :=
    solutionPath_hasDerivAt_ode hρ₀ hP_conv.1 (fun i ↦ (hP_conv.2.1 i).1)
      (fun i ↦ (hP_conv.2.1 i).2) hP_conv.2.2
      (Q.contDiff_obj.contDiffAt.of_le le_top)
      (fun i ↦ (Q.contDiff_eqCon i).contDiffAt.differentiableAt (by simp))
      (fun j ↦ (Q.contDiff_ineqCon j).contDiffAt.of_le le_top)
      (fun ρ hρ ↦ by
        have hc := Q.tendsto_exactPenalty_cocompact hρ.le
        rwa [ConvProgram.exactPenalty_def] at hc)
      (fun ρ hρ ↦ by
        have hs := Q.strictConvexOn_exactPenalty hρ.le
        rwa [ConvProgram.exactPenalty_def] at hs)
      (fun ρ hρ ↦ by
        have hm := hx_min ρ hρ
        rwa [ConvProgram.exactPenalty_def] at hm)
      hstat₀ hs₀_int ht₀_int hJ₀
  have hp0 := hU_prop ρ₀ hρ₀_U
  have hst0_eq : s₀ = s ρ₀ ∧ t₀ = t ρ₀ := hp0.2.1 s₀ t₀ hstat₀
  have hderiv₀ := hp0.2.2.2.2.2.2.2.2.2.2.2
  let dx₀ := (pathODERHS N_E Z_E P_E Z_I P_I P.obj P.eqCon P.ineqCon ρ₀ (x ρ₀)
    (fun j : ↥Z_I ↦ ρ₀ * t ρ₀ j.1)).1
  let dlam_sub := (pathODERHS N_E Z_E P_E Z_I P_I P.obj P.eqCon P.ineqCon ρ₀ (x ρ₀)
    (fun j : ↥Z_I ↦ ρ₀ * t ρ₀ j.1)).2.1
  let dom_sub := (pathODERHS N_E Z_E P_E Z_I P_I P.obj P.eqCon P.ineqCon ρ₀ (x ρ₀)
    (fun j : ↥Z_I ↦ ρ₀ * t ρ₀ j.1)).2.2
  let dlam₀ : ιEq → ℝ := fun i ↦ if hi : i ∈ Z_E then dlam_sub ⟨i, hi⟩ else 0
  let dom₀ : ιIneq → ℝ := fun j ↦ if hj : j ∈ Z_I then dom_sub ⟨j, hj⟩ else 0
  let p1 := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ((↥Z_E → ℝ) × (↥Z_I → ℝ))
  let p23 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ((↥Z_E → ℝ) × (↥Z_I → ℝ))
  let p2 := ContinuousLinearMap.fst ℝ (↥Z_E → ℝ) (↥Z_I → ℝ)
  let p3 := ContinuousLinearMap.snd ℝ (↥Z_E → ℝ) (↥Z_I → ℝ)
  have hx_deriv : HasDerivAt x dx₀ ρ₀ :=
    p1.hasFDerivAt.comp_hasDerivAt ρ₀ hderiv₀
  have h23 := p23.hasFDerivAt.comp_hasDerivAt ρ₀ hderiv₀
  have hlam_sub : HasDerivAt (fun r (i : ↥Z_E) ↦ r * s r i.1) dlam_sub ρ₀ :=
    p2.hasFDerivAt.comp_hasDerivAt ρ₀ h23
  have hom_sub : HasDerivAt (fun r (j : ↥Z_I) ↦ r * t r j.1) dom_sub ρ₀ :=
    p3.hasFDerivAt.comp_hasDerivAt ρ₀ h23
  have hlam_deriv : ∀ i ∈ Z_E, HasDerivAt (fun r ↦ r * s r i) (dlam₀ i) ρ₀ := fun i hi ↦ by
    simp only [dlam₀, hi, ↓reduceDIte]
    exact hasDerivAt_pi.mp hlam_sub ⟨i, hi⟩
  have hom_deriv : ∀ j ∈ Z_I, HasDerivAt (fun r ↦ r * t r j) (dom₀ j) ρ₀ := fun j hj ↦ by
    simp only [dom₀, hj, ↓reduceDIte]
    exact hasDerivAt_pi.mp hom_sub ⟨j, hj⟩
  have hstat_ev : ∀ᶠ ρ in 𝓝 ρ₀,
      gradient P.obj (x ρ) +
        ρ • inactiveGradSumOn N_E P_E P_I P.eqCon P.ineqCon (x ρ) +
        ∑ i ∈ Z_E, (ρ * s ρ i) • gradient (P.eqCon i) (x ρ) +
        ∑ j ∈ Z_I, (ρ * t ρ j) • gradient (P.ineqCon j) (x ρ) = 0 := by
    filter_upwards [hU_open.mem_nhds hρ₀_U] with ρ hρU
    have hp := hU_prop ρ hρU
    rcases (isPathStationary_iff _ _ _ _ _ _ _).1 hp.1 with ⟨hsN, _, hsP, htN, _, htP, hgrad0⟩
    have hpartEq :
        Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ := by
      refine ⟨Finset.disjoint_left.2 fun i h1 h2 ↦ by
          have := mem_negEqSet_iff.1 h1; have := mem_zeroEqSet_iff.1 h2; linarith,
        Finset.disjoint_left.2 fun i h1 h2 ↦ ?_, ?_⟩
      · rw [Finset.mem_union] at h1
        have hgt := mem_posEqSet_iff.1 h2
        rcases h1 with h1 | h1
        · have := mem_negEqSet_iff.1 h1; linarith
        · have := mem_zeroEqSet_iff.1 h1; linarith
      · ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases lt_trichotomy (P.eqCon i (x ρ₀)) 0 with hi | hi | hi
        · exact Or.inl (Or.inl (mem_negEqSet_iff.2 hi))
        · exact Or.inl (Or.inr (mem_zeroEqSet_iff.2 hi))
        · exact Or.inr (mem_posEqSet_iff.2 hi)
    have hpartIn :
        Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ := by
      refine ⟨Finset.disjoint_left.2 fun j h1 h2 ↦ by
          have := mem_negIneqSet_iff.1 h1; have := mem_zeroIneqSet_iff.1 h2; linarith,
        Finset.disjoint_left.2 fun j h1 h2 ↦ ?_, ?_⟩
      · rw [Finset.mem_union] at h1
        have hgt := mem_posIneqSet_iff.1 h2
        rcases h1 with h1 | h1
        · have := mem_negIneqSet_iff.1 h1; linarith
        · have := mem_zeroIneqSet_iff.1 h1; linarith
      · ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases lt_trichotomy (P.ineqCon j (x ρ₀)) 0 with hj | hj | hj
        · exact Or.inl (Or.inl (mem_negIneqSet_iff.2 hj))
        · exact Or.inl (Or.inr (mem_zeroIneqSet_iff.2 hj))
        · exact Or.inr (mem_posIneqSet_iff.2 hj)
    have hEq_split : ρ • ∑ i : ιEq, s ρ i • gradient (P.eqCon i) (x ρ) =
        ρ • (-∑ i ∈ N_E, gradient (P.eqCon i) (x ρ) + ∑ i ∈ P_E, gradient (P.eqCon i) (x ρ)) +
          ∑ i ∈ Z_E, (ρ * s ρ i) • gradient (P.eqCon i) (x ρ) := by
      have h1 : ∑ i ∈ N_E, s ρ i • gradient (P.eqCon i) (x ρ) =
          -∑ i ∈ N_E, gradient (P.eqCon i) (x ρ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hsN i (mem_negEqSet_iff.1 (hp.2.2.1.symm ▸ hi)), neg_one_smul]
      have h2 : ∑ i ∈ P_E, s ρ i • gradient (P.eqCon i) (x ρ) =
          ∑ i ∈ P_E, gradient (P.eqCon i) (x ρ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hsP i (mem_posEqSet_iff.1 (hp.2.2.2.2.1.symm ▸ hi)), one_smul]
      conv_lhs => rw [← hpartEq.2.2, Finset.sum_union hpartEq.2.1, Finset.sum_union hpartEq.1,
        h1, h2, smul_add, smul_add, Finset.smul_sum]
      simp_rw [smul_smul]; module
    have hIn_split : ρ • ∑ j : ιIneq, t ρ j • gradient (P.ineqCon j) (x ρ) =
        ρ • ∑ j ∈ P_I, gradient (P.ineqCon j) (x ρ) +
          ∑ j ∈ Z_I, (ρ * t ρ j) • gradient (P.ineqCon j) (x ρ) := by
      have h1 : ∑ j ∈ N_I, t ρ j • gradient (P.ineqCon j) (x ρ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [htN j (mem_negIneqSet_iff.1 (hp.2.2.2.2.2.1.symm ▸ hj)), zero_smul]
      have h2 : ∑ j ∈ P_I, t ρ j • gradient (P.ineqCon j) (x ρ) =
          ∑ j ∈ P_I, gradient (P.ineqCon j) (x ρ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [htP j (mem_posIneqSet_iff.1 (hp.2.2.2.2.2.2.2.1.symm ▸ hj)), one_smul]
      conv_lhs => rw [← hpartIn.2.2, Finset.sum_union hpartIn.2.1, Finset.sum_union hpartIn.1,
        h1, zero_add, h2, smul_add, Finset.smul_sum]
      simp_rw [smul_smul]; abel
    rw [inactiveGradSumOn_def]
    have hcomb : gradient P.obj (x ρ) +
        (ρ • -∑ i ∈ N_E, gradient (P.eqCon i) (x ρ) + ρ • ∑ i ∈ P_E, gradient (P.eqCon i) (x ρ) +
          ρ • ∑ j ∈ P_I, gradient (P.ineqCon j) (x ρ)) +
        ∑ i ∈ Z_E, (ρ * s ρ i) • gradient (P.eqCon i) (x ρ) +
        ∑ j ∈ Z_I, (ρ * t ρ j) • gradient (P.ineqCon j) (x ρ) =
        gradient P.obj (x ρ) + ρ • ∑ i, s ρ i • gradient (P.eqCon i) (x ρ) +
          ρ • ∑ j, t ρ j • gradient (P.ineqCon j) (x ρ) := by
      rw [hEq_split, hIn_split]; simp only [smul_add]; abel
    rw [smul_add, smul_add, hcomb]
    exact hgrad0
  have hactEq_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ Z_E, P.eqCon i (x ρ) = 0 := by
    filter_upwards [hU_open.mem_nhds hρ₀_U] with ρ hρU i hi
    exact mem_zeroEqSet_iff.1 ((hU_prop ρ hρU).2.2.2.1 ▸ hi)
  have hactIn_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ Z_I, P.ineqCon j (x ρ) = 0 := by
    filter_upwards [hU_open.mem_nhds hρ₀_U] with ρ hρU j hj
    exact mem_zeroIneqSet_iff.1 ((hU_prop ρ hρU).2.2.2.2.2.2.1 ▸ hj)
  have hUnit_t : IsUnit (saddleJacobianMatrix P ρ₀ (fun j ↦ ρ₀ * t ρ₀ j) (x ρ₀)) := by
    rwa [← hst0_eq.2]
  have hode_eq := Q.hasDerivAt_eq_saddlePathRHS_of_differentiable
    (lam := fun r i ↦ r * s r i) (om := fun r j ↦ r * t r j)
    hx_deriv hlam_deriv hom_deriv hUnit_t hstat_ev hactEq_ev hactIn_ev
  rw [← hst0_eq.2] at hode_eq
  refine ⟨U, hU_open, hρ₀_U, hU_pos, s, t, fun ρ hρ ↦ ?_, hΦ_c1, dx₀, dlam₀, dom₀,
    hx_deriv, hlam_deriv, hom_deriv, hode_eq⟩
  have hp := hU_prop ρ hρ
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩

end ConvexQCQP

/-- Three-disk convex QCQP benchmark:
minimize `(1/2) x₀² + x₁² - x₀ x₁ + (1/2) x₀ - 2 x₁` over the intersection of the three unit disks
centered at `(1/2, 0)`, `(-1/2, 0)`, and `(0, 1/2)`. -/
def qcqp3Disk : ConvexQCQP (Fin 2) Empty (Fin 3) where
  P₀ := !![1, -1; -1, 2]
  b₀ := WithLp.toLp 2 ![1 / 2, -2]
  c₀ := 0
  P₀_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h; apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
    have heq : star v ⬝ᵥ (!![(1 : ℝ), -1; -1, 2] *ᵥ v) = (v 0 - v 1) ^ 2 + (v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [heq]
    rcases hne with h0 | h1
    · by_cases hv1 : v 1 = 0
      · rw [hv1, sub_zero, zero_pow two_ne_zero, add_zero]; exact sq_pos_of_ne_zero h0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv1)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  aEq := isEmptyElim
  dEq := isEmptyElim
  P _ := !![2, 0; 0, 2]
  b j := match j with
    | 0 => WithLp.toLp 2 ![-1, 0]
    | 1 => WithLp.toLp 2 ![1, 0]
    | 2 => WithLp.toLp 2 ![0, -1]
  c _ := -3 / 4
  P_posSemidef _ := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v ↦ ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem qcqp3Disk_formulas (x : EuclideanSpace ℝ (Fin 2)) :
    qcqp3Disk.toConvProgram.obj x =
      (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 - x.ofLp 0 * x.ofLp 1 +
        (1 / 2 : ℝ) * x.ofLp 0 - 2 * x.ofLp 1 ∧
      qcqp3Disk.toConvProgram.ineqCon 0 x = (x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1) ^ 2 - 1 ∧
      qcqp3Disk.toConvProgram.ineqCon 1 x = (x.ofLp 0 + 1 / 2) ^ 2 + (x.ofLp 1) ^ 2 - 1 ∧
      qcqp3Disk.toConvProgram.ineqCon 2 x = (x.ofLp 0) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2 - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [qcqp3Disk, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring)

/-- Slater's condition holds for `qcqp3Disk` at the origin `(0, 0)`. -/
theorem qcqp3Disk_hasSlaterCondition :
    TauCeti.HasSlaterCondition
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Empty, qcqp3Disk.toConvProgram.eqCon i x = 0}
      qcqp3Disk.toConvProgram.ineqCon := by
  rw [TauCeti.hasSlaterCondition_iff]
  refine ⟨0, fun i ↦ i.elim, fun j ↦ ?_⟩
  fin_cases j
  · change qcqp3Disk.toConvProgram.ineqCon 0 0 < 0
    rw [(qcqp3Disk_formulas 0).2.1]; norm_num
  · change qcqp3Disk.toConvProgram.ineqCon 1 0 < 0
    rw [(qcqp3Disk_formulas 0).2.2.1]; norm_num
  · change qcqp3Disk.toConvProgram.ineqCon 2 0 < 0
    rw [(qcqp3Disk_formulas 0).2.2.2]; norm_num

/-- Unconstrained minimizer `x(0) = (1, 3/2)` of `qcqp3Disk` at `ρ = 0`. -/
theorem qcqp3Disk_unconstrainedMin :
    ∀ x : EuclideanSpace ℝ (Fin 2),
      IsMinOn (qcqp3Disk.toConvProgram.exactPenalty 0) Set.univ x ↔
        x = WithLp.toLp 2 ![1, 3 / 2] := by
  have hx0 : WithLp.toLp 2 (-(qcqp3Disk.P₀⁻¹ *ᵥ qcqp3Disk.b₀.ofLp)) =
      WithLp.toLp 2 ![1, 3 / 2] := by
    have hdet : IsUnit qcqp3Disk.P₀.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp qcqp3Disk.P₀_posDef.isUnit
    have hmul : qcqp3Disk.P₀ *ᵥ ![(1 : ℝ), 3 / 2] = -qcqp3Disk.b₀.ofLp := by
      ext i; fin_cases i <;> dsimp <;>
        simp [qcqp3Disk, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    ext k
    have hin := congrArg (qcqp3Disk.P₀⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hin
    change (-(qcqp3Disk.P₀⁻¹ *ᵥ qcqp3Disk.b₀.ofLp)) k = ![1, 3 / 2] k
    exact (congr_fun hin k).symm
  intro x; refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · exact (qcqp3Disk.eq_of_isMinOn_exactPenalty_zero hx).trans hx0
  · rw [h, ← hx0]; exact qcqp3Disk.isMinOn_exactPenalty_zero

/-- Existence and uniqueness of the constrained global minimizer of `qcqp3Disk`. -/
theorem qcqp3Disk_existsUnique_constrainedMin :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      qcqp3Disk.toConvProgram.IsFeasible xStar ∧
        IsMinOn qcqp3Disk.toConvProgram.obj qcqp3Disk.toConvProgram.feasibleSet xStar := by
  have hsub_compact : IsCompact qcqp3Disk.toConvProgram.feasibleSet := by
    have hclosed : IsClosed qcqp3Disk.toConvProgram.feasibleSet := by
      have heq : qcqp3Disk.toConvProgram.feasibleSet =
          ⋂ j : Fin 3,
            {x : EuclideanSpace ℝ (Fin 2) | qcqp3Disk.toConvProgram.ineqCon j x ≤ 0} := by
        ext x; simp [ConvProgram.mem_feasibleSet_iff, ConvProgram.isFeasible_iff]
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_le
        (qcqp3Disk.contDiff_ineqCon j).continuous continuous_const
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hx.2 1
    rw [(qcqp3Disk_formulas x).2.2.1] at h1
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [euclideanSpace_norm_sq_fin2]
      nlinarith [sq_nonneg (x.ofLp 0 + 1 / 2), sq_nonneg (x.ofLp 0 - 1)]
    exact (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)).2
  have hne : qcqp3Disk.toConvProgram.feasibleSet.Nonempty := ⟨0, by
    rw [ConvProgram.mem_feasibleSet_iff, ConvProgram.isFeasible_iff]
    refine ⟨fun i ↦ i.elim, fun j ↦ ?_⟩
    fin_cases j <;> dsimp <;> simp [qcqp3Disk] <;> norm_num⟩
  obtain ⟨xStar, hx_feas, hx_min⟩ :=
    hsub_compact.exists_isMinOn hne qcqp3Disk.contDiff_obj.continuous.continuousOn
  refine ⟨xStar, ⟨hx_feas, hx_min⟩, fun z ⟨hz_feas, hz_min⟩ ↦ ?_⟩
  by_contra hne_z
  have hmid : ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • xStar) ∈ qcqp3Disk.toConvProgram.feasibleSet :=
    qcqp3Disk.isConvexProgram.convex_feasibleSet hz_feas hx_feas (by norm_num) (by norm_num)
      (by norm_num)
  have hlt := qcqp3Disk.strictConvexOn_obj.2 (mem_univ z) (mem_univ xStar) hne_z
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : qcqp3Disk.toConvProgram.obj z ≤ qcqp3Disk.toConvProgram.obj xStar := hz_min hx_feas
  have h2 : qcqp3Disk.toConvProgram.obj xStar ≤
      qcqp3Disk.toConvProgram.obj ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • xStar) := hx_min hmid
  simp only [smul_eq_mul] at hlt; linarith

/-- Exact penalty equivalence above a finite Slater threshold for `qcqp3Disk`. -/
theorem qcqp3Disk_exists_threshold_exactPenalty :
    ∃ ρ₀ ≥ 0, ∀ ρ : ℝ, ρ₀ < ρ → ∀ x : EuclideanSpace ℝ (Fin 2),
      IsMinOn (qcqp3Disk.toConvProgram.exactPenalty ρ) Set.univ x ↔
        qcqp3Disk.toConvProgram.IsFeasible x ∧
          IsMinOn qcqp3Disk.toConvProgram.obj qcqp3Disk.toConvProgram.feasibleSet x := by
  obtain ⟨xStar, hx, _⟩ := qcqp3Disk_existsUnique_constrainedMin
  exact qcqp3Disk.toConvProgram.exists_threshold_exactPenalty_iff_of_slater
    qcqp3Disk.isConvexProgram qcqp3Disk_hasSlaterCondition ⟨xStar, hx⟩

/-- Quantitative proximity of the unique constrained minimizer of `qcqp3Disk` to the three-decimal
approximation `(0.059, 0.829)`. -/
theorem qcqp3Disk_constrainedMin_approx :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      qcqp3Disk.toConvProgram.IsFeasible xStar ∧
        IsMinOn qcqp3Disk.toConvProgram.obj qcqp3Disk.toConvProgram.feasibleSet xStar ∧
        ‖xStar - WithLp.toLp 2 ![(59 / 1000 : ℝ), (829 / 1000 : ℝ)]‖ < (1 / 1000 : ℝ) := by
  obtain ⟨xStar, ⟨hx_feas, hx_min⟩, hx_uniq⟩ := qcqp3Disk_existsUnique_constrainedMin
  let t : ℝ := 10637 / 20000
  let q : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-1 / 2 + (1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]
  have ht_den : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hq_circ : (q.ofLp 0 + 1 / 2) ^ 2 + (q.ofLp 1) ^ 2 = 1 := by
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ht_den.ne']; ring
  have hq_feas : qcqp3Disk.toConvProgram.IsFeasible q := by
    rw [ConvProgram.isFeasible_iff]
    refine ⟨fun i ↦ i.elim, fun j ↦ ?_⟩
    fin_cases j
    · change qcqp3Disk.toConvProgram.ineqCon 0 q ≤ 0
      rw [(qcqp3Disk_formulas q).2.1]; norm_num [q, t]
    · change qcqp3Disk.toConvProgram.ineqCon 1 q ≤ 0
      rw [(qcqp3Disk_formulas q).2.2.1, hq_circ, sub_self]
    · change qcqp3Disk.toConvProgram.ineqCon 2 q ≤ 0
      rw [(qcqp3Disk_formulas q).2.2.2]; norm_num [q, t]
  have hfx : qcqp3Disk.toConvProgram.obj xStar ≤ qcqp3Disk.toConvProgram.obj q := hx_min hq_feas
  let d : EuclideanSpace ℝ (Fin 2) := xStar - q
  have hobj_sub : qcqp3Disk.toConvProgram.obj xStar - qcqp3Disk.toConvProgram.obj q =
      ((qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) ⬝ᵥ d.ofLp) +
        (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (qcqp3Disk.P₀ *ᵥ d.ofLp)) := by
    rw [qcqp3Disk.obj_eq_qpObj_add, qcqp3Disk.obj_eq_qpObj_add, add_sub_add_right_eq_sub]
    have hS : qcqp3Disk.P₀.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qcqp3Disk]
    simpa only [d, WithLp.ofLp_sub] using Optimization.qpObj_sub_eq
      hS qcqp3Disk.b₀.ofLp q.ofLp xStar.ofLp
  have hineq1_sub : qcqp3Disk.toConvProgram.ineqCon 1 xStar -
      qcqp3Disk.toConvProgram.ineqCon 1 q =
      ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) ⬝ᵥ d.ofLp +
        (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (qcqp3Disk.P 1 *ᵥ d.ofLp)) := by
    rw [qcqp3Disk.ineqCon_eq_qpObj_add, qcqp3Disk.ineqCon_eq_qpObj_add, add_sub_add_right_eq_sub]
    have hS : (qcqp3Disk.P 1).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qcqp3Disk]
    simpa only [d, WithLp.ofLp_sub] using Optimization.qpObj_sub_eq
      hS (qcqp3Disk.b 1).ofLp q.ofLp xStar.ofLp
  have h1q : qcqp3Disk.toConvProgram.ineqCon 1 q = 0 := by
    rw [(qcqp3Disk_formulas q).2.2.1, hq_circ, sub_self]
  have h1x : qcqp3Disk.toConvProgram.ineqCon 1 xStar ≤ 0 := hx_feas.2 1
  have hP1_nn : 0 ≤ d.ofLp ⬝ᵥ (qcqp3Disk.P 1 *ᵥ d.ofLp) := by
    simpa using (qcqp3Disk.P_posSemidef 1).dotProduct_mulVec_nonneg d.ofLp
  have hlin1 : ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) ⬝ᵥ d.ofLp ≤ 0 := by linarith
  let μ : ℝ := -((qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) 1) /
    (((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) 1)
  have hμ_pos : 0 < μ := by
    simp only [μ, qcqp3Disk, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, q, t]
    norm_num
  have hres1 : (qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) 1 +
      μ * ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) 1 = 0 := by
    have hden : ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) 1 ≠ 0 := by
      simp only [qcqp3Disk, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, q, t]
      norm_num
    dsimp only [μ]; field_simp [hden]; ring
  have hres0_abs : |(qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) 0 +
      μ * ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) 0| < 1 / 100000 := by
    simp only [μ, qcqp3Disk, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, q, t]
    norm_num
  have hquad_lb : (1 / 6 : ℝ) * ‖d‖ ^ 2 ≤
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (qcqp3Disk.P₀ *ᵥ d.ofLp)) := by
    rw [euclideanSpace_norm_sq_fin2]
    have hP₀ : d.ofLp ⬝ᵥ (qcqp3Disk.P₀ *ᵥ d.ofLp) =
        (d.ofLp 0 - d.ofLp 1) ^ 2 + (d.ofLp 1) ^ 2 := by
      simp [qcqp3Disk, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hP₀]
    nlinarith [sq_nonneg (d.ofLp 0 - (3 / 2 : ℝ) * d.ofLp 1), sq_nonneg (d.ofLp 1)]
  have hcomb : (1 / 6 : ℝ) * ‖d‖ ^ 2 ≤ (1 / 100000 : ℝ) * ‖d‖ := by
    have hdot_le : -(((qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) +
        μ • ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp)) ⬝ᵥ d.ofLp) ≤
        (1 / 100000 : ℝ) * ‖d‖ := by
      rw [dotProduct, Fin.sum_univ_two]
      change -((qcqp3Disk.b₀.ofLp 0 + (qcqp3Disk.P₀ *ᵥ q.ofLp) 0 +
          μ * ((qcqp3Disk.b 1).ofLp 0 + (qcqp3Disk.P 1 *ᵥ q.ofLp) 0)) * d.ofLp 0 +
        ((qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) 1 +
          μ * ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) 1) * d.ofLp 1) ≤
        (1 / 100000 : ℝ) * ‖d‖
      rw [hres1, zero_mul, add_zero]
      have hd0 : |d.ofLp 0| ≤ ‖d‖ := by
        rw [← Real.sqrt_sq (norm_nonneg d), euclideanSpace_norm_sq_fin2]
        calc |d.ofLp 0| = Real.sqrt ((d.ofLp 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((d.ofLp 0) ^ 2 + (d.ofLp 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d.ofLp 1)])
      have hneg := neg_le_abs (((qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) 0 +
          μ * ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) 0) * d.ofLp 0)
      rw [abs_mul] at hneg
      have hbd : |((qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) 0 +
          μ * ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) 0)| * |d.ofLp 0| ≤
          (1 / 100000 : ℝ) * ‖d‖ :=
        mul_le_mul hres0_abs.le hd0 (abs_nonneg _) (by positivity)
      simp only [Pi.add_apply] at hneg hbd
      linarith
    have hsum : (qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) ⬝ᵥ d.ofLp +
        μ * (((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) ⬝ᵥ d.ofLp) +
        (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (qcqp3Disk.P₀ *ᵥ d.ofLp)) ≤ 0 := by
      have hμ_lin : μ * (((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) ⬝ᵥ d.ofLp) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hμ_pos.le hlin1
      linarith
    have hrew : (qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) ⬝ᵥ d.ofLp +
        μ * (((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp) ⬝ᵥ d.ofLp) =
        ((qcqp3Disk.b₀.ofLp + qcqp3Disk.P₀ *ᵥ q.ofLp) +
          μ • ((qcqp3Disk.b 1).ofLp + qcqp3Disk.P 1 *ᵥ q.ofLp)) ⬝ᵥ d.ofLp := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← add_dotProduct]
    rw [hrew] at hsum; linarith
  have hd_bound : ‖d‖ ≤ 6 / 100000 := by
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; norm_num
    · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      nlinarith
  have hq_approx : ‖q - WithLp.toLp 2 ![(59 / 1000 : ℝ), (829 / 1000 : ℝ)]‖ < 3 / 10000 := by
    have hsq : ‖q - WithLp.toLp 2 ![(59 / 1000 : ℝ), (829 / 1000 : ℝ)]‖ ^ 2 <
        (3 / 10000 : ℝ) ^ 2 := by
      rw [euclideanSpace_norm_sq_fin2]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, q, t]
      norm_num
    exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  have hdist : ‖xStar - WithLp.toLp 2 ![(59 / 1000 : ℝ), (829 / 1000 : ℝ)]‖ < (1 / 1000 : ℝ) := by
    have htri := norm_add_le d (q - WithLp.toLp 2 ![(59 / 1000 : ℝ), (829 / 1000 : ℝ)])
    have hvec : d + (q - WithLp.toLp 2 ![(59 / 1000 : ℝ), (829 / 1000 : ℝ)]) =
        xStar - WithLp.toLp 2 ![(59 / 1000 : ℝ), (829 / 1000 : ℝ)] := by simp [d]
    rw [hvec] at htri; linarith
  exact ⟨xStar, ⟨hx_feas, hx_min, hdist⟩, fun z ⟨hz1, hz2, _⟩ ↦ hx_uniq z ⟨hz1, hz2⟩⟩

end QCQP

/-! ### 2. Geometric Programming and Proposition 4.5 (Example 4.4) -/

section GeometricProgramming

/-- On `positiveOrthant ι`, any posynomial equals its exponential reparameterization
`∑ k, c_k exp(α_k ⬝ᵥ coordLog x)`. -/
theorem posynomial_eval_eq_eval_coordExp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : Optimization.Posynomial ι κ) {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι) :
    p.eval x = p.eval (Optimization.coordExp (Optimization.coordLog x)) ∧
      p.eval (Optimization.coordExp (Optimization.coordLog x)) =
        ∑ k : κ, (p.terms k).coeff * Real.exp ((p.terms k).exp ⬝ᵥ Optimization.coordLog x) := by
  refine ⟨by rw [Optimization.coordExp_coordLog hx], ?_⟩
  rw [p.eval_coordExp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.exp_add, Real.exp_log (p.terms k).coeff_pos, mul_comm]

/-- Exact Euclidean gradient formula `∇(p ∘ exp)(y) = ∑ k, c_k exp(α_k ⬝ᵥ y) α_k`. -/
theorem posynomial_gradient_eval_coordExp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : Optimization.Posynomial ι κ) (y : EuclideanSpace ℝ ι) :
    gradient (fun z : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp z.ofLp)) y =
      WithLp.toLp 2 (∑ k : κ,
        ((p.terms k).coeff * Real.exp ((p.terms k).exp ⬝ᵥ y.ofLp)) • (p.terms k).exp) := by
  rw [p.gradient_eval_coordExp_euclidean y]
  ext i
  change (∑ k : κ, (p.terms k).eval (Optimization.coordExp y.ofLp) • (p.terms k).exp) i =
    (∑ k : κ, ((p.terms k).coeff * Real.exp ((p.terms k).exp ⬝ᵥ y.ofLp)) • (p.terms k).exp) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Optimization.Monomial.eval_coordExp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.exp_add, Real.exp_log (p.terms k).coeff_pos]; ring

/-- Exact Hessian matrix `d²(p ∘ exp)(y) = ∑ k, c_k exp(α_k ⬝ᵥ y) α_k α_kᵀ`. -/
theorem posynomial_hessianMatrix_eval_coordExp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : Optimization.Posynomial ι κ) (y : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (fun z : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp z.ofLp))
      y = ∑ k : κ, ((p.terms k).coeff * Real.exp ((p.terms k).exp ⬝ᵥ y.ofLp)) •
        Matrix.of fun i j ↦ (p.terms k).exp i * (p.terms k).exp j := by
  let e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp_grad : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp z.ofLp)) =
      fun z ↦ ∑ k : κ, (p.terms k).eval (Optimization.coordExp z.ofLp) •
        ((Optimization.dotProductCLM (p.terms k).exp).comp e) := by
    ext z d
    have heq_fn : (fun z : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp z.ofLp)) =
        (fun u : ι → ℝ ↦ p.eval (Optimization.coordExp u)) ∘ WithLp.ofLp := rfl
    have hfd := (p.hasFDerivAt_eval_coordExp z.ofLp).comp z e.hasFDerivAt
    rw [heq_fn, hfd.fderiv]
    simp only [Optimization.dotProductCLM_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, sum_dotProduct, smul_dotProduct, e]
  have hsnd : ∀ u v : EuclideanSpace ℝ ι,
      fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦
        p.eval (Optimization.coordExp z.ofLp))) y u v =
          ∑ k : κ, (p.terms k).eval (Optimization.coordExp y.ofLp) *
            ((p.terms k).exp ⬝ᵥ u.ofLp) * ((p.terms k).exp ⬝ᵥ v.ofLp) := fun u v ↦ by
    have hs := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (((p.terms k).hasFDerivAt_eval_coordExp y.ofLp).comp y e.hasFDerivAt).smul_const
        ((Optimization.dotProductCLM (p.terms k).exp).comp e)
    have hfn : (fun z : EuclideanSpace ℝ ι ↦
        ∑ k : κ, ((fun u ↦ (p.terms k).eval (Optimization.coordExp u)) ∘ WithLp.ofLp) z •
          ((Optimization.dotProductCLM (p.terms k).exp).comp e)) =
        fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp z.ofLp)) := by
      rw [hcomp_grad]; rfl
    rw [← hfn, hs.fderiv]
    simp only [Optimization.dotProductCLM_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, e]
    rfl
  ext i j
  rw [Optimization.hessianMatrix_apply, hsnd]
  simp only [Optimization.Monomial.eval_coordExp, EuclideanSpace.single, PiLp.ofLp_single]
  have hrhs : (∑ k : κ, ((p.terms k).coeff * Real.exp ((p.terms k).exp ⬝ᵥ y.ofLp)) •
        Matrix.of fun i j ↦ (p.terms k).exp i * (p.terms k).exp j) i j =
      ∑ k : κ, ((p.terms k).coeff * Real.exp ((p.terms k).exp ⬝ᵥ y.ofLp)) *
        ((p.terms k).exp i * (p.terms k).exp j) := by
    rw [Matrix.sum_apply]; simp [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.exp_add, Real.exp_log (p.terms k).coeff_pos]
  simp only [dotProduct_single, mul_one]; ring

/-- Log-transformed convex program associated with a geometric program `G`. -/
def gpLogConvProgram {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [∀ j, Fintype (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) :
    ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq where
  obj y := Real.log (G.obj.eval (Optimization.coordExp y.ofLp))
  eqCon i y := Real.log ((G.eqCon i).eval (Optimization.coordExp y.ofLp))
  ineqCon j y := Real.log ((G.ineqCon j).eval (Optimization.coordExp y.ofLp))

theorem gpLogConvProgram_def {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [∀ j, Fintype (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) :
    gpLogConvProgram G =
      ⟨fun y ↦ Real.log (G.obj.eval (Optimization.coordExp y.ofLp)),
       fun i y ↦ Real.log ((G.eqCon i).eval (Optimization.coordExp y.ofLp)),
       fun j y ↦ Real.log ((G.ineqCon j).eval (Optimization.coordExp y.ofLp))⟩ := rfl

@[simp, grind =]
theorem gpLogConvProgram_obj {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [∀ j, Fintype (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : EuclideanSpace ℝ ι) :
    (gpLogConvProgram G).obj y = Real.log (G.obj.eval (Optimization.coordExp y.ofLp)) := rfl

@[simp, grind =]
theorem gpLogConvProgram_eqCon {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [∀ j, Fintype (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) (i : ιEq)
    (y : EuclideanSpace ℝ ι) :
    (gpLogConvProgram G).eqCon i y =
      Real.log ((G.eqCon i).eval (Optimization.coordExp y.ofLp)) := rfl

@[simp, grind =]
theorem gpLogConvProgram_ineqCon {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [∀ j, Fintype (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) (j : ιIneq)
    (y : EuclideanSpace ℝ ι) :
    (gpLogConvProgram G).ineqCon j y =
      Real.log ((G.ineqCon j).eval (Optimization.coordExp y.ofLp)) := rfl

private lemma convexOn_euclidean_of_fun {ι : Type*} {f : (ι → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ ι ↦ f y.ofLp) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦ hf.2 (mem_univ x.ofLp) (mem_univ y.ofLp) ha hb hab⟩

/-- `gpLogConvProgram G` is a convex program when objective and inequality posynomials are
nonempty. -/
theorem isConvexProgram_gpLogConvProgram {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [Nonempty κ₀] [∀ j, Fintype (κIneq j)] [∀ j, Nonempty (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) :
    (gpLogConvProgram G).IsConvexProgram := by
  refine ⟨convexOn_euclidean_of_fun G.obj.convexOn_univ_log_eval_coordExp, fun i ↦ ?_, fun j ↦ ?_⟩
  · have heq : ∀ y : EuclideanSpace ℝ ι, (gpLogConvProgram G).eqCon i y =
        Real.log (G.eqCon i).coeff + (G.eqCon i).exp ⬝ᵥ y.ofLp := fun y ↦ by
      rw [gpLogConvProgram_eqCon, (G.eqCon i).log_eval_coordExp, add_comm]
    refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩,
      ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
    · rw [heq, heq, heq]
      have hC : a * Real.log (G.eqCon i).coeff + b * Real.log (G.eqCon i).coeff =
          Real.log (G.eqCon i).coeff := by rw [← add_mul, hab, one_mul]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    · rw [heq, heq, heq]
      have hC : a * Real.log (G.eqCon i).coeff + b * Real.log (G.eqCon i).coeff =
          Real.log (G.eqCon i).coeff := by rw [← add_mul, hab, one_mul]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
  · exact convexOn_euclidean_of_fun (G.ineqCon j).convexOn_univ_log_eval_coordExp

/-- Feasibility equivalence between `gpLogConvProgram G` and `G` under `coordExp`. -/
theorem gpLogConvProgram_isFeasible_iff {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [∀ j, Fintype (κIneq j)] [∀ j, Nonempty (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : EuclideanSpace ℝ ι) :
    (gpLogConvProgram G).IsFeasible y ↔ G.IsFeasible (Optimization.coordExp y.ofLp) := by
  rw [ConvProgram.isFeasible_iff, G.isFeasible_coordExp_iff,
    Optimization.GeometricProgram.isLogFeasible_iff]
  rfl

/-- Optimality equivalence between `gpLogConvProgram G` and `G.IsPrimalOpt (coordExp y.ofLp)`. -/
theorem isMinOn_gpLogConvProgram_iff_isPrimalOpt {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [Nonempty κ₀] [∀ j, Fintype (κIneq j)] [∀ j, Nonempty (κIneq j)]
    (G : Optimization.GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : EuclideanSpace ℝ ι) :
    (gpLogConvProgram G).IsFeasible y ∧
        IsMinOn (gpLogConvProgram G).obj (gpLogConvProgram G).feasibleSet y ↔
      G.IsPrimalOpt (Optimization.coordExp y.ofLp) := by
  rw [G.isPrimalOpt_coordExp_iff, Optimization.GeometricProgram.isLogOpt_iff,
    gpLogConvProgram_isFeasible_iff, G.isFeasible_coordExp_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y' hy' ↦ ?_, fun h y' hy' ↦ ?_⟩
  · exact h ((gpLogConvProgram_isFeasible_iff G (WithLp.toLp 2 y')).mpr
      ((G.isFeasible_coordExp_iff y').mpr hy'))
  · exact h y'.ofLp ((G.isFeasible_coordExp_iff y'.ofLp).mp
      ((gpLogConvProgram_isFeasible_iff G y').mp hy'))

/-- **Strict convexity of transformed posynomials**: on `EuclideanSpace ℝ ι`,
`y ↦ p.eval (coordExp y.ofLp)` is strictly convex iff the exponent vectors span `ι → ℝ`. -/
theorem gp_strictConvexOn_iff_span_eq_top {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : Optimization.Posynomial ι κ) :
    StrictConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp y.ofLp)) ↔
      Submodule.span ℝ (Set.range fun k : κ ↦ (p.terms k).exp) = ⊤ := by
  rw [← p.strictConvexOn_univ_eval_coordExp_iff]
  refine ⟨fun h ↦ ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩,
      fun h ↦ ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩⟩
  · have hc := h.2 (mem_univ (WithLp.toLp 2 x)) (mem_univ (WithLp.toLp 2 y))
      (fun heq ↦ hxy (congrArg WithLp.ofLp heq)) ha hb hab
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using hc
  · exact h.2 (mem_univ x.ofLp) (mem_univ y.ofLp) (fun heq ↦ hxy (WithLp.ofLp_injective _ heq))
      ha hb hab

/-- **Coercivity characterization of transformed posynomials**: equivalence of polar cone `{0}`,
`0 ∈ interior (convexHull S)`, and coercivity of `p ∘ exp` and `log (p ∘ exp)` on
`EuclideanSpace ℝ ι`. -/
theorem gp_coercive_tfae {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (p : Optimization.Posynomial ι κ) :
    List.TFAE
      [ {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0},
        (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp)),
        Tendsto (fun y : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp y.ofLp))
          (cocompact (EuclideanSpace ℝ ι)) atTop,
        Tendsto (fun y : EuclideanSpace ℝ ι ↦ Real.log (p.eval (Optimization.coordExp y.ofLp)))
          (cocompact (EuclideanSpace ℝ ι)) atTop ] := by
  let e := (EuclideanSpace.equiv ι ℝ).toHomeomorph
  have h13 : {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0} ↔
      Tendsto (fun y : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp y.ofLp))
        (cocompact (EuclideanSpace ℝ ι)) atTop := by
    have ht := (p.coercive_tfae.out 1 3 : _ ↔ _)
    rw [ht]; constructor
    · intro h; exact h.comp e.isClosedEmbedding.tendsto_cocompact
    · intro h
      have he : (fun z : ι → ℝ ↦ p.eval (Optimization.coordExp z)) =
          (fun y : EuclideanSpace ℝ ι ↦ p.eval (Optimization.coordExp y.ofLp)) ∘ e.symm := rfl
      rw [he]; exact h.comp e.symm.isClosedEmbedding.tendsto_cocompact
  have h14 : {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0} ↔
      Tendsto (fun y : EuclideanSpace ℝ ι ↦ Real.log (p.eval (Optimization.coordExp y.ofLp)))
        (cocompact (EuclideanSpace ℝ ι)) atTop := by
    have ht := (p.coercive_tfae.out 1 5 : _ ↔ _)
    rw [ht]; constructor
    · intro h; exact h.comp e.isClosedEmbedding.tendsto_cocompact
    · intro h
      have he : (fun z : ι → ℝ ↦ Real.log (p.eval (Optimization.coordExp z))) =
          (fun y : EuclideanSpace ℝ ι ↦ Real.log (p.eval (Optimization.coordExp y.ofLp))) ∘
            e.symm := rfl
      rw [he]; exact h.comp e.symm.isClosedEmbedding.tendsto_cocompact
  tfae_have 1 ↔ 2 := (p.coercive_tfae.out 1 2)
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_finish

private lemma lagrange_sum_sq_diff {κ : Type*} [Fintype κ] (w α : κ → ℝ) :
    (∑ j : κ, w j) * (∑ k : κ, w k * (α k) ^ 2) - (∑ k : κ, w k * α k) ^ 2 =
      (1 / 2 : ℝ) * ∑ j : κ, ∑ k : κ, w j * w k * (α j - α k) ^ 2 := by
  have h1 : ∑ j : κ, ∑ k : κ, w j * w k * (α j) ^ 2 =
      (∑ j : κ, w j) * (∑ k : κ, w k * (α k) ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : κ, ∑ k : κ, w j * w k * (α k) ^ 2 =
      (∑ j : κ, w j) * (∑ k : κ, w k * (α k) ^ 2) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : ∑ j : κ, ∑ k : κ, w j * w k * (2 * α j * α k) = 2 * (∑ k : κ, w k * α k) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit : ∑ j : κ, ∑ k : κ, w j * w k * (α j - α k) ^ 2 =
      ((∑ j : κ, ∑ k : κ, w j * w k * (α j) ^ 2) -
        ∑ j : κ, ∑ k : κ, w j * w k * (2 * α j * α k)) +
        ∑ j : κ, ∑ k : κ, w j * w k * (α k) ^ 2 := by
    have hterm : ∀ j k : κ, w j * w k * (α j - α k) ^ 2 =
        (w j * w k * (α j) ^ 2 - w j * w k * (2 * α j * α k)) +
          w j * w k * (α k) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2, h3]; ring

/-- Strict convexity of `y ↦ Real.log (p.eval (coordExp y.ofLp))` whenever `0 ∈ int(conv S)`. -/
theorem strictConvexOn_log_eval_coordExp_of_zero_mem_interior_convexHull {ι κ : Type*}
    [Fintype ι] [Fintype κ] (p : Optimization.Posynomial ι κ)
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp))) :
    StrictConvexOn ℝ Set.univ
      (fun y : EuclideanSpace ℝ ι ↦ Real.log (p.eval (Optimization.coordExp y.ofLp))) := by
  have hnonempty : Nonempty κ := by
    by_contra hEmp
    have hE : IsEmpty κ := not_nonempty_iff.mp hEmp
    have hcv : convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp) = ∅ := by
      simp [Set.range_eq_empty]
    rw [hcv, interior_empty] at h0
    exact False.elim h0
  have hpol : {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0} :=
    (Optimization.zero_mem_interior_convexHull_iff_polarCone_eq_zero _).mp h0
  let e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ p.eval (Optimization.coordExp y.ofLp)
  have hφ_pos : ∀ y, 0 < φ y :=
    fun y ↦ p.eval_pos (Optimization.coordExp_mem_positiveOrthant y.ofLp)
  have hφ_c : ContDiff ℝ 2 φ := (p.contDiff_eval_coordExp.of_le (by simp)).comp e.contDiff
  have hη_c : ContDiff ℝ 2 (fun y ↦ Real.log (φ y)) :=
    hφ_c.log fun y ↦ (hφ_pos y).ne'
  refine Convex.strictConvexOn_of_hessian_pos isOpen_univ convex_univ
      hη_c.contDiffOn fun y _ v hv ↦ ?_
  have hfd_φ : fderiv ℝ φ = fun z ↦
      ∑ k : κ, (p.terms k).eval (Optimization.coordExp z.ofLp) •
        ((Optimization.dotProductCLM (p.terms k).exp).comp e) := by
    ext z d
    have heq_fn : φ = (fun u : ι → ℝ ↦ p.eval (Optimization.coordExp u)) ∘ WithLp.ofLp := rfl
    have hfd := (p.hasFDerivAt_eval_coordExp z.ofLp).comp z e.hasFDerivAt
    rw [heq_fn, hfd.fderiv]
    simp only [Optimization.dotProductCLM_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, sum_dotProduct, smul_dotProduct, e]
  have hhas_fd2 := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (((p.terms k).hasFDerivAt_eval_coordExp y.ofLp).comp y e.hasFDerivAt).smul_const
      ((Optimization.dotProductCLM (p.terms k).exp).comp e)
  have hfn : (fun z : EuclideanSpace ℝ ι ↦
      ∑ k : κ, ((fun u ↦ (p.terms k).eval (Optimization.coordExp u)) ∘ WithLp.ofLp) z •
        ((Optimization.dotProductCLM (p.terms k).exp).comp e)) = fderiv ℝ φ := by
    rw [hfd_φ]; rfl
  have hhas_fd2' : HasFDerivAt (fderiv ℝ φ) _ y := hfn ▸ hhas_fd2
  have hfd_η : fderiv ℝ (fun z ↦ Real.log (φ z)) = fun z ↦ (φ z)⁻¹ • fderiv ℝ φ z := by
    ext z d
    have hz := ((hφ_c.differentiable (by norm_num) z).hasFDerivAt).log (hφ_pos z).ne'
    rw [hz.fderiv]
  have hφ_at : HasFDerivAt φ (fderiv ℝ φ y) y :=
    (hφ_c.differentiable (by norm_num) y).hasFDerivAt
  have hfn_η : ((fun x ↦ x⁻¹) ∘ φ) • fderiv ℝ φ = fderiv ℝ (fun z ↦ Real.log (φ z)) := by
    rw [hfd_η]; rfl
  have hhas_η2 := hfn_η ▸ ((hasDerivAt_inv (hφ_pos y).ne').comp_hasFDerivAt y hφ_at).smul
    hhas_fd2'
  have hv_eval : fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (φ z))) y v v =
      (φ y * fderiv ℝ (fderiv ℝ φ) y v v - (fderiv ℝ φ y v) ^ 2) / (φ y) ^ 2 := by
    rw [hhas_η2.fderiv, hhas_fd2'.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
      smul_eq_mul]
    have hne : φ y ≠ 0 := (hφ_pos y).ne'
    field_simp [hne]; ring
  rw [hv_eval]
  refine div_pos ?_ (sq_pos_of_ne_zero (hφ_pos y).ne')
  let w : κ → ℝ := fun k ↦ (p.terms k).eval (Optimization.coordExp y.ofLp)
  let α : κ → ℝ := fun k ↦ (p.terms k).exp ⬝ᵥ v.ofLp
  have hφ_sum : φ y = ∑ j : κ, w j := Optimization.Posynomial.eval_def p _
  have hfd1_sum : fderiv ℝ φ y v = ∑ k : κ, w k * α k := by
    rw [hfd_φ]
    simp only [Optimization.dotProductCLM_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, w, α, e]
    rfl
  have hfd2_sum : fderiv ℝ (fderiv ℝ φ) y v v = ∑ k : κ, w k * (α k) ^ 2 := by
    rw [hhas_fd2'.fderiv]
    simp only [Optimization.dotProductCLM_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, w, α, e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change w k * α k * α k = w k * (α k) ^ 2
    rw [mul_assoc, ← sq]
  rw [hφ_sum, hfd1_sum, hfd2_sum, lagrange_sum_sq_diff]
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective _ h)
  have hj : ∃ j : κ, 0 < α j := by
    by_contra! hj; have hmem : v.ofLp ∈ {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} :=
      fun k ↦ by simpa [α, dotProduct_comm] using hj k
    rw [hpol] at hmem; exact hv' hmem
  have hk : ∃ k : κ, α k < 0 := by
    by_contra! hk; have hmem : -v.ofLp ∈ {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} :=
      fun k ↦ by simpa [α, dotProduct_comm, neg_dotProduct] using hk k
    rw [hpol, Set.mem_singleton_iff, neg_eq_zero] at hmem; exact hv' hmem
  obtain ⟨j₀, hj₀⟩ := hj; obtain ⟨k₀, hk₀⟩ := hk
  have hw_pos : ∀ k, 0 < w k :=
    fun k ↦ (p.terms k).eval_pos (Optimization.coordExp_mem_positiveOrthant _)
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (hw_pos j).le (hw_pos k).le) (sq_nonneg _)) ⟨j₀, Finset.mem_univ j₀,
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (mul_nonneg (hw_pos j₀).le (hw_pos k).le)
      (sq_nonneg _)) ⟨k₀, Finset.mem_univ k₀, mul_pos (mul_pos (hw_pos j₀) (hw_pos k₀))
      (sq_pos_of_ne_zero (by linarith))⟩⟩)

/-- Coordinatewise chain rule along the log-space GP path:
`d/dρ (x_i(ρ)) = x_i(ρ) * dy_i(ρ)/dρ`. -/
theorem hasDerivAt_coordExp_coord {ι : Type*} {y : ℝ → EuclideanSpace ℝ ι}
    {dy : EuclideanSpace ℝ ι} {ρ₀ : ℝ} {i : ι}
    (hy : HasDerivAt (fun ρ ↦ (y ρ).ofLp i) (dy.ofLp i) ρ₀) :
    HasDerivAt (fun ρ ↦ Optimization.coordExp (y ρ).ofLp i)
      (Optimization.coordExp (y ρ₀).ofLp i * dy.ofLp i) ρ₀ :=
  ((Real.hasDerivAt_exp ((y ρ₀).ofLp i)).comp ρ₀ hy).congr_deriv
    (by simp [Optimization.coordExp_apply, mul_comm])

/-- Chain rule along a log-space GP solution path `y : ℝ → EuclideanSpace ℝ (Fin n)`:
`d/dρ (x_i(ρ)) = x_i(ρ) * dy_i(ρ)/dρ`. -/
theorem hasDerivAt_coordExp_path {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {dy : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ} (hy : HasDerivAt y dy ρ₀) (i : Fin n) :
    HasDerivAt (fun ρ ↦ Optimization.coordExp (y ρ).ofLp i)
      (Optimization.coordExp (y ρ₀).ofLp i * dy.ofLp i) ρ₀ := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact hasDerivAt_coordExp_coord (proj.hasFDerivAt.comp_hasDerivAt ρ₀ hy)

/-- Continuity of the primal GP path `x(ρ) = coordExp (y ρ).ofLp` when `y` is continuous. -/
theorem continuousOn_coordExp_path {ι : Type*} [Finite ι] {y : ℝ → EuclideanSpace ℝ ι}
    {s : Set ℝ} (hy : ContinuousOn y s) :
    ContinuousOn (fun ρ ↦ Optimization.coordExp (y ρ).ofLp) s := by
  have := Fintype.ofFinite ι
  rw [continuousOn_pi]; intro i
  let proj : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
      (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact Real.continuous_exp.comp_continuousOn (proj.continuous.comp_continuousOn hy)

/-- Two-variable geometric programming benchmark:
`min x₀⁻³ + 3 x₀⁻¹ x₁⁻² + x₀ x₁` subject to `(1/6) x₀^(1/2) + (2/3) x₁ ≤ 1`, `x₀ > 0, x₁ > 0`. -/
def gpToy : Optimization.GeometricProgram (Fin 2) (Fin 3) Empty (Fin 1) (fun _ ↦ Fin 2) where
  obj := Optimization.coercivePosynomialFin2
  eqCon := isEmptyElim
  ineqCon _ := ⟨![⟨1 / 6, by norm_num, ![1 / 2, 0]⟩, ⟨2 / 3, by norm_num, ![0, 1]⟩]⟩

theorem gpToy_def :
    gpToy = ⟨Optimization.coercivePosynomialFin2, isEmptyElim,
      fun _ ↦ ⟨![⟨1 / 6, by norm_num, ![1 / 2, 0]⟩, ⟨2 / 3, by norm_num, ![0, 1]⟩]⟩⟩ := rfl

theorem gpToy_formulas (x : Fin 2 → ℝ) :
    gpToy.obj.eval x = x 0 ^ (-3 : ℝ) + 3 * x 0 ^ (-1 : ℝ) * x 1 ^ (-2 : ℝ) + x 0 * x 1 ∧
      (gpToy.ineqCon 0).eval x = (1 / 6 : ℝ) * x 0 ^ (1 / 2 : ℝ) + (2 / 3 : ℝ) * x 1 := by
  rw [gpToy_def]
  change (Optimization.coercivePosynomialFin2).eval x = _ ∧
      (Optimization.Posynomial.mk ![⟨1 / 6, by norm_num, ![1 / 2, 0]⟩,
        ⟨2 / 3, by norm_num, ![0, 1]⟩]).eval x = _
  simp only [Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.prod_univ_two]
  constructor
  · have h0 : Optimization.coercivePosynomialFin2.terms 0 = ⟨1, zero_lt_one, ![-3, 0]⟩ := rfl
    have h1 : Optimization.coercivePosynomialFin2.terms 1 = ⟨3, by norm_num, ![-1, -2]⟩ := rfl
    have h2 : Optimization.coercivePosynomialFin2.terms 2 = ⟨1, zero_lt_one, ![1, 1]⟩ := rfl
    rw [h0, h1, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one, one_mul,
      mul_one]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one, one_mul,
      mul_one]

/-- `gpToy.obj` is strictly convex and coercive in log-coordinates (`y` and `log f(y)`). -/
theorem gpToy_strictConvex_and_coercive :
    StrictConvexOn ℝ Set.univ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ gpToy.obj.eval (Optimization.coordExp y.ofLp)) ∧
      StrictConvexOn ℝ Set.univ (gpLogConvProgram gpToy).obj ∧
      Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ gpToy.obj.eval (Optimization.coordExp y.ofLp))
        (cocompact (EuclideanSpace ℝ (Fin 2))) atTop ∧
      Tendsto (gpLogConvProgram gpToy).obj (cocompact (EuclideanSpace ℝ (Fin 2))) atTop := by
  have hw := Optimization.exists_coercive_strictConvex_posynomial_fin2
  have h0 : (0 : Fin 2 → ℝ) ∈
      interior (convexHull ℝ (Set.range fun k : Fin 3 ↦ (gpToy.obj.terms k).exp)) := hw.2.1
  have hspan : Submodule.span ℝ (Set.range fun k : Fin 3 ↦ (gpToy.obj.terms k).exp) = ⊤ :=
    hw.2.2.1
  refine ⟨(gp_strictConvexOn_iff_span_eq_top gpToy.obj).mpr hspan,
    strictConvexOn_log_eval_coordExp_of_zero_mem_interior_convexHull gpToy.obj h0,
    ((gp_coercive_tfae gpToy.obj).out 2 3).mp h0,
    ((gp_coercive_tfae gpToy.obj).out 2 4).mp h0⟩

/-- Unconstrained global minimum of `gpToy` at `y(0) = ((1/5) ln 6, (1/5) ln 6)` and
`x(0) = (6^(1/5), 6^(1/5))`. -/
theorem gpToy_unconstrainedMin :
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 6 / 5, Real.log 6 / 5]
    (∀ y : EuclideanSpace ℝ (Fin 2),
      IsMinOn ((gpLogConvProgram gpToy).exactPenalty 0) Set.univ y ↔ y = y₀) ∧
      Optimization.coordExp y₀.ofLp = ![6 ^ (1 / 5 : ℝ), 6 ^ (1 / 5 : ℝ)] := by
  intro y₀
  obtain ⟨_, _, _, _, _, _, hmin_y, _, _⟩ :=
    Optimization.exists_coercive_strictConvex_posynomial_fin2
  have hy_min : IsMinOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      gpToy.obj.eval (Optimization.coordExp y.ofLp)) Set.univ y₀ :=
    fun y _ ↦ hmin_y (mem_univ y.ofLp)
  have hy_log : IsMinOn ((gpLogConvProgram gpToy).exactPenalty 0) Set.univ y₀ := by
    intro y _
    change (gpLogConvProgram gpToy).exactPenalty 0 y₀ ≤ (gpLogConvProgram gpToy).exactPenalty 0 y
    rw [ConvProgram.exactPenalty_zero, ConvProgram.exactPenalty_zero, gpLogConvProgram_obj,
      gpLogConvProgram_obj]
    exact Real.log_le_log (gpToy.obj.eval_pos (Optimization.coordExp_mem_positiveOrthant _))
      (hy_min (mem_univ y))
  have hsc0 : StrictConvexOn ℝ Set.univ ((gpLogConvProgram gpToy).exactPenalty 0) :=
    ConvProgram.strictConvexOn_exactPenalty_of_strictConvexOn _
      gpToy_strictConvex_and_coercive.2.1
      (fun i ↦ i.elim) (fun j ↦ (isConvexProgram_gpLogConvProgram gpToy).2.2 j) le_rfl
  refine ⟨fun y ↦ ⟨fun hy ↦ hsc0.eq_of_isMinOn hy hy_log (mem_univ y) (mem_univ y₀),
      fun h ↦ h ▸ hy_log⟩, ?_⟩
  ext i; fin_cases i <;>
    simp [y₀, Optimization.coordExp_apply,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6)] <;>
    ring_nf

/-- Slater's constraint qualification holds for `gpLogConvProgram gpToy` at `y = 0`
(`x = (1, 1)`). -/
theorem gpToy_hasSlaterCondition :
    TauCeti.HasSlaterCondition
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Empty, (gpLogConvProgram gpToy).eqCon i y = 0}
      (gpLogConvProgram gpToy).ineqCon := by
  rw [TauCeti.hasSlaterCondition_iff]
  refine ⟨0, fun i ↦ i.elim, fun j ↦ ?_⟩
  fin_cases j; dsimp; simp only [Optimization.coordExp_zero]
  have hval : (gpToy.ineqCon 0).eval (1 : Fin 2 → ℝ) = (5 / 6 : ℝ) := by
    change (gpToy.ineqCon 0).eval (fun _ ↦ (1 : ℝ)) = 5 / 6
    rw [(gpToy_formulas _).2]; norm_num
  change Real.log ((gpToy.ineqCon 0).eval 1) < 0
  rw [hval]; exact Real.log_neg (by norm_num) (by norm_num)

/-- Existence, uniqueness, and continuity of the exact-penalty solution path `y(ρ)` (and primal
path `x(ρ) = coordExp (y ρ).ofLp`), plus existence and uniqueness of the constrained minimizer for
`gpToy`. -/
theorem gpToy_existsUnique_solutionPath_and_constrainedMin :
    (∀ ρ ≥ 0, ∃! y : EuclideanSpace ℝ (Fin 2),
      IsMinOn ((gpLogConvProgram gpToy).exactPenalty ρ) Set.univ y) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ ρ ≥ 0, IsMinOn ((gpLogConvProgram gpToy).exactPenalty ρ) Set.univ (y ρ)) →
          ContinuousOn y (Set.Ici 0) ∧
          ContinuousOn (fun ρ ↦ Optimization.coordExp (y ρ).ofLp) (Set.Ici 0)) ∧
      (∃! xStar : Fin 2 → ℝ, gpToy.IsPrimalOpt xStar) ∧
      (∃ ρ₀ ≥ 0, ∀ ρ : ℝ, ρ₀ < ρ → ∀ y : EuclideanSpace ℝ (Fin 2),
        IsMinOn ((gpLogConvProgram gpToy).exactPenalty ρ) Set.univ y ↔
          gpToy.IsPrimalOpt (Optimization.coordExp y.ofLp)) := by
  have hP := isConvexProgram_gpLogConvProgram gpToy
  have hstrict : ∀ ρ ≥ 0, StrictConvexOn ℝ Set.univ ((gpLogConvProgram gpToy).exactPenalty ρ) :=
    fun ρ hρ ↦ ConvProgram.strictConvexOn_exactPenalty_of_strictConvexOn _
      gpToy_strictConvex_and_coercive.2.1 (fun i ↦ i.elim) hP.2.2 hρ
  have hcoerc : ∀ ρ ≥ 0, Tendsto ((gpLogConvProgram gpToy).exactPenalty ρ)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop := fun ρ hρ ↦
    ConvProgram.isCoercive_exactPenalty_of_isCoercive_obj _ hρ gpToy_strictConvex_and_coercive.2.2.2
  have hex : ∀ ρ ≥ 0, ∃! y : EuclideanSpace ℝ (Fin 2),
      IsMinOn ((gpLogConvProgram gpToy).exactPenalty ρ) Set.univ y := fun ρ hρ ↦ by
    simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
      existsUnique_isMinOn_penalized (g := (gpLogConvProgram gpToy).eqCon)
        (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ)) isEmptyElim
        (fun j ↦ continuousOn_univ.mp ((hP.2.2 j).continuousOn isOpen_univ))
        (by simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
          hstrict ρ hρ)
        (by simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
          hcoerc ρ hρ)
  have hcont : ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ ρ ≥ 0, IsMinOn ((gpLogConvProgram gpToy).exactPenalty ρ) Set.univ (y ρ)) →
        ContinuousOn y (Set.Ici 0) ∧
        ContinuousOn (fun ρ ↦ Optimization.coordExp (y ρ).ofLp) (Set.Ici 0) := fun y hy ↦ by
    have hc : ContinuousOn y (Set.Ici 0) :=
      Papers.arxiv_1201_3593.continuousOn_solutionPath_Ici
        (g := (gpLogConvProgram gpToy).eqCon) (h := (gpLogConvProgram gpToy).ineqCon)
        (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ)) isEmptyElim
        (fun j ↦ continuousOn_univ.mp ((hP.2.2 j).continuousOn isOpen_univ))
        gpToy_strictConvex_and_coercive.2.2.2
        (fun ρ hρ ↦ by simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero,
          add_zero] using hstrict ρ hρ)
        (fun ρ hρ ↦ by simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero,
          add_zero] using hy ρ hρ)
    exact ⟨hc, continuousOn_coordExp_path hc⟩
  have hfeas0 : (gpLogConvProgram gpToy).IsFeasible 0 := by
    rw [ConvProgram.isFeasible_iff]; refine ⟨fun i ↦ i.elim, fun j ↦ ?_⟩
    fin_cases j; dsimp; simp only [Optimization.coordExp_zero]
    have hval : (gpToy.ineqCon 0).eval (1 : Fin 2 → ℝ) = (5 / 6 : ℝ) := by
      change (gpToy.ineqCon 0).eval (fun _ ↦ (1 : ℝ)) = 5 / 6
      rw [(gpToy_formulas _).2]; norm_num
    change Real.log ((gpToy.ineqCon 0).eval 1) ≤ 0
    rw [hval]; exact (Real.log_neg (by norm_num) (by norm_num)).le
  have hsub_compact : IsCompact ((gpLogConvProgram gpToy).feasibleSet ∩
      {y : EuclideanSpace ℝ (Fin 2) |
        (gpLogConvProgram gpToy).obj y ≤ (gpLogConvProgram gpToy).obj 0}) := by
    have hsub : IsCompact {y : EuclideanSpace ℝ (Fin 2) |
        (gpLogConvProgram gpToy).obj y ≤ (gpLogConvProgram gpToy).obj 0} := by
      let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph
      have h0 : (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : Fin 3 ↦
          (gpToy.obj.terms k).exp)) :=
        Optimization.exists_coercive_strictConvex_posynomial_fin2.2.1
      have hc := gpToy.obj.isCompact_sublevel_log_eval_coordExp_of_zero_mem_interior_convexHull h0
        ((gpLogConvProgram gpToy).obj 0)
      exact e.symm.isCompact_preimage.mpr hc
    have hclosed : IsClosed (gpLogConvProgram gpToy).feasibleSet := by
      have heq : (gpLogConvProgram gpToy).feasibleSet =
          ⋂ j : Fin 1,
            {y : EuclideanSpace ℝ (Fin 2) | (gpLogConvProgram gpToy).ineqCon j y ≤ 0} := by
        ext y; simp [ConvProgram.mem_feasibleSet_iff, ConvProgram.isFeasible_iff]
      rw [heq]; exact isClosed_iInter fun j ↦ isClosed_le
        (continuousOn_univ.mp ((hP.2.2 j).continuousOn isOpen_univ)) continuous_const
    exact hsub.of_isClosed_subset (hclosed.inter (isClosed_le
      (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ)) continuous_const))
      Set.inter_subset_right
  obtain ⟨yStar, hy_mem, hy_min⟩ := hsub_compact.exists_isMinOn
    ⟨0, ⟨hfeas0, Set.mem_ofPred.mpr le_rfl⟩⟩
    (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ)).continuousOn
  have hy_opt : IsMinOn (gpLogConvProgram gpToy).obj (gpLogConvProgram gpToy).feasibleSet yStar :=
    fun z hz ↦ by
      by_cases hzle : (gpLogConvProgram gpToy).obj z ≤ (gpLogConvProgram gpToy).obj 0
      · exact hy_min ⟨hz, Set.mem_ofPred.mpr hzle⟩
      · push Not at hzle
        exact (hy_min ⟨hfeas0, Set.mem_ofPred.mpr le_rfl⟩).trans hzle.le
  have hy_uniq : ∀ y, (gpLogConvProgram gpToy).IsFeasible y →
      IsMinOn (gpLogConvProgram gpToy).obj (gpLogConvProgram gpToy).feasibleSet y → y = yStar := by
    intro y hyf hym; by_contra hne
    have hmid : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • yStar) ∈ (gpLogConvProgram gpToy).feasibleSet :=
      hP.convex_feasibleSet hyf hy_mem.1 (by norm_num) (by norm_num) (by norm_num)
    have hlt := gpToy_strictConvex_and_coercive.2.1.2 (mem_univ y) (mem_univ yStar) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h1 : (gpLogConvProgram gpToy).obj y ≤ (gpLogConvProgram gpToy).obj yStar := hym hy_mem.1
    have h2 : (gpLogConvProgram gpToy).obj yStar ≤
        (gpLogConvProgram gpToy).obj ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • yStar) := hy_opt hmid
    simp only [smul_eq_mul] at hlt; linarith
  have hx_uniq : ∃! xStar : Fin 2 → ℝ, gpToy.IsPrimalOpt xStar := by
    refine ⟨Optimization.coordExp yStar.ofLp,
      (isMinOn_gpLogConvProgram_iff_isPrimalOpt gpToy yStar).mp ⟨hy_mem.1, hy_opt⟩,
      fun x hx ↦ ?_⟩
    have hxpos : x ∈ Optimization.positiveOrthant (Fin 2) := hx.1.1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Optimization.coordLog x)
    have hyx : Optimization.coordExp y.ofLp = x := Optimization.coordExp_coordLog hxpos
    have hy_opt' := (isMinOn_gpLogConvProgram_iff_isPrimalOpt gpToy y).mpr (hyx ▸ hx)
    rw [← hyx, hy_uniq y hy_opt'.1 hy_opt'.2]
  obtain ⟨ρ₀, hρ₀, hthresh⟩ := (gpLogConvProgram gpToy).exists_threshold_exactPenalty_iff_of_slater
    hP gpToy_hasSlaterCondition ⟨yStar, hy_mem.1, hy_opt⟩
  refine ⟨hex, hcont, hx_uniq, ρ₀, hρ₀, fun ρ hρ y ↦ ?_⟩
  rw [hthresh ρ hρ y, isMinOn_gpLogConvProgram_iff_isPrimalOpt]

end GeometricProgramming

end arxiv_1201_3593

end Papers

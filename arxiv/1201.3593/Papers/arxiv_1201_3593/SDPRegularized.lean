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

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1201_3593.PathAlgorithm
public import Papers.arxiv_1201_3593.SDPDuplication

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Frobenius-Regularized SDP Surrogate, Initiation, and Path Continuity

Formalization under standard Lean axioms of the Frobenius-regularized semidefinite programming
surrogate in Section 4, Example 4.6 (lines 608–617) of Hua Zhou and Kenneth Lange, *Path
Following in the Exact Penalty Method of Convex Programming* (`arXiv:1201.3593`).

## Main declarations

- `sdpRegObj`, `sdpRegObj_def`, `sdpRegObj_apply`, `sdpRegObj_eq_duplication`,
  `sdpRegConvProgram`, `sdpRegConvProgram_isConvexProgram`, `sdpRegPenalty`, `contDiff_sdpRegObj`,
  `hasGradientAt_sdpRegObj`, `gradient_sdpRegObj`, `hessianMatrix_sdpRegObj`,
  `posDef_hessianMatrix_sdpRegObj`, `convexOn_sdpRegObj`, `strictConvexOn_sdpRegObj`,
  `coercive_sdpRegObj`.
- `isMinOn_sdpRegObj_iff_eq_neg_inv_smul`, `isMinOn_sdpRegPenalty_zero_iff`,
  `existsUnique_isMinOn_sdpRegPenalty`, `continuousOn_sdpRegPath_Ici`.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4, Example 4.6
(lines 608–617).

-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix

namespace Papers.arxiv_1201_3593

/-! ### 1. Frobenius-Regularized SDP Surrogate, Initiation, and Path Continuity -/

section FrobeniusRegularizedSDP

/-- Frobenius-regularized SDP surrogate objective
`tr(C X(x)) + (ε / 2) ‖X(x)‖_F²` in lower-triangular coordinates. -/
def sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) : ℝ :=
  (C * symmOfLowerTriVec x.ofLp).trace + (ε / 2) * frobeniusNormSq (symmOfLowerTriVec x.ofLp)

/-- Definitional unfolding of `sdpRegObj`. -/
theorem sdpRegObj_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    sdpRegObj C ε = fun x ↦ (C * symmOfLowerTriVec x.ofLp).trace +
      (ε / 2) * frobeniusNormSq (symmOfLowerTriVec x.ofLp) := rfl

@[simp, grind =] theorem sdpRegObj_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    sdpRegObj C ε x = (C * symmOfLowerTriVec x.ofLp).trace +
      (ε / 2) * frobeniusNormSq (symmOfLowerTriVec x.ofLp) := rfl

/-- Duplication-matrix expression `sdpRegObj C ε x = vec(C)ᵀ D x + (ε / 2) xᵀ Dᵀ D x`. -/
theorem sdpRegObj_eq_duplication {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    sdpRegObj C ε x = matrixVec C ⬝ᵥ (duplicationMatrix n *ᵥ x.ofLp) +
      (ε / 2) * (x.ofLp ⬝ᵥ (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ x.ofLp)) := by
  rw [sdpRegObj_apply, trace_mul_symmOfLowerTriVec_eq_dotProduct,
    frobeniusNormSq_symmOfLowerTriVec_eq_quadForm]

/-- Frobenius-regularized SDP formulated as a `ConvProgram` in lower-triangular coordinates. -/
def sdpRegConvProgram {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ) :
    ConvProgram (EuclideanSpace ℝ (LowerTriIndex n)) (Fin p) (Fin 1) where
  obj := sdpRegObj C ε
  eqCon i x := (A i * symmOfLowerTriVec x.ofLp).trace - b i
  ineqCon _ x := -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)

@[simp, grind =] theorem sdpRegConvProgram_obj {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ) :
    (sdpRegConvProgram C A b ε).obj = sdpRegObj C ε := rfl

@[simp, grind =] theorem sdpRegConvProgram_eqCon {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ) (i : Fin p)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (sdpRegConvProgram C A b ε).eqCon i x = (A i * symmOfLowerTriVec x.ofLp).trace - b i := rfl

@[simp, grind =] theorem sdpRegConvProgram_ineqCon {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ) (j : Fin 1)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (sdpRegConvProgram C A b ε).ineqCon j x =
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp) := rfl

/-- Exact penalty surrogate `\mathcal{E}_ρ(x)` for the regularized SDP with schedule `ε(ρ)`. -/
def sdpRegPenalty {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) : ℝ :=
  (sdpRegConvProgram C A b (ε ρ)).exactPenalty ρ x

theorem sdpRegPenalty_def {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ → ℝ) :
    sdpRegPenalty C A b ε = fun ρ x ↦ (sdpRegConvProgram C A b (ε ρ)).exactPenalty ρ x := rfl

@[simp, grind =] theorem sdpRegPenalty_apply {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    sdpRegPenalty C A b ε ρ x = (sdpRegConvProgram C A b (ε ρ)).exactPenalty ρ x := rfl

private def diagWeight (n : ℕ) (ij : LowerTriIndex n) : ℝ :=
  if ij.1.1 = ij.1.2 then 1 else 2

private lemma one_le_diagWeight {n : ℕ} (ij : LowerTriIndex n) : 1 ≤ diagWeight n ij := by
  dsimp [diagWeight]; split_ifs <;> norm_num

private lemma dupT_mul_dup_mulVec {n : ℕ} (v : LowerTriIndex n → ℝ) (ij : LowerTriIndex n) :
    (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ v) ij = diagWeight n ij * v ij := by
  rw [duplicationMatrix_transpose_mul_self, Matrix.mulVec_diagonal]
  rfl

private lemma sdpRegObj_coord_sum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    sdpRegObj C ε x =
      (∑ ij : LowerTriIndex n,
        ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * x.ofLp ij) +
        (ε / 2) * ∑ ij : LowerTriIndex n, diagWeight n ij * (x.ofLp ij) ^ 2 := by
  rw [sdpRegObj_eq_duplication, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  congr 1
  congr 1
  rw [dotProduct]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [dupT_mul_dup_mulVec]; ring

private noncomputable def coordProj {n : ℕ} (ij : LowerTriIndex n) :
    EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ij).comp
    (EuclideanSpace.equiv (LowerTriIndex n) ℝ).toContinuousLinearMap

private lemma coordProj_apply {n : ℕ} (ij : LowerTriIndex n)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) : coordProj ij x = x.ofLp ij := rfl

/-- Analytic (`C^ω`) smoothness of `sdpRegObj C ε`. -/
theorem contDiff_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    ContDiff ℝ (ω : ℕ∞ω) (sdpRegObj C ε) := by
  have hfn : sdpRegObj C ε = fun x ↦
      (∑ ij : LowerTriIndex n, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * coordProj ij x) +
        (ε / 2) * ∑ ij : LowerTriIndex n, diagWeight n ij * (coordProj ij x) ^ 2 :=
    funext fun x ↦ sdpRegObj_coord_sum C ε x
  rw [hfn]
  refine (ContDiff.sum fun ij _ ↦ contDiff_const.mul (coordProj ij).contDiff).add ?_
  exact contDiff_const.mul (ContDiff.sum fun ij _ ↦
    contDiff_const.mul ((coordProj ij).contDiff.pow 2))

private noncomputable def sdpRegFDeriv {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    StrongDual ℝ (EuclideanSpace ℝ (LowerTriIndex n)) :=
  ∑ ij : LowerTriIndex n,
    (((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij + ε * diagWeight n ij * x.ofLp ij) •
      coordProj ij

private lemma hasFDerivAt_sq_coordProj {n : ℕ} (ij : LowerTriIndex n)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    HasFDerivAt (fun y ↦ (coordProj ij y) ^ 2) ((2 * coordProj ij x) • coordProj ij) x := by
  have hm := ((coordProj ij).hasFDerivAt (x := x)).fun_mul ((coordProj ij).hasFDerivAt (x := x))
  have hfn : (fun y ↦ coordProj ij y * coordProj ij y) = fun y ↦ (coordProj ij y) ^ 2 :=
    funext fun y ↦ (sq _).symm
  have hder : coordProj ij x • coordProj ij + coordProj ij x • coordProj ij =
      (2 * coordProj ij x) • coordProj ij := by
    ext d; simp [smul_eq_mul]; ring
  rw [hfn, hder] at hm
  exact hm

private lemma hasFDerivAt_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    HasFDerivAt (sdpRegObj C ε) (sdpRegFDeriv C ε x) x := by
  have hfn : sdpRegObj C ε = fun y ↦
      (∑ ij : LowerTriIndex n, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * coordProj ij y) +
        (ε / 2) * ∑ ij : LowerTriIndex n, diagWeight n ij * (coordProj ij y) ^ 2 :=
    funext fun y ↦ sdpRegObj_coord_sum C ε y
  have h1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
        ∑ ij : LowerTriIndex n, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * coordProj ij y)
      (∑ ij : LowerTriIndex n,
        ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij • coordProj ij) x :=
    HasFDerivAt.fun_sum fun ij _ ↦ ((coordProj ij).hasFDerivAt.const_mul _)
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
        (ε / 2) * ∑ ij : LowerTriIndex n, diagWeight n ij * (coordProj ij y) ^ 2)
      ((ε / 2) • ∑ ij : LowerTriIndex n,
        diagWeight n ij • ((2 * coordProj ij x) • coordProj ij)) x :=
    (HasFDerivAt.fun_sum fun ij _ ↦
      ((hasFDerivAt_sq_coordProj ij x).const_mul _)).const_mul _
  have hder : (∑ ij : LowerTriIndex n, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij • coordProj ij) +
      (ε / 2) • ∑ ij : LowerTriIndex n, diagWeight n ij • ((2 * coordProj ij x) • coordProj ij) =
      sdpRegFDeriv C ε x := by
    ext d
    simp only [sdpRegFDeriv, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      add_apply, smul_eq_mul, coordProj_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    ring
  rw [hfn, ← hder]
  exact h1.add h2

/-- Exact gradient witness for `sdpRegObj C ε`. -/
theorem hasGradientAt_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    HasGradientAt (sdpRegObj C ε)
      (WithLp.toLp 2 ((duplicationMatrix n)ᵀ *ᵥ matrixVec C +
        ε • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ x.ofLp))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_sdpRegObj C ε x).congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [sdpRegFDeriv, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, coordProj_apply, RCLike.inner_apply, conj_trivial, Pi.add_apply,
    dupT_mul_dup_mulVec]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  ring

/-- Exact gradient formula `∇(sdpRegObj C ε)(x) = Dᵀ vec(C) + ε Dᵀ D x`. -/
theorem gradient_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (gradient (sdpRegObj C ε) x).ofLp =
      (duplicationMatrix n)ᵀ *ᵥ matrixVec C +
        ε • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ x.ofLp) := by
  rw [(hasGradientAt_sdpRegObj C ε x).gradient]

/-- Exact Hessian matrix `H(sdpRegObj C ε)(x) = ε • (Dᵀ * D)`. -/
theorem hessianMatrix_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    Optimization.hessianMatrix (sdpRegObj C ε) x =
      ε • ((duplicationMatrix n)ᵀ * duplicationMatrix n) := by
  let L0 : StrongDual ℝ (EuclideanSpace ℝ (LowerTriIndex n)) :=
    ∑ ij : LowerTriIndex n, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij • coordProj ij
  let B : EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (LowerTriIndex n)) :=
    ({ toFun := fun y ↦ ∑ ij : LowerTriIndex n, (ε * diagWeight n ij * y.ofLp ij) • coordProj ij
       map_add' := fun y z ↦ by
         ext d; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
           smul_eq_mul, WithLp.ofLp_add, Pi.add_apply, add_apply]
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun ij _ ↦ ?_; ring
       map_smul' := fun c y ↦ by
         ext d; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
           smul_eq_mul, WithLp.ofLp_smul, RingHom.id_apply, Finset.mul_sum]
         refine Finset.sum_congr rfl fun ij _ ↦ ?_; ring } :
      EuclideanSpace ℝ (LowerTriIndex n) →ₗ[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (LowerTriIndex n))).toContinuousLinearMap
  have hfd_eq : fderiv ℝ (sdpRegObj C ε) = fun y ↦ L0 + B y := funext fun y ↦ by
    rw [(hasFDerivAt_sdpRegObj C ε y).fderiv]
    ext d
    simp only [sdpRegFDeriv, L0, B, add_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_; ring
  have h2 : fderiv ℝ (fderiv ℝ (sdpRegObj C ε)) x = B := by
    rw [hfd_eq]
    exact (B.hasFDerivAt.const_add L0).fderiv
  ext ij kl
  rw [Optimization.hessianMatrix_apply, h2]
  simp only [B, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coordProj_apply, PiLp.single_apply, Matrix.smul_apply, duplicationMatrix_transpose_mul_self,
    Matrix.diagonal_apply]
  by_cases hkl : ij = kl
  · subst hkl
    rw [Finset.sum_eq_single ij]
    · simp [diagWeight]
    · intro p _ hp; simp [hp]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hkl]
    · intro p _; by_cases hp : p = ij <;> simp [hp, hkl]

/-- Positive definiteness of the Hessian of `sdpRegObj C ε` whenever `0 < ε`. -/
theorem posDef_hessianMatrix_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (Optimization.hessianMatrix (sdpRegObj C ε) x).PosDef := by
  rw [hessianMatrix_sdpRegObj]
  exact (posDef_duplicationMatrix_transpose_mul_self n).smul hε

/-- Convexity of `sdpRegObj C ε` whenever `0 ≤ ε`. -/
theorem convexOn_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (sdpRegObj C ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [sdpRegObj_coord_sum, sdpRegObj_coord_sum, sdpRegObj_coord_sum]
  have hlin : ∑ ij : LowerTriIndex n,
      ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * (a • x + b • y).ofLp ij =
      a * (∑ ij, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * x.ofLp ij) +
        b * (∑ ij, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * y.ofLp ij) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hquad : ∑ ij : LowerTriIndex n, diagWeight n ij * ((a • x + b • y).ofLp ij) ^ 2 ≤
      a * (∑ ij, diagWeight n ij * (x.ofLp ij) ^ 2) +
        b * (∑ ij, diagWeight n ij * (y.ofLp ij) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hw : 0 ≤ diagWeight n ij := by linarith [one_le_diagWeight ij]
    have hdiff : a * (x.ofLp ij) ^ 2 + b * (y.ofLp ij) ^ 2 -
        (a * x.ofLp ij + b * y.ofLp ij) ^ 2 = a * b * (x.ofLp ij - y.ofLp ij) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    have hsq : 0 ≤ a * b * (x.ofLp ij - y.ofLp ij) ^ 2 := by positivity
    nlinarith
  simp only [smul_eq_mul]; rw [hlin]; nlinarith

/-- Strict convexity of `sdpRegObj C ε` whenever `0 < ε`. -/
theorem strictConvexOn_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ Set.univ (sdpRegObj C ε) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  rw [sdpRegObj_coord_sum, sdpRegObj_coord_sum, sdpRegObj_coord_sum]
  have hlin : ∑ ij : LowerTriIndex n,
      ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * (a • x + b • y).ofLp ij =
      a * (∑ ij, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * x.ofLp ij) +
        b * (∑ ij, ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * y.ofLp ij) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hne : ∃ ij : LowerTriIndex n, x.ofLp ij ≠ y.ofLp ij := by
    by_contra h; apply hxy; ext ij; push Not at h; exact h ij
  obtain ⟨ij₀, hij₀⟩ := hne
  have hquad : ∑ ij : LowerTriIndex n, diagWeight n ij * ((a • x + b • y).ofLp ij) ^ 2 <
      a * (∑ ij, diagWeight n ij * (x.ofLp ij) ^ 2) +
        b * (∑ ij, diagWeight n ij * (y.ofLp ij) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum ?_ ⟨ij₀, Finset.mem_univ _, ?_⟩
    · intro ij _
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hw : 0 ≤ diagWeight n ij := by linarith [one_le_diagWeight ij]
      have hdiff : a * (x.ofLp ij) ^ 2 + b * (y.ofLp ij) ^ 2 -
          (a * x.ofLp ij + b * y.ofLp ij) ^ 2 = a * b * (x.ofLp ij - y.ofLp ij) ^ 2 := by
        rw [show b = 1 - a by linarith]; ring
      have hsq : 0 ≤ a * b * (x.ofLp ij - y.ofLp ij) ^ 2 := by positivity
      nlinarith
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hw : 0 < diagWeight n ij₀ := by linarith [one_le_diagWeight ij₀]
      have hdiff : a * (x.ofLp ij₀) ^ 2 + b * (y.ofLp ij₀) ^ 2 -
          (a * x.ofLp ij₀ + b * y.ofLp ij₀) ^ 2 = a * b * (x.ofLp ij₀ - y.ofLp ij₀) ^ 2 := by
        rw [show b = 1 - a by linarith]; ring
      have hsq : 0 < a * b * (x.ofLp ij₀ - y.ofLp ij₀) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hij₀))
      nlinarith
  simp only [smul_eq_mul]; rw [hlin]; nlinarith

/-- Convex-program regularity of `sdpRegConvProgram` whenever `0 ≤ ε`. -/
theorem sdpRegConvProgram_isConvexProgram {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (sdpRegConvProgram C A b ε).IsConvexProgram := by
  refine ⟨convexOn_sdpRegObj C hε, ?_, fun _ ↦ convexOn_neg_minEigenvalue_euc n⟩
  intro i
  have hAff := (sdpConvProgram_isConvexProgram C A b).2.1 i
  exact ⟨hAff.1, hAff.2⟩

/-- Coercivity lower bound `sdpRegObj C ε x ≥ (ε / 2) * ‖x‖² - K * ‖x‖`. -/
private lemma sdpRegObj_ge_quad {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (ε / 2) * ‖x‖ ^ 2 - ‖WithLp.toLp 2 ((duplicationMatrix n)ᵀ *ᵥ matrixVec C)‖ * ‖x‖ ≤
      sdpRegObj C ε x := by
  rw [sdpRegObj_coord_sum]
  let c : EuclideanSpace ℝ (LowerTriIndex n) :=
    WithLp.toLp 2 ((duplicationMatrix n)ᵀ *ᵥ matrixVec C)
  have hlin : ∑ ij : LowerTriIndex n, c.ofLp ij * x.ofLp ij = ⟪c, x⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hcs : -(‖c‖ * ‖x‖) ≤ ∑ ij : LowerTriIndex n, c.ofLp ij * x.ofLp ij := by
    rw [hlin]; exact (abs_le.mp (abs_real_inner_le_norm c x)).1
  have hquad : ‖x‖ ^ 2 ≤ ∑ ij : LowerTriIndex n, diagWeight n ij * (x.ofLp ij) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_diagWeight ij)
  have h2 : (ε / 2) * ‖x‖ ^ 2 ≤ (ε / 2) * ∑ ij, diagWeight n ij * (x.ofLp ij) ^ 2 :=
    mul_le_mul_of_nonneg_left hquad (by linarith)
  linarith

/-- Coercivity of `sdpRegObj C ε` along `cocompact` whenever `0 < ε`. -/
theorem coercive_sdpRegObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (sdpRegObj C ε) (cocompact (EuclideanSpace ℝ (LowerTriIndex n))) atTop := by
  let K : ℝ := ‖WithLp.toLp 2 ((duplicationMatrix n)ᵀ *ᵥ matrixVec C)‖
  have hpoly : Tendsto (fun r : ℝ ↦ (ε / 2) * r ^ 2 - K * r) atTop atTop := by
    have hmul : Tendsto (fun r : ℝ ↦ (ε / 2) * r - K) atTop atTop :=
      (tendsto_id.const_mul_atTop (by positivity : 0 < ε / 2)).atTop_add tendsto_const_nhds
    have heq : (fun r : ℝ ↦ (ε / 2) * r ^ 2 - K * r) = fun r ↦ r * ((ε / 2) * r - K) :=
      funext fun r ↦ by ring
    rw [heq]
    exact tendsto_id.atTop_mul_atTop₀ hmul
  exact tendsto_atTop_mono (fun x ↦ sdpRegObj_ge_quad C hε.le x)
    (hpoly.comp tendsto_norm_cocompact_atTop)

/-- **Path initiation identity (`X(0) = -ε⁻¹ C`)**: for symmetric `C` and `0 < ε`, `x₀` globally
minimizes `sdpRegObj C ε` if and only if `symmOfLowerTriVec x₀.ofLp = -(ε⁻¹) • C`. -/
theorem isMinOn_sdpRegObj_iff_eq_neg_inv_smul {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsSymm) {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) :
    IsMinOn (sdpRegObj C ε) Set.univ x₀ ↔ symmOfLowerTriVec x₀.ofLp = -(ε⁻¹) • C := by
  have hconv : ConvexOn ℝ Set.univ (sdpRegObj C ε) := convexOn_sdpRegObj C hε.le
  have hdiff : DifferentiableAt ℝ (sdpRegObj C ε) x₀ :=
    ((contDiff_sdpRegObj C ε).differentiable (by simp) x₀)
  have hmin_iff : IsMinOn (sdpRegObj C ε) Set.univ x₀ ↔ gradient (sdpRegObj C ε) x₀ = 0 := by
    constructor
    · intro h
      have hfd : fderiv ℝ (sdpRegObj C ε) x₀ = 0 := (h.isLocalMin Filter.univ_mem).fderiv_eq_zero
      exact (InnerProductSpace.toDual ℝ _).injective (by simp [hfd])
    · intro hg
      have h0 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (LowerTriIndex n))
          (gradient (sdpRegObj C ε) x₀) = 0 := by rw [hg, map_zero]
      exact hconv.isMinOn_univ_of_hasFDerivAt_zero (h0 ▸ hdiff.hasGradientAt.hasFDerivAt)
  have hDC : matrixVec C = duplicationMatrix n *ᵥ lowerTriVec C := by
    rw [duplicationMatrix_mulVec_eq_matrixVec, symmOfLowerTriVec_lowerTriVec hC]
  have hgrad_iff : gradient (sdpRegObj C ε) x₀ = 0 ↔
      symmOfLowerTriVec x₀.ofLp = -(ε⁻¹) • C := by
    have hg : gradient (sdpRegObj C ε) x₀ = 0 ↔ (gradient (sdpRegObj C ε) x₀).ofLp = 0 := by
      constructor <;> intro h <;> ext ij
      · exact congrArg (fun v : EuclideanSpace ℝ (LowerTriIndex n) ↦ v.ofLp ij) h
      · exact congrFun h ij
    rw [hg, gradient_sdpRegObj, hDC, Matrix.mulVec_mulVec, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_add]
    have hpd := posDef_duplicationMatrix_transpose_mul_self n
    have hinj : Function.Injective ((duplicationMatrix n)ᵀ * duplicationMatrix n).mulVecLin :=
      Matrix.mulVec_injective_of_isUnit hpd.isUnit
    have h0 : ((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ
        (lowerTriVec C + ε • x₀.ofLp) = 0 ↔ lowerTriVec C + ε • x₀.ofLp = 0 := by
      rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, LinearMap.ker_eq_bot.mpr hinj,
        Submodule.mem_bot]
    rw [h0]
    constructor
    · intro hsum
      have hx : x₀.ofLp = -(ε⁻¹) • lowerTriVec C := by
        ext ij
        have hij := congrFun hsum ij
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hij ⊢
        field_simp [hε.ne']; linarith
      rw [hx]
      have hsym_smul : symmOfLowerTriVec ((-(ε⁻¹)) • lowerTriVec C) =
          (-(ε⁻¹)) • symmOfLowerTriVec (lowerTriVec C) :=
        (symmOfLowerTriVecLM n).map_smul (-(ε⁻¹)) (lowerTriVec C)
      rw [hsym_smul, symmOfLowerTriVec_lowerTriVec hC]
    · intro hX
      have hx : x₀.ofLp = -(ε⁻¹) • lowerTriVec C := by
        have hlt := congrArg lowerTriVec hX
        rw [lowerTriVec_symmOfLowerTriVec] at hlt
        ext ij; simpa [lowerTriVec_def] using congrFun hlt ij
      rw [hx]; ext ij; simp [hε.ne']
  exact hmin_iff.trans hgrad_iff

/-- Initial condition at `ρ = 0`: `x₀` minimizes `sdpRegPenalty C A b ε 0` iff
`symmOfLowerTriVec x₀.ofLp = -((ε 0)⁻¹) • C`. -/
theorem isMinOn_sdpRegPenalty_zero_iff {n p : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) {ε : ℝ → ℝ} (hε0 : 0 < ε 0)
    (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) :
    IsMinOn (sdpRegPenalty C A b ε 0) Set.univ x₀ ↔ symmOfLowerTriVec x₀.ofLp = -((ε 0)⁻¹) • C := by
  have heq : sdpRegPenalty C A b ε 0 = sdpRegObj C (ε 0) := funext fun y ↦ by
    simp [sdpRegPenalty]
  rw [heq]
  exact isMinOn_sdpRegObj_iff_eq_neg_inv_smul hC hε0 x₀

/-- Existence and uniqueness of the global minimizer of `sdpRegPenalty C A b ε ρ` for `0 ≤ ρ` and
`0 < ε ρ`. -/
theorem existsUnique_isMinOn_sdpRegPenalty {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (ε : ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hερ : 0 < ε ρ) :
    ∃! x : EuclideanSpace ℝ (LowerTriIndex n), IsMinOn (sdpRegPenalty C A b ε ρ) Set.univ x := by
  let P := sdpRegConvProgram C A b (ε ρ)
  have hP := sdpRegConvProgram_isConvexProgram C A b hερ.le
  have hstrict : StrictConvexOn ℝ Set.univ (P.exactPenalty ρ) :=
    P.strictConvexOn_exactPenalty_of_strictConvexOn (strictConvexOn_sdpRegObj C hερ)
      (fun i ↦ hP.2.1 i) hP.2.2 hρ
  have hcoerc : Tendsto (P.exactPenalty ρ)
      (cocompact (EuclideanSpace ℝ (LowerTriIndex n))) atTop :=
    tendsto_atTop_mono (fun y ↦ P.obj_le_exactPenalty hρ y) (coercive_sdpRegObj C hερ)
  exact existsUnique_isMinOn_penalized_of_convex hP.1 (fun i ↦ (hP.2.1 i).1) hP.2.2 hstrict hcoerc

private lemma continuous_sum_of_continuous {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (φ : α → X → ℝ) (hφ : ∀ a ∈ s, Continuous (φ a)) :
    Continuous (fun y ↦ ∑ a ∈ s, φ a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hφ a (Finset.mem_insert_self a s)).fun_add
      (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

/-- **Continuity of the regularized SDP solution path on `[0, ∞)`** for any positive continuous
regularization schedule `ε : ℝ → ℝ`. -/
theorem continuousOn_sdpRegPath_Ici {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) {ε : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (LowerTriIndex n)}
    (hε_cont : ContinuousOn ε (Set.Ici 0)) (hε_pos : ∀ ρ ∈ Set.Ici (0 : ℝ), 0 < ε ρ)
    (hmin : ∀ ρ ∈ Set.Ici (0 : ℝ), IsMinOn (sdpRegPenalty C A b ε ρ) Set.univ (x ρ)) :
    ContinuousOn x (Set.Ici (0 : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (continuousOn_const (c := (0 : EuclideanSpace ℝ (LowerTriIndex 0)))).congr
      fun r _ ↦ by ext ij; exact Fin.elim0 ij.1.1
  have : NeZero n := ⟨hn⟩
  intro ρ₀ (hρ₀ : 0 ≤ ρ₀)
  let B : ℝ := ρ₀ + 1
  have hIcc_sub : Set.Icc (0 : ℝ) B ⊆ Set.Ici 0 := fun r hr ↦ hr.1
  have hρ₀_mem : ρ₀ ∈ Set.Icc 0 B := ⟨hρ₀, by linarith⟩
  have hε_Icc : ContinuousOn ε (Set.Icc 0 B) := hε_cont.mono hIcc_sub
  obtain ⟨rMin, hrMin, hε_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, by linarith⟩ hε_Icc
  let εMin : ℝ := ε rMin
  have hεMin_pos : 0 < εMin := hε_pos rMin hrMin.1
  let P₀ := sdpRegConvProgram C A b 0
  have hP₀ := sdpRegConvProgram_isConvexProgram C A b le_rfl
  have hg_cont : ∀ i : Fin p, Continuous (P₀.eqCon i) := fun i ↦
    continuousOn_univ.1 (by rw [← interior_univ]; exact (hP₀.2.1 i).1.continuousOn_interior)
  have hh_cont : ∀ j : Fin 1, Continuous (P₀.ineqCon j) := fun j ↦
    continuousOn_univ.1 (by rw [← interior_univ]; exact (hP₀.2.2 j).continuousOn_interior)
  let pen (ρ : ℝ) (y : EuclideanSpace ℝ (LowerTriIndex n)) : ℝ := sdpRegPenalty C A b ε ρ y
  have hcoerc_min : Tendsto (sdpRegObj C εMin)
      (cocompact (EuclideanSpace ℝ (LowerTriIndex n))) atTop :=
    coercive_sdpRegObj C hεMin_pos
  let C0 : ℝ := B * ∑ i : Fin p, |b i|
  have hev : ∀ᶠ y in cocompact (EuclideanSpace ℝ (LowerTriIndex n)),
      C0 + 1 ≤ sdpRegObj C εMin y :=
    hcoerc_min.eventually (eventually_ge_atTop (C0 + 1))
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
  rcases hev with ⟨K, hK, hKM⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (LowerTriIndex n))
  let R' : ℝ := max R 1
  have hbd : ∀ y, y ∉ closedBall (0 : EuclideanSpace ℝ (LowerTriIndex n)) R' →
      C0 + 1 ≤ sdpRegObj C εMin y := fun y hy ↦
    hKM fun hyK ↦ hy (hR.trans (closedBall_subset_closedBall (le_max_left R 1)) hyK)
  have hzero_le : ∀ ρ ∈ Set.Icc 0 B, pen ρ 0 ≤ C0 := fun ρ hρ ↦ by
    have hZ : symmOfLowerTriVec (0 : LowerTriIndex n → ℝ) = 0 := symmOfLowerTriVec_zero n
    have h0_obj : sdpRegObj C (ε ρ) 0 = 0 := by
      simp [sdpRegObj]
    have h0_eq : ∀ i : Fin p, (A i * symmOfLowerTriVec (0 : LowerTriIndex n → ℝ)).trace - b i =
        -b i := fun i ↦ by rw [hZ, Matrix.mul_zero, Matrix.trace_zero, zero_sub]
    have h0_ineq : -Matrix.minEigenvalue (symmOfLowerTriVec (0 : LowerTriIndex n → ℝ)) = 0 := by
      rw [hZ, Matrix.minEigenvalue_zero, neg_zero]
    have hsum_nn : 0 ≤ ∑ i : Fin p, |b i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [pen, sdpRegPenalty_apply, ConvProgram.exactPenalty_apply, sdpRegConvProgram_obj,
      sdpRegConvProgram_eqCon, sdpRegConvProgram_ineqCon, WithLp.ofLp_zero, h0_obj, zero_add,
      h0_eq, abs_neg, h0_ineq, max_self, Finset.sum_const_zero, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hρ.2 hsum_nn
  have hmin_le_pen : ∀ ρ ∈ Set.Icc 0 B, ∀ y, sdpRegObj C εMin y ≤ pen ρ y := fun ρ hρ y ↦ by
    have h1 : sdpRegObj C εMin y ≤ sdpRegObj C (ε ρ) y := by
      simp only [sdpRegObj_apply]
      have hfn : 0 ≤ frobeniusNormSq (symmOfLowerTriVec y.ofLp) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle : εMin ≤ ε ρ := hε_min hρ
      nlinarith
    exact h1.trans ((sdpRegConvProgram C A b (ε ρ)).obj_le_exactPenalty hρ.1 y)
  have hx_mem : ∀ ρ ∈ Set.Icc 0 B,
      x ρ ∈ closedBall (0 : EuclideanSpace ℝ (LowerTriIndex n)) R' := fun ρ hρ ↦ by
    by_contra hxR
    have h1 : C0 + 1 ≤ sdpRegObj C εMin (x ρ) := hbd (x ρ) hxR
    have h2 : sdpRegObj C εMin (x ρ) ≤ pen ρ (x ρ) := hmin_le_pen ρ hρ (x ρ)
    have h3 : pen ρ (x ρ) ≤ pen ρ 0 := hmin ρ hρ.1 (mem_univ 0)
    have h4 : pen ρ 0 ≤ C0 := hzero_le ρ hρ
    linarith
  have hcont_Icc : ContinuousOn x (Set.Icc 0 B) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u r hu
    have hcompact : IsCompact (closedBall (0 : EuclideanSpace ℝ (LowerTriIndex n)) R') :=
      isCompact_closedBall 0 R'
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨y, _, ψ, hψ, hy⟩ :=
      hcompact.tendsto_subseq fun k ↦ hx_mem (u (φ k)).1 (u (φ k)).2
    have huy : Tendsto (fun k ↦ (u (φ (ψ k))).1) atTop (𝓝 r.1) :=
      (continuousAt_subtype_val.tendsto.comp hu).comp (hφ.comp hψ.tendsto_atTop)
    have hε_tend : Tendsto (fun k ↦ ε (u (φ (ψ k))).1) atTop (𝓝 (ε r.1)) :=
      (hε_Icc r.1 r.2).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        huy (Eventually.of_forall fun k ↦ (u (φ (ψ k))).2))
    let penProd : (ℝ × ℝ) × EuclideanSpace ℝ (LowerTriIndex n) → ℝ := fun q ↦
      sdpRegObj C q.1.2 q.2 + q.1.1 * (∑ i : Fin p, |P₀.eqCon i q.2|) +
        q.1.1 * (∑ j : Fin 1, max 0 (P₀.ineqCon j q.2))
    have hc_pen : Continuous penProd := by
      have hc_obj : Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (LowerTriIndex n) ↦
          sdpRegObj C q.1.2 q.2) := by
        have hfn : (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (LowerTriIndex n) ↦
            sdpRegObj C q.1.2 q.2) = fun q ↦
            (∑ ij : LowerTriIndex n,
              ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * q.2.ofLp ij) +
              (q.1.2 / 2) * ∑ ij : LowerTriIndex n, diagWeight n ij * (q.2.ofLp ij) ^ 2 :=
          funext fun q ↦ sdpRegObj_coord_sum C q.1.2 q.2
        rw [hfn]
        have hc1 : Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (LowerTriIndex n) ↦
            ∑ ij : LowerTriIndex n,
              ((duplicationMatrix n)ᵀ *ᵥ matrixVec C) ij * q.2.ofLp ij) :=
          continuous_sum_of_continuous Finset.univ _ fun ij _ ↦
            continuous_const.mul ((coordProj ij).continuous.comp continuous_snd)
        have hc2 : Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (LowerTriIndex n) ↦
            ∑ ij : LowerTriIndex n, diagWeight n ij * (q.2.ofLp ij) ^ 2) :=
          continuous_sum_of_continuous Finset.univ _ fun ij _ ↦
            continuous_const.mul (((coordProj ij).continuous.comp continuous_snd).pow 2)
        exact hc1.add ((continuous_snd.comp continuous_fst).div_const 2 |>.mul hc2)
      have hc_eq : Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (LowerTriIndex n) ↦
          ∑ i : Fin p, |P₀.eqCon i q.2|) :=
        continuous_sum_of_continuous Finset.univ _ fun i _ ↦ ((hg_cont i).comp continuous_snd).abs
      have hc_in : Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (LowerTriIndex n) ↦
          ∑ j : Fin 1, max 0 (P₀.ineqCon j q.2)) :=
        continuous_sum_of_continuous Finset.univ _ fun j _ ↦
          continuous_const.max ((hh_cont j).comp continuous_snd)
      exact (hc_obj.add ((continuous_fst.comp continuous_fst).mul hc_eq)).add
        ((continuous_fst.comp continuous_fst).mul hc_in)
    have hpen_eq : ∀ r' z, pen r' z = penProd ((r', ε r'), z) := fun r' z ↦ rfl
    have hy_min : IsMinOn (pen r.1) Set.univ y := fun z _ ↦ by
      have hle : ∀ k, pen (u (φ (ψ k))).1 (x (u (φ (ψ k))).1) ≤ pen (u (φ (ψ k))).1 z := fun k ↦
        hmin _ (u (φ (ψ k))).2.1 (mem_univ z)
      have ht1 : Tendsto (fun k ↦ pen (u (φ (ψ k))).1 (x (u (φ (ψ k))).1))
          atTop (𝓝 (pen r.1 y)) := by
        simp_rw [hpen_eq]
        exact (hc_pen.tendsto ((r.1, ε r.1), y)).comp ((huy.prodMk_nhds hε_tend).prodMk_nhds hy)
      have ht2 : Tendsto (fun k ↦ pen (u (φ (ψ k))).1 z) atTop (𝓝 (pen r.1 z)) := by
        simp_rw [hpen_eq]
        exact (hc_pen.tendsto ((r.1, ε r.1), z)).comp
          ((huy.prodMk_nhds hε_tend).prodMk_nhds tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hle)
    have huniq := existsUnique_isMinOn_sdpRegPenalty C A b ε r.2.1 (hε_pos r.1 r.2.1)
    have hy_eq : y = x r.1 := by
      obtain ⟨z, _, hzuniq⟩ := huniq
      exact (hzuniq y hy_min).trans (hzuniq (x r.1) (hmin r.1 r.2.1)).symm
    exact ⟨ψ, by simpa [Set.domRestrict_apply, hy_eq, Function.comp_def] using hy⟩
  have hnhds : Set.Icc (0 : ℝ) B ∈ 𝓝[Set.Ici 0] ρ₀ :=
    mem_nhdsWithin.2 ⟨Set.Iio B, isOpen_Iio, by simp [B], fun _ ht ↦ ⟨ht.2, ht.1.le⟩⟩
  exact (hcont_Icc ρ₀ hρ₀_mem).mono_of_mem_nhdsWithin hnhds

end FrobeniusRegularizedSDP

end Papers.arxiv_1201_3593

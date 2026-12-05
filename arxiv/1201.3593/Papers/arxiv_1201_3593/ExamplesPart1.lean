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
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1201_3593.ExactPenalty
public import Papers.arxiv_1201_3593.PathAlgorithm

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Path Following Examples Part 1: Saddle-Point Helpers and Projection onto a Feasible Region

Formalization under standard Lean axioms of Section 4, Example 4.1 (lines 381–437) of Hua Zhou and
Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`).

## Main declarations

- **Saddle-point path ODE helpers**: `saddleHessianBlock`, `saddleJacobianMatrix`, `saddlePathRHS`,
  `isUnit_saddleJacobianMatrix_of_posDef`, `hasDerivAt_eq_saddlePathRHS_of_stationarity`.
- **Projection onto a feasible region (Example 4.1)**: `halfDiskProjProgram`,
  `isFeasible_halfDiskProj_iff`, `hasSlaterCondition_halfDiskProj`, `isConvexProgram_halfDiskProj`,
  `existsUnique_isMinOn_halfDiskProj_exactPenalty`, `continuousOn_halfDiskProj_solutionPath`,
  `halfDisk_region1_saddlePathRHS` through `halfDisk_region5_saddlePathRHS`,
  `halfDisk_region2_explicit_matrix_inv`, `halfDisk_region4_explicit_matrix_inv`,
  `halfDiskProj_benchmark_constrained_opt`, `halfDiskProj_benchmark_exactPath`.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4
(lines 381–437): Example 4.1 (lines 386–437).

## Formalization notes

- In Example 4.1 (`arXiv:1201.3593`, lines 416–419), all three signs on the right-hand side of the
  Region 4 arc ODE are reversed: the source writes
  `(-x₂² / (1 + ω₁), x₁ x₂ / (1 + ω₁), -x₁)ᵀ`, which multiplies the saddle matrix to `(-1, 0, 0)ᵀ`
  instead of `-(-1, 0, 0)ᵀ = (1, 0, 0)ᵀ`, whereas `-(M⁻¹ *ᵥ (-e₁))` gives
  `dx₁/dρ = x₂² / (1 + ω₁)`, `dx₂/dρ = -x₁ x₂ / (1 + ω₁)`, `dω₁/dρ = x₁`
  (`halfDisk_region4_saddlePathRHS`, `halfDisk_region4_explicit_matrix_inv`).
-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_1201_3593

/-! ### 0. Common Linear-Algebraic, Quadratic-Form, and Saddle-Point Path ODE Helpers -/

section SaddleHelpers

private lemma det_unique_of_forall_eq {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (a : α) (ha : ∀ b : α, b = a) (M : Matrix α α R) : M.det = M a a := by
  let _ : Unique α := { default := a, uniq := ha }; exact Matrix.det_unique M

private lemma neg_inv_mulVec_eq_of_mulVec_neg {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) {v w : α → ℝ} (h : M *ᵥ (-w) = v) : -(M⁻¹ *ᵥ v) = w := by
  have h1 : M⁻¹ *ᵥ v = -w := by
    rw [← h, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).1 hM), Matrix.one_mulVec]
  rw [h1, neg_neg]

private lemma neg_inv_stabilizedSaddle_mulVec_eq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hM : IsUnit (Matrix.stabilizedSaddleMatrix A B 0)) {f u : n → ℝ} {q : m → ℝ}
    (h1 : A *ᵥ u + Bᵀ *ᵥ q = -f) (h2 : B *ᵥ u = 0) :
    -((Matrix.stabilizedSaddleMatrix A B 0)⁻¹ *ᵥ Sum.elim f 0) = Sum.elim u q := by
  refine neg_inv_mulVec_eq_of_mulVec_neg hM ?_
  have hneg : -(Sum.elim u q) = Sum.elim (-u) (-q) := by ext (i | j) <;> rfl
  rw [hneg, Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
  simp only [Matrix.mulVec_neg, Matrix.zero_mulVec, sub_zero, h2, neg_zero]
  congr 1; ext i; have hi := congr_fun h1 i
  simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith

private lemma euclideanSpace_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

lemma negEqSet_empty {E : Type*} (g : Empty → E → ℝ) (x : E) : negEqSet g x = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim

lemma posEqSet_empty {E : Type*} (g : Empty → E → ℝ) (x : E) : posEqSet g x = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim

private noncomputable def coordProjCLM {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordProjCLM_apply {ι : Type*} [Fintype ι] (i : ι) (x : EuclideanSpace ℝ ι) :
    coordProjCLM i x = x.ofLp i := rfl

private lemma quadForm_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) + v ⬝ᵥ z.ofLp + c =
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, M i j * (coordProjCLM i z * coordProjCLM j z)) +
        (∑ i : ι, v i * coordProjCLM i z) + c := by
  simp only [dotProduct, Matrix.mulVec, coordProjCLM_apply]
  congr 2; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma quadForm_contDiff {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) (c : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) + v ⬝ᵥ z.ofLp + c) := by
  rw [funext (quadForm_eq_sum M v c)]
  exact ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul ((coordProjCLM i).contDiff.mul (coordProjCLM j).contDiff))).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (coordProjCLM i).contDiff)).add contDiff_const

lemma quadForm_hasGradientAt {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (v : ι → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) + v ⬝ᵥ z.ofLp + c)
      (WithLp.toLp 2 (M *ᵥ x.ofLp + v)) x := by
  rw [funext (quadForm_eq_sum M v c), hasGradientAt_iff_hasFDerivAt]
  have hq := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (((coordProjCLM i).hasFDerivAt (x := x)).fun_mul
        ((coordProjCLM j).hasFDerivAt (x := x))).const_mul (M i j)).const_mul (1 / 2 : ℝ)
  have hl := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    ((coordProjCLM i).hasFDerivAt (x := x)).const_mul (v i)
  refine ((hq.fun_add hl).add_const c).congr_fderiv ?_; ext d
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, coordProjCLM_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hswap : ∑ i : ι, ∑ j : ι, M i j * (x.ofLp i * d.ofLp j + x.ofLp j * d.ofLp i) =
      2 * ∑ i : ι, (∑ j : ι, M i j * x.ofLp j) * d.ofLp i := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ i : ι, ∑ j : ι, M i j * (x.ofLp i * d.ofLp j) =
        ∑ i : ι, (∑ j : ι, M i j * x.ofLp j) * d.ofLp i := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hM.apply j i]; ring
    have hs2 : ∑ i : ι, ∑ j : ι, M i j * (x.ofLp j * d.ofLp i) =
        ∑ i : ι, (∑ j : ι, M i j * x.ofLp j) * d.ofLp i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, hs2, two_mul]
  have hhalf : ∑ i : ι, ∑ j : ι,
      (1 / 2 : ℝ) * (M i j * (x.ofLp i * d.ofLp j + x.ofLp j * d.ofLp i)) =
      ∑ i : ι, (∑ j : ι, M i j * x.ofLp j) * d.ofLp i := by
    simp_rw [← Finset.mul_sum, hswap]; ring
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  have hLHS' : (∑ i : ι, ∑ j : ι,
      (1 / 2 : ℝ) * (M i j * (x.ofLp i * d.ofLp j + x.ofLp j * d.ofLp i))) +
      ∑ i : ι, v i * d.ofLp i = ∑ i : ι, d.ofLp i * ((∑ j : ι, M i j * x.ofLp j) + v i) := by
    rw [hhalf, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simpa [mul_assoc] using hLHS'

lemma quadForm_hessianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (v : ι → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) + v ⬝ᵥ z.ofLp + c) x = M := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) + v ⬝ᵥ z.ofLp + c) x :=
    (((quadForm_contDiff M v c).contDiffAt.of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right
      (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by norm_num)
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : ι ↦ ∑ j : ι, M k j • coordProjCLM j)
  have hgrad : (gradient fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) + v ⬝ᵥ z.ofLp + c) =
      fun z ↦ L z + WithLp.toLp 2 v := funext fun z ↦ by
    rw [(quadForm_hasGradientAt hM v c z).gradient]; ext k
    simp [L, coordProjCLM_apply, Matrix.mulVec, dotProduct]
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hd2 j k, hgrad,
    (L.hasFDerivAt.add_const _).fderiv]
  have hval : (L (EuclideanSpace.single j (1 : ℝ))).ofLp k = M k j := by
    simp [L, coordProjCLM_apply, EuclideanSpace.single]
  change (L (EuclideanSpace.single j (1 : ℝ))).ofLp k = M j k
  rw [hval, hM.apply j k]

section SaddleDefs

variable {ι ιEq ιIneq : Type*} [DecidableEq ι]

/-- Upper-left Hessian block
`d²f(x) + ρ ∑_{j ∈ P_I} d²h_j(x) + ∑_{j ∈ Z_I} ω_j d²h_j(x)`. -/
def saddleHessianBlock [Fintype ιIneq] (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (ρ : ℝ) (om : ιIneq → ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Optimization.hessianMatrix P.obj x +
    ρ • ∑ j ∈ posIneqSet P.ineqCon x, Optimization.hessianMatrix (P.ineqCon j) x +
    ∑ j ∈ zeroIneqSet P.ineqCon x, om j • Optimization.hessianMatrix (P.ineqCon j) x

/-- Definitional unfolding of `saddleHessianBlock`. -/
theorem saddleHessianBlock_def [Fintype ιIneq] (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (ρ : ℝ) (om : ιIneq → ℝ) (x : EuclideanSpace ℝ ι) :
    saddleHessianBlock P ρ om x = Optimization.hessianMatrix P.obj x +
      ρ • ∑ j ∈ posIneqSet P.ineqCon x, Optimization.hessianMatrix (P.ineqCon j) x +
      ∑ j ∈ zeroIneqSet P.ineqCon x, om j • Optimization.hessianMatrix (P.ineqCon j) x := rfl

/-- Saddle-point path Jacobian matrix `[H, U_Z(x)ᵀ; U_Z(x), 0]`. -/
def saddleJacobianMatrix [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (ρ : ℝ) (om : ιIneq → ℝ)
    (x : EuclideanSpace ℝ ι) : Matrix (ι ⊕ (↥(zeroEqSet P.eqCon x) ⊕ ↥(zeroIneqSet P.ineqCon x)))
      (ι ⊕ (↥(zeroEqSet P.eqCon x) ⊕ ↥(zeroIneqSet P.ineqCon x))) ℝ :=
  Matrix.stabilizedSaddleMatrix (saddleHessianBlock P ρ om x)
    (activeJacMatrix P.eqCon P.ineqCon x) 0

/-- Definitional unfolding of `saddleJacobianMatrix`. -/
theorem saddleJacobianMatrix_def [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (ρ : ℝ) (om : ιIneq → ℝ)
    (x : EuclideanSpace ℝ ι) :
    saddleJacobianMatrix P ρ om x = Matrix.stabilizedSaddleMatrix
      (saddleHessianBlock P ρ om x) (activeJacMatrix P.eqCon P.ineqCon x) 0 := rfl

/-- Right-hand side `-(saddleJacobianMatrix P ρ om x)⁻¹ *ᵥ (u_{\bar Z}(x), 0)` of the path ODE. -/
def saddlePathRHS [Fintype ι] [Fintype ιEq] [DecidableEq ιEq] [Fintype ιIneq] [DecidableEq ιIneq]
    (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (ρ : ℝ) (om : ιIneq → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ι ⊕ (↥(zeroEqSet P.eqCon x) ⊕ ↥(zeroIneqSet P.ineqCon x)) → ℝ :=
  -((saddleJacobianMatrix P ρ om x)⁻¹ *ᵥ Sum.elim (inactiveGradSum P.eqCon P.ineqCon x).ofLp 0)

/-- Definitional unfolding of `saddlePathRHS`. -/
theorem saddlePathRHS_def [Fintype ι] [Fintype ιEq] [DecidableEq ιEq] [Fintype ιIneq]
    [DecidableEq ιIneq] (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (ρ : ℝ) (om : ιIneq → ℝ) (x : EuclideanSpace ℝ ι) :
    saddlePathRHS P ρ om x =
      -((saddleJacobianMatrix P ρ om x)⁻¹ *ᵥ
        Sum.elim (inactiveGradSum P.eqCon P.ineqCon x).ofLp 0) := rfl

/-- Invertibility of `saddleJacobianMatrix` when `saddleHessianBlock` is positive definite and
`activeJacMatrix` has full row rank. -/
theorem isUnit_saddleJacobianMatrix_of_posDef [Fintype ι] [Fintype ιEq] [DecidableEq ιEq]
    [Fintype ιIneq] [DecidableEq ιIneq] (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {ρ : ℝ} {om : ιIneq → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (saddleHessianBlock P ρ om x).PosDef)
    (hU : (activeJacMatrix P.eqCon P.ineqCon x).HasFullRowRank) :
    IsUnit (saddleJacobianMatrix P ρ om x) :=
  Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank hH Matrix.PosSemidef.zero hU

end SaddleDefs

section SaddleDiff

variable {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]

private lemma hasDerivAt_gradient_comp {φ : EuclideanSpace ℝ ι → ℝ}
    {x : ℝ → EuclideanSpace ℝ ι} {dx : EuclideanSpace ℝ ι} {ρ₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x ρ₀)) (hx : HasDerivAt x dx ρ₀) :
    HasDerivAt (fun ρ ↦ gradient φ (x ρ))
      (WithLp.toLp 2 (Optimization.hessianMatrix φ (x ρ₀) *ᵥ dx.ofLp)) ρ₀ := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ φ) (x ρ₀) :=
    (hφ.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by norm_num)
  let toDualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap
  have hgrad_fd : HasFDerivAt (gradient φ)
      (toDualInv.comp (fderiv ℝ (fderiv ℝ φ) (x ρ₀))) (x ρ₀) := by
    have heq : gradient φ = toDualInv ∘ fderiv ℝ φ := funext fun y ↦ rfl
    rw [heq]; exact toDualInv.hasFDerivAt.comp (x ρ₀) hf1.hasFDerivAt
  refine (hgrad_fd.comp_hasDerivAt ρ₀ hx).congr_deriv ?_; ext k
  rw [ContinuousLinearMap.comp_apply]
  have h1 : (toDualInv (fderiv ℝ (fderiv ℝ φ) (x ρ₀) dx)).ofLp k =
      ⟪toDualInv (fderiv ℝ (fderiv ℝ φ) (x ρ₀) dx), EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
      (fderiv ℝ (fderiv ℝ φ) (x ρ₀) dx), EuclideanSpace.single k (1 : ℝ)⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
  simp only [dotProduct, Matrix.mulVec, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(Optimization.hessianMatrix_isSymm hφ).apply j k, mul_comm]

private lemma hasDerivAt_eval_comp {ι' : Type*} [Fintype ι'] {φ : EuclideanSpace ℝ ι' → ℝ}
    {x : ℝ → EuclideanSpace ℝ ι'} {dx : EuclideanSpace ℝ ι'} {ρ₀ : ℝ}
    (hφ : DifferentiableAt ℝ φ (x ρ₀)) (hx : HasDerivAt x dx ρ₀) :
    HasDerivAt (fun ρ ↦ φ (x ρ)) (∑ k : ι', (gradient φ (x ρ₀)).ofLp k * dx.ofLp k) ρ₀ := by
  refine (hφ.hasGradientAt.hasFDerivAt.comp_hasDerivAt ρ₀ hx).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]; simp [mul_comm]

/-- **Saddle-point ODE derivation along an active/inactive regular path segment**: on a
neighborhood of `ρ₀` where `(x, lam, om)` satisfies KKT stationarity and active constraints with
fixed sets `N_E(x(ρ₀)), Z_E(x(ρ₀)), P_E(x(ρ₀)), Z_I(x(ρ₀)), P_I(x(ρ₀))` and invertible
`saddleJacobianMatrix`, `(dx, dlam, dom)` equals `saddlePathRHS`. -/
theorem hasDerivAt_eq_saddlePathRHS_of_stationarity [DecidableEq ιEq] [DecidableEq ιIneq]
    (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {x : ℝ → EuclideanSpace ℝ ι} {lam : ℝ → ιEq → ℝ} {om : ℝ → ιIneq → ℝ}
    {dx : EuclideanSpace ℝ ι} {dlam : ιEq → ℝ} {dom : ιIneq → ℝ} {ρ₀ : ℝ}
    (hx : HasDerivAt x dx ρ₀)
    (hlam : ∀ i ∈ zeroEqSet P.eqCon (x ρ₀), HasDerivAt (fun ρ ↦ lam ρ i) (dlam i) ρ₀)
    (hom : ∀ j ∈ zeroIneqSet P.ineqCon (x ρ₀), HasDerivAt (fun ρ ↦ om ρ j) (dom j) ρ₀)
    (hf : ContDiffAt ℝ 2 P.obj (x ρ₀))
    (hEq_aff : ∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i))
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) (x ρ₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) (x ρ₀))
    (hUnit : IsUnit (saddleJacobianMatrix P ρ₀ (om ρ₀) (x ρ₀)))
    (hstat_ev : ∀ᶠ ρ in 𝓝 ρ₀,
      gradient P.obj (x ρ) +
        ρ • inactiveGradSumOn (negEqSet P.eqCon (x ρ₀)) (posEqSet P.eqCon (x ρ₀))
          (posIneqSet P.ineqCon (x ρ₀)) P.eqCon P.ineqCon (x ρ) +
        ∑ i ∈ zeroEqSet P.eqCon (x ρ₀), lam ρ i • gradient (P.eqCon i) (x ρ) +
        ∑ j ∈ zeroIneqSet P.ineqCon (x ρ₀), om ρ j • gradient (P.ineqCon j) (x ρ) = 0)
    (hactEq_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ zeroEqSet P.eqCon (x ρ₀), P.eqCon i (x ρ) = 0)
    (hactIn_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ zeroIneqSet P.ineqCon (x ρ₀), P.ineqCon j (x ρ) = 0) :
    Sum.elim dx.ofLp
        (Sum.elim (fun i : ↥(zeroEqSet P.eqCon (x ρ₀)) ↦ dlam i.1)
          (fun j : ↥(zeroIneqSet P.ineqCon (x ρ₀)) ↦ dom j.1)) =
      saddlePathRHS P ρ₀ (om ρ₀) (x ρ₀) := by
  have hU_der : activeJacMatrix P.eqCon P.ineqCon (x ρ₀) *ᵥ dx.ofLp = 0 := by
    ext (i | j)
    · have h0 := (hasDerivAt_const ρ₀ (0 : ℝ)).congr_of_eventuallyEq
        (hactEq_ev.mono fun ρ hρ ↦ hρ i.1 i.2)
      simpa [Matrix.mulVec, dotProduct, activeJacMatrix_def, activeJacMatrixOn_def] using
        (hasDerivAt_eval_comp (hEq i.1) hx).unique h0
    · have h0 := (hasDerivAt_const ρ₀ (0 : ℝ)).congr_of_eventuallyEq
        (hactIn_ev.mono fun ρ hρ ↦ hρ j.1 j.2)
      simpa [Matrix.mulVec, dotProduct, activeJacMatrix_def, activeJacMatrixOn_def] using
        (hasDerivAt_eval_comp ((hIneq j.1).differentiableAt (by norm_num)) hx).unique h0
  let N_E₀ := negEqSet P.eqCon (x ρ₀); let Z_E₀ := zeroEqSet P.eqCon (x ρ₀)
  let P_E₀ := posEqSet P.eqCon (x ρ₀); let Z_I₀ := zeroIneqSet P.ineqCon (x ρ₀)
  let P_I₀ := posIneqSet P.ineqCon (x ρ₀)
  have hgradEq : ∀ i, HasDerivAt (fun ρ ↦ gradient (P.eqCon i) (x ρ)) 0 ρ₀ := fun i ↦ by
    simpa only [fun y ↦ gradient_eq_of_affine (hEq_aff i).1 (hEq_aff i).2 (hEq i) y] using
      hasDerivAt_const ρ₀ (gradient (P.eqCon i) (x ρ₀))
  have hgradIn : ∀ j, HasDerivAt (fun ρ ↦ gradient (P.ineqCon j) (x ρ))
      (WithLp.toLp 2 (Optimization.hessianMatrix (P.ineqCon j) (x ρ₀) *ᵥ dx.ofLp)) ρ₀ :=
    fun j ↦ hasDerivAt_gradient_comp (hIneq j) hx
  have hu_der : HasDerivAt (fun ρ ↦ inactiveGradSumOn N_E₀ P_E₀ P_I₀ P.eqCon P.ineqCon (x ρ))
      (WithLp.toLp 2
        ((∑ j ∈ P_I₀, Optimization.hessianMatrix (P.ineqCon j) (x ρ₀)) *ᵥ dx.ofLp)) ρ₀ := by
    have heq : (fun ρ ↦ inactiveGradSumOn N_E₀ P_E₀ P_I₀ P.eqCon P.ineqCon (x ρ)) = fun ρ ↦
        -∑ i ∈ N_E₀, gradient (P.eqCon i) (x ρ) + ∑ i ∈ P_E₀, gradient (P.eqCon i) (x ρ) +
          ∑ j ∈ P_I₀, gradient (P.ineqCon j) (x ρ) := funext fun ρ ↦ by simp [inactiveGradSumOn_def]
    rw [heq]
    have hN : HasDerivAt (fun ρ ↦ -∑ i ∈ N_E₀, gradient (P.eqCon i) (x ρ)) 0 ρ₀ := by
      simpa using (HasDerivAt.fun_sum fun i _ ↦ hgradEq i).fun_neg
    have hP : HasDerivAt (fun ρ ↦ ∑ i ∈ P_E₀, gradient (P.eqCon i) (x ρ)) 0 ρ₀ := by
      simpa using HasDerivAt.fun_sum fun i _ ↦ hgradEq i
    have hPI : HasDerivAt (fun ρ ↦ ∑ j ∈ P_I₀, gradient (P.ineqCon j) (x ρ))
        (WithLp.toLp 2
          ((∑ j ∈ P_I₀, Optimization.hessianMatrix (P.ineqCon j) (x ρ₀)) *ᵥ dx.ofLp)) ρ₀ := by
      have hs := HasDerivAt.fun_sum fun j (_ : j ∈ P_I₀) ↦ hgradIn j
      convert hs using 1; ext k; simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.sum_mulVec]
    simpa [zero_add] using (hN.fun_add hP).fun_add hPI
  have hρu_der : HasDerivAt
      (fun ρ ↦ ρ • inactiveGradSumOn N_E₀ P_E₀ P_I₀ P.eqCon P.ineqCon (x ρ))
      ((1 : ℝ) • inactiveGradSum P.eqCon P.ineqCon (x ρ₀) +
        ρ₀ • WithLp.toLp 2
          ((∑ j ∈ P_I₀, Optimization.hessianMatrix (P.ineqCon j) (x ρ₀)) *ᵥ dx.ofLp)) ρ₀ :=
    ((hasDerivAt_id ρ₀).fun_smul hu_der).congr_deriv
      (by simp only [id_eq, inactiveGradSum_def, N_E₀, P_E₀, P_I₀]; module)
  have hZE_der : HasDerivAt (fun ρ ↦ ∑ i ∈ Z_E₀, lam ρ i • gradient (P.eqCon i) (x ρ))
      (∑ i ∈ Z_E₀, (dlam i • gradient (P.eqCon i) (x ρ₀) + lam ρ₀ i • (0 : EuclideanSpace ℝ ι)))
      ρ₀ := HasDerivAt.fun_sum fun i hi ↦ ((hlam i hi).fun_smul (hgradEq i)).congr_deriv (by module)
  have hZI_der : HasDerivAt (fun ρ ↦ ∑ j ∈ Z_I₀, om ρ j • gradient (P.ineqCon j) (x ρ))
      (∑ j ∈ Z_I₀, (dom j • gradient (P.ineqCon j) (x ρ₀) +
        om ρ₀ j • WithLp.toLp 2 (Optimization.hessianMatrix (P.ineqCon j) (x ρ₀) *ᵥ dx.ofLp)))
      ρ₀ := HasDerivAt.fun_sum fun j hj ↦ ((hom j hj).fun_smul (hgradIn j)).congr_deriv (by module)
  have hsum_eq := ((((hasDerivAt_gradient_comp hf hx).fun_add hρu_der).fun_add hZE_der).fun_add
    hZI_der).unique ((hasDerivAt_const ρ₀ (0 : EuclideanSpace ℝ ι)).congr_of_eventuallyEq hstat_ev)
  let q := Sum.elim (fun i : ↥Z_E₀ ↦ dlam i.1) (fun j : ↥Z_I₀ ↦ dom j.1)
  have hlin : saddleHessianBlock P ρ₀ (om ρ₀) (x ρ₀) *ᵥ dx.ofLp +
      (activeJacMatrix P.eqCon P.ineqCon (x ρ₀))ᵀ *ᵥ q =
      -(inactiveGradSum P.eqCon P.ineqCon (x ρ₀)).ofLp := by
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp k) hsum_eq
    have hUT : ((activeJacMatrix P.eqCon P.ineqCon (x ρ₀))ᵀ *ᵥ q) k =
        (∑ i ∈ zeroEqSet P.eqCon (x ρ₀), (gradient (P.eqCon i) (x ρ₀)).ofLp k * dlam i) +
          (∑ j ∈ zeroIneqSet P.ineqCon (x ρ₀), (gradient (P.ineqCon j) (x ρ₀)).ofLp k * dom j) := by
      dsimp only [q]; rw [activeJacMatrix_def, activeJacMatrixOn_def]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      congr 1
      · exact Finset.sum_attach _ fun i ↦ (gradient (P.eqCon i) (x ρ₀)).ofLp k * dlam i
      · exact Finset.sum_attach _ fun j ↦ (gradient (P.ineqCon j) (x ρ₀)).ofLp k * dom j
    have hH : (saddleHessianBlock P ρ₀ (om ρ₀) (x ρ₀) *ᵥ dx.ofLp) k =
        (Optimization.hessianMatrix P.obj (x ρ₀) *ᵥ dx.ofLp) k +
          ρ₀ * ((∑ j ∈ P_I₀, Optimization.hessianMatrix (P.ineqCon j) (x ρ₀)) *ᵥ dx.ofLp) k +
          ∑ j ∈ Z_I₀, om ρ₀ j * (Optimization.hessianMatrix (P.ineqCon j) (x ρ₀) *ᵥ dx.ofLp) k := by
      simp only [saddleHessianBlock_def, P_I₀, Z_I₀, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.sum_mulVec, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_zero,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply, smul_eq_mul, one_smul,
      smul_zero, add_zero, Finset.sum_add_distrib] at hk
    rw [Pi.add_apply, Pi.neg_apply, hH, hUT]
    simp only [Z_E₀, Z_I₀, P_I₀] at hk hH ⊢
    simp_rw [mul_comm (dlam _) _, mul_comm (dom _) _] at hk
    linarith
  have hM' : IsUnit (Matrix.stabilizedSaddleMatrix
      (saddleHessianBlock P ρ₀ (om ρ₀) (x ρ₀)) (activeJacMatrix P.eqCon P.ineqCon (x ρ₀)) 0) :=
    saddleJacobianMatrix_def P ρ₀ (om ρ₀) (x ρ₀) ▸ hUnit
  exact (neg_inv_stabilizedSaddle_mulVec_eq hM' hlin hU_der).symm

end SaddleDiff

end SaddleHelpers

/-! ### 1. Projection onto the Feasible Region (Half-Disk Example) -/

section HalfDiskProjection

/-- Exact penalty convex program for Euclidean projection onto the closed left half-disk
`{x ∈ ℝ² | (1/2)(‖x‖² - 1) ≤ 0 ∧ -x₀ ≤ 0}`. -/
def halfDiskProjProgram (b : EuclideanSpace ℝ (Fin 2)) :
    ConvProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 2) where
  obj x := (1 / 2 : ℝ) * ‖x - b‖ ^ 2
  eqCon := isEmptyElim
  ineqCon j x := if j = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 else -x.ofLp 0

theorem halfDiskProjProgram_def (b : EuclideanSpace ℝ (Fin 2)) :
    halfDiskProjProgram b =
      ⟨fun x ↦ (1 / 2 : ℝ) * ‖x - b‖ ^ 2, isEmptyElim,
        fun j x ↦ if j = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 else -x.ofLp 0⟩ := rfl

@[simp, grind =]
theorem halfDiskProjProgram_obj (b x : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).obj x = (1 / 2 : ℝ) * ‖x - b‖ ^ 2 := rfl

@[simp, grind =]
theorem halfDiskProjProgram_ineqCon_zero (b x : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).ineqCon 0 x = (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 := rfl

@[simp, grind =]
theorem halfDiskProjProgram_ineqCon_one (b x : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).ineqCon 1 x = -x.ofLp 0 := rfl

/-- Feasibility equivalence: `halfDiskProjProgram b` encodes the closed right half-disk
`{x | ‖x‖² ≤ 1 ∧ 0 ≤ x₀}`. -/
theorem isFeasible_halfDiskProj_iff (b x : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).IsFeasible x ↔ ‖x‖ ^ 2 ≤ 1 ∧ 0 ≤ x.ofLp 0 := by
  rw [ConvProgram.isFeasible_iff, Fin.forall_fin_two]
  simp only [IsEmpty.forall_iff, true_and, halfDiskProjProgram_ineqCon_zero,
    halfDiskProjProgram_ineqCon_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Slater's constraint qualification holds for `halfDiskProjProgram b` at `(1 / 2, 0)`. -/
theorem hasSlaterCondition_halfDiskProj (b : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasSlaterCondition
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Empty, (halfDiskProjProgram b).eqCon i x = 0}
      (halfDiskProjProgram b).ineqCon := by
  rw [TauCeti.hasSlaterCondition_iff]
  refine ⟨WithLp.toLp 2 ![1 / 2, 0], fun i ↦ i.elim, fun j ↦ ?_⟩
  fin_cases j <;> dsimp
  · rw [euclideanSpace_norm_sq_fin2]; norm_num
  · norm_num

/-- Strict convexity of the half-disk projection objective `(halfDiskProjProgram b).obj`. -/
theorem strictConvexOn_halfDiskProj_obj (b : EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ Set.univ (halfDiskProjProgram b).obj := by
  refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hαβ ↦ ?_⟩
  have hsc := (Convex.strictConvexOn_univ_norm_sq (F := EuclideanSpace ℝ (Fin 2))).2
    (mem_univ (x - b)) (mem_univ (y - b)) (fun h ↦ hxy (sub_left_inj.mp h)) hα hβ hαβ
  have hpt : (α • x + β • y) - b = α • (x - b) + β • (y - b) := by
    calc (α • x + β • y) - b = (α • x + β • y) - (α + β) • b := by rw [hαβ, one_smul]
      _ = α • (x - b) + β • (y - b) := by module
  simp only [halfDiskProjProgram_obj, smul_eq_mul] at hsc ⊢; rw [hpt]; linarith

/-- Convexity of the half-disk inequality constraint functions. -/
theorem convexOn_halfDiskProj_ineqCon (b : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    ConvexOn ℝ Set.univ ((halfDiskProjProgram b).ineqCon j) := by
  fin_cases j
  · refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    have hc := (Convex.strictConvexOn_univ_norm_sq (F := EuclideanSpace ℝ (Fin 2))).convexOn.2
      (mem_univ x) (mem_univ y) hα hβ hαβ
    change (1 / 2 : ℝ) * ‖α • x + β • y‖ ^ 2 - 1 / 2 ≤
      α * ((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2) + β * ((1 / 2 : ℝ) * ‖y‖ ^ 2 - 1 / 2)
    simp only [smul_eq_mul] at hc; linarith
  · refine ⟨convex_univ, fun x _ y _ α β _ _ _ ↦ ?_⟩
    change -((α • x + β • y).ofLp 0) ≤ α * (-x.ofLp 0) + β * (-y.ofLp 0)
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- `halfDiskProjProgram b` is a convex program. -/
theorem isConvexProgram_halfDiskProj (b : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).IsConvexProgram :=
  ⟨(strictConvexOn_halfDiskProj_obj b).convexOn, isEmptyElim, convexOn_halfDiskProj_ineqCon b⟩

/-- Strict convexity of `(halfDiskProjProgram b).exactPenalty ρ` for all `ρ ≥ 0`. -/
theorem strictConvexOn_halfDiskProj_exactPenalty (b : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : StrictConvexOn ℝ Set.univ ((halfDiskProjProgram b).exactPenalty ρ) :=
  ConvProgram.strictConvexOn_exactPenalty_of_strictConvexOn _
    (strictConvexOn_halfDiskProj_obj b) isEmptyElim (convexOn_halfDiskProj_ineqCon b) hρ

/-- Coercivity of `(halfDiskProjProgram b).obj` along `cocompact`. -/
theorem tendsto_halfDiskProj_obj_cocompact (b : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (halfDiskProjProgram b).obj (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_atTop_mono
    (fun x ↦ by linarith [norm_sub_norm_le x b])
    ((tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))).atTop_add
      (tendsto_const_nhds (x := -‖b‖))))).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)

/-- Coercivity of `(halfDiskProjProgram b).exactPenalty ρ` for every `ρ ≥ 0`. -/
theorem tendsto_halfDiskProj_exactPenalty_cocompact (b : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    Tendsto ((halfDiskProjProgram b).exactPenalty ρ)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
  ConvProgram.isCoercive_exactPenalty_of_isCoercive_obj _ hρ (tendsto_halfDiskProj_obj_cocompact b)

/-- At `ρ = 0`, `b` is the unique global minimizer of `(halfDiskProjProgram b).exactPenalty 0`. -/
theorem isMinOn_halfDiskProj_exactPenalty_zero (b : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn ((halfDiskProjProgram b).exactPenalty 0) Set.univ b := fun x _ ↦ by
  change (halfDiskProjProgram b).exactPenalty 0 b ≤ (halfDiskProjProgram b).exactPenalty 0 x
  rw [ConvProgram.exactPenalty_zero, ConvProgram.exactPenalty_zero, halfDiskProjProgram_obj,
    halfDiskProjProgram_obj, sub_self, norm_zero, sq, mul_zero, mul_zero]; positivity

/-- Uniqueness of the unconstrained starting point `x(0) = b` for `halfDiskProjProgram b`. -/
theorem eq_of_isMinOn_halfDiskProj_exactPenalty_zero (b : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : IsMinOn ((halfDiskProjProgram b).exactPenalty 0) Set.univ x) : x = b :=
  (strictConvexOn_halfDiskProj_exactPenalty b le_rfl).eq_of_isMinOn hx
    (isMinOn_halfDiskProj_exactPenalty_zero b) (mem_univ x) (mem_univ b)

/-- Existence and uniqueness of the exact penalty minimizer `x(ρ)` for all `ρ ≥ 0`. -/
theorem existsUnique_isMinOn_halfDiskProj_exactPenalty (b : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      IsMinOn ((halfDiskProjProgram b).exactPenalty ρ) Set.univ x := by
  have hP := isConvexProgram_halfDiskProj b
  simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
    existsUnique_isMinOn_penalized (g := (halfDiskProjProgram b).eqCon)
      (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ)) isEmptyElim
      (fun j ↦ continuousOn_univ.mp ((hP.2.2 j).continuousOn isOpen_univ))
      (by simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
        strictConvexOn_halfDiskProj_exactPenalty b hρ)
      (by simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
        tendsto_halfDiskProj_exactPenalty_cocompact b hρ)

/-- Continuity of the exact penalty solution path `x(ρ)` on `[0, ∞)` for `halfDiskProjProgram`. -/
theorem continuousOn_halfDiskProj_solutionPath (b : EuclideanSpace ℝ (Fin 2))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hmin : ∀ ρ ≥ 0, IsMinOn ((halfDiskProjProgram b).exactPenalty ρ) Set.univ (x ρ)) :
    ContinuousOn x (Set.Ici (0 : ℝ)) := by
  have hP := isConvexProgram_halfDiskProj b
  exact continuousOn_solutionPath_Ici (g := (halfDiskProjProgram b).eqCon)
    (continuousOn_univ.mp (hP.1.continuousOn isOpen_univ)) isEmptyElim
    (fun j ↦ continuousOn_univ.mp ((hP.2.2 j).continuousOn isOpen_univ))
    (tendsto_halfDiskProj_obj_cocompact b)
    (fun ρ hρ ↦ by
      simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
        strictConvexOn_halfDiskProj_exactPenalty b hρ)
    (fun ρ hρ ↦ by
      simpa only [ConvProgram.exactPenalty_def, Fintype.sum_empty, mul_zero, add_zero] using
        hmin ρ hρ)

private lemma halfDisk_obj_eq_quad (b : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).obj = fun z ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z.ofLp)) +
        (-b.ofLp) ⬝ᵥ z.ofLp + (1 / 2 : ℝ) * ‖b‖ ^ 2 := funext fun z ↦ by
  simp only [halfDiskProjProgram_obj, euclideanSpace_norm_sq_fin2, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Pi.neg_apply]; ring

private lemma halfDisk_ineq0_eq_quad (b : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).ineqCon 0 = fun z ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z.ofLp)) +
        (0 : Fin 2 → ℝ) ⬝ᵥ z.ofLp + (-1 / 2) := funext fun z ↦ by
  simp only [halfDiskProjProgram_ineqCon_zero, euclideanSpace_norm_sq_fin2, Matrix.one_mulVec,
    dotProduct, Fin.sum_univ_two, Pi.zero_apply]; ring

private lemma halfDisk_ineq1_eq_quad (b : EuclideanSpace ℝ (Fin 2)) :
    (halfDiskProjProgram b).ineqCon 1 = fun z ↦
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z.ofLp)) +
        (-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) ⬝ᵥ z.ofLp + 0 := funext fun z ↦ by
  simp [halfDiskProjProgram_ineqCon_one, dotProduct, Fin.sum_univ_two, EuclideanSpace.single]

private lemma halfDisk_half_norm_sub_hasGradientAt (b x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2) (x - b) x := by
  have h := halfDisk_obj_eq_quad b ▸ quadForm_hasGradientAt Matrix.isSymm_one (-b.ofLp) _ x
  rwa [show WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp + -b.ofLp) = x - b by
    ext k; simp [Matrix.one_mulVec, sub_eq_add_neg]] at h

private lemma halfDisk_ineq0_hasGradientAt (b x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ((halfDiskProjProgram b).ineqCon 0) x x := by
  have h := halfDisk_ineq0_eq_quad b ▸ quadForm_hasGradientAt Matrix.isSymm_one 0 (-1 / 2) x
  rwa [show WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp + 0) = x by ext k; simp] at h

private lemma halfDisk_ineq1_hasGradientAt (b x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ((halfDiskProjProgram b).ineqCon 1) (-EuclideanSpace.single (0 : Fin 2) 1) x := by
  have h := halfDisk_ineq1_eq_quad b ▸ quadForm_hasGradientAt (M := (0 : Matrix (Fin 2) (Fin 2) ℝ))
    Matrix.isSymm_zero (-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) 0 x
  convert h using 1; ext k; simp [EuclideanSpace.single, Pi.single_apply]

/-- Smoothness (`C^∞`) of the half-disk objective and inequality constraints. -/
theorem contDiff_halfDiskProj (b : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (halfDiskProjProgram b).obj ∧
      ∀ j, ContDiff ℝ (⊤ : WithTop ℕ∞) ((halfDiskProjProgram b).ineqCon j) := by
  refine ⟨halfDisk_obj_eq_quad b ▸ quadForm_contDiff 1 (-b.ofLp) _, fun j ↦ ?_⟩
  fin_cases j
  · exact halfDisk_ineq0_eq_quad b ▸ quadForm_contDiff 1 0 (-1 / 2)
  · exact halfDisk_ineq1_eq_quad b ▸
      quadForm_contDiff 0 (-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) 0

/-- Exact gradients of `f`, `h₁`, and `h₂` in the half-disk projection problem. -/
theorem gradient_halfDiskProj (b x : EuclideanSpace ℝ (Fin 2)) :
    gradient (halfDiskProjProgram b).obj x = x - b ∧
      gradient ((halfDiskProjProgram b).ineqCon 0) x = x ∧
      gradient ((halfDiskProjProgram b).ineqCon 1) x = -EuclideanSpace.single 0 1 :=
  ⟨(halfDisk_half_norm_sub_hasGradientAt b x).gradient,
    (halfDisk_ineq0_hasGradientAt b x).gradient, (halfDisk_ineq1_hasGradientAt b x).gradient⟩

/-- Exact Hessian matrices `d²f = I₂`, `d²h₁ = I₂`, and `d²h₂ = 0` in the half-disk projection
problem. -/
theorem hessianMatrix_halfDiskProj (b x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix (halfDiskProjProgram b).obj x = 1 ∧
      Optimization.hessianMatrix ((halfDiskProjProgram b).ineqCon 0) x = 1 ∧
      Optimization.hessianMatrix ((halfDiskProjProgram b).ineqCon 1) x = 0 :=
  ⟨halfDisk_obj_eq_quad b ▸ quadForm_hessianMatrix Matrix.isSymm_one (-b.ofLp) _ x,
    halfDisk_ineq0_eq_quad b ▸ quadForm_hessianMatrix Matrix.isSymm_one 0 (-1 / 2) x,
    halfDisk_ineq1_eq_quad b ▸
      quadForm_hessianMatrix Matrix.isSymm_zero (-(EuclideanSpace.single 0 (1 : ℝ)).ofLp) 0 x⟩

private lemma halfDisk_emptyZ_rhs {b x : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (om : Fin 2 → ℝ)
    (hzero : zeroIneqSet (halfDiskProjProgram b).ineqCon x = ∅)
    {c : ℝ} (hc : c ≠ 0) (hHess : saddleHessianBlock (halfDiskProjProgram b) ρ om x = c • 1)
    {u : Fin 2 → ℝ}
    (hu : c • u =
      -(inactiveGradSum (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x).ofLp) :
    IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) ∧
      ∀ k : Fin 2, saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl k) = u k := by
  have hEmpty : IsEmpty (↥(zeroEqSet (halfDiskProjProgram b).eqCon x) ⊕
      ↥(zeroIneqSet (halfDiskProjProgram b).ineqCon x)) := by
    rw [hzero]; exact ⟨fun s ↦ s.elim (fun a ↦ a.1.elim) (fun a ↦ Finset.notMem_empty _ a.2)⟩
  have hA_unit : IsUnit (saddleHessianBlock (halfDiskProjProgram b) ρ om x) := by
    rw [hHess, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one]; exact (pow_ne_zero 2 hc).isUnit
  have hM_unit : IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) := by
    rw [saddleJacobianMatrix_def, Matrix.isUnit_stabilizedSaddleMatrix_iff _ _ hA_unit,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]; exact one_ne_zero.isUnit
  have hM' : IsUnit (Matrix.stabilizedSaddleMatrix
      (saddleHessianBlock (halfDiskProjProgram b) ρ om x)
      (activeJacMatrix (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x) 0) :=
    saddleJacobianMatrix_def (halfDiskProjProgram b) ρ om x ▸ hM_unit
  let q0 : ↥(zeroEqSet (halfDiskProjProgram b).eqCon x) ⊕
      ↥(zeroIneqSet (halfDiskProjProgram b).ineqCon x) → ℝ := 0
  have hrhs := neg_inv_stabilizedSaddle_mulVec_eq hM' (f := (inactiveGradSum
      (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x).ofLp) (u := u) (q := q0)
    (by ext i; rw [hHess, Matrix.smul_mulVec, Matrix.one_mulVec]
        simpa [q0, Matrix.mulVec_transpose, add_zero] using congr_fun hu i)
    (by ext a; exact (hEmpty.false a).elim)
  rw [← saddleJacobianMatrix_def, ← saddlePathRHS_def] at hrhs
  exact ⟨hM_unit, fun k ↦ congr_fun hrhs (Sum.inl k)⟩

private lemma halfDisk_oneZ_rhs {b x : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (om : Fin 2 → ℝ)
    {j₀ : Fin 2} (hzero : zeroIneqSet (halfDiskProjProgram b).ineqCon x = {j₀})
    {c : ℝ} (hc : c ≠ 0) (hHess : saddleHessianBlock (halfDiskProjProgram b) ρ om x = c • 1)
    {r₀ : Fin 2 → ℝ}
    (hU_row : ∀ k : Fin 2, activeJacMatrix (halfDiskProjProgram b).eqCon
      (halfDiskProjProgram b).ineqCon x (Sum.inr ⟨j₀, by rw [hzero]; simp⟩) k = r₀ k)
    (hr₀ : r₀ 0 ^ 2 + r₀ 1 ^ 2 ≠ 0) {u : Fin 2 → ℝ} {q₀ : ℝ}
    (hlin : ∀ i : Fin 2, c * u i + r₀ i * q₀ =
      -(inactiveGradSum (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x).ofLp i)
    (horth : r₀ 0 * u 0 + r₀ 1 * u 1 = 0) :
    IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) ∧
      (∀ k : Fin 2, saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl k) = u k) ∧
      ∀ hj : j₀ ∈ zeroIneqSet (halfDiskProjProgram b).ineqCon x,
        saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inr (Sum.inr ⟨j₀, hj⟩)) = q₀ := by
  let idx : ↥(zeroEqSet (halfDiskProjProgram b).eqCon x) ⊕
      ↥(zeroIneqSet (halfDiskProjProgram b).ineqCon x) := Sum.inr ⟨j₀, by rw [hzero]; simp⟩
  have huniq : ∀ r, r = idx := by
    rintro (i | j); · exact i.1.elim
    · congr 1; exact Subtype.ext (by simpa [hzero] using j.2)
  have hA_unit : IsUnit (saddleHessianBlock (halfDiskProjProgram b) ρ om x) := by
    rw [hHess, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one]; exact (pow_ne_zero 2 hc).isUnit
  let U := activeJacMatrix (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x
  have hSchur : Matrix.stabilizedSchur (saddleHessianBlock (halfDiskProjProgram b) ρ om x) U 0
      idx idx = c⁻¹ * (r₀ 0 ^ 2 + r₀ 1 ^ 2) := by
    rw [Matrix.stabilizedSchur_def, _root_.add_zero, hHess,
      show (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • 1 from Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc,
          one_smul])]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, smul_eq_mul]
    dsimp only [U]; rw [hU_row 0, hU_row 1]; norm_num; ring
  have hM_unit : IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) := by
    rw [saddleJacobianMatrix_def, Matrix.isUnit_stabilizedSaddleMatrix_iff _ _ hA_unit,
      Matrix.isUnit_iff_isUnit_det, det_unique_of_forall_eq idx huniq]
    change IsUnit (Matrix.stabilizedSchur (saddleHessianBlock (halfDiskProjProgram b) ρ om x) U 0
      idx idx)
    rw [hSchur]; exact (mul_ne_zero (inv_ne_zero hc) hr₀).isUnit
  have hM' : IsUnit (Matrix.stabilizedSaddleMatrix
      (saddleHessianBlock (halfDiskProjProgram b) ρ om x) U 0) :=
    saddleJacobianMatrix_def (halfDiskProjProgram b) ρ om x ▸ hM_unit
  let qVec : ↥(zeroEqSet (halfDiskProjProgram b).eqCon x) ⊕
      ↥(zeroIneqSet (halfDiskProjProgram b).ineqCon x) → ℝ := fun _ ↦ q₀
  have hrhs := neg_inv_stabilizedSaddle_mulVec_eq hM' (f := (inactiveGradSum
      (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x).ofLp) (u := u) (q := qVec)
    (by ext i; have hUT : (Uᵀ *ᵥ qVec) i = r₀ i * q₀ := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single idx (fun r hr ↦ absurd (huniq r) hr)]
          dsimp only [Matrix.transpose_apply, U, qVec]; rw [hU_row i, mul_comm]
        rw [hHess, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hUT]; exact hlin i)
    (by ext r; rw [huniq r]; dsimp only [U]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
        rw [hU_row 0, hU_row 1]; exact horth)
  rw [← saddleJacobianMatrix_def, ← saddlePathRHS_def] at hrhs
  refine ⟨hM_unit, fun k ↦ congr_fun hrhs (Sum.inl k), fun hj ↦ ?_⟩
  have heq : (Sum.inr (Sum.inr ⟨j₀, hj⟩) : Fin 2 ⊕ (↥(zeroEqSet (halfDiskProjProgram b).eqCon x) ⊕
      ↥(zeroIneqSet (halfDiskProjProgram b).ineqCon x))) = Sum.inr idx := rfl
  simpa [qVec, heq] using congr_fun hrhs (Sum.inr idx)

/-- **Half-disk Region 1 ODE RHS (`‖x‖² > 1`, `x₀ > 0`)**:
`saddlePathRHS` is well-defined (`IsUnit` when `1 + ρ ≠ 0`) and equals `-(1 + ρ)⁻¹ • x`. -/
theorem halfDisk_region1_saddlePathRHS {b x : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} (hρ : 1 + ρ ≠ 0) (om : Fin 2 → ℝ) (hx1 : 1 < ‖x‖ ^ 2) (hx2 : 0 < x.ofLp 0) :
    IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) ∧
      (∀ k : Fin 2, saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl k) =
        -(1 / (1 + ρ)) * x.ofLp k) := by
  have hpos : posIneqSet (halfDiskProjProgram b).ineqCon x = {0} := by
    ext j; fin_cases j <;> simp [mem_posIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hzero : zeroIneqSet (halfDiskProjProgram b).ineqCon x = ∅ := by
    ext j; fin_cases j <;> simp [mem_zeroIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hHess : saddleHessianBlock (halfDiskProjProgram b) ρ om x = (1 + ρ) • 1 := by
    simp only [saddleHessianBlock_def, hpos, hzero, Finset.sum_singleton, Finset.sum_empty,
      add_zero, (hessianMatrix_halfDiskProj b x).1, (hessianMatrix_halfDiskProj b x).2.1]
    ext i j; simp; ring
  have hu :
      inactiveGradSum (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x = x := by
    simp [inactiveGradSum_def, inactiveGradSumOn_def, hpos, negEqSet_empty, posEqSet_empty,
      (gradient_halfDiskProj b x).2.1]
  exact halfDisk_emptyZ_rhs om hzero hρ hHess (by ext k; rw [hu]; simp; field_simp [hρ])

/-- **Half-disk Region 2 ODE RHS (`|x₁| > 1`, `x₀ = 0`)**:
when `1 + ρ ≠ 0`, `saddleJacobianMatrix` is invertible, `dx₀/dρ = 0`, `dx₁/dρ = -(1/(1+ρ)) x₁`,
and `dω₁/dρ = 0`. -/
theorem halfDisk_region2_saddlePathRHS {b x : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} (hρ : 1 + ρ ≠ 0) (om : Fin 2 → ℝ) (hx1 : 1 < |x.ofLp 1|) (hx2 : x.ofLp 0 = 0) :
    IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 0) = 0 ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 1) = -(1 / (1 + ρ)) * x.ofLp 1 ∧
      ∀ h1 : (1 : Fin 2) ∈ zeroIneqSet (halfDiskProjProgram b).ineqCon x,
        saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inr (Sum.inr ⟨1, h1⟩)) = 0 := by
  have hsq : 1 < (x.ofLp 1) ^ 2 := by nlinarith [sq_abs (x.ofLp 1)]
  have hnorm : 1 < ‖x‖ ^ 2 := by rw [euclideanSpace_norm_sq_fin2, hx2]; linarith
  have hpos : posIneqSet (halfDiskProjProgram b).ineqCon x = {0} := by
    ext j; fin_cases j <;> simp [mem_posIneqSet_iff, hx2]; nlinarith [norm_nonneg x]
  have hzero : zeroIneqSet (halfDiskProjProgram b).ineqCon x = {1} := by
    ext j; fin_cases j <;> simp [mem_zeroIneqSet_iff, hx2]; nlinarith [norm_nonneg x]
  have hHess : saddleHessianBlock (halfDiskProjProgram b) ρ om x = (1 + ρ) • 1 := by
    simp only [saddleHessianBlock_def, hpos, hzero, Finset.sum_singleton,
      (hessianMatrix_halfDiskProj b x).1, (hessianMatrix_halfDiskProj b x).2.1,
      (hessianMatrix_halfDiskProj b x).2.2, smul_zero, add_zero]
    ext i j; simp; ring
  have hu :
      inactiveGradSum (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x = x := by
    simp [inactiveGradSum_def, inactiveGradSumOn_def, hpos, negEqSet_empty, posEqSet_empty,
      (gradient_halfDiskProj b x).2.1]
  have hres := halfDisk_oneZ_rhs (j₀ := 1) om hzero hρ hHess
    (r₀ := ![-1, 0]) (u := ![0, -(1 / (1 + ρ)) * x.ofLp 1]) (q₀ := 0)
    (fun k ↦ by fin_cases k <;> simp [activeJacMatrix_def,
      (gradient_halfDiskProj b x).2.2, EuclideanSpace.single])
    (by norm_num) (fun i ↦ by rw [hu]; fin_cases i <;> simp [hx2]; field_simp [hρ]) (by simp)
  exact ⟨hres.1, hres.2.1 0, hres.2.1 1, hres.2.2⟩

/-- Explicit `3 × 3` matrix inverse identity for half-disk Region 2 (`x₀ = 0`, `1 + ρ ≠ 0`). -/
theorem halfDisk_region2_explicit_matrix_inv {ρ x₀ x₁ : ℝ} (hρ : 1 + ρ ≠ 0) (hx₀ : x₀ = 0) :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![1 + ρ, 0, -1; 0, 1 + ρ, 0; -1, 0, 0]
    IsUnit M ∧ -(M⁻¹ *ᵥ ![x₀, x₁, 0]) = -(1 / (1 + ρ)) • ![0, x₁, 0] := by
  intro M
  have hdet : M.det = -(1 + ρ) := by rw [Matrix.det_fin_three]; simp [M]
  have hM : IsUnit M :=
    Matrix.isUnit_iff_isUnit_det M |>.mpr (by rw [hdet]; exact (neg_ne_zero.mpr hρ).isUnit)
  refine ⟨hM, neg_inv_mulVec_eq_of_mulVec_neg hM ?_⟩
  ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx₀]
  field_simp [hρ]

/-- **Half-disk Region 3 ODE RHS (`‖x‖² > 1`, `x₀ < 0`)**:
when `1 + ρ ≠ 0`, `dx₀/dρ = -(1/(1+ρ))(x₀ - 1)` and `dx₁/dρ = -(1/(1+ρ)) x₁`. -/
theorem halfDisk_region3_saddlePathRHS {b x : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} (hρ : 1 + ρ ≠ 0) (om : Fin 2 → ℝ) (hx1 : 1 < ‖x‖ ^ 2) (hx2 : x.ofLp 0 < 0) :
    IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 0) = -(1 / (1 + ρ)) * (x.ofLp 0 - 1) ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 1) = -(1 / (1 + ρ)) * x.ofLp 1 := by
  have hpos : posIneqSet (halfDiskProjProgram b).ineqCon x = Finset.univ := by
    ext j; fin_cases j <;> simp [mem_posIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hzero : zeroIneqSet (halfDiskProjProgram b).ineqCon x = ∅ := by
    ext j; fin_cases j <;> simp [mem_zeroIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hHess : saddleHessianBlock (halfDiskProjProgram b) ρ om x = (1 + ρ) • 1 := by
    simp only [saddleHessianBlock_def, hpos, hzero, Fin.sum_univ_two, Finset.sum_empty, add_zero,
      (hessianMatrix_halfDiskProj b x).1, (hessianMatrix_halfDiskProj b x).2.1,
      (hessianMatrix_halfDiskProj b x).2.2]
    ext i j; simp; ring
  have hu : inactiveGradSum (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x =
      x - EuclideanSpace.single 0 (1 : ℝ) := by
    simp [inactiveGradSum_def, inactiveGradSumOn_def, hpos, Fin.sum_univ_two, negEqSet_empty,
      posEqSet_empty, (gradient_halfDiskProj b x).2.1, (gradient_halfDiskProj b x).2.2,
      sub_eq_add_neg]
  have hres := halfDisk_emptyZ_rhs om hzero hρ hHess
    (u := fun k ↦ -(1 / (1 + ρ)) * (if k = 0 then x.ofLp 0 - 1 else x.ofLp 1))
    (by ext k; rw [hu]; fin_cases k <;> simp [EuclideanSpace.single] <;> field_simp [hρ]; ring)
  exact ⟨hres.1, hres.2 0, hres.2 1⟩

/-- **Half-disk Region 4 ODE RHS (`‖x‖² = 1`, `x₀ < 0`) — repaired signs**:
when `1 + om 0 ≠ 0`, `saddleJacobianMatrix` is invertible and
`dx₀/dρ = x₁² / (1 + om 0)`, `dx₁/dρ = -(x₀ x₁) / (1 + om 0)`, `dom₀/dρ = x₀`. -/
theorem halfDisk_region4_saddlePathRHS {b x : EuclideanSpace ℝ (Fin 2)}
    (ρ : ℝ) {om : Fin 2 → ℝ} (hω : 1 + om 0 ≠ 0) (hx1 : ‖x‖ ^ 2 = 1) (hx2 : x.ofLp 0 < 0) :
    IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 0) = (x.ofLp 1) ^ 2 / (1 + om 0) ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 1) =
        -(x.ofLp 0 * x.ofLp 1) / (1 + om 0) ∧
      ∀ h0 : (0 : Fin 2) ∈ zeroIneqSet (halfDiskProjProgram b).ineqCon x,
        saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inr (Sum.inr ⟨0, h0⟩)) = x.ofLp 0 := by
  have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1 := by rwa [← euclideanSpace_norm_sq_fin2]
  have hpos : posIneqSet (halfDiskProjProgram b).ineqCon x = {1} := by
    ext j; fin_cases j <;> simp [mem_posIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hzero : zeroIneqSet (halfDiskProjProgram b).ineqCon x = {0} := by
    ext j; fin_cases j <;> simp [mem_zeroIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hHess : saddleHessianBlock (halfDiskProjProgram b) ρ om x = (1 + om 0) • 1 := by
    simp only [saddleHessianBlock_def, hpos, hzero, Finset.sum_singleton,
      (hessianMatrix_halfDiskProj b x).1, (hessianMatrix_halfDiskProj b x).2.1,
      (hessianMatrix_halfDiskProj b x).2.2, smul_zero, add_zero]
    ext i j; simp; ring
  have hu : inactiveGradSum (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x =
      -EuclideanSpace.single 0 (1 : ℝ) := by
    simp [inactiveGradSum_def, inactiveGradSumOn_def, hpos, negEqSet_empty, posEqSet_empty,
      (gradient_halfDiskProj b x).2.2]
  have hres := halfDisk_oneZ_rhs (j₀ := 0) om hzero hω hHess
    (r₀ := x.ofLp) (u := ![(x.ofLp 1) ^ 2 / (1 + om 0), -(x.ofLp 0 * x.ofLp 1) / (1 + om 0)])
    (q₀ := x.ofLp 0) (fun k ↦ by simp [activeJacMatrix_def, (gradient_halfDiskProj b x).2.1])
    (by linarith [hsq])
    (fun i ↦ by rw [hu]; fin_cases i
                · simp [EuclideanSpace.single]; field_simp [hω]; nlinarith [hsq]
                · simp [EuclideanSpace.single]; field_simp [hω]; ring)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hω]; ring)
  exact ⟨hres.1, hres.2.1 0, hres.2.1 1, hres.2.2⟩

/-- Explicit `3 × 3` matrix inverse identity for half-disk Region 4 (`‖x‖² = 1`, `1 + om₀ ≠ 0`). -/
theorem halfDisk_region4_explicit_matrix_inv {om₀ x₀ x₁ : ℝ} (hω : 1 + om₀ ≠ 0)
    (hcirc : x₀ ^ 2 + x₁ ^ 2 = 1) :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![1 + om₀, 0, x₀; 0, 1 + om₀, x₁; x₀, x₁, 0]
    IsUnit M ∧ -(M⁻¹ *ᵥ ![-1, 0, 0]) = ![x₁ ^ 2 / (1 + om₀), -(x₀ * x₁) / (1 + om₀), x₀] := by
  intro M
  have hdet : M.det = -(1 + om₀) := by
    rw [Matrix.det_fin_three]; have h : -(1 + om₀) * (x₀ ^ 2 + x₁ ^ 2) = -(1 + om₀) := by
      rw [hcirc, mul_one]
    simp [M]; linear_combination h
  have hM : IsUnit M :=
    Matrix.isUnit_iff_isUnit_det M |>.mpr (by rw [hdet]; exact (neg_ne_zero.mpr hω).isUnit)
  refine ⟨hM, neg_inv_mulVec_eq_of_mulVec_neg hM ?_⟩
  ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · field_simp [hω]; nlinarith [hcirc]
  · field_simp [hω]; ring
  · field_simp [hω]; ring

/-- **Half-disk Region 5 ODE RHS (`‖x‖² < 1`, `x₀ < 0`)**:
`saddleJacobianMatrix` is invertible and `dx/dρ = (1, 0)`. -/
theorem halfDisk_region5_saddlePathRHS {b x : EuclideanSpace ℝ (Fin 2)}
    (ρ : ℝ) (om : Fin 2 → ℝ) (hx1 : ‖x‖ ^ 2 < 1) (hx2 : x.ofLp 0 < 0) :
    IsUnit (saddleJacobianMatrix (halfDiskProjProgram b) ρ om x) ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 0) = 1 ∧
      saddlePathRHS (halfDiskProjProgram b) ρ om x (Sum.inl 1) = 0 := by
  have hpos : posIneqSet (halfDiskProjProgram b).ineqCon x = {1} := by
    ext j; fin_cases j <;> simp [mem_posIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hzero : zeroIneqSet (halfDiskProjProgram b).ineqCon x = ∅ := by
    ext j; fin_cases j <;> simp [mem_zeroIneqSet_iff] <;> nlinarith [norm_nonneg x]
  have hHess : saddleHessianBlock (halfDiskProjProgram b) ρ om x = (1 : ℝ) • 1 := by
    simp only [saddleHessianBlock_def, hpos, hzero, Finset.sum_singleton, Finset.sum_empty,
      add_zero, (hessianMatrix_halfDiskProj b x).1, (hessianMatrix_halfDiskProj b x).2.2,
      smul_zero, one_smul]
  have hu : inactiveGradSum (halfDiskProjProgram b).eqCon (halfDiskProjProgram b).ineqCon x =
      -EuclideanSpace.single 0 (1 : ℝ) := by
    simp [inactiveGradSum_def, inactiveGradSumOn_def, hpos, negEqSet_empty, posEqSet_empty,
      (gradient_halfDiskProj b x).2.2]
  have hres := halfDisk_emptyZ_rhs om hzero one_ne_zero hHess (u := ![1, 0])
    (by ext k; rw [hu]; fin_cases k <;> simp [EuclideanSpace.single])
  exact ⟨hres.1, hres.2 0, hres.2 1⟩

/-- Benchmark point `b = (-1, 2)` for the half-disk projection problem: `(0, 1)` is the unique
constrained minimizer of `halfDiskProjProgram b`, and `(0, 1)` uniquely minimizes
`exactPenalty (halfDiskProjProgram b) ρ` for all `ρ > 1`. -/
theorem halfDiskProj_benchmark_constrained_opt :
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (halfDiskProjProgram b).IsFeasible yStar ∧
      IsMinOn (halfDiskProjProgram b).obj (halfDiskProjProgram b).feasibleSet yStar ∧
      (∀ z ∈ (halfDiskProjProgram b).feasibleSet,
        IsMinOn (halfDiskProjProgram b).obj (halfDiskProjProgram b).feasibleSet z → z = yStar) ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ z : EuclideanSpace ℝ (Fin 2),
        IsMinOn ((halfDiskProjProgram b).exactPenalty ρ) Set.univ z ↔ z = yStar := by
  intro b yStar
  have hfeas : (halfDiskProjProgram b).IsFeasible yStar := by
    rw [isFeasible_halfDiskProj_iff, euclideanSpace_norm_sq_fin2]; norm_num [yStar]
  let mu : Fin 2 → ℝ := fun _ ↦ 1
  have hL_id : ∀ x : EuclideanSpace ℝ (Fin 2),
      (halfDiskProjProgram b).convLagrangian x isEmptyElim mu =
        (x.ofLp 0) ^ 2 + (x.ofLp 1 - 1) ^ 2 + 1 := fun x ↦ by
    simp only [ConvProgram.convLagrangian_apply, halfDiskProjProgram_obj,
      halfDiskProjProgram_ineqCon_zero, halfDiskProjProgram_ineqCon_one, Fintype.sum_empty,
      add_zero, Fin.sum_univ_two, mu, one_mul, euclideanSpace_norm_sq_fin2]
    rw [show (x - b).ofLp 0 ^ 2 + (x - b).ofLp 1 ^ 2 = (x.ofLp 0 + 1) ^ 2 + (x.ofLp 1 - 2) ^ 2 by
      simp [b]]; ring
  have hminL : IsMinOn (fun x ↦ (halfDiskProjProgram b).convLagrangian x isEmptyElim mu)
      Set.univ yStar := fun x _ ↦ by
    change (halfDiskProjProgram b).convLagrangian yStar isEmptyElim mu ≤
      (halfDiskProjProgram b).convLagrangian x isEmptyElim mu
    rw [hL_id yStar, hL_id x, show (yStar.ofLp 0) ^ 2 + (yStar.ofLp 1 - 1) ^ 2 + 1 = 1 by
      norm_num [yStar]]; nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1 - 1)]
  have hcompl : ∀ j, mu j * (halfDiskProjProgram b).ineqCon j yStar = 0 := fun j ↦ by
    fin_cases j <;> dsimp
    · rw [euclideanSpace_norm_sq_fin2]; norm_num [yStar]
    · norm_num [yStar]
  have hopt_y : IsMinOn (halfDiskProjProgram b).obj (halfDiskProjProgram b).feasibleSet yStar :=
    fun x hx ↦ (((halfDiskProjProgram b).convLagrangian_eq_obj_eq_exactPenalty 2
      (lam := isEmptyElim) hfeas hcompl).1.symm.le.trans (hminL (mem_univ x))).trans
      ((halfDiskProjProgram b).convLagrangian_le_obj_of_isFeasible 2 (lam := isEmptyElim)
        (mu := mu) (fun _ ↦ zero_le_one) hx).1
  have huniq_feas : ∀ z ∈ (halfDiskProjProgram b).feasibleSet,
      IsMinOn (halfDiskProjProgram b).obj (halfDiskProjProgram b).feasibleSet z → z = yStar := by
    intro z hz hminz; by_contra hne
    have hmid : ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • yStar) ∈ (halfDiskProjProgram b).feasibleSet :=
      (isConvexProgram_halfDiskProj b).convex_feasibleSet hz hfeas
        (by norm_num) (by norm_num) (by norm_num)
    have hlt := (strictConvexOn_halfDiskProj_obj b).2 (mem_univ z) (mem_univ yStar) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hz1 := hminz hfeas; have hm := hopt_y hmid
    change (halfDiskProjProgram b).obj z ≤ (halfDiskProjProgram b).obj yStar at hz1
    change (halfDiskProjProgram b).obj yStar ≤
      (halfDiskProjProgram b).obj ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • yStar) at hm
    simp only [smul_eq_mul] at hlt; linarith
  refine ⟨hfeas, hopt_y, huniq_feas, fun ρ hρ z ↦ ?_⟩
  rw [(halfDiskProjProgram b).isMinOn_exactPenalty_iff_of_saddle hfeas (fun _ ↦ zero_le_one) hcompl
    hminL (fun i ↦ i.elim) (fun _ ↦ by simpa [mu] using hρ) z]
  exact ⟨fun ⟨hzf, hzm⟩ ↦ huniq_feas z hzf hzm, fun h ↦ h ▸ ⟨hfeas, hopt_y⟩⟩

/-- Explicit exact penalty trajectory for `b = (-1, 2)`. -/
theorem halfDiskProj_benchmark_exactPath :
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
    let path : ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ ↦
      if ρ ≤ 1 then WithLp.toLp 2 ![(ρ - 1) / (1 + ρ), 2 / (1 + ρ)] else WithLp.toLp 2 ![0, 1]
    path 0 = b ∧ path 1 = WithLp.toLp 2 ![0, 1] ∧
      (∀ ρ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin 2),
        IsMinOn ((halfDiskProjProgram b).exactPenalty ρ) Set.univ z ↔ z = path ρ) ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt path (WithLp.toLp 2 fun k ↦
          saddlePathRHS (halfDiskProjProgram b) ρ 0 (path ρ) (Sum.inl k)) ρ := by
  intro b path
  have hp0 : path 0 = b := by ext i; fin_cases i <;> simp [path, b]
  have hp1 : path 1 = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [path]; norm_num
  refine ⟨hp0, hp1, fun ρ hρ z ↦ ?_, fun ρ hρ ↦ ?_⟩
  · by_cases h1 : ρ ≤ 1
    · have hpρ : path ρ = WithLp.toLp 2 ![(ρ - 1) / (1 + ρ), 2 / (1 + ρ)] := by simp [path, h1]
      have hpos_ρ : 0 < 1 + ρ := by linarith
      have hx0 : (path ρ).ofLp 0 ≤ 0 := by
        rw [hpρ]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos_ρ.le
      have hx_norm : 1 ≤ ‖path ρ‖ ^ 2 := by
        rw [euclideanSpace_norm_sq_fin2, hpρ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_pow, div_pow, ← add_div, one_le_div (sq_pos_of_pos hpos_ρ)]; nlinarith
      have hmin_p : IsMinOn ((halfDiskProjProgram b).exactPenalty ρ) Set.univ (path ρ) := by
        intro w _; let mu : Fin 2 → ℝ := fun _ ↦ ρ
        have hsand := (halfDiskProjProgram b).convLagrangian_le_exactPenalty (lam := isEmptyElim)
          isEmptyElim (fun _ ↦ hρ) (fun _ ↦ le_rfl) w
        have hEq_path : (halfDiskProjProgram b).exactPenalty ρ (path ρ) =
            (halfDiskProjProgram b).convLagrangian (path ρ) isEmptyElim mu := by
          simp only [ConvProgram.exactPenalty_apply, ConvProgram.convLagrangian_apply,
            Fintype.sum_empty, mul_zero, add_zero, Fin.sum_univ_two,
            halfDiskProjProgram_ineqCon_zero, halfDiskProjProgram_ineqCon_one, mu]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        have hL_conv := ConvProgram.convexOn_convLagrangian (isConvexProgram_halfDiskProj b)
          isEmptyElim (fun _ ↦ hρ)
        let gI : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦
          if j = 0 then path ρ else -EuclideanSpace.single (0 : Fin 2) 1
        have hL_grad : HasGradientAt
            (fun w ↦ (halfDiskProjProgram b).convLagrangian w isEmptyElim mu) 0 (path ρ) := by
          have hg := (halfDiskProjProgram b).hasGradientAt_convLagrangian (lam := isEmptyElim)
            (gg := isEmptyElim) (mu := mu) (gh := gI)
            (halfDisk_half_norm_sub_hasGradientAt b (path ρ)) isEmptyElim fun j ↦ by
              fin_cases j
              · simpa [gI] using halfDisk_ineq0_hasGradientAt b (path ρ)
              · simpa [gI] using halfDisk_ineq1_hasGradientAt b (path ρ)
          convert hg using 1; ext k
          simp only [Fintype.sum_empty, add_zero, Fin.sum_univ_two, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mu, hpρ, gI]
          fin_cases k <;> simp [b, EuclideanSpace.single] <;> field_simp [hpos_ρ.ne'] <;> ring
        exact hEq_path.le.trans ((hL_conv.isMinOn_univ_of_hasFDerivAt_zero
          (by simpa using hL_grad.hasFDerivAt) (mem_univ w)).trans hsand)
      exact ⟨fun hz ↦ (strictConvexOn_halfDiskProj_exactPenalty b hρ).eq_of_isMinOn hz hmin_p
          (mem_univ z) (mem_univ _), fun h ↦ h ▸ hmin_p⟩
    · push Not at h1
      rw [show path ρ = WithLp.toLp 2 ![0, 1] by simp [path, not_le_of_gt h1]]
      exact halfDiskProj_benchmark_constrained_opt.2.2.2 ρ h1 z
  · have hp_ev : path =ᶠ[𝓝 ρ] fun r ↦ WithLp.toLp 2 ![(r - 1) / (1 + r), 2 / (1 + r)] :=
      Filter.eventually_of_mem (Iio_mem_nhds hρ.2) fun r hr ↦ by simp [path, hr.le]
    have hpos_ρ : 0 < 1 + ρ := by linarith [hρ.1]
    have hpρ : path ρ = WithLp.toLp 2 ![(ρ - 1) / (1 + ρ), 2 / (1 + ρ)] := by simp [path, hρ.2.le]
    have hreg3_norm : 1 < ‖path ρ‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_fin2, hpρ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_pow, div_pow, ← add_div, one_lt_div (sq_pos_of_pos hpos_ρ)]; nlinarith [hρ.1, hρ.2]
    have hreg3_x0 : (path ρ).ofLp 0 < 0 := by
      rw [hpρ]; exact div_neg_of_neg_of_pos (by linarith [hρ.2]) hpos_ρ
    have hRHS := halfDisk_region3_saddlePathRHS (b := b) hpos_ρ.ne' 0 hreg3_norm hreg3_x0
    have hd0 : HasDerivAt (fun r : ℝ ↦ (r - 1) / (1 + r))
        (-(1 / (1 + ρ)) * ((path ρ).ofLp 0 - 1)) ρ := by
      have hsub := ((hasDerivAt_id ρ).sub_const (1 : ℝ)).fun_div
        ((hasDerivAt_id ρ).const_add (1 : ℝ)) hpos_ρ.ne'
      refine hsub.congr_deriv ?_
      rw [hpρ]; simp only [Matrix.cons_val_zero, id_eq]; field_simp [hpos_ρ.ne']; ring
    have hd1 : HasDerivAt (fun r : ℝ ↦ (2 : ℝ) / (1 + r))
        (-(1 / (1 + ρ)) * (path ρ).ofLp 1) ρ := by
      have hdiv := (hasDerivAt_const ρ (2 : ℝ)).fun_div
        ((hasDerivAt_id ρ).const_add (1 : ℝ)) hpos_ρ.ne'
      refine hdiv.congr_deriv ?_
      rw [hpρ]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, id_eq]
      field_simp [hpos_ρ.ne']; ring
    have hcomb : (fun r : ℝ ↦ WithLp.toLp 2 ![(r - 1) / (1 + r), 2 / (1 + r)]) =
        fun r ↦ ((r - 1) / (1 + r)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((2 : ℝ) / (1 + r)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext r k; fin_cases k <;> simp [EuclideanSpace.single]
    have hpair : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 ![(r - 1) / (1 + r), 2 / (1 + r)])
        (WithLp.toLp 2 fun k ↦
          saddlePathRHS (halfDiskProjProgram b) ρ 0 (path ρ) (Sum.inl k)) ρ := by
      rw [hcomb]
      have hder := (hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      convert hder using 1; ext k; fin_cases k <;> simp [hRHS.2.1, hRHS.2.2, EuclideanSpace.single]
    exact hpair.congr_of_eventuallyEq hp_ev

end HalfDiskProjection

end arxiv_1201_3593

end Papers

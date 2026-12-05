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
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_1201_3593.PathAlgorithm
public import Papers.arxiv_1201_3593.PathSystem

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_1201_3593.ExactPenalty
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Path Following ODE Specializations, Null-Space Reparameterization, and Step Updates

Block matrix specializations, quadratic-program piecewise linearity, explicit $2 \times 2$ block
saddle-point inverse, null-space reparameterization (including the line 353 erratum repair),
Euler/Newton predictor–corrector step theorems, and non-vacuity witnesses supporting Section 3
of Hua Zhou and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`).

## Main declarations

* `Papers.arxiv_1201_3593.pathODERHS`,
  `Papers.arxiv_1201_3593.pathODERHS_def`, `Papers.arxiv_1201_3593.pathODERHS_apply`,
  `Papers.arxiv_1201_3593.pathODERHS_eq_neg_inverse`
* `Papers.arxiv_1201_3593.pathJacobianMatrix_eq_of_affine_constraints`,
  `Papers.arxiv_1201_3593.hessianMatrix_quadratic`,
  `Papers.arxiv_1201_3593.qp_solutionPath_affine_on_segment`
* `Papers.arxiv_1201_3593.stabilizedSaddleMatrix_zero_inv`
* `Papers.arxiv_1201_3593.nullSpaceReparam`, `Papers.arxiv_1201_3593.nullSpaceReparamCLM`,
  `Papers.arxiv_1201_3593.gradient_comp_nullSpaceReparam`,
  `Papers.arxiv_1201_3593.hessianMatrix_comp_nullSpaceReparam`,
  `Papers.arxiv_1201_3593.gradient_inactiveSum_comp_reparamY`,
  `Papers.arxiv_1201_3593.isUnit_stabilizedSaddleMatrix_of_nullSpace`,
  `Papers.arxiv_1201_3593.nullSpace_ode_alt`
* `Papers.arxiv_1201_3593.eulerPathStep`, `Papers.arxiv_1201_3593.isLittleO_eulerPathStep`,
  `Papers.arxiv_1201_3593.newtonPathStep`, `Papers.arxiv_1201_3593.newtonPathStep_eq_self_iff`
* `Papers.arxiv_1201_3593.exists_nonvacuous_prop33_fin2_witness`,
  `Papers.arxiv_1201_3593.exists_isUnit_saddle_singular_hessian_fin2_witness`

## Source correspondence

Corresponds to `path-convprog.tex`, Section 3 (lines 302–380):
QP ODE (Eq. (9)), affine convex ODE (Eq. (10)),
$2 \times 2$ block inverse (lines 343–345), null-space reparameterization
(Eqs. (11)–(12)), and Euler/Newton predictor–corrector
updates (lines 368–378).

## Formalization notes

- On line 353 of `path-convprog.tex`, the identity
  `Yᵀ u_{\bar Z}(x) = ∇_y [ ... ]` includes an extraneous factor `ρ` inside the gradient on the
  right-hand side; the exact chain-rule identity proven in `gradient_inactiveSum_comp_reparamY`
  carries no `ρ` factor.
-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_1201_3593

section PathODERHS

/-- Right-hand side vector field of the path-following ODE (Eq. (8)):
`- (∂_{x,λ,ω} k(ρ, x, λ, ω))⁻¹ (∂_ρ k(ρ, x, λ, ω))`. -/
noncomputable def pathODERHS {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) :
    EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ) :=
  matrixToPathCLM Z_E Z_I (-(pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)⁻¹)
    (inactiveGradSumOn N_E P_E P_I g h x, 0, 0)

/-- Definitional unfolding of `pathODERHS`. -/
theorem pathODERHS_def {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) :
    pathODERHS N_E Z_E P_E Z_I P_I f g h ρ x omega =
      matrixToPathCLM Z_E Z_I (-(pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)⁻¹)
        (inactiveGradSumOn N_E P_E P_I g h x, 0, 0) := rfl

/-- Evaluation of `pathODERHS` via `pathStateEquiv` and matrix-vector multiplication. -/
@[simp, grind =]
theorem pathODERHS_apply {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) :
    pathODERHS N_E Z_E P_E Z_I P_I f g h ρ x omega =
      (pathStateEquiv ι Z_E Z_I).symm
        (-((pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)⁻¹ *ᵥ
          Sum.elim (inactiveGradSumOn N_E P_E P_I g h x).ofLp 0)) := by
  simp only [pathODERHS_def, matrixToPathCLM_apply, pathStateEquiv_apply, Matrix.neg_mulVec]
  congr 2; ext (i | (i | j)) <;> simp

/-- `pathODERHS` equals `-((matrixToPathCLM Z_E Z_I J).inverse) (u_{N_E, P_E, P_I}(x), 0, 0)`
when `J = pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega` is a unit. -/
theorem pathODERHS_eq_neg_inverse {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ}
    {ρ : ℝ} {x : EuclideanSpace ℝ ι} {omega : ↥Z_I → ℝ}
    (hJ : IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)) :
    pathODERHS N_E Z_E P_E Z_I P_I f g h ρ x omega =
      -((matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)).inverse
        (inactiveGradSumOn N_E P_E P_I g h x, 0, 0)) := by
  rw [inverse_matrixToPathCLM_eq hJ, pathODERHS_def]
  simp only [matrixToPathCLM_apply, Matrix.neg_mulVec]
  ext <;> simp [pathStateEquiv_apply]

end PathODERHS

/-! ### 4. QP, Affine-Constraint, Null-Space Reparameterization, and Euler/Newton Steps -/

section SpecializationsAndUpdates

/-! #### 4a. Affine-Constraint & Quadratic Program Path ODEs -/

section AffineAndQP

variable {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]

/-- When every inequality constraint `h_j` is affine (`ConvexOn` + `ConcaveOn` on `univ`) and
differentiable at `x₀`, all constraint gradients are globally constant and all constraint Hessians
vanish identically; hence `pathHessianMatrix` equals `Optimization.hessianMatrix f x`,
`activeJacMatrixOn` is independent of `x`, and `inactiveGradSumOn` is independent of `x`. -/
theorem pathJacobianMatrix_eq_of_affine_constraints
    {Z_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ) {x₀ : EuclideanSpace ℝ ι}
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x₀)
    (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j)) (hh_conc : ∀ j, ConcaveOn ℝ Set.univ (h j))
    (hh_diff : ∀ j, DifferentiableAt ℝ (h j) x₀)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) :
    pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega =
      Matrix.stabilizedSaddleMatrix (Optimization.hessianMatrix f x)
        (activeJacMatrixOn Z_E Z_I g h x₀) 0 := by
  have hg_grad : ∀ i y, gradient (g i) y = gradient (g i) x₀ := fun i y ↦
    gradient_eq_of_affine (hg_conv i) (hg_conc i) (hg_diff i) y
  have hh_grad : ∀ j y, gradient (h j) y = gradient (h j) x₀ := fun j y ↦
    gradient_eq_of_affine (hh_conv j) (hh_conc j) (hh_diff j) y
  have hh_hess : ∀ j, Optimization.hessianMatrix (h j) x = 0 := fun j ↦ by
    have hfd : ∀ y, fderiv ℝ (h j) y = fderiv ℝ (h j) x₀ :=
      (affine_regularity_of_differentiableAt (hh_conv j) (hh_conc j) (hh_diff j)).2.1
    ext r c
    rw [Optimization.hessianMatrix_apply]
    have hfd' : fderiv ℝ (h j) = fun _ ↦ fderiv ℝ (h j) x₀ := funext hfd
    rw [hfd', fderiv_const_apply]
    simp
  rw [pathJacobianMatrix_def, pathHessianMatrix_def]
  simp_rw [hh_hess, smul_zero, Finset.sum_const_zero, smul_zero, add_zero]
  have hU : activeJacMatrixOn Z_E Z_I g h x = activeJacMatrixOn Z_E Z_I g h x₀ := by
    ext r k
    rcases r with i | j
    · simp only [activeJacMatrixOn_inl, hg_grad]
    · simp only [activeJacMatrixOn_inr, hh_grad]
  rw [hU]

/-- For a quadratic objective `f x = (1 / 2) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + b ⬝ᵥ x.ofLp + c`
with symmetric matrix `A`, the coordinate Hessian matrix equals `A` everywhere. -/
theorem hessianMatrix_quadratic (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : ι → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix
        (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) + b ⬝ᵥ y.ofLp + c)
        x = A := by
  let f : EuclideanSpace ℝ ι → ℝ := fun y ↦
    (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) + b ⬝ᵥ y.ofLp + c
  let L : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦
    WithLp.toLp 2 (A *ᵥ y.ofLp + b)
  have hf_fderiv :
      ∀ y, HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (L y)) y := by
    intro y
    have hq : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (A *ᵥ y.ofLp))) y := by
      have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp))
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (WithLp.toLp 2 ((A + Aᵀ) *ᵥ y.ofLp)))
          y := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have heq : (fun h : EuclideanSpace ℝ ι ↦
            (y + h).ofLp ⬝ᵥ (A *ᵥ (y + h).ofLp) - y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) -
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
                (WithLp.toLp 2 ((A + Aᵀ) *ᵥ y.ofLp)) h) =
            fun h : EuclideanSpace ℝ ι ↦ h.ofLp ⬝ᵥ (A *ᵥ h.ofLp) := by
          ext h
          have hsym_dot : y.ofLp ⬝ᵥ (A *ᵥ h.ofLp) = h.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
            rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hA.eq,
              dotProduct_mulVec]
          simp only [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
            InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, Matrix.add_mulVec, hA.eq]
          have h1 : (A *ᵥ y.ofLp) ⬝ᵥ h.ofLp = h.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := dotProduct_comm _ _
          have h2 : (A *ᵥ y.ofLp + A *ᵥ y.ofLp) ⬝ᵥ h.ofLp =
              h.ofLp ⬝ᵥ (A *ᵥ y.ofLp) + h.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
            rw [add_dotProduct, h1]
          linarith [hsym_dot, h2]
        simp_rw [heq]
        have hC : ∃ C : ℝ, ∀ h : EuclideanSpace ℝ ι,
            ‖h.ofLp ⬝ᵥ (A *ᵥ h.ofLp)‖ ≤ C * ‖h‖ ^ 2 := by
          let M : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
          refine ⟨M, fun h ↦ ?_⟩
          rw [Real.norm_eq_abs]
          calc |h.ofLp ⬝ᵥ (A *ᵥ h.ofLp)|
              = |∑ i, h.ofLp i * ∑ j, A i j * h.ofLp j| := by simp [dotProduct, Matrix.mulVec]
            _ ≤ ∑ i, |h.ofLp i * ∑ j, A i j * h.ofLp j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, ‖h‖ * ∑ j, |A i j| * ‖h‖ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul]
                refine mul_le_mul (PiLp.norm_apply_le h i) ?_ (abs_nonneg _) (norm_nonneg h)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h j) (abs_nonneg _)
            _ = M * ‖h‖ ^ 2 := by
                simp only [M, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                ring
        obtain ⟨C, hC⟩ := hC
        refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
          (div_pos hc (by positivity : 0 < max C 1))] with h hh
        rw [mem_ball_zero_iff] at hh
        calc ‖h.ofLp ⬝ᵥ (A *ᵥ h.ofLp)‖
            ≤ C * ‖h‖ ^ 2 := hC h
          _ ≤ max C 1 * (‖h‖ * ‖h‖) := by
              rw [sq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = (max C 1 * ‖h‖) * ‖h‖ := by ring
          _ ≤ c * ‖h‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
              exact (le_div_iff₀' (by positivity : 0 < max C 1)).1 hh.le
      convert hquad.const_smul (1 / 2 : ℝ) using 1
      ext h
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, hA.eq, Matrix.add_mulVec]
      ring
    have hl : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ b ⬝ᵥ z.ofLp)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 b)) y := by
      let B : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 b)
      have hBeq : (fun z : EuclideanSpace ℝ ι ↦ b ⬝ᵥ z.ofLp) = B := by
        ext z
        simp [B, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct_comm]
      rw [hBeq]
      exact B.hasFDerivAt
    refine (hq.add hl).add_const c |>.congr_fderiv ?_
    ext h; simp [L, map_add, WithLp.toLp_add]
  have hf_grad : gradient f = L := by
    ext y k
    have h1 := (hf_fderiv y).fderiv
    have h2 : gradient f y = L y := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
      (by rw [toDual_gradient, h1])
    rw [h2]
  have hL_fderiv : HasFDerivAt L
      (((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearMap.comp
        A.mulVecLin.toContinuousLinearMap).comp
        (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap) x := by
    let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearMap.comp
        A.mulVecLin.toContinuousLinearMap).comp
        (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap
    have hLeq : L = fun y ↦ T y + WithLp.toLp 2 b := by
      ext y k; simp [T, L]
    rw [hLeq]
    exact T.hasFDerivAt.add_const _
  ext j k
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have hfd_eq : fderiv ℝ f =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap ∘ L := by
      ext y v
      exact congrArg (fun φ : StrongDual ℝ (EuclideanSpace ℝ ι) ↦ φ v) (hf_fderiv y).fderiv
    rw [hfd_eq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap.differentiableAt
      ).comp x hL_fderiv.differentiableAt
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hf_grad, hL_fderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply,
    Matrix.mulVecLin_apply]
  change (A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = A j k
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = fun x ↦ if x = j then 1 else 0 := by
    ext x; simp
  rw [hsingle]
  have hmul : (A *ᵥ fun x ↦ if x = j then (1 : ℝ) else 0) k = A k j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul, hA.apply k j]

/-- For a quadratic program with symmetric Hessian `A` and affine equality and inequality
constraints, on any open interval `(a, b)` where the active/inactive index sets and `x(ρ), λ(ρ),
ω(ρ)` satisfy the path ODE Eq. (9) with `IsUnit (stabilizedSaddleMatrix A U_Z 0)`, the
path derivative `(d/dρ)(x, λ, ω)` is constant, so `x(ρ)`, `λ(ρ)`, and `ω(ρ)` are affine
(piecewise linear along segments) on `(a, b)`. -/
theorem qp_solutionPath_affine_on_segment
    [DecidableEq ιEq] [DecidableEq ιIneq]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) (c : ℝ)
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x₀)
    (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j)) (hh_conc : ∀ j, ConcaveOn ℝ Set.univ (h j))
    (hh_diff : ∀ j, DifferentiableAt ℝ (h j) x₀)
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (x : ℝ → EuclideanSpace ℝ ι) (lam : ℝ → ↥Z_E → ℝ) (omega : ℝ → ↥Z_I → ℝ)
    {a b_end : ℝ} (hab : a < b_end)
    (hderiv : ∀ ρ ∈ Set.Icc a b_end,
      HasDerivAt (fun r ↦ (x r, lam r, omega r))
        (pathODERHS N_E Z_E P_E Z_I P_I
          (fun y ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) + b ⬝ᵥ y.ofLp + c) g h ρ (x ρ)
          (omega ρ)) ρ) :
    let v_const :=
      pathODERHS N_E Z_E P_E Z_I P_I
        (fun y ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) + b ⬝ᵥ y.ofLp + c) g h a (x a) (omega a)
    ∀ ρ ∈ Set.Icc a b_end, (x ρ, lam ρ, omega ρ) = (x a, lam a, omega a) + (ρ - a) • v_const := by
  intro v_const ρ hρ
  let f : EuclideanSpace ℝ ι → ℝ := fun y ↦
    (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) + b ⬝ᵥ y.ofLp + c
  have hv_eq : ∀ r, pathODERHS N_E Z_E P_E Z_I P_I f g h r (x r) (omega r) = v_const := by
    intro r
    have hg_grad : ∀ i y, gradient (g i) y = gradient (g i) x₀ := fun i y ↦
      gradient_eq_of_affine (hg_conv i) (hg_conc i) (hg_diff i) y
    have hh_grad : ∀ j y, gradient (h j) y = gradient (h j) x₀ := fun j y ↦
      gradient_eq_of_affine (hh_conv j) (hh_conc j) (hh_diff j) y
    have hu_eq : ∀ y, inactiveGradSumOn N_E P_E P_I g h y =
        inactiveGradSumOn N_E P_E P_I g h x₀ := fun y ↦ by
      simp only [inactiveGradSumOn_def, hg_grad, hh_grad]
    have hJ_eq : ∀ s y om, pathJacobianMatrix Z_E Z_I P_I f g h s y om =
        Matrix.stabilizedSaddleMatrix A (activeJacMatrixOn Z_E Z_I g h x₀) 0 := fun s y om ↦ by
      rw [pathJacobianMatrix_eq_of_affine_constraints f g h hg_conv hg_conc hg_diff hh_conv
        hh_conc hh_diff s y om, hessianMatrix_quadratic A hA b c y]
    change pathODERHS N_E Z_E P_E Z_I P_I f g h r (x r) (omega r) =
      pathODERHS N_E Z_E P_E Z_I P_I f g h a (x a) (omega a)
    simp only [pathODERHS_def, hu_eq, hJ_eq]
  let Φ : ℝ → EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ) := fun r ↦ (x r, lam r, omega r)
  let G : ℝ → EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ) := fun r ↦ Φ r - r • v_const
  have hG_deriv : ∀ r ∈ Set.Icc a b_end, HasDerivAt G 0 r := fun r hr ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s • v_const) v_const r := by
      simpa only [one_smul] using (hasDerivAt_id' r).smul_const v_const
    have hΦr := (hderiv r hr).congr_deriv (hv_eq r)
    simpa only [sub_self] using hΦr.fun_sub hlin
  have hG_eq : G ρ = G a := by
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc a b_end) ?_ ?_ hρ
      (left_mem_Icc.2 hab.le)
    · intro r hr
      exact (hG_deriv r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr_diff : DifferentiableAt ℝ G r := (hG_deriv r hr).differentiableAt
      have hfd : fderivWithin ℝ G (Set.Icc a b_end) r = fderiv ℝ G r :=
        hr_diff.hasFDerivAt.hasFDerivWithinAt.fderivWithin
          ((uniqueDiffOn_Icc hab) r hr)
      rw [hfd, (hG_deriv r hr).hasFDerivAt.fderiv]
      simp
  have hsub : Φ ρ - ρ • v_const = Φ a - a • v_const := hG_eq
  calc Φ ρ
      = (Φ ρ - ρ • v_const) + ρ • v_const := (sub_add_cancel _ _).symm
    _ = (Φ a - a • v_const) + ρ • v_const := by rw [hsub]
    _ = Φ a + (ρ - a) • v_const := by rw [sub_smul]; abel

end AffineAndQP

/-! #### 4b. Explicit $2 \times 2$ Block Saddle-Point Inverse (Lines 343–345) -/

section BlockInverseFormula

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Explicit $2 \times 2$ block inverse formula:
when `A` and `B * A⁻¹ * Bᵀ` are invertible,
```
[A, Bᵀ; B, 0]⁻¹ =
  [A⁻¹ - A⁻¹ Bᵀ (B A⁻¹ Bᵀ)⁻¹ B A⁻¹,   A⁻¹ Bᵀ (B A⁻¹ Bᵀ)⁻¹;
   (B A⁻¹ Bᵀ)⁻¹ B A⁻¹,                -(B A⁻¹ Bᵀ)⁻¹].
```
-/
theorem stabilizedSaddleMatrix_zero_inv {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : IsUnit A) (hS : IsUnit (B * A⁻¹ * Bᵀ)) :
    (Matrix.stabilizedSaddleMatrix A B 0)⁻¹ =
      Matrix.fromBlocks
        (A⁻¹ - A⁻¹ * Bᵀ * (B * A⁻¹ * Bᵀ)⁻¹ * B * A⁻¹)
        (A⁻¹ * Bᵀ * (B * A⁻¹ * Bᵀ)⁻¹)
        ((B * A⁻¹ * Bᵀ)⁻¹ * B * A⁻¹)
        (-(B * A⁻¹ * Bᵀ)⁻¹) := by
  let S : Matrix m m ℝ := B * A⁻¹ * Bᵀ
  let R : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks
      (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * B * A⁻¹)
      (A⁻¹ * Bᵀ * S⁻¹)
      (S⁻¹ * B * A⁻¹)
      (-S⁻¹)
  have hA1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).1 hA)
  have hS1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).1 hS)
  have hmul : Matrix.stabilizedSaddleMatrix A B 0 * R = 1 := by
    rw [Matrix.stabilizedSaddleMatrix_def, Matrix.fromBlocks_multiply]
    have h1 : (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) =
        Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (1 : Matrix m m ℝ) :=
      (Matrix.fromBlocks_one).symm
    rw [h1, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A * (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * B * A⁻¹) + Bᵀ * (S⁻¹ * B * A⁻¹)
          = A * A⁻¹ - (A * A⁻¹) * Bᵀ * S⁻¹ * B * A⁻¹ + Bᵀ * (S⁻¹ * B * A⁻¹) := by
              rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
        _ = 1 - Bᵀ * S⁻¹ * B * A⁻¹ + Bᵀ * S⁻¹ * B * A⁻¹ := by
              rw [hA1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := sub_add_cancel _ _
    · calc A * (A⁻¹ * Bᵀ * S⁻¹) + Bᵀ * (-S⁻¹)
          = (A * A⁻¹) * Bᵀ * S⁻¹ - Bᵀ * S⁻¹ := by
              rw [Matrix.mul_neg, sub_eq_add_neg]; simp only [Matrix.mul_assoc]
        _ = Bᵀ * S⁻¹ - Bᵀ * S⁻¹ := by rw [hA1, Matrix.one_mul]
        _ = 0 := sub_self _
    · calc B * (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * B * A⁻¹) + (-0 : Matrix m m ℝ) * (S⁻¹ * B * A⁻¹)
          = B * A⁻¹ - (B * A⁻¹ * Bᵀ) * S⁻¹ * B * A⁻¹ := by
              rw [Matrix.mul_sub, neg_zero, Matrix.zero_mul, add_zero]
              simp only [Matrix.mul_assoc]
        _ = B * A⁻¹ - (S * S⁻¹) * B * A⁻¹ := by simp only [S]
        _ = B * A⁻¹ - B * A⁻¹ := by rw [hS1, Matrix.one_mul]
        _ = 0 := sub_self _
    · calc B * (A⁻¹ * Bᵀ * S⁻¹) + (-0 : Matrix m m ℝ) * (-S⁻¹)
          = (B * A⁻¹ * Bᵀ) * S⁻¹ := by
              rw [neg_zero, Matrix.zero_mul, add_zero]; simp only [Matrix.mul_assoc]
        _ = S * S⁻¹ := rfl
        _ = 1 := hS1
  exact Matrix.inv_eq_right_inv hmul

end BlockInverseFormula

/-! #### 4c. Null-Space Reparameterization and Line 353 Erratum -/

section NullSpaceReparameterization

/-- Reparameterization `x = w + Y *ᵥ y` via a matrix `Y : Matrix ι k ℝ` whose columns span
`ker U_Z` (`U_Z * Y = 0`). -/
def nullSpaceReparam {ι k : Type*} [Fintype k] (w : EuclideanSpace ℝ ι)
    (Y : Matrix ι k ℝ) (y : EuclideanSpace ℝ k) : EuclideanSpace ℝ ι :=
  w + WithLp.toLp 2 (Y *ᵥ y.ofLp)

/-- Definitional unfolding of `nullSpaceReparam`. -/
theorem nullSpaceReparam_def {ι k : Type*} [Fintype k] (w : EuclideanSpace ℝ ι)
    (Y : Matrix ι k ℝ) (y : EuclideanSpace ℝ k) :
    nullSpaceReparam w Y y = w + WithLp.toLp 2 (Y *ᵥ y.ofLp) := rfl

@[simp, grind =]
theorem nullSpaceReparam_apply {ι k : Type*} [Fintype k] (w : EuclideanSpace ℝ ι)
    (Y : Matrix ι k ℝ) (y : EuclideanSpace ℝ k) :
    nullSpaceReparam w Y y = w + WithLp.toLp 2 (Y *ᵥ y.ofLp) := rfl

/-- Linear map `dy ↦ WithLp.toLp 2 (Y *ᵥ dy.ofLp)` as a `ContinuousLinearMap`. -/
def nullSpaceReparamCLM {ι k : Type*} [Fintype ι] [Fintype k] (Y : Matrix ι k ℝ) :
    EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ ι :=
  ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearMap.comp
    Y.mulVecLin.toContinuousLinearMap).comp
    (WithLp.linearEquiv 2 ℝ (k → ℝ)).toContinuousLinearMap

@[simp, grind =]
theorem nullSpaceReparamCLM_apply {ι k : Type*} [Fintype ι] [Fintype k] (Y : Matrix ι k ℝ)
    (v : EuclideanSpace ℝ k) :
    nullSpaceReparamCLM Y v = WithLp.toLp 2 (Y *ᵥ v.ofLp) := rfl

/-- Fréchet derivative of `y ↦ nullSpaceReparam w Y y` is `nullSpaceReparamCLM Y`. -/
theorem hasFDerivAt_nullSpaceReparam {ι k : Type*} [Fintype ι] [Fintype k]
    (w : EuclideanSpace ℝ ι) (Y : Matrix ι k ℝ) (y : EuclideanSpace ℝ k) :
    HasFDerivAt (nullSpaceReparam w Y) (nullSpaceReparamCLM Y) y := by
  have heq : nullSpaceReparam w Y = fun z ↦ w + nullSpaceReparamCLM Y z := by
    ext z i; simp [nullSpaceReparam_apply]
  rw [heq]
  exact (nullSpaceReparamCLM Y).hasFDerivAt.const_add w

/-- Chain rule for the gradient of a composition `y ↦ φ (w + Y *ᵥ y)`:
`∇_y (φ ∘ nullSpaceReparam w Y) y = Yᵀ *ᵥ (∇φ (w + Y *ᵥ y))`. -/
theorem gradient_comp_nullSpaceReparam {ι k : Type*} [Fintype ι] [Fintype k]
    {φ : EuclideanSpace ℝ ι → ℝ} (w : EuclideanSpace ℝ ι)
    (Y : Matrix ι k ℝ) {y : EuclideanSpace ℝ k}
    (hφ : DifferentiableAt ℝ φ (nullSpaceReparam w Y y)) :
    (gradient (fun z ↦ φ (nullSpaceReparam w Y z)) y).ofLp =
      Yᵀ *ᵥ (gradient φ (nullSpaceReparam w Y y)).ofLp := by
  classical
  let T := nullSpaceReparamCLM Y
  have hcomp : HasFDerivAt (fun z ↦ φ (nullSpaceReparam w Y z))
      ((fderiv ℝ φ (nullSpaceReparam w Y y)).comp T) y :=
    hφ.hasFDerivAt.comp y (hasFDerivAt_nullSpaceReparam w Y y)
  ext a
  have h1 : ⟪gradient (fun z ↦ φ (nullSpaceReparam w Y z)) y, EuclideanSpace.single a 1⟫_ℝ =
      (fderiv ℝ φ (nullSpaceReparam w Y y)) (T (EuclideanSpace.single a 1)) := by
    rw [← ContinuousLinearMap.comp_apply, ← hcomp.fderiv]
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k)
        (gradient (fun z ↦ φ (nullSpaceReparam w Y z)) y) (EuclideanSpace.single a 1) = _
    simp [gradient]
  have h2 : (fderiv ℝ φ (nullSpaceReparam w Y y)) (T (EuclideanSpace.single a 1)) =
      ⟪gradient φ (nullSpaceReparam w Y y), T (EuclideanSpace.single a 1)⟫_ℝ := by
    change _ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
      (gradient φ (nullSpaceReparam w Y y)) (T (EuclideanSpace.single a 1))
    simp [gradient]
  rw [EuclideanSpace.inner_single_right, one_mul] at h1
  change (gradient (fun z ↦ φ (nullSpaceReparam w Y z)) y).ofLp a = _
  rw [show (gradient (fun z ↦ φ (nullSpaceReparam w Y z)) y).ofLp a =
    (starRingEnd ℝ) ((gradient (fun z ↦ φ (nullSpaceReparam w Y z)) y).ofLp a) from
      (star_trivial _).symm, h1, h2, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [T, dotProduct, Matrix.mulVec, mul_comm]

/-- Chain rule for the coordinate Hessian of `y ↦ φ (w + Y *ᵥ y)`:
`d²_y f(w + Y y) = Yᵀ * d²f(w + Y y) * Y`. -/
theorem hessianMatrix_comp_nullSpaceReparam {ι k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] {φ : EuclideanSpace ℝ ι → ℝ}
    (w : EuclideanSpace ℝ ι) (Y : Matrix ι k ℝ) {y : EuclideanSpace ℝ k}
    (hφ : ContDiffAt ℝ 2 φ (nullSpaceReparam w Y y)) :
    Optimization.hessianMatrix (fun z ↦ φ (nullSpaceReparam w Y z)) y =
      Yᵀ * Optimization.hessianMatrix φ (nullSpaceReparam w Y y) * Y := by
  let T := nullSpaceReparamCLM Y
  have hreparam_c2 : ContDiff ℝ 2 (nullSpaceReparam w Y) := by
    have heq : nullSpaceReparam w Y = fun z ↦ w + T z := by
      ext z i; simp [T, nullSpaceReparam_apply]
    rw [heq]; exact contDiff_const.add T.contDiff
  have hcomp_c2 : ContDiffAt ℝ 2 (fun z ↦ φ (nullSpaceReparam w Y z)) y :=
    hφ.comp y hreparam_c2.contDiffAt
  have hev_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ φ (nullSpaceReparam w Y z) :=
    (hreparam_c2.continuous.continuousAt).eventually
      ((hφ.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hgrad_ev : (fun z ↦ gradient (fun u ↦ φ (nullSpaceReparam w Y u)) z) =ᶠ[𝓝 y]
      fun z ↦ WithLp.toLp 2 (Yᵀ *ᵥ (gradient φ (nullSpaceReparam w Y z)).ofLp) := by
    filter_upwards [hev_diff] with z hz
    ext a; exact congr_fun (gradient_comp_nullSpaceReparam w Y hz) a
  have hdiff_grad : HasFDerivAt
      (fun z ↦ WithLp.toLp 2 (Yᵀ *ᵥ (gradient φ (nullSpaceReparam w Y z)).ofLp))
      ((nullSpaceReparamCLM Yᵀ).comp
        ((fderiv ℝ (gradient φ) (nullSpaceReparam w Y y)).comp T)) y := by
    let S := nullSpaceReparamCLM Yᵀ
    have h1 : HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) (nullSpaceReparam w Y y))
        (nullSpaceReparam w Y y) :=
      hasFDerivAt_gradient_of_contDiffAt hφ
    have h2 : HasFDerivAt (fun z ↦ gradient φ (nullSpaceReparam w Y z))
        ((fderiv ℝ (gradient φ) (nullSpaceReparam w Y y)).comp T) y :=
      h1.comp y (hasFDerivAt_nullSpaceReparam w Y y)
    exact S.hasFDerivAt.comp y h2
  have hdiff_lhs : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ φ (nullSpaceReparam w Y u))) y :=
    (hcomp_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgrad_fd : fderiv ℝ (gradient (fun u ↦ φ (nullSpaceReparam w Y u))) y =
      (nullSpaceReparamCLM Yᵀ).comp
        ((fderiv ℝ (gradient φ) (nullSpaceReparam w Y y)).comp T) := by
    rw [hgrad_ev.fderiv_eq]
    exact hdiff_grad.fderiv
  ext a b
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_lhs a b, hgrad_fd]
  simp only [ContinuousLinearMap.comp_apply, nullSpaceReparamCLM_apply, WithLp.ofLp_toLp]
  have hT_single : T (EuclideanSpace.single a 1) =
      WithLp.toLp 2 (Y *ᵥ (EuclideanSpace.single a (1 : ℝ)).ofLp) := rfl
  change (Yᵀ *ᵥ ((fderiv ℝ (∇ φ) (nullSpaceReparam w Y y))
      (T (EuclideanSpace.single a 1))).ofLp) b =
    (Yᵀ * Optimization.hessianMatrix φ (nullSpaceReparam w Y y) * Y) a b
  rw [hT_single, fderiv_gradient_ofLp_eq_hessianMatrix_mulVec hφ
    (WithLp.toLp 2 (Y *ᵥ (EuclideanSpace.single a (1 : ℝ)).ofLp))]
  have hsingle : (EuclideanSpace.single a (1 : ℝ)).ofLp = fun j ↦ if j = a then 1 else 0 := by
    ext j; simp
  rw [hsingle]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have hsum_single : ∀ v : k → ℝ, (∑ j : k, v j * if j = a then (1 : ℝ) else 0) = v a := by
    intro v; simp
  have hinner : ∀ l : ι, (∑ j : k, Y l j * if j = a then (1 : ℝ) else 0) = Y l a := fun l ↦
    hsum_single (Y l)
  simp_rw [hinner, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hsymm := (Optimization.hessianMatrix_isSymm hφ).apply r c
  rw [hsymm]; ring

/-- Exact chain-rule identity for the unscaled inactive gradient sum under `x = w + Y *ᵥ y`:
`Yᵀ *ᵥ u_{\bar Z}(w + Y *ᵥ y)` equals
`∇_y [-∑_{i ∈ N_E} g_i(w + Y y) + ∑_{i ∈ P_E} g_i(w + Y y) + ∑_{j ∈ P_I} h_j(w + Y y)]`. -/
theorem gradient_inactiveSum_comp_reparamY {ι ιEq ιIneq k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq ιEq]
    (N_E P_E : Finset ιEq) (P_I : Finset ιIneq)
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (w : EuclideanSpace ℝ ι) (Y : Matrix ι k ℝ) (y : EuclideanSpace ℝ k)
    (hg : ∀ i ∈ N_E ∪ P_E, DifferentiableAt ℝ (g i) (nullSpaceReparam w Y y))
    (hh : ∀ j ∈ P_I, DifferentiableAt ℝ (h j) (nullSpaceReparam w Y y)) :
    Yᵀ *ᵥ (inactiveGradSumOn N_E P_E P_I g h (nullSpaceReparam w Y y)).ofLp =
      (gradient (fun z ↦ -∑ i ∈ N_E, g i (nullSpaceReparam w Y z) +
        ∑ i ∈ P_E, g i (nullSpaceReparam w Y z) +
        ∑ j ∈ P_I, h j (nullSpaceReparam w Y z)) y).ofLp := by
  classical
  have hg_comp : ∀ i ∈ N_E ∪ P_E,
      DifferentiableAt ℝ (fun z ↦ g i (nullSpaceReparam w Y z)) y := fun i hi ↦
    (hg i hi).comp y (hasFDerivAt_nullSpaceReparam w Y y).differentiableAt
  have hh_comp : ∀ j ∈ P_I,
      DifferentiableAt ℝ (fun z ↦ h j (nullSpaceReparam w Y z)) y := fun j hj ↦
    (hh j hj).comp y (hasFDerivAt_nullSpaceReparam w Y y).differentiableAt
  have hg_grad : ∀ i ∈ N_E ∪ P_E,
      (gradient (fun z ↦ g i (nullSpaceReparam w Y z)) y).ofLp =
        Yᵀ *ᵥ (gradient (g i) (nullSpaceReparam w Y y)).ofLp := fun i hi ↦
    gradient_comp_nullSpaceReparam w Y (hg i hi)
  have hh_grad : ∀ j ∈ P_I,
      (gradient (fun z ↦ h j (nullSpaceReparam w Y z)) y).ofLp =
        Yᵀ *ᵥ (gradient (h j) (nullSpaceReparam w Y y)).ofLp := fun j hj ↦
    gradient_comp_nullSpaceReparam w Y (hh j hj)
  have hsum1 : HasFDerivAt (fun z ↦ -∑ i ∈ N_E, g i (nullSpaceReparam w Y z))
      (∑ i ∈ N_E, -fderiv ℝ (fun z ↦ g i (nullSpaceReparam w Y z)) y) y := by
    simpa [← Finset.sum_neg_distrib] using HasFDerivAt.fun_sum fun i hi ↦
      (hg_comp i (Finset.mem_union_left P_E hi)).hasFDerivAt.neg
  have hsum2 : HasFDerivAt (fun z ↦ ∑ i ∈ P_E, g i (nullSpaceReparam w Y z))
      (∑ i ∈ P_E, fderiv ℝ (fun z ↦ g i (nullSpaceReparam w Y z)) y) y :=
    HasFDerivAt.fun_sum fun i hi ↦ (hg_comp i (Finset.mem_union_right N_E hi)).hasFDerivAt
  have hsum3 : HasFDerivAt (fun z ↦ ∑ j ∈ P_I, h j (nullSpaceReparam w Y z))
      (∑ j ∈ P_I, fderiv ℝ (fun z ↦ h j (nullSpaceReparam w Y z)) y) y :=
    HasFDerivAt.fun_sum fun j hj ↦ (hh_comp j hj).hasFDerivAt
  have htot := (hsum1.fun_add hsum2).fun_add hsum3
  have hgrad_tot : gradient (fun z ↦ -∑ i ∈ N_E, g i (nullSpaceReparam w Y z) +
      ∑ i ∈ P_E, g i (nullSpaceReparam w Y z) +
      ∑ j ∈ P_I, h j (nullSpaceReparam w Y z)) y =
      -(∑ i ∈ N_E, gradient (fun z ↦ g i (nullSpaceReparam w Y z)) y) +
        (∑ i ∈ P_E, gradient (fun z ↦ g i (nullSpaceReparam w Y z)) y) +
        (∑ j ∈ P_I, gradient (fun z ↦ h j (nullSpaceReparam w Y z)) y) := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k)).injective
    rw [toDual_gradient, htot.fderiv]
    simp only [map_add, map_neg, map_sum, toDual_gradient, Finset.sum_neg_distrib]
  rw [hgrad_tot, inactiveGradSumOn_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_sum, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.mulVec_sum]
  congr 1
  · congr 1
    · congr 1
      ext a
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact (congr_fun (hg_grad i (Finset.mem_union_left P_E hi)) a).symm
    · ext a
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact (congr_fun (hg_grad i (Finset.mem_union_right N_E hi)) a).symm
  · ext a
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (congr_fun (hh_grad j hj) a).symm

/-- When `B` has full row rank, `Y` spans the kernel of `B` (`B * Y = 0` and
`∀ v, B *ᵥ v = 0 → ∃ y, v = Y *ᵥ y`), and `Yᵀ * H * Y` is invertible on the null space (with
`H` symmetric), the saddle-point matrix `stabilizedSaddleMatrix H B 0` is invertible even when
`H` itself is singular! -/
theorem isUnit_stabilizedSaddleMatrix_of_nullSpace {ι k m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    {H : Matrix ι ι ℝ} {B : Matrix m ι ℝ} {Y : Matrix ι k ℝ}
    (hB : B.HasFullRowRank) (hBY : B * Y = 0)
    (hker : ∀ v : ι → ℝ, B *ᵥ v = 0 → ∃ y : k → ℝ, v = Y *ᵥ y)
    (hYHY : IsUnit (Yᵀ * H * Y)) :
    IsUnit (Matrix.stabilizedSaddleMatrix H B 0) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro z₁ z₂ hz
  suffices h0 : z₁ - z₂ = 0 by exact sub_eq_zero.1 h0
  have hzsub : Matrix.stabilizedSaddleMatrix H B 0 *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, hz, sub_self]
  let v : ι → ℝ := fun i ↦ (z₁ - z₂) (Sum.inl i)
  let q : m → ℝ := fun j ↦ (z₁ - z₂) (Sum.inr j)
  have hsplit : z₁ - z₂ = Sum.elim v q := by ext (i | j) <;> rfl
  rw [hsplit, Matrix.stabilizedSaddleMatrix_mulVec_sumElim, Matrix.zero_mulVec, sub_zero] at hzsub
  have hv_eq : H *ᵥ v + Bᵀ *ᵥ q = 0 := funext fun i ↦ congr_fun hzsub (Sum.inl i)
  have hBv : B *ᵥ v = 0 := funext fun j ↦ congr_fun hzsub (Sum.inr j)
  obtain ⟨y, hy⟩ := hker v hBv
  rw [hy] at hv_eq
  have hYT : Yᵀ *ᵥ (H *ᵥ (Y *ᵥ y) + Bᵀ *ᵥ q) = 0 := by rw [hv_eq, Matrix.mulVec_zero]
  have hYTB : Yᵀ * Bᵀ = 0 := by rw [← Matrix.transpose_mul, hBY, Matrix.transpose_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hYTB, Matrix.zero_mulVec, add_zero] at hYT
  obtain ⟨u, hu⟩ := hYHY
  have hy0 : y = 0 := by
    have h1 := congrArg ((↑u⁻¹ : Matrix k k ℝ) *ᵥ ·) hYT
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  rw [hy0, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add] at hv_eq
  have hq0 : q = 0 :=
    (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.1 hB)
      (hv_eq.trans (Matrix.mulVec_zero Bᵀ).symm)
  rw [hsplit, hy, hy0, Matrix.mulVec_zero, hq0]
  ext (i | j) <;> rfl

/-- **Null-space ODE equivalence**: under affine constraints (`d²h_j = 0`), when `U_Z` has full row
rank, `U_Z * Y = 0`, `x' = Y *ᵥ y'`, and `Yᵀ * H * Y` is invertible, any solution `(x', λ', ω')` to
the full saddle-point linear system `[H, U_Zᵀ; U_Z, 0] [x'; λ'; ω'] = -[u_{\bar Z}; 0]` satisfies
the reduced null-space ODE
1. `y' = -(Yᵀ * H * Y)⁻¹ (Yᵀ * u_{\bar Z})`,
2. `x' = -Y * (Yᵀ * H * Y)⁻¹ * Yᵀ * u_{\bar Z}`,
3. `[λ'; ω'] = -(U_Z * U_Zᵀ)⁻¹ * U_Z * (H * x' + u_{\bar Z})`. -/
theorem nullSpace_ode_alt {ι k m : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m]
    {H : Matrix ι ι ℝ} {U_Z : Matrix m ι ℝ} {Y : Matrix ι k ℝ} {u_bar : ι → ℝ}
    (hUZ : U_Z.HasFullRowRank) (hUY : U_Z * Y = 0)
    (hYHY : IsUnit (Yᵀ * H * Y))
    {x' : ι → ℝ} {y' : k → ℝ} {μ' : m → ℝ}
    (hx' : x' = Y *ᵥ y')
    (hsaddle : Matrix.stabilizedSaddleMatrix H U_Z 0 *ᵥ Sum.elim x' μ' = -Sum.elim u_bar 0) :
    y' = -((Yᵀ * H * Y)⁻¹ *ᵥ (Yᵀ *ᵥ u_bar)) ∧
    x' = -(Y *ᵥ ((Yᵀ * H * Y)⁻¹ *ᵥ (Yᵀ *ᵥ u_bar))) ∧
    μ' = -((U_Z * U_Zᵀ)⁻¹ *ᵥ (U_Z *ᵥ (H *ᵥ x' + u_bar))) := by
  rw [Matrix.stabilizedSaddleMatrix_mulVec_sumElim, Matrix.zero_mulVec, sub_zero] at hsaddle
  have heq1 : H *ᵥ x' + U_Zᵀ *ᵥ μ' = -u_bar := funext fun i ↦ congr_fun hsaddle (Sum.inl i)
  have hYTB : Yᵀ * U_Zᵀ = 0 := by rw [← Matrix.transpose_mul, hUY, Matrix.transpose_zero]
  have hy_sys : (Yᵀ * H * Y) *ᵥ y' = -(Yᵀ *ᵥ u_bar) := by
    have h1 := congrArg (Yᵀ *ᵥ ·) heq1
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hYTB, Matrix.zero_mulVec,
      add_zero, hx', Matrix.mulVec_mulVec, Matrix.mulVec_neg] at h1
    exact h1
  have hy'_eq : y' = -((Yᵀ * H * Y)⁻¹ *ᵥ (Yᵀ *ᵥ u_bar)) := by
    have h1 := congrArg ((Yᵀ * H * Y)⁻¹ *ᵥ ·) hy_sys
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hYHY),
      Matrix.one_mulVec, Matrix.mulVec_neg] at h1
    exact h1
  have hx'_eq : x' = -(Y *ᵥ ((Yᵀ * H * Y)⁻¹ *ᵥ (Yᵀ *ᵥ u_bar))) := by
    rw [hx', hy'_eq, Matrix.mulVec_neg]
  have hμ_sys : (U_Z * U_Zᵀ) *ᵥ μ' = -(U_Z *ᵥ (H *ᵥ x' + u_bar)) := by
    have h1 : (U_Z * U_Zᵀ) *ᵥ μ' + U_Z *ᵥ (H *ᵥ x' + u_bar) = 0 := by
      have h2 := congrArg (U_Z *ᵥ ·) heq1
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_neg] at h2
      rw [Matrix.mulVec_add]
      have h3 : U_Z *ᵥ (H *ᵥ x') + (U_Z * U_Zᵀ) *ᵥ μ' + U_Z *ᵥ u_bar = 0 := by
        have h4 := congrArg (· + U_Z *ᵥ u_bar) h2
        simpa [add_neg_cancel] using h4
      linear_combination h3
    exact eq_neg_of_add_eq_zero_left h1
  have hu : IsUnit (U_Z * U_Zᵀ) := hUZ.posDef_mul_transpose.isUnit
  have hμ'_eq : μ' = -((U_Z * U_Zᵀ)⁻¹ *ᵥ (U_Z *ᵥ (H *ᵥ x' + u_bar))) := by
    have h1 := congrArg ((U_Z * U_Zᵀ)⁻¹ *ᵥ ·) hμ_sys
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.one_mulVec, Matrix.mulVec_neg] at h1
    exact h1
  exact ⟨hy'_eq, hx'_eq, hμ'_eq⟩

end NullSpaceReparameterization

/-! #### 4d. Euler and Newton Predictor–Corrector Steps (Lines 368–378) -/

section EulerAndNewton

variable {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]

/-- Euler update step `(x, λ, ω) + Δρ • d/dρ (x, λ, ω)`. -/
noncomputable def eulerPathStep
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ dρ : ℝ) (x : EuclideanSpace ℝ ι) (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ) :=
  (x, lam, omega) + dρ • pathODERHS N_E Z_E P_E Z_I P_I f g h ρ x omega

/-- Definitional unfolding of `eulerPathStep`. -/
theorem eulerPathStep_def
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ dρ : ℝ) (x : EuclideanSpace ℝ ι) (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    eulerPathStep N_E Z_E P_E Z_I P_I f g h ρ dρ x lam omega =
      (x, lam, omega) + dρ • pathODERHS N_E Z_E P_E Z_I P_I f g h ρ x omega := rfl

/-- First-order Taylor accuracy of `eulerPathStep` along any path `(x, λ, ω)` satisfying
`HasDerivAt (fun r ↦ (x r, lam r, omega r)) (pathODERHS ...) ρ`:
`(x(ρ + dρ), λ(ρ + dρ), ω(ρ + dρ)) - eulerPathStep(...) = o(dρ)` as `dρ → 0`. -/
theorem isLittleO_eulerPathStep
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ}
    {x : ℝ → EuclideanSpace ℝ ι} {lam : ℝ → ↥Z_E → ℝ} {omega : ℝ → ↥Z_I → ℝ}
    (hderiv : HasDerivAt (fun r ↦ (x r, lam r, omega r))
      (pathODERHS N_E Z_E P_E Z_I P_I f g h ρ (x ρ) (omega ρ)) ρ) :
    (fun dρ : ℝ ↦ (x (ρ + dρ), lam (ρ + dρ), omega (ρ + dρ)) -
      eulerPathStep N_E Z_E P_E Z_I P_I f g h ρ dρ (x ρ) (lam ρ) (omega ρ)) =o[𝓝 0]
      (fun dρ : ℝ ↦ dρ) := by
  have h1 := hderiv.hasFDerivAt.isLittleO
  have hadd : Tendsto (fun dρ : ℝ ↦ ρ + dρ) (𝓝 0) (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).add (continuous_id.tendsto 0)
  have hcomp : (fun dρ : ℝ ↦
      (x (ρ + dρ), lam (ρ + dρ), omega (ρ + dρ)) - (x ρ, lam ρ, omega ρ) -
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (pathODERHS N_E Z_E P_E Z_I P_I f g h ρ (x ρ) (omega ρ))) ((ρ + dρ) - ρ))
      =o[𝓝 0] (fun dρ : ℝ ↦ (ρ + dρ) - ρ) :=
    h1.comp_tendsto hadd
  have heq1 : (fun dρ : ℝ ↦ (x (ρ + dρ), lam (ρ + dρ), omega (ρ + dρ)) -
      eulerPathStep N_E Z_E P_E Z_I P_I f g h ρ dρ (x ρ) (lam ρ) (omega ρ)) =
      fun dρ : ℝ ↦ (x (ρ + dρ), lam (ρ + dρ), omega (ρ + dρ)) - (x ρ, lam ρ, omega ρ) -
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (pathODERHS N_E Z_E P_E Z_I P_I f g h ρ (x ρ) (omega ρ))) ((ρ + dρ) - ρ) := by
    ext dρ <;> simp [eulerPathStep_def, sub_add_eq_sub_sub]
  have heq2 : (fun dρ : ℝ ↦ (ρ + dρ) - ρ) = fun dρ : ℝ ↦ dρ := by
    ext dρ; ring
  rwa [← heq1, heq2] at hcomp

/-- Newton corrector step `(x, λ, ω) - (∂_{x,λ,ω} k)⁻¹ k(ρ, x, λ, ω)`. -/
noncomputable def newtonPathStep
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ) :=
  (x, lam, omega) -
    matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)⁻¹
      (pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, x, lam, omega))

/-- Definitional unfolding of `newtonPathStep`. -/
theorem newtonPathStep_def
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    newtonPathStep N_E Z_E P_E Z_I P_I f g h ρ x lam omega =
      (x, lam, omega) -
        matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)⁻¹
          (pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, x, lam, omega)) := rfl

/-- Fixed-point property of `newtonPathStep`: any solution `(x, λ, ω)` of
`pathSystemMap ... = 0` is fixed by the Newton step, and if `pathJacobianMatrix` is invertible
then the converse holds as well. -/
theorem newtonPathStep_eq_self_iff
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ ι} {lam : ↥Z_E → ℝ} {omega : ↥Z_I → ℝ}
    (hJ : IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)) :
    newtonPathStep N_E Z_E P_E Z_I P_I f g h ρ x lam omega = (x, lam, omega) ↔
      pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, x, lam, omega) = 0 := by
  rw [newtonPathStep_def, sub_eq_self]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hinv := congrArg
        (matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)) hk
    rw [map_zero, matrixToPathCLM_apply, matrixToPathCLM_apply,
      ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hJ), Matrix.one_mulVec,
      ContinuousLinearEquiv.symm_apply_apply] at hinv
    exact hinv
  · rw [hk, map_zero]

end EulerAndNewton

end SpecializationsAndUpdates

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Nonlinear `Fin 2` non-vacuity witness for the path-following ODE**:
`f(x) = (1 / 2) ((x₀ - 2)² + x₁²)`, `h₀(x) = (1 / 2) (x₀² + x₁² - 1)` at `ρ₀ = 2`,
`x₀ = (1, 0)`, `t₀ = 1/2 ∈ (0, 1)`. All hypotheses of `solutionPath_hasDerivAt_ode_of_isMinOn`
hold jointly and non-vacuously. -/
theorem exists_nonvacuous_prop33_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ((x.ofLp 0 - 2) ^ 2 + (x.ofLp 1) ^ 2)
    let g : Empty → EuclideanSpace ℝ (Fin 2) → ℝ := Empty.elim
    let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 - 1)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ρ₀ : ℝ := 2
    let s₀ : Empty → ℝ := Empty.elim
    let t₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    IsPathStationary f g h ρ₀ x₀ s₀ t₀ ∧
      (∀ j ∈ zeroIneqSet h x₀, t₀ j ∈ Set.Ioo 0 1) ∧
      IsUnit (pathJacobianMatrix (zeroEqSet g x₀) (zeroIneqSet h x₀) (posIneqSet h x₀)
        f g h ρ₀ x₀ (fun j : ↥(zeroIneqSet h x₀) ↦ ρ₀ * t₀ j.1)) := by
  intro f g h x₀ ρ₀ s₀ t₀
  have hf_deriv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![x.ofLp 0 - 2, x.ofLp 1])) x := by
    intro x
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 - (2 : ℝ)) p0 x :=
      p0.hasFDerivAt.sub_const (2 : ℝ)
    have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) p1 x :=
      p1.hasFDerivAt
    have h0 := hp0.pow 2
    have h1 := hp1.pow 2
    convert (h0.add h1).const_mul (1 / 2 : ℝ) using 1
    ext v
    simp [p0, p1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have hh_deriv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (h 0) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1])) x := by
    intro x
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) p0 x := p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) p1 x := p1.hasFDerivAt
    have h0 := hp0.pow 2
    have h1 := hp1.pow 2
    convert ((h0.add h1).sub_const 1).const_mul (1 / 2 : ℝ) using 1
    ext v
    simp [p0, p1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have hgf : gradient f x₀ = WithLp.toLp 2 ![-1, 0] := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, (hf_deriv x₀).fderiv]
    ext v; simp [x₀, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have hgh : gradient (h 0) x₀ = WithLp.toLp 2 ![1, 0] := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, (hh_deriv x₀).fderiv]
    ext v; simp [x₀, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  have hh0_val : h 0 x₀ = 0 := by simp [h, x₀]
  have hZ : zeroIneqSet h x₀ = {0} := by
    ext j; fin_cases j; simp [hh0_val]
  have hP : posIneqSet h x₀ = ∅ := by
    ext j; fin_cases j; simp [hh0_val]
  refine ⟨?_, ?_, ?_⟩
  · refine (isPathStationary_iff f g h ρ₀ x₀ s₀ t₀).2
      ⟨fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun j hj ↦ by
          fin_cases j; simp [hh0_val] at hj,
        fun j _ ↦ ⟨by norm_num [t₀], by norm_num [t₀]⟩,
        fun j hj ↦ by fin_cases j; simp [hh0_val] at hj, ?_⟩
    ext k; fin_cases k
    · simp [hgf, hgh, ρ₀, t₀]
    · simp [hgf, hgh, ρ₀, t₀]
  · intro j _
    norm_num [t₀]
  · have hgrad_f_eq : gradient f = fun y ↦ y - WithLp.toLp 2 ![2, 0] := by
      ext y k
      have h' : gradient f y = WithLp.toLp 2 ![y.ofLp 0 - 2, y.ofLp 1] :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
          (by rw [toDual_gradient, (hf_deriv y).fderiv])
      rw [h']
      fin_cases k <;> simp
    have hgrad_h_eq : gradient (h 0) = id := by
      ext y k
      have h' : gradient (h 0) y = WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1] :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
          (by rw [toDual_gradient, (hh_deriv y).fderiv])
      rw [h']
      fin_cases k <;> simp
    have hHf : Optimization.hessianMatrix f x₀ = 1 := by
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) x₀ := by
        let hdual :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
        have hfd_eq : fderiv ℝ f =
            (hdual ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y - WithLp.toLp 2 ![2, 0]) := by
          ext y v
          have h1 : fderiv ℝ f y = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
              (gradient f y) := (toDual_gradient (𝕜 := ℝ) (f := f) (x := y)).symm
          rw [h1, hgrad_f_eq]
          rfl
        rw [hfd_eq]
        have hsub : DifferentiableAt ℝ
            (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - WithLp.toLp 2 ![2, 0]) x₀ :=
          differentiableAt_id.sub_const _
        exact hdual.differentiableAt.comp x₀ hsub
      have hgf_deriv : HasFDerivAt (gradient f) (ContinuousLinearMap.id ℝ _) x₀ := by
        rw [hgrad_f_eq]
        exact (hasFDerivAt_id x₀).sub_const _
      ext j k
      rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k, hgf_deriv.fderiv]
      fin_cases j <;> fin_cases k <;> simp
    have hHh : Optimization.hessianMatrix (h 0) x₀ = 1 := by
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (h 0)) x₀ := by
        have hfd_eq : fderiv ℝ (h 0) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap := by
          ext y v
          have h1 : fderiv ℝ (h 0) y = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
              (gradient (h 0) y) := (toDual_gradient (𝕜 := ℝ) (f := h 0) (x := y)).symm
          rw [h1, hgrad_h_eq]
          rfl
        rw [hfd_eq]
        exact ContinuousLinearMap.differentiableAt _
      have hgh_deriv : HasFDerivAt (gradient (h 0)) (ContinuousLinearMap.id ℝ _) x₀ := by
        rw [hgrad_h_eq]; exact hasFDerivAt_id x₀
      ext j k
      rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k, hgh_deriv.fderiv]
      fin_cases j <;> fin_cases k <;> simp
    have hH_eq : pathHessianMatrix (zeroIneqSet h x₀) (posIneqSet h x₀) f h ρ₀ x₀
        (fun j ↦ ρ₀ * t₀ j.1) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [pathHessianMatrix_def, hZ, hP, Finset.sum_empty, smul_zero, add_zero]
      have hsum : ∑ j : ↥({(0 : Fin 1)} : Finset (Fin 1)),
          (ρ₀ * t₀ j.1) • Optimization.hessianMatrix (h j.1) x₀ =
          (ρ₀ * t₀ 0) • Optimization.hessianMatrix (h 0) x₀ :=
        Fintype.sum_unique fun j : ↥({(0 : Fin 1)} : Finset (Fin 1)) ↦
          (ρ₀ * t₀ j.1) • Optimization.hessianMatrix (h j.1) x₀
      rw [hsum, hHf, hHh]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ρ₀, t₀]
    have hposdef : (pathHessianMatrix (zeroIneqSet h x₀) (posIneqSet h x₀) f h ρ₀ x₀
        (fun j ↦ ρ₀ * t₀ j.1)).PosDef := by
      rw [hH_eq]
      exact Matrix.PosDef.one.smul (by norm_num)
    have hrank : (activeJacMatrixOn (zeroEqSet g x₀) (zeroIneqSet h x₀) g h x₀).HasFullRowRank := by
      rw [hasFullRowRank_activeJacMatrixOn_iff_linearIndependent, Fintype.linearIndependent_iff]
      intro c hc k
      have hk0 : (∑ a : ↥(zeroEqSet g x₀) ⊕ ↥(zeroIneqSet h x₀), c a •
          Sum.elim (fun i : ↥(zeroEqSet g x₀) ↦ gradient (g i.1) x₀)
            (fun j : ↥(zeroIneqSet h x₀) ↦ gradient (h j.1) x₀) a).ofLp 0 = 0 := by
        rw [hc]; simp
      rcases k with ⟨i, _⟩ | ⟨j, hj⟩
      · exact i.elim
      · have hj0 : j = 0 := by
          have : j ∈ ({0} : Finset (Fin 1)) := hZ ▸ hj
          exact Finset.mem_singleton.1 this
        subst hj0
        have hun : Unique ↥(zeroIneqSet h x₀) :=
          ⟨⟨⟨0, hj⟩⟩, fun a ↦ Subtype.ext (Fin.eq_zero a.1)⟩
        have hsum_k : (∑ a : ↥(zeroEqSet g x₀) ⊕ ↥(zeroIneqSet h x₀), c a •
            Sum.elim (fun i : ↥(zeroEqSet g x₀) ↦ gradient (g i.1) x₀)
              (fun j : ↥(zeroIneqSet h x₀) ↦ gradient (h j.1) x₀) a) =
            c (Sum.inr ⟨0, hj⟩) • gradient (h 0) x₀ := by
          have hempty : (Finset.univ : Finset ↥(zeroEqSet g x₀)) = ∅ :=
            Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ i.1.elim⟩
          rw [Fintype.sum_sum_type, hempty, Finset.sum_empty, zero_add]
          have hsum_inr := Fintype.sum_unique
            (fun j : ↥(zeroIneqSet h x₀) ↦ c (Sum.inr j) • gradient (h j.1) x₀)
          have hdef : (default : ↥(zeroIneqSet h x₀)) = ⟨0, hj⟩ :=
            Subtype.ext (Fin.eq_zero _)
          simp [hdef]
        rw [hsum_k, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hgh] at hk0
        simpa [x₀] using hk0
    exact isUnit_pathJacobianMatrix_of_posDef_of_hasFullRowRank hposdef hrank

/-- **Null-space non-vacuity witness with singular objective Hessian (`Fin 2`)**:
for `H = Matrix.diagonal ![1, 0]` (singular, `det H = 0`), active constraint `U_Z = !![0, 1]`
(full row rank), and null-space basis `Y = !![1; 0]`, we have `U_Z * Y = 0` and
`Yᵀ * H * Y = 1` (invertible), so `stabilizedSaddleMatrix H U_Z 0` is invertible by
`isUnit_stabilizedSaddleMatrix_of_nullSpace`. -/
theorem exists_isUnit_saddle_singular_hessian_fin2_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let U_Z : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let Y : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    H.det = 0 ∧ U_Z.HasFullRowRank ∧ U_Z * Y = 0 ∧
      (∀ v : Fin 2 → ℝ, U_Z *ᵥ v = 0 → ∃ y : Fin 1 → ℝ, v = Y *ᵥ y) ∧
      IsUnit (Yᵀ * H * Y) ∧ IsUnit (Matrix.stabilizedSaddleMatrix H U_Z 0) := by
  intro H U_Z Y
  have hdet : H.det = 0 := by simp [H]
  have hrank : U_Z.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
    intro c₁ c₂ h
    ext i; fin_cases i
    have h1 := congr_fun h 1
    simpa [U_Z, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h1
  have hUY : U_Z * Y = 0 := by ext i j; fin_cases i; fin_cases j; simp [U_Z, Y]
  have hker : ∀ v : Fin 2 → ℝ, U_Z *ᵥ v = 0 → ∃ y : Fin 1 → ℝ, v = Y *ᵥ y := by
    intro v hv
    refine ⟨![v 0], ?_⟩
    have hv1 : v 1 = 0 := by
      have h0 := congr_fun hv 0
      simpa [U_Z, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    ext i; fin_cases i <;> simp [Y, Matrix.mulVec, dotProduct, hv1]
  have hYHY : Yᵀ * H * Y = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Y, H, Matrix.mul_apply, Fin.sum_univ_two]
  have hYHY_unit : IsUnit (Yᵀ * H * Y) := by rw [hYHY]; exact isUnit_one
  exact ⟨hdet, hrank, hUY, hker, hYHY_unit,
    isUnit_stabilizedSaddleMatrix_of_nullSpace hrank hUY hker hYHY_unit⟩

end NonVacuityWitnesses

end Papers.arxiv_1201_3593

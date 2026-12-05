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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1201_3593.PathAlgorithm
public import Papers.arxiv_1201_3593.SDPDuplication
public import Papers.arxiv_1201_3593.SDPHadamard
public import Papers.arxiv_1201_3593.SDPRegularized

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Papers.arxiv_1201_3593.PathSystem
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Path Following Examples Part 2A: Regularized Semidefinite Programming

Formalization under standard Lean axioms of Section 4, Example 4.6 (repaired path-following ODE and
the `2 × 2` SDP toy example; lines 618–660) of Hua Zhou and Kenneth Lange, *Path Following in the
Exact Penalty Method of Convex Programming* (`arXiv:1201.3593`). Lower-triangular duplication,
Hadamard eigenvalue infrastructure, and the Frobenius-regularized SDP surrogate / path continuity
are imported from `SDPDuplication`, `SDPHadamard`, and `SDPRegularized`; Example 4.7 (image
denoising) is in `ExamplesDenoising`.

## Main declarations

- **Repaired regularized SDP path ODE**: `sdpRegHessianBlock`, `posDef_sdpRegHessianBlock`,
  `sdpActiveJacMatrix`, `sdpRegSaddleMatrix`, `isUnit_sdpRegSaddleMatrix`, `sdpRegODERHS`,
  `sdpRegPathODE_repaired`, and `exists_nondegenerate_sdp_line628_hessian_nonzero`.
- **`2 × 2` SDP toy example**: `sdpToyC`, `sdpToyA`, `sdpToyb`, `sdpToyEps`, `sdpToyX₀`,
  `sdpToyX₀_isMinOn`, `sdpToy_slater`, `sdpToyXStarMat`, `sdpToyXStar`, `sdpToyXStar_posSemidef`,
  `sdpToyXStar_isFeasible`, `sdpToyXStar_value`, `sdpToyXStar_optimal`,
  `sdpToyXStar_isMinOn_unique`.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4, Example 4.6
(lines 618–660).

## Formalization notes

- In Example 4.6 (`arXiv:1201.3593`, line 628), the upper-left block of the path-following ODE
  saddle matrix writes `ε(ρ) Dᵀ D - ω_{Z_I} d²ν₁(x) 1_{ν₁(X)=0}`, omitting the second-order
  penalty contribution `-ρ d²ν₁(x) 1_{ν₁(X)<0}` (`= ρ d²(-ν₁)(x) 1_{ν₁(X)<0}`) in the violated
  semidefinite regime `ν₁(X) < 0`. Theorem `sdpRegPathODE_repaired` includes this term, and
  `exists_nondegenerate_sdp_line628_hessian_nonzero` exhibits a concrete non-degenerate `2 × 2`
  matrix with `ν₁(X) = -1 < 0` where `d²(-ν₁)(x)` has entry `1 ≠ 0`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix

namespace Papers.arxiv_1201_3593

/-! ### 1. Repaired Regularized SDP Path-Following ODE (Lines 618–639) -/

section RegularizedSDPPathODE

private noncomputable def coordProj {n : ℕ} (ij : LowerTriIndex n) :
    EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ij).comp
    (EuclideanSpace.equiv (LowerTriIndex n) ℝ).toContinuousLinearMap

private lemma coordProj_apply {n : ℕ} (ij : LowerTriIndex n)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) : coordProj ij x = x.ofLp ij := rfl

/-- Upper-left repaired Hessian block of the regularized SDP path-following ODE:
`ε₀ Dᵀ D + (ρ₀ 1_{ν₁(X) < 0} + ω₀ 1_{ν₁(X) = 0}) d²(-ν₁)(x₀)`. -/
def sdpRegHessianBlock {n : ℕ} (ε₀ ρ₀ om₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) :
    Matrix (LowerTriIndex n) (LowerTriIndex n) ℝ :=
  ε₀ • ((duplicationMatrix n)ᵀ * duplicationMatrix n) +
    ((if Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) < 0 then ρ₀ else 0) +
      (if Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) = 0 then om₀ else 0)) •
      Optimization.hessianMatrix (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀

/-- Definitional unfolding of `sdpRegHessianBlock`. -/
theorem sdpRegHessianBlock_def {n : ℕ} (ε₀ ρ₀ om₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) :
    sdpRegHessianBlock ε₀ ρ₀ om₀ x₀ =
      ε₀ • ((duplicationMatrix n)ᵀ * duplicationMatrix n) +
        ((if Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) < 0 then ρ₀ else 0) +
          (if Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) = 0 then om₀ else 0)) •
          Optimization.hessianMatrix (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
            -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ := rfl

/-- Positive definiteness of `sdpRegHessianBlock` whenever `0 < ε₀`, `0 ≤ ρ₀`, `0 ≤ om₀`, and
`ν₁(X₀)` is simple. -/
theorem posDef_sdpRegHessianBlock {n : ℕ} [NeZero n] {ε₀ ρ₀ om₀ : ℝ}
    (hε₀ : 0 < ε₀) (hρ₀ : 0 ≤ ρ₀) (hom₀ : 0 ≤ om₀)
    {x₀ : EuclideanSpace ℝ (LowerTriIndex n)} {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues j) :
    (sdpRegHessianBlock ε₀ ρ₀ om₀ x₀).PosDef := by
  have h1 : (ε₀ • ((duplicationMatrix n)ᵀ * duplicationMatrix n)).PosDef :=
    (posDef_duplicationMatrix_transpose_mul_self n).smul hε₀
  have hcd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ :=
    contDiffAt_neg_minEigenvalue_of_simple hsimple
  have hpsd : (Optimization.hessianMatrix (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀).PosSemidef :=
    posSemidef_hessianMatrix_of_convexOn_contDiffAt (convexOn_neg_minEigenvalue_euc n) hcd
  let c : ℝ := (if Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) < 0 then ρ₀ else 0) +
    (if Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) = 0 then om₀ else 0)
  have hc : 0 ≤ c := add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  have h2 : (c • Optimization.hessianMatrix (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀).PosSemidef :=
    hpsd.smul hc
  exact h1.add_posSemidef h2

/-- Active constraint Jacobian matrix `U_Z` for the SDP equality constraints `tr(A_i X) - b_i`
(`i ∈ Z_E`) and active minimum-eigenvalue constraint `-ν₁(X)` (`j ∈ Z_I`). -/
def sdpActiveJacMatrix {n p : ℕ} (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (Z_E : Finset (Fin p)) (Z_I : Finset (Fin 1))
    (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) :
    Matrix (↥Z_E ⊕ ↥Z_I) (LowerTriIndex n) ℝ :=
  Matrix.of (Sum.elim (fun i ↦ (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i.1))
    (fun _ ↦ (gradient (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀).ofLp))

/-- Repaired saddle-point matrix `[[sdpRegHessianBlock, U_Zᵀ], [U_Z, 0]]` for the regularized
SDP path-following ODE. -/
def sdpRegSaddleMatrix {n p : ℕ} (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (ε₀ ρ₀ om₀ : ℝ) (Z_E : Finset (Fin p)) (Z_I : Finset (Fin 1))
    (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) :
    Matrix (LowerTriIndex n ⊕ (↥Z_E ⊕ ↥Z_I)) (LowerTriIndex n ⊕ (↥Z_E ⊕ ↥Z_I)) ℝ :=
  Matrix.stabilizedSaddleMatrix (sdpRegHessianBlock ε₀ ρ₀ om₀ x₀)
    (sdpActiveJacMatrix A Z_E Z_I x₀) 0

/-- Nonsingularity of `sdpRegSaddleMatrix` whenever `0 < ε₀`, `0 ≤ ρ₀`, `0 ≤ om₀`, `ν₁(X₀)` is
simple, and `sdpActiveJacMatrix` has full row rank. -/
theorem isUnit_sdpRegSaddleMatrix {n p : ℕ} [NeZero n]
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) {ε₀ ρ₀ om₀ : ℝ}
    (hε₀ : 0 < ε₀) (hρ₀ : 0 ≤ ρ₀) (hom₀ : 0 ≤ om₀)
    (Z_E : Finset (Fin p)) (Z_I : Finset (Fin 1))
    {x₀ : EuclideanSpace ℝ (LowerTriIndex n)} {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues j)
    (hrank : (sdpActiveJacMatrix A Z_E Z_I x₀).HasFullRowRank) :
    IsUnit (sdpRegSaddleMatrix A ε₀ ρ₀ om₀ Z_E Z_I x₀) :=
  Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank
    (posDef_sdpRegHessianBlock hε₀ hρ₀ hom₀ hsimple) Matrix.PosSemidef.zero hrank

/-- Upper block of the right-hand side of the repaired regularized SDP ODE:
`ε'(ρ₀) Dᵀ D x₀ - ∑_{N_E} Dᵀ vec(A_i) + ∑_{P_E} Dᵀ vec(A_i) + 1_{ν₁(X₀) < 0} ∇(-ν₁)(x₀)`. -/
def sdpRegODERHS {n p : ℕ} (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (N_E P_E : Finset (Fin p)) (ε' : ℝ)
    (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) : LowerTriIndex n → ℝ :=
  ε' • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ x₀.ofLp) -
    ∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
    ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
    if Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) < 0 then
      (gradient (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀).ofLp
    else 0

private lemma gradient_trace_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (gradient (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
        (A * symmOfLowerTriVec y.ofLp).trace - b) x).ofLp =
      (duplicationMatrix n)ᵀ *ᵥ matrixVec A := by
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
      (A * symmOfLowerTriVec y.ofLp).trace - b)
      (WithLp.toLp 2 ((duplicationMatrix n)ᵀ *ᵥ matrixVec A)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let w : LowerTriIndex n → ℝ := (duplicationMatrix n)ᵀ *ᵥ matrixVec A
    let L : StrongDual ℝ (EuclideanSpace ℝ (LowerTriIndex n)) :=
      ∑ ij : LowerTriIndex n, w ij • coordProj ij
    have hfn : (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
        (A * symmOfLowerTriVec y.ofLp).trace - b) = fun y ↦ L y - b := funext fun y ↦ by
      rw [trace_mul_symmOfLowerTriVec_eq_dotProduct, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp [L, w, coordProj_apply, dotProduct]
    rw [hfn]
    convert L.hasFDerivAt.sub_const b using 1
    ext d
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp [L, w, coordProj_apply, RCLike.inner_apply, mul_comm]
  rw [hgrad.gradient]

private lemma hev_finset_open {α : Type*} (S : Finset α) (ψ : α → ℝ → ℝ) (p : ℝ → Prop)
    (ρ₀ : ℝ) (hp : IsOpen {r : ℝ | p r}) (hcont : ∀ a ∈ S, ContinuousAt (ψ a) ρ₀)
    (hS : ∀ a ∈ S, p (ψ a ρ₀)) :
    ∀ᶠ ρ in 𝓝 ρ₀, ∀ a ∈ S, p (ψ a ρ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
  | insert a s ha ih =>
    filter_upwards [(hcont a (Finset.mem_insert_self a s)).eventually
        (hp.mem_nhds (hS a (Finset.mem_insert_self a s))),
      ih (fun b hb ↦ hcont b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hS b (Finset.mem_insert_of_mem hb))] with ρ hρ hs b hb
    rcases Finset.mem_insert.1 hb with rfl | hbs <;> [exact hρ; exact hs b hbs]

private lemma hasDerivAt_grad_neg_minEigenvalue {n : ℕ}
    {x : ℝ → EuclideanSpace ℝ (LowerTriIndex n)} {ρ₀ : ℝ}
    {dx : EuclideanSpace ℝ (LowerTriIndex n)} (hx_diff : HasDerivAt x dx ρ₀)
    (hh_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀)) :
    HasDerivAt
      (fun ρ ↦ (gradient (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) (x ρ)).ofLp)
      (Optimization.hessianMatrix (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) (x ρ₀) *ᵥ dx.ofLp) ρ₀ := by
  let φ : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (LowerTriIndex n) :=
    fun y ↦ gradient (fun z ↦ -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) y
  rw [hasDerivAt_pi]
  intro kl
  have hcomp_eq : (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦ (φ y).ofLp kl) =
      fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) y (EuclideanSpace.single kl 1) := by
    ext y
    have hin : fderiv ℝ (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
          -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) y (EuclideanSpace.single kl 1) =
        ⟪φ y, EuclideanSpace.single kl 1⟫_ℝ := by
      simp [φ]
    rw [hin, PiLp.inner_apply]; simp [PiLp.single_apply]
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦ (φ y).ofLp kl)
      ((fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp))) (x ρ₀)).flip
        (EuclideanSpace.single kl 1)) (x ρ₀) := by
    rw [hcomp_eq]
    exact hh_c2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single kl 1)
  have hcomp := hfd.comp_hasDerivAt ρ₀ hx_diff
  have hder_eq : ((fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp))) (x ρ₀)).flip
        (EuclideanSpace.single kl 1)) dx =
      (Optimization.hessianMatrix (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) (x ρ₀) *ᵥ dx.ofLp) kl := by
    simp only [ContinuousLinearMap.flip_apply, Matrix.mulVec, dotProduct]
    have hdx_sum : dx = ∑ m : LowerTriIndex n, dx.ofLp m • EuclideanSpace.single m (1 : ℝ) := by
      ext m; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    conv_lhs => rw [hdx_sum, map_sum]
    simp only [map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm (dx.ofLp m), ← Optimization.hessianMatrix_apply]
    rw [(Optimization.hessianMatrix_isSymm hh_c2).apply m kl]
  rwa [hder_eq] at hcomp

private lemma sdpReg_inactive_hasDerivAt {n p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ)
    {x : ℝ → EuclideanSpace ℝ (LowerTriIndex n)} {ρ₀ : ℝ}
    {dx : EuclideanSpace ℝ (LowerTriIndex n)} (hx_diff : HasDerivAt x dx ρ₀)
    (hh_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀)) :
    let g := (sdpConvProgram (0 : Matrix (Fin n) (Fin n) ℝ) A b).eqCon
    let h := (sdpConvProgram (0 : Matrix (Fin n) (Fin n) ℝ) A b).ineqCon
    let N_E := negEqSet g (x ρ₀)
    let P_E := posEqSet g (x ρ₀)
    let P_I := posIneqSet h (x ρ₀)
    HasDerivAt (fun ρ ↦ (ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ)).ofLp)
      ((-∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
          ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) +
        ((if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then
            (gradient (fun y ↦ -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀)).ofLp
          else 0) +
         (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then ρ₀ else 0) •
            (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
              -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp))) ρ₀ := by
  intro g h N_E P_E P_I
  let φ : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (LowerTriIndex n) :=
    fun y ↦ gradient (fun z ↦ -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) y
  have hφ_deriv : HasDerivAt (fun ρ ↦ (φ (x ρ)).ofLp)
      (Optimization.hessianMatrix (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) (x ρ₀) *ᵥ dx.ofLp) ρ₀ :=
    hasDerivAt_grad_neg_minEigenvalue hx_diff hh_c2
  have hgrad_g : ∀ i ρ, (gradient (g i) (x ρ)).ofLp =
      (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) := fun i ρ ↦
    gradient_trace_sub (A i) (b i) (x ρ)
  have hh_fn : ∀ j, h j = fun z ↦ -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp) := fun _ ↦ rfl
  have hfn : (fun ρ ↦ (ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ)).ofLp) = fun ρ ↦
      ρ • (-∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
        ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) +
      ∑ _j ∈ P_I, ρ • (φ (x ρ)).ofLp := funext fun ρ ↦ by
    simp only [inactiveGradSumOn_def, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_neg,
      WithLp.ofLp_sum, hgrad_g, hh_fn]
    ext kl; simp [φ, Finset.sum_apply, mul_add, add_assoc]
  rw [hfn]
  have ha : HasDerivAt (fun ρ : ℝ ↦
      ρ • (-∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
        ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)))
      (-∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
        ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) ρ₀ := by
    have hsm := (hasDerivAt_id ρ₀).smul_const
      (-∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
        ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i))
    rwa [one_smul] at hsm
  have hb_term : HasDerivAt (fun ρ ↦ ρ • (φ (x ρ)).ofLp)
      ((φ (x ρ₀)).ofLp + ρ₀ • (Optimization.hessianMatrix
        (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
          -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp)) ρ₀ := by
    have hmul := (hasDerivAt_id ρ₀).smul hφ_deriv
    rw [add_comm, one_smul] at hmul
    exact hmul
  have hb : HasDerivAt (fun ρ ↦ ∑ _j ∈ P_I, ρ • (φ (x ρ)).ofLp)
      (∑ _j ∈ P_I, ((φ (x ρ₀)).ofLp + ρ₀ • (Optimization.hessianMatrix
        (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
          -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp))) ρ₀ :=
    HasDerivAt.fun_sum fun _ _ ↦ hb_term
  have hPI_sum : (∑ _j ∈ P_I, ((φ (x ρ₀)).ofLp + ρ₀ • (Optimization.hessianMatrix
        (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
          -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp))) =
      (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then
        (φ (x ρ₀)).ofLp else 0) +
        (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then ρ₀ else 0) •
          (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
            -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp) := by
    by_cases hlt : Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0
    · have hPI_eq : P_I = Finset.univ := by
        ext j; rw [Fin.eq_zero j]; simp [P_I, h, hlt]
      rw [hPI_eq, Finset.sum_eq_single_of_mem (0 : Fin 1) (Finset.mem_univ _)]
      · simp [hlt]
      · intro j _ hj; exact absurd (Fin.eq_zero j) hj
    · have hPI_eq : P_I = ∅ := by
        ext j; rw [Fin.eq_zero j]; simp [P_I, h, hlt]
      rw [hPI_eq, Finset.sum_empty]; simp [hlt]
  rw [← hPI_sum]
  exact ha.add hb

private lemma sdpReg_activeIneq_hasDerivAt {n p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ)
    {x : ℝ → EuclideanSpace ℝ (LowerTriIndex n)} {t : ℝ → Fin 1 → ℝ}
    {ρ₀ : ℝ} {dx : EuclideanSpace ℝ (LowerTriIndex n)}
    {dom : ↥(zeroIneqSet (sdpConvProgram (0 : Matrix (Fin n) (Fin n) ℝ) A b).ineqCon (x ρ₀)) → ℝ}
    (hx_diff : HasDerivAt x dx ρ₀) (hom_diff : HasDerivAt (fun ρ j ↦ ρ * t ρ j.1) dom ρ₀)
    (hh_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀)) :
    let h := (sdpConvProgram (0 : Matrix (Fin n) (Fin n) ℝ) A b).ineqCon
    let Z_I := zeroIneqSet h (x ρ₀)
    let om₀ : ℝ := if 0 ∈ Z_I then ρ₀ * t ρ₀ 0 else 0
    let φ : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (LowerTriIndex n) :=
      fun y ↦ gradient (fun z ↦ -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) y
    HasDerivAt (fun ρ ↦ (∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ)).ofLp)
      (∑ j : ↥Z_I, dom j • (φ (x ρ₀)).ofLp +
        (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) = 0 then om₀ else 0) •
          (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
            -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp)) ρ₀ := by
  intro h Z_I om₀ φ
  have hφ_deriv : HasDerivAt (fun ρ ↦ (φ (x ρ)).ofLp)
      (Optimization.hessianMatrix (fun z : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) (x ρ₀) *ᵥ dx.ofLp) ρ₀ :=
    hasDerivAt_grad_neg_minEigenvalue hx_diff hh_c2
  have hh_fn : ∀ j, h j = fun z ↦ -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp) := fun _ ↦ rfl
  have hfn : (fun ρ ↦ (∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ)).ofLp) =
      fun ρ ↦ ∑ j : ↥Z_I, (ρ * t ρ j.1) • (φ (x ρ)).ofLp := funext fun ρ ↦ by
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, φ, hh_fn]
  rw [hfn]
  have hsum : HasDerivAt (fun ρ ↦ ∑ j : ↥Z_I, (ρ * t ρ j.1) • (φ (x ρ)).ofLp)
      (∑ j : ↥Z_I, (dom j • (φ (x ρ₀)).ofLp + (ρ₀ * t ρ₀ j.1) •
        (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
          -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp))) ρ₀ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hsm := ((hasDerivAt_pi.mp hom_diff) j).smul hφ_deriv
    rw [add_comm] at hsm
    exact hsm
  have hder_eq :
      (∑ j : ↥Z_I, (dom j • (φ (x ρ₀)).ofLp + (ρ₀ * t ρ₀ j.1) •
        (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
          -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp))) =
      ∑ j : ↥Z_I, dom j • (φ (x ρ₀)).ofLp +
        (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) = 0 then om₀ else 0) •
          (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
            -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp) := by
    rw [Finset.sum_add_distrib]; congr 1
    by_cases heq0 : Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) = 0
    · have hZI_eq : Z_I = Finset.univ := by
        ext j; rw [Fin.eq_zero j]; simp [Z_I, h, heq0]
      have h0in : (0 : Fin 1) ∈ Z_I := by rw [hZI_eq]; exact Finset.mem_univ 0
      rw [Finset.sum_eq_single_of_mem ⟨0, h0in⟩ (Finset.mem_univ _)]
      · simp [om₀, h0in, heq0]
      · intro j _ hj; exfalso; exact hj (Subtype.ext (Fin.eq_zero j.1))
    · have hZI_eq : Z_I = ∅ := by
        ext j; rw [Fin.eq_zero j]; simp [Z_I, h, heq0]
      have hsum0 : ∑ j : ↥Z_I, (ρ₀ * t ρ₀ j.1) • (Optimization.hessianMatrix
            (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
              -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ False.elim (by simpa [hZI_eq] using j.2)
      rw [hsum0]; simp [heq0]
  rwa [hder_eq] at hsum

private lemma sdpRegPathODE_repaired_of_hasDerivAt {n p : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℝ) (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ)
    {ε : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (LowerTriIndex n)}
    {s : ℝ → Fin p → ℝ} {t : ℝ → Fin 1 → ℝ}
    {ρ₀ ε' : ℝ} {dx : EuclideanSpace ℝ (LowerTriIndex n)}
    {dlam : ↥(zeroEqSet (sdpConvProgram C A b).eqCon (x ρ₀)) → ℝ}
    {dom : ↥(zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀)) → ℝ}
    (hρ₀ : 0 < ρ₀) (hε_pos : 0 < ε ρ₀) (hε_deriv : HasDerivAt ε ε' ρ₀)
    (hx_diff : HasDerivAt x dx ρ₀)
    (hlam_diff : HasDerivAt (fun ρ i ↦ ρ * s ρ i.1) dlam ρ₀)
    (hom_diff : HasDerivAt (fun ρ j ↦ ρ * t ρ j.1) dom ρ₀)
    (hx_zeroE : ∀ᶠ ρ in 𝓝 ρ₀,
      ∀ i ∈ zeroEqSet (sdpConvProgram C A b).eqCon (x ρ₀),
        (sdpConvProgram C A b).eqCon i (x ρ) = 0)
    (hx_zeroI : ∀ᶠ ρ in 𝓝 ρ₀,
      ∀ j ∈ zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀),
        (sdpConvProgram C A b).ineqCon j (x ρ) = 0)
    (hstat : ∀ᶠ ρ in 𝓝 ρ₀, IsPathStationary (sdpRegObj C (ε ρ))
      (sdpConvProgram C A b).eqCon (sdpConvProgram C A b).ineqCon ρ (x ρ) (s ρ) (t ρ))
    {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec (x ρ₀).ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_symmOfLowerTriVec (x ρ₀).ofLp)).eigenvalues j)
    (hrank : (sdpActiveJacMatrix A
      (zeroEqSet (sdpConvProgram C A b).eqCon (x ρ₀))
      (zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀)) (x ρ₀)).HasFullRowRank) :
    let Z_E := zeroEqSet (sdpConvProgram C A b).eqCon (x ρ₀)
    let Z_I := zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀)
    let N_E := negEqSet (sdpConvProgram C A b).eqCon (x ρ₀)
    let P_E := posEqSet (sdpConvProgram C A b).eqCon (x ρ₀)
    let om₀ : ℝ := if 0 ∈ Z_I then ρ₀ * t ρ₀ 0 else 0
    Sum.elim dx.ofLp (Sum.elim dlam dom) =
      -((sdpRegSaddleMatrix A (ε ρ₀) ρ₀ om₀ Z_E Z_I (x ρ₀))⁻¹ *ᵥ
        Sum.elim (sdpRegODERHS A N_E P_E ε' (x ρ₀)) 0) := by
  classical
  let g := (sdpConvProgram C A b).eqCon
  let h := (sdpConvProgram C A b).ineqCon
  let N_E := negEqSet g (x ρ₀)
  let Z_E := zeroEqSet g (x ρ₀)
  let P_E := posEqSet g (x ρ₀)
  let N_I := negIneqSet h (x ρ₀)
  let Z_I := zeroIneqSet h (x ρ₀)
  let P_I := posIneqSet h (x ρ₀)
  let om₀ : ℝ := if 0 ∈ Z_I then ρ₀ * t ρ₀ 0 else 0
  have hom₀_nn : 0 ≤ om₀ := by
    dsimp only [om₀]; split_ifs with h0
    · obtain ⟨_, _, _, _, ht2, _, _⟩ := (isPathStationary_iff _ _ _ _ _ _ _).1 hstat.self_of_nhds
      exact mul_nonneg hρ₀.le (ht2 0 (mem_zeroIneqSet_iff.1 h0)).1
    · exact le_rfl
  have hunit : IsUnit (sdpRegSaddleMatrix A (ε ρ₀) ρ₀ om₀ Z_E Z_I (x ρ₀)) :=
    isUnit_sdpRegSaddleMatrix A hε_pos hρ₀.le hom₀_nn Z_E Z_I hsimple hrank
  have hP := sdpRegConvProgram_isConvexProgram C A b le_rfl
  have hg_cont : ∀ i : Fin p, Continuous (g i) := fun i ↦
    continuousOn_univ.1 (by rw [← interior_univ]; exact (hP.2.1 i).1.continuousOn_interior)
  have hh_cont : ∀ j : Fin 1, Continuous (h j) := fun j ↦
    continuousOn_univ.1 (by rw [← interior_univ]; exact (hP.2.2 j).continuousOn_interior)
  have hh_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) :=
    contDiffAt_neg_minEigenvalue_of_simple hsimple
  have hx_cont : ContinuousAt x ρ₀ := hx_diff.continuousAt
  have hNE_ev := hev_finset_open N_E (fun i ρ ↦ g i (x ρ)) (· < 0) ρ₀ isOpen_Iio
    (fun i _ ↦ (hg_cont i).continuousAt.comp hx_cont) fun _ hi ↦ mem_negEqSet_iff.1 hi
  have hPE_ev := hev_finset_open P_E (fun i ρ ↦ g i (x ρ)) (0 < ·) ρ₀ isOpen_Ioi
    (fun i _ ↦ (hg_cont i).continuousAt.comp hx_cont) fun _ hi ↦ mem_posEqSet_iff.1 hi
  have hNI_ev := hev_finset_open N_I (fun j ρ ↦ h j (x ρ)) (· < 0) ρ₀ isOpen_Iio
    (fun j _ ↦ (hh_cont j).continuousAt.comp hx_cont) fun _ hj ↦ mem_negIneqSet_iff.1 hj
  have hPI_ev := hev_finset_open P_I (fun j ρ ↦ h j (x ρ)) (0 < ·) ρ₀ isOpen_Ioi
    (fun j _ ↦ (hh_cont j).continuousAt.comp hx_cont) fun _ hj ↦ mem_posIneqSet_iff.1 hj
  have hsys_ev : ∀ᶠ ρ in 𝓝 ρ₀,
      (gradient (sdpRegObj C (ε ρ)) (x ρ) + ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ) +
        ∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ) +
        ∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ) = 0) := by
    filter_upwards [hstat, hNE_ev, hPE_ev, hNI_ev, hPI_ev] with ρ hst hNE hPE hNI hPI
    rcases (isPathStationary_iff _ _ _ _ _ _ _).1 hst with
      ⟨hsN, _, hsP, htN, _, htP, hgrad0⟩
    have hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧
        (N_E ∪ Z_E) ∪ P_E = Finset.univ := by
      refine ⟨Finset.disjoint_left.2 fun i h1 h2 ↦ by simp [N_E, Z_E] at h1 h2; linarith,
        Finset.disjoint_left.2 fun i h1 h2 ↦ ?_, ?_⟩
      · simp only [Finset.mem_union, N_E, Z_E, P_E, mem_negEqSet_iff, mem_zeroEqSet_iff,
          mem_posEqSet_iff] at h1 h2
        rcases h1 with h1 | h1 <;> linarith
      · ext i; simp only [Finset.mem_union, N_E, Z_E, P_E, mem_negEqSet_iff, mem_zeroEqSet_iff,
          mem_posEqSet_iff, Finset.mem_univ, iff_true]
        rcases lt_trichotomy (g i (x ρ₀)) 0 with hi | hi | hi <;> simp [hi]
    have hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧
        (N_I ∪ Z_I) ∪ P_I = Finset.univ := by
      refine ⟨Finset.disjoint_left.2 fun j h1 h2 ↦ by simp [N_I, Z_I] at h1 h2; linarith,
        Finset.disjoint_left.2 fun j h1 h2 ↦ ?_, ?_⟩
      · simp only [Finset.mem_union, N_I, Z_I, P_I, mem_negIneqSet_iff, mem_zeroIneqSet_iff,
          mem_posIneqSet_iff] at h1 h2
        rcases h1 with h1 | h1 <;> linarith
      · ext j; simp only [Finset.mem_union, N_I, Z_I, P_I, mem_negIneqSet_iff, mem_zeroIneqSet_iff,
          mem_posIneqSet_iff, Finset.mem_univ, iff_true]
        rcases lt_trichotomy (h j (x ρ₀)) 0 with hj | hj | hj <;> simp [hj]
    have hEq_split : ρ • ∑ i : Fin p, s ρ i • gradient (g i) (x ρ) =
        ρ • (-∑ i ∈ N_E, gradient (g i) (x ρ) + ∑ i ∈ P_E, gradient (g i) (x ρ)) +
          ∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ) := by
      have h1 : ∑ i ∈ N_E, s ρ i • gradient (g i) (x ρ) = -∑ i ∈ N_E, gradient (g i) (x ρ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hsN i (hNE i hi), neg_one_smul]
      have h2 : ∑ i ∈ P_E, s ρ i • gradient (g i) (x ρ) = ∑ i ∈ P_E, gradient (g i) (x ρ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hsP i (hPE i hi), one_smul]
      have h3 : ρ • ∑ i ∈ Z_E, s ρ i • gradient (g i) (x ρ) =
          ∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ) := by
        rw [Finset.smul_sum]; simp_rw [smul_smul]
        exact (Finset.sum_attach Z_E fun i ↦ (ρ * s ρ i) • gradient (g i) (x ρ)).symm
      conv_lhs => rw [← hpartEq.2.2, Finset.sum_union hpartEq.2.1, Finset.sum_union hpartEq.1,
        h1, h2, smul_add, smul_add, h3]
      module
    have hIn_split : ρ • ∑ j : Fin 1, t ρ j • gradient (h j) (x ρ) =
        ρ • ∑ j ∈ P_I, gradient (h j) (x ρ) +
          ∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ) := by
      have h1 : ∑ j ∈ N_I, t ρ j • gradient (h j) (x ρ) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [htN j (hNI j hj), zero_smul]
      have h2 : ∑ j ∈ P_I, t ρ j • gradient (h j) (x ρ) = ∑ j ∈ P_I, gradient (h j) (x ρ) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [htP j (hPI j hj), one_smul]
      have h3 : ρ • ∑ j ∈ Z_I, t ρ j • gradient (h j) (x ρ) =
          ∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ) := by
        rw [Finset.smul_sum]; simp_rw [smul_smul]
        exact (Finset.sum_attach Z_I fun j ↦ (ρ * t ρ j) • gradient (h j) (x ρ)).symm
      conv_lhs => rw [← hpartIn.2.2, Finset.sum_union hpartIn.2.1, Finset.sum_union hpartIn.1,
        h1, zero_add, h2, smul_add, h3]
      abel
    rw [inactiveGradSumOn_def]
    have hcomb : gradient (sdpRegObj C (ε ρ)) (x ρ) +
        (ρ • -∑ i ∈ N_E, gradient (g i) (x ρ) + ρ • ∑ i ∈ P_E, gradient (g i) (x ρ) +
          ρ • ∑ j ∈ P_I, gradient (h j) (x ρ)) +
        ∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ) +
        ∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ) =
        gradient (sdpRegObj C (ε ρ)) (x ρ) + ρ • ∑ i, s ρ i • gradient (g i) (x ρ) +
          ρ • ∑ j, t ρ j • gradient (h j) (x ρ) := by
      rw [hEq_split, hIn_split]; simp only [smul_add]; abel
    rw [smul_add, smul_add, hcomb]
    exact hgrad0
  let φ : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (LowerTriIndex n) :=
    fun y ↦ gradient (fun z ↦ -Matrix.minEigenvalue (symmOfLowerTriVec z.ofLp)) y
  have h1 : HasDerivAt (fun ρ ↦ (gradient (sdpRegObj C (ε ρ)) (x ρ)).ofLp)
      (ε' • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ (x ρ₀).ofLp) +
        ε ρ₀ • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ dx.ofLp)) ρ₀ := by
    have hfn : (fun ρ ↦ (gradient (sdpRegObj C (ε ρ)) (x ρ)).ofLp) =
        fun ρ ↦ (duplicationMatrix n)ᵀ *ᵥ matrixVec C +
          ε ρ • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ (x ρ).ofLp) :=
      funext fun ρ ↦ gradient_sdpRegObj C (ε ρ) (x ρ)
    rw [hfn]
    let M_DD : Matrix (LowerTriIndex n) (LowerTriIndex n) ℝ :=
      (duplicationMatrix n)ᵀ * duplicationMatrix n
    have hMx : HasDerivAt (fun ρ ↦ M_DD *ᵥ (x ρ).ofLp) (M_DD *ᵥ dx.ofLp) ρ₀ := by
      let L : EuclideanSpace ℝ (LowerTriIndex n) →ₗ[ℝ] (LowerTriIndex n → ℝ) :=
        M_DD.mulVecLin.comp (EuclideanSpace.equiv (LowerTriIndex n) ℝ).toLinearMap
      exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ρ₀ hx_diff
    have hsm := (hε_deriv.smul hMx).const_add ((duplicationMatrix n)ᵀ *ᵥ matrixVec C)
    rw [add_comm (ε ρ₀ • (M_DD *ᵥ dx.ofLp))] at hsm
    exact hsm
  have h2 : HasDerivAt (fun ρ ↦ (ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ)).ofLp)
      ((-∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
          ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) +
        ((if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then
            (gradient (fun y ↦ -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀)).ofLp
          else 0) +
         (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then ρ₀ else 0) •
            (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
              -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp))) ρ₀ :=
    sdpReg_inactive_hasDerivAt A b hx_diff hh_c2
  have h3 : HasDerivAt (fun ρ ↦
      (∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ)).ofLp)
      (∑ i : ↥Z_E, dlam i • ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i.1))) ρ₀ := by
    have hgrad_g : ∀ i ρ, (gradient (g i) (x ρ)).ofLp =
        (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) := fun i ρ ↦
      gradient_trace_sub (A i) (b i) (x ρ)
    have hfn : (fun ρ ↦ (∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ)).ofLp) =
        fun ρ ↦ ∑ i : ↥Z_E, (ρ * s ρ i.1) • ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i.1)) :=
      funext fun ρ ↦ by simp [WithLp.ofLp_sum, WithLp.ofLp_smul, hgrad_g]
    rw [hfn]
    exact HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_pi.mp hlam_diff) i).smul_const _
  have h4 : HasDerivAt (fun ρ ↦ (∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ)).ofLp)
      (∑ j : ↥Z_I, dom j • (φ (x ρ₀)).ofLp +
        (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) = 0 then om₀ else 0) •
          (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
            -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp)) ρ₀ :=
    sdpReg_activeIneq_hasDerivAt A b hx_diff hom_diff hh_c2
  have hU : (sdpActiveJacMatrix A Z_E Z_I (x ρ₀))ᵀ *ᵥ Sum.elim dlam dom =
      ∑ i : ↥Z_E, dlam i • ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i.1)) +
        ∑ j : ↥Z_I, dom j • (φ (x ρ₀)).ofLp := by
    ext kl
    simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, sdpActiveJacMatrix, Matrix.of_apply, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, mul_comm]
  have htot := ((h1.add h2).add h3).add h4
  have hfn_tot :
      ((((fun ρ ↦ (gradient (sdpRegObj C (ε ρ)) (x ρ)).ofLp) +
          (fun ρ ↦ (ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ)).ofLp)) +
        (fun ρ ↦ (∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ)).ofLp)) +
      (fun ρ ↦ (∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ)).ofLp)) = fun ρ ↦
      (gradient (sdpRegObj C (ε ρ)) (x ρ) + ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ) +
        ∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ) +
        ∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ)).ofLp :=
    funext fun ρ ↦ by ext kl; simp
  have hder_tot :
      ε' • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ (x ρ₀).ofLp) +
        ε ρ₀ • (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ dx.ofLp) +
      ((-∑ i ∈ N_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) +
          ∑ i ∈ P_E, (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) +
        ((if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then
            (gradient (fun y ↦ -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀)).ofLp
          else 0) +
         (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then ρ₀ else 0) •
            (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
              -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp))) +
      ∑ i : ↥Z_E, dlam i • ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i.1)) +
      (∑ j : ↥Z_I, dom j • (φ (x ρ₀)).ofLp +
        (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) = 0 then om₀ else 0) •
          (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
            -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) *ᵥ dx.ofLp)) =
      sdpRegHessianBlock (ε ρ₀) ρ₀ om₀ (x ρ₀) *ᵥ dx.ofLp +
        (sdpActiveJacMatrix A Z_E Z_I (x ρ₀))ᵀ *ᵥ Sum.elim dlam dom +
        sdpRegODERHS A N_E P_E ε' (x ρ₀) := by
    simp only [sdpRegHessianBlock, sdpRegODERHS, Matrix.add_mulVec, Matrix.smul_mulVec,
      add_smul, hU]
    abel
  have hstationarity_deriv :
      HasDerivAt (fun ρ ↦
        ((gradient (sdpRegObj C (ε ρ)) (x ρ) + ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ) +
          ∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ) +
          ∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ)).ofLp))
        (sdpRegHessianBlock (ε ρ₀) ρ₀ om₀ (x ρ₀) *ᵥ dx.ofLp +
          (sdpActiveJacMatrix A Z_E Z_I (x ρ₀))ᵀ *ᵥ Sum.elim dlam dom +
          sdpRegODERHS A N_E P_E ε' (x ρ₀)) ρ₀ := by
    change HasDerivAt
      ((((fun ρ ↦ (gradient (sdpRegObj C (ε ρ)) (x ρ)).ofLp) +
          (fun ρ ↦ (ρ • inactiveGradSumOn N_E P_E P_I g h (x ρ)).ofLp)) +
        (fun ρ ↦ (∑ i : ↥Z_E, (ρ * s ρ i.1) • gradient (g i.1) (x ρ)).ofLp)) +
      (fun ρ ↦ (∑ j : ↥Z_I, (ρ * t ρ j.1) • gradient (h j.1) (x ρ)).ofLp)) _ ρ₀ at htot
    rw [hfn_tot, hder_tot] at htot
    exact htot
  have htop : sdpRegHessianBlock (ε ρ₀) ρ₀ om₀ (x ρ₀) *ᵥ dx.ofLp +
      (sdpActiveJacMatrix A Z_E Z_I (x ρ₀))ᵀ *ᵥ Sum.elim dlam dom +
      sdpRegODERHS A N_E P_E ε' (x ρ₀) = 0 := by
    have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : LowerTriIndex n → ℝ)) 0 ρ₀ := hasDerivAt_const ρ₀ 0
    exact hstationarity_deriv.unique (hzero.congr_of_eventuallyEq
      (hsys_ev.mono fun ρ hρ ↦ by dsimp only; rw [hρ]; rfl))
  have hbotE : ∀ i : ↥Z_E, ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i.1)) ⬝ᵥ dx.ofLp = 0 := by
    intro ⟨i, hi⟩
    let L : EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ] ℝ :=
      ∑ kl : LowerTriIndex n,
        ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) kl • coordProj kl
    have hfn : g i = fun y ↦ L y - b i := funext fun y ↦ by
      simp only [g, sdpConvProgram_eqCon, trace_mul_symmOfLowerTriVec_eq_dotProduct,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [L, coordProj_apply, dotProduct]
    have hfd : HasFDerivAt (g i) L (x ρ₀) := by rw [hfn]; exact L.hasFDerivAt.sub_const _
    have hd : HasDerivAt (fun ρ ↦ g i (x ρ)) (L dx) ρ₀ := hfd.comp_hasDerivAt ρ₀ hx_diff
    have hL_eq : L dx = ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) ⬝ᵥ dx.ofLp := by
      simp [L, coordProj_apply, dotProduct]
    rw [hL_eq] at hd
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 ρ₀ := hasDerivAt_const ρ₀ 0
    exact hd.unique (h0.congr_of_eventuallyEq (hx_zeroE.mono fun ρ hρ ↦ hρ i hi))
  have hbotI : ∀ j : ↥Z_I, (φ (x ρ₀)).ofLp ⬝ᵥ dx.ofLp = 0 := by
    intro ⟨j, hj⟩
    have hfd : HasFDerivAt (h j) (fderiv ℝ (h j) (x ρ₀)) (x ρ₀) :=
      (hh_c2.differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasDerivAt (fun ρ ↦ h j (x ρ)) (fderiv ℝ (h j) (x ρ₀) dx) ρ₀ :=
      hfd.comp_hasDerivAt ρ₀ hx_diff
    have hfd_eq : fderiv ℝ (h j) (x ρ₀) dx = (φ (x ρ₀)).ofLp ⬝ᵥ dx.ofLp := by
      have hj_fn : h j = fun y ↦ -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp) :=
        funext fun y ↦ sdpConvProgram_ineqCon C A b j y
      have h1 : fderiv ℝ (h j) (x ρ₀) dx = ⟪φ (x ρ₀), dx⟫_ℝ := by
        rw [hj_fn]; simp [φ]
      rw [h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [hfd_eq] at hd
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 ρ₀ := hasDerivAt_const ρ₀ 0
    exact hd.unique (h0.congr_of_eventuallyEq (hx_zeroI.mono fun ρ hρ ↦ hρ j hj))
  have hbot : sdpActiveJacMatrix A Z_E Z_I (x ρ₀) *ᵥ dx.ofLp = 0 := by
    ext (i | j)
    · exact hbotE i
    · exact hbotI j
  have hfull : sdpRegSaddleMatrix A (ε ρ₀) ρ₀ om₀ Z_E Z_I (x ρ₀) *ᵥ
      Sum.elim dx.ofLp (Sum.elim dlam dom) =
      -(Sum.elim (sdpRegODERHS A N_E P_E ε' (x ρ₀)) 0) := by
    rw [sdpRegSaddleMatrix, Matrix.stabilizedSaddleMatrix_mulVec_sumElim, Matrix.zero_mulVec,
      sub_zero, hbot]
    ext (kl | r)
    · simp [Sum.elim_inl, eq_neg_of_add_eq_zero_left htop]
    · simp
  have hinv := congrArg (fun v ↦ (sdpRegSaddleMatrix A (ε ρ₀) ρ₀ om₀ Z_E Z_I (x ρ₀))⁻¹ *ᵥ v)
    hfull
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
    Matrix.one_mulVec, Matrix.mulVec_neg] at hinv

/-- **Repaired regularized SDP path-following ODE**: along any solution path `x` minimizing the
Frobenius-regularized exact-penalty objective `(sdpRegConvProgram C A b (ε ρ)).exactPenalty ρ` for
all `ρ > 0`, near any `ρ₀ > 0` with `0 < ε(ρ₀)`, `ε` `C¹` at `ρ₀`, simple minimum eigenvalue
`ν₁(X(ρ₀))`, interior active multipliers `-1 < s₀ i < 1` and `0 < t₀ j < 1`, and full-row-rank
active constraint Jacobian, there exists an open neighborhood `U ⊆ (0, ∞)` of `ρ₀` on which the
active/inactive sets stay constant, the multipliers stay unique and interior,
`(x, λ_{Z_E}, ω_{Z_I})` is `C¹`, and `(dx, dlam, dom)` satisfies
`-(M_repaired)⁻¹ *ᵥ (u_rhs, 0)` including the violated-regime eigenvalue Hessian term
`-ρ d²ν₁(x) 1_{ν₁(X) < 0}`. -/
theorem sdpRegPathODE_repaired {n p : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℝ) (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ)
    {ε : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (LowerTriIndex n)}
    {ρ₀ ε' : ℝ}
    (hρ₀ : 0 < ρ₀) (hε_pos : 0 < ε ρ₀) (hε_c1 : ContDiffAt ℝ 1 ε ρ₀)
    (hε_deriv : HasDerivAt ε ε' ρ₀)
    (hx_min : ∀ ρ > 0, IsMinOn ((sdpRegConvProgram C A b (ε ρ)).exactPenalty ρ) Set.univ (x ρ))
    {s₀ : Fin p → ℝ} {t₀ : Fin 1 → ℝ}
    (hstat₀ : IsPathStationary (sdpRegObj C (ε ρ₀))
      (sdpConvProgram C A b).eqCon (sdpConvProgram C A b).ineqCon ρ₀ (x ρ₀) s₀ t₀)
    (hs₀_int : ∀ i ∈ zeroEqSet (sdpConvProgram C A b).eqCon (x ρ₀), s₀ i ∈ Set.Ioo (-1) 1)
    (ht₀_int : ∀ j ∈ zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀), t₀ j ∈ Set.Ioo 0 1)
    {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec (x ρ₀).ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_symmOfLowerTriVec (x ρ₀).ofLp)).eigenvalues j)
    (hrank : (sdpActiveJacMatrix A
      (zeroEqSet (sdpConvProgram C A b).eqCon (x ρ₀))
      (zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀)) (x ρ₀)).HasFullRowRank) :
    let N_E := negEqSet (sdpConvProgram C A b).eqCon (x ρ₀)
    let Z_E := zeroEqSet (sdpConvProgram C A b).eqCon (x ρ₀)
    let P_E := posEqSet (sdpConvProgram C A b).eqCon (x ρ₀)
    let N_I := negIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀)
    let Z_I := zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀)
    let P_I := posIneqSet (sdpConvProgram C A b).ineqCon (x ρ₀)
    let om₀ : ℝ := if 0 ∈ Z_I then ρ₀ * t₀ 0 else 0
    ∃ U : Set ℝ, IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ∃ (s : ℝ → Fin p → ℝ) (t : ℝ → Fin 1 → ℝ),
        (∀ ρ ∈ U, IsPathStationary (sdpRegObj C (ε ρ))
            (sdpConvProgram C A b).eqCon (sdpConvProgram C A b).ineqCon ρ (x ρ) (s ρ) (t ρ) ∧
          (∀ s' t', IsPathStationary (sdpRegObj C (ε ρ))
            (sdpConvProgram C A b).eqCon (sdpConvProgram C A b).ineqCon ρ (x ρ) s' t' →
            s' = s ρ ∧ t' = t ρ) ∧
          negEqSet (sdpConvProgram C A b).eqCon (x ρ) = N_E ∧
          zeroEqSet (sdpConvProgram C A b).eqCon (x ρ) = Z_E ∧
          posEqSet (sdpConvProgram C A b).eqCon (x ρ) = P_E ∧
          negIneqSet (sdpConvProgram C A b).ineqCon (x ρ) = N_I ∧
          zeroIneqSet (sdpConvProgram C A b).ineqCon (x ρ) = Z_I ∧
          posIneqSet (sdpConvProgram C A b).ineqCon (x ρ) = P_I) ∧
        ContDiffOn ℝ 1
          (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1)) U ∧
        ∃ (dx : EuclideanSpace ℝ (LowerTriIndex n))
          (dlam : ↥Z_E → ℝ) (dom : ↥Z_I → ℝ),
          HasDerivAt (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1))
            (dx, dlam, dom) ρ₀ ∧
          Sum.elim dx.ofLp (Sum.elim dlam dom) =
            -((sdpRegSaddleMatrix A (ε ρ₀) ρ₀ om₀ Z_E Z_I (x ρ₀))⁻¹ *ᵥ
              Sum.elim (sdpRegODERHS A N_E P_E ε' (x ρ₀)) 0) := by
  classical
  intro N_E Z_E P_E N_I Z_I P_I om₀
  let g := (sdpConvProgram C A b).eqCon
  let h := (sdpConvProgram C A b).ineqCon
  have hh_fn : ∀ j, h j = fun y ↦ -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp) :=
    fun _ ↦ rfl
  have hg_grad : ∀ i y, (gradient (g i) y).ofLp = (duplicationMatrix n)ᵀ *ᵥ matrixVec (A i) :=
    fun i y ↦ gradient_trace_sub (A i) (b i) y
  have hg_grad_euc : ∀ i y,
      gradient (g i) y = WithLp.toLp 2 ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) :=
    fun i y ↦ WithLp.ofLp_injective _ (hg_grad i y)
  let W := EuclideanSpace ℝ (LowerTriIndex n) × (↥Z_E → ℝ) × (↥Z_I → ℝ)
  let lam₀ : ↥Z_E → ℝ := fun i ↦ ρ₀ * s₀ i.1
  let omega₀ : ↥Z_I → ℝ := fun j ↦ ρ₀ * t₀ j.1
  let Φ₀ : W := (x ρ₀, lam₀, omega₀)
  let K₀ : ℝ × W → W := pathSystemMap N_E Z_E P_E Z_I P_I (sdpRegObj C (ε ρ₀)) g h
  let M_DD : Matrix (LowerTriIndex n) (LowerTriIndex n) ℝ :=
    (duplicationMatrix n)ᵀ * duplicationMatrix n
  let L_DD : EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ] EuclideanSpace ℝ (LowerTriIndex n) :=
    ((WithLp.linearEquiv 2 ℝ (LowerTriIndex n → ℝ)).symm.toLinearMap.comp
      (M_DD.mulVecLin.comp
        (EuclideanSpace.equiv (LowerTriIndex n) ℝ).toLinearMap)).toContinuousLinearMap
  have hL_DD_apply : ∀ y,
      (L_DD y).ofLp = ((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ y.ofLp := fun _ ↦ rfl
  let K : ℝ × W → W := fun p ↦
    ((ε p.1 - ε ρ₀) • L_DD p.2.1 + (K₀ p).1, (K₀ p).2.1, (K₀ p).2.2)
  have hK_eq_sys : ∀ p : ℝ × W, K p =
      pathSystemMap N_E Z_E P_E Z_I P_I (sdpRegObj C (ε p.1)) g h p := by
    intro ⟨r, y, l, o⟩
    refine Prod.ext (WithLp.ofLp_injective _ ?_) (Prod.ext rfl rfl)
    ext kl
    simp only [K, K₀, pathSystemMap_def, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum,
      gradient_sdpRegObj, hL_DD_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    ring
  have hP₀ := sdpRegConvProgram_isConvexProgram C A b hε_pos.le
  have hf_c2 : ContDiffAt ℝ 2 (sdpRegObj C (ε ρ₀)) (x ρ₀) :=
    (contDiff_sdpRegObj C (ε ρ₀)).contDiffAt.of_le (by norm_num)
  have hh_c2 : ContDiffAt ℝ 2 (h 0) (x ρ₀) :=
    contDiffAt_neg_minEigenvalue_of_simple hsimple
  have hg_diff : ∀ i : Fin p, DifferentiableAt ℝ (g i) (x ρ₀) := fun i ↦ by
    let L : EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ] ℝ :=
      ∑ kl : LowerTriIndex n, ((duplicationMatrix n)ᵀ *ᵥ matrixVec (A i)) kl • coordProj kl
    have hfn : g i = fun y ↦ L y - b i := funext fun y ↦ by
      simp only [g, sdpConvProgram_eqCon, trace_mul_symmOfLowerTriVec_eq_dotProduct,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [L, coordProj_apply, dotProduct]
    rw [hfn]
    exact (L.hasFDerivAt.sub_const _).differentiableAt
  have hK₀_c1 : ContDiffAt ℝ 1 K₀ (ρ₀, Φ₀) :=
    contDiffAt_pathSystemMap hf_c2 (fun i ↦ (hP₀.2.1 i).1) (fun i ↦ (hP₀.2.1 i).2) hg_diff
      (fun j ↦ by rw [Fin.eq_zero j]; exact hh_c2) lam₀ omega₀
  have hK_c1 : ContDiffAt ℝ 1 K (ρ₀, Φ₀) := by
    have hdiff_c1 : ContDiffAt ℝ 1 (fun p : ℝ × W ↦ (ε p.1 - ε ρ₀) • L_DD p.2.1) (ρ₀, Φ₀) :=
      ((hε_c1.comp (ρ₀, Φ₀) contDiffAt_fst).sub contDiffAt_const).smul
        (L_DD.contDiff.contDiffAt.comp (ρ₀, Φ₀) (contDiffAt_fst.comp (ρ₀, Φ₀) contDiffAt_snd))
    exact (hdiff_c1.add (contDiffAt_fst.comp (ρ₀, Φ₀) hK₀_c1)).prodMk
      ((contDiffAt_fst.comp (ρ₀, Φ₀) (contDiffAt_snd.comp (ρ₀, Φ₀) hK₀_c1)).prodMk
        (contDiffAt_snd.comp (ρ₀, Φ₀) (contDiffAt_snd.comp (ρ₀, Φ₀) hK₀_c1)))
  have hK_slice : (fun w : W ↦ K (ρ₀, w)) = fun w : W ↦ K₀ (ρ₀, w) := funext fun w ↦ by
    rcases w with ⟨y, l, o⟩; simp [K]
  have hom₀_nn : 0 ≤ om₀ := by
    dsimp only [om₀]; split_ifs with h0
    · exact mul_nonneg hρ₀.le (ht₀_int 0 h0).1.le
    · exact le_rfl
  have hunit₀ : IsUnit (sdpRegSaddleMatrix A (ε ρ₀) ρ₀ om₀ Z_E Z_I (x ρ₀)) :=
    isUnit_sdpRegSaddleMatrix A hε_pos hρ₀.le hom₀_nn Z_E Z_I hsimple hrank
  have hJ_eq : pathJacobianMatrix Z_E Z_I P_I (sdpRegObj C (ε ρ₀)) g h ρ₀ (x ρ₀) omega₀ =
      sdpRegSaddleMatrix A (ε ρ₀) ρ₀ om₀ Z_E Z_I (x ρ₀) := by
    rw [pathJacobianMatrix_def, sdpRegSaddleMatrix]
    congr 1
    · ext kl kl'
      have hom_eq : ∑ j : ↥Z_I, omega₀ j * Optimization.hessianMatrix (h j.1) (x ρ₀) kl kl' =
          (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) = 0 then om₀ else 0) *
            Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
              -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) kl kl' := by
        by_cases heq0 : Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) = 0
        · have hZI_eq : Z_I = Finset.univ := by
            ext j; rw [Fin.eq_zero j]; simp [Z_I, heq0]
          have h0in : (0 : Fin 1) ∈ Z_I := by rw [hZI_eq]; exact Finset.mem_univ 0
          rw [Finset.sum_eq_single_of_mem ⟨0, h0in⟩ (Finset.mem_univ _)]
          · simp [heq0, om₀, omega₀, h0in, hh_fn]
          · intro j _ hj; exfalso; exact hj (Subtype.ext (Fin.eq_zero j.1))
        · have hZI_e : Z_I = ∅ := by
            ext j; rw [Fin.eq_zero j]; simp [Z_I, heq0]
          have hsum0 : ∑ j : ↥Z_I, omega₀ j *
              Optimization.hessianMatrix (h j.1) (x ρ₀) kl kl' = 0 :=
            Finset.sum_eq_zero fun j _ ↦
              False.elim (by rw [hZI_e] at j; exact Finset.notMem_empty _ j.2)
          rw [hsum0]
          simp [heq0]
      have hPI_eq : (if Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0 then ρ₀ else 0) *
          Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (LowerTriIndex n) ↦
            -Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp)) (x ρ₀) kl kl' =
          ρ₀ * ∑ j ∈ P_I, Optimization.hessianMatrix (h j) (x ρ₀) kl kl' := by
        by_cases hlt : Matrix.minEigenvalue (symmOfLowerTriVec (x ρ₀).ofLp) < 0
        · have hPI_u : P_I = Finset.univ := by
            ext j; rw [Fin.eq_zero j]; simp [P_I, hlt]
          rw [hPI_u, Finset.sum_eq_single_of_mem (0 : Fin 1) (Finset.mem_univ _)]
          · simp [hlt, hh_fn]
          · intro j _ hj; exact absurd (Fin.eq_zero j) hj
        · have hPI_e : P_I = ∅ := by
            ext j; rw [Fin.eq_zero j]; simp [P_I, hlt]
          simp [hlt, hPI_e]
      have hhess_obj : Optimization.hessianMatrix (sdpRegObj C (ε ρ₀)) (x ρ₀) kl kl' =
          (ε ρ₀ • M_DD) kl kl' := by
        rw [hessianMatrix_sdpRegObj]
      simp only [pathHessianMatrix_def, sdpRegHessianBlock_def, Matrix.add_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hhess_obj, M_DD]
      linarith [hom_eq, hPI_eq]
    · ext (i | j) kl
      · simp [sdpActiveJacMatrix, hg_grad]
      · simp [sdpActiveJacMatrix, hh_fn]
  have hi₀ : (fderiv ℝ K (ρ₀, Φ₀) ∘L ContinuousLinearMap.inr ℝ ℝ W).IsInvertible := by
    have hfd_eq : fderiv ℝ K (ρ₀, Φ₀) ∘L ContinuousLinearMap.inr ℝ ℝ W =
        fderiv ℝ K₀ (ρ₀, Φ₀) ∘L ContinuousLinearMap.inr ℝ ℝ W := by
      have h1 : HasFDerivAt (fun w : W ↦ K (ρ₀, w))
          (fderiv ℝ K (ρ₀, Φ₀) ∘L ContinuousLinearMap.inr ℝ ℝ W) Φ₀ :=
        (hK_c1.differentiableAt one_ne_zero).hasFDerivAt.comp Φ₀
          (hasFDerivAt_prodMk_right ρ₀ Φ₀)
      have h2 : HasFDerivAt (fun w : W ↦ K₀ (ρ₀, w))
          (fderiv ℝ K₀ (ρ₀, Φ₀) ∘L ContinuousLinearMap.inr ℝ ℝ W) Φ₀ :=
        (hK₀_c1.differentiableAt one_ne_zero).hasFDerivAt.comp Φ₀
          (hasFDerivAt_prodMk_right ρ₀ Φ₀)
      rw [hK_slice] at h1
      exact h1.unique h2
    have hg_conv₀ : ∀ i : Fin p, ConvexOn ℝ Set.univ (g i) := fun i ↦ (hP₀.2.1 i).1
    have hg_conc₀ : ∀ i : Fin p, ConcaveOn ℝ Set.univ (g i) := fun i ↦ (hP₀.2.1 i).2
    rw [hfd_eq]
    dsimp only [K₀, Φ₀, W]
    rw [fderiv_pathSystemMap_comp_inr hf_c2 hg_conv₀ hg_conc₀ hg_diff
      (fun j ↦ by rw [Fin.eq_zero j]; exact hh_c2) lam₀ omega₀, hJ_eq]
    exact isInvertible_matrixToPathCLM_of_isUnit hunit₀
  have hK_nhds : ∀ᶠ p : ℝ × W in 𝓝 (ρ₀, Φ₀), ContDiffAt ℝ 1 K p :=
    hK_c1.eventually (by simp)
  rcases _root_.mem_nhds_iff.1 hK_nhds with ⟨Ω, hΩ_sub, hΩ_open, hρ₀_Ω⟩
  have hK_on : ContDiffOn ℝ 1 K Ω := fun p hp ↦ (hΩ_sub hp).contDiffWithinAt
  obtain ⟨U₁, hU₁_open, hρ₀_U₁, hψ_c1⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hK_on hΩ_open hρ₀_Ω one_ne_zero hi₀
  let ψ : ℝ → W := (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).implicitFunction one_ne_zero hi₀
  have hψ_root : ∀ᶠ ρ in 𝓝 ρ₀, K (ρ, ψ ρ) = K (ρ₀, Φ₀) :=
    (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).eventually_apply_implicitFunction one_ne_zero hi₀
  have hψ_self : ψ ρ₀ = Φ₀ :=
    (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).implicitFunction_apply_self one_ne_zero hi₀
  have hψ_cont_at : ContinuousAt ψ ρ₀ := hψ_c1.continuousOn.continuousAt (hU₁_open.mem_nhds hρ₀_U₁)
  have hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ := by
    refine ⟨Finset.disjoint_left.2 fun i h1 h2 ↦ by
        have := mem_negEqSet_iff.1 h1; have := mem_zeroEqSet_iff.1 h2; linarith,
      Finset.disjoint_left.2 fun i h1 h2 ↦ ?_, ?_⟩
    · rw [Finset.mem_union] at h1
      have hgt := mem_posEqSet_iff.1 h2
      rcases h1 with h1 | h1
      · have := mem_negEqSet_iff.1 h1; linarith
      · have := mem_zeroEqSet_iff.1 h1; linarith
    · ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases lt_trichotomy (g i (x ρ₀)) 0 with hi | hi | hi
      · exact Or.inl (Or.inl (mem_negEqSet_iff.2 hi))
      · exact Or.inl (Or.inr (mem_zeroEqSet_iff.2 hi))
      · exact Or.inr (mem_posEqSet_iff.2 hi)
  have hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ := by
    refine ⟨Finset.disjoint_left.2 fun j h1 h2 ↦ by
        have := mem_negIneqSet_iff.1 h1; have := mem_zeroIneqSet_iff.1 h2; linarith,
      Finset.disjoint_left.2 fun j h1 h2 ↦ ?_, ?_⟩
    · rw [Finset.mem_union] at h1
      have hgt := mem_posIneqSet_iff.1 h2
      rcases h1 with h1 | h1
      · have := mem_negIneqSet_iff.1 h1; linarith
      · have := mem_zeroIneqSet_iff.1 h1; linarith
    · ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases lt_trichotomy (h j (x ρ₀)) 0 with hj | hj | hj
      · exact Or.inl (Or.inl (mem_negIneqSet_iff.2 hj))
      · exact Or.inl (Or.inr (mem_zeroIneqSet_iff.2 hj))
      · exact Or.inr (mem_posIneqSet_iff.2 hj)
  have hK_root₀ : K (ρ₀, Φ₀) = 0 := by
    rw [hK_eq_sys]
    exact pathSystemMap_eq_zero_of_isPathStationary hstat₀ hpartEq hpartIn
      (fun i hi ↦ mem_negEqSet_iff.1 hi) (fun i hi ↦ mem_zeroEqSet_iff.1 hi)
      (fun i hi ↦ mem_posEqSet_iff.1 hi) (fun j hj ↦ mem_negIneqSet_iff.1 hj)
      (fun j hj ↦ mem_zeroIneqSet_iff.1 hj) (fun j hj ↦ mem_posIneqSet_iff.1 hj)
  have hε_ev : ∀ᶠ ρ in 𝓝 ρ₀, 0 < ε ρ :=
    (hε_c1.continuousAt).eventually (isOpen_Ioi.mem_nhds hε_pos)
  have hψ_lam_int : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i : ↥Z_E, (ψ ρ).2.1 i / ρ ∈ Set.Ioo (-1) 1 := by
    refine eventually_all.2 fun i ↦ ?_
    have hcont : ContinuousAt (fun ρ ↦ (ψ ρ).2.1 i / ρ) ρ₀ :=
      ((continuousAt_apply i _).comp (continuousAt_fst.comp (continuousAt_snd.comp hψ_cont_at))).div
        continuousAt_id hρ₀.ne'
    refine hcont.eventually (isOpen_Ioo.mem_nhds ?_)
    have hx0 : (ψ ρ₀).2.1 i = ρ₀ * s₀ i.1 := by
      simpa [Φ₀, lam₀] using congrArg (fun p : W ↦ p.2.1 i) hψ_self
    change (ψ ρ₀).2.1 i / ρ₀ ∈ Set.Ioo (-1) 1
    rw [hx0, mul_div_cancel_left₀ _ hρ₀.ne']
    exact hs₀_int i.1 i.2
  have hψ_omega_int : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j : ↥Z_I, (ψ ρ).2.2 j / ρ ∈ Set.Ioo 0 1 := by
    refine eventually_all.2 fun j ↦ ?_
    have hcont : ContinuousAt (fun ρ ↦ (ψ ρ).2.2 j / ρ) ρ₀ :=
      ((continuousAt_apply j _).comp (continuousAt_snd.comp (continuousAt_snd.comp hψ_cont_at))).div
        continuousAt_id hρ₀.ne'
    refine hcont.eventually (isOpen_Ioo.mem_nhds ?_)
    have hx0 : (ψ ρ₀).2.2 j = ρ₀ * t₀ j.1 := by
      simpa [Φ₀, omega₀] using congrArg (fun p : W ↦ p.2.2 j) hψ_self
    change (ψ ρ₀).2.2 j / ρ₀ ∈ Set.Ioo 0 1
    rw [hx0, mul_div_cancel_left₀ _ hρ₀.ne']
    exact ht₀_int j.1 j.2
  have hg_cont : ∀ i : Fin p, Continuous (g i) := fun i ↦
    continuousOn_univ.1 (by rw [← interior_univ]; exact (hP₀.2.1 i).1.continuousOn_interior)
  have hh_cont : ∀ j : Fin 1, Continuous (h j) := fun j ↦
    continuousOn_univ.1 (by rw [← interior_univ]; exact (hP₀.2.2 j).continuousOn_interior)
  have hψ_x_at : ContinuousAt (fun ρ ↦ (ψ ρ).1) ρ₀ := continuousAt_fst.comp hψ_cont_at
  have hψ_x_tend : Tendsto (fun ρ ↦ (ψ ρ).1) (𝓝 ρ₀) (𝓝 (x ρ₀)) := by
    simpa [hψ_self, Φ₀] using hψ_x_at.tendsto
  have hψ_NE : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ N_E, g i (ψ ρ).1 < 0 :=
    hev_finset_open N_E (fun i ρ ↦ g i (ψ ρ).1) (· < 0) ρ₀ isOpen_Iio
      (fun i _ ↦ (hg_cont i).continuousAt.comp hψ_x_at) fun i hi ↦ by
        rw [hψ_self]; exact mem_negEqSet_iff.1 hi
  have hψ_PE : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ P_E, 0 < g i (ψ ρ).1 :=
    hev_finset_open P_E (fun i ρ ↦ g i (ψ ρ).1) (0 < ·) ρ₀ isOpen_Ioi
      (fun i _ ↦ (hg_cont i).continuousAt.comp hψ_x_at) fun i hi ↦ by
        rw [hψ_self]; exact mem_posEqSet_iff.1 hi
  have hψ_NI : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ N_I, h j (ψ ρ).1 < 0 :=
    hev_finset_open N_I (fun j ρ ↦ h j (ψ ρ).1) (· < 0) ρ₀ isOpen_Iio
      (fun j _ ↦ (hh_cont j).continuousAt.comp hψ_x_at) fun j hj ↦ by
        rw [hψ_self]; exact mem_negIneqSet_iff.1 hj
  have hψ_PI : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ P_I, 0 < h j (ψ ρ).1 :=
    hev_finset_open P_I (fun j ρ ↦ h j (ψ ρ).1) (0 < ·) ρ₀ isOpen_Ioi
      (fun j _ ↦ (hh_cont j).continuousAt.comp hψ_x_at) fun j hj ↦ by
        rw [hψ_self]; exact mem_posIneqSet_iff.1 hj
  have hhrank_ev : ∀ᶠ ρ in 𝓝 ρ₀, (activeJacMatrixOn Z_E Z_I g h (ψ ρ).1).HasFullRowRank := by
    have hrank_act₀ : (activeJacMatrixOn Z_E Z_I g h (x ρ₀)).HasFullRowRank := by
      convert hrank using 1
      ext (i | j) kl
      · simp [sdpActiveJacMatrix, hg_grad]
      · simp [sdpActiveJacMatrix, hh_fn]
    have hli₀ := (hasFullRowRank_activeJacMatrixOn_iff_linearIndependent Z_E Z_I g h (x ρ₀)).1
      hrank_act₀
    let Φ_grad : ℝ → (↥Z_E ⊕ ↥Z_I) → EuclideanSpace ℝ (LowerTriIndex n) := fun ρ ↦
      Sum.elim (fun i ↦ gradient (g i.1) (ψ ρ).1) (fun j ↦ gradient (h j.1) (ψ ρ).1)
    have hΦ_grad_cont : ContinuousAt Φ_grad ρ₀ := continuousAt_pi.2 fun k ↦ match k with
      | Sum.inl i => by
        simp only [Φ_grad, Sum.elim_inl, hg_grad_euc]
        exact continuousAt_const
      | Sum.inr j => by
        dsimp only [Φ_grad, Sum.elim_inr]
        have hc_g : ContinuousAt (gradient (h j.1)) (x ρ₀) :=
          (contDiffAt_gradient_of_contDiffAt (by rw [Fin.eq_zero j.1]; exact hh_c2)).continuousAt
        have hc_ψ : ContinuousAt (gradient (h j.1)) (ψ ρ₀).1 := by
          simpa [hψ_self, Φ₀] using hc_g
        exact ContinuousAt.comp (g := gradient (h j.1)) (f := fun ρ ↦ (ψ ρ).1) hc_ψ hψ_x_at
    have hΦ_grad₀ : LinearIndependent ℝ (Φ_grad ρ₀) := by
      simpa [Φ_grad, hψ_self, Φ₀] using hli₀
    filter_upwards [hΦ_grad_cont.eventually
      (isOpen_setOfPred_linearIndependent.mem_nhds hΦ_grad₀)] with ρ hli
    exact (hasFullRowRank_activeJacMatrixOn_iff_linearIndependent Z_E Z_I g h (ψ ρ).1).2 hli
  let s : ℝ → Fin p → ℝ := fun r i ↦
    if i ∈ N_E then -1 else if hi : i ∈ Z_E then (ψ r).2.1 ⟨i, hi⟩ / r else 1
  let t : ℝ → Fin 1 → ℝ := fun r j ↦
    if j ∈ N_I then 0 else if hj : j ∈ Z_I then (ψ r).2.2 ⟨j, hj⟩ / r else 1
  have hgood_ev : ∀ᶠ ρ in 𝓝 ρ₀, ρ ∈ U₁ ∧ 0 < ρ ∧ 0 < ε ρ ∧ x ρ = (ψ ρ).1 ∧
      IsPathStationary (sdpRegObj C (ε ρ)) g h ρ (x ρ) (s ρ) (t ρ) ∧
      (∀ s' t', IsPathStationary (sdpRegObj C (ε ρ)) g h ρ (x ρ) s' t' →
        s' = s ρ ∧ t' = t ρ) ∧
      negEqSet g (x ρ) = N_E ∧ zeroEqSet g (x ρ) = Z_E ∧ posEqSet g (x ρ) = P_E ∧
      negIneqSet h (x ρ) = N_I ∧ zeroIneqSet h (x ρ) = Z_I ∧ posIneqSet h (x ρ) = P_I := by
    filter_upwards [hU₁_open.mem_nhds hρ₀_U₁, Ioi_mem_nhds hρ₀, hε_ev, hψ_root,
      hψ_lam_int, hψ_omega_int, hψ_NE, hψ_PE, hψ_NI, hψ_PI, hhrank_ev,
      hψ_x_tend.eventually (hh_c2.eventually (by norm_num))] with
      ρ hU₁ hρ_pos hε_r hroot hlam_i hom_i hNE hPE hNI hPI hrk hh_c2_r
    rw [hK_eq_sys, hK_root₀] at hroot
    have hZE_val : ∀ i : ↥Z_E, g i.1 (ψ ρ).1 = 0 := fun i ↦
      congrFun (congrArg Prod.fst (congrArg Prod.snd hroot)) i
    have hZI_val : ∀ j : ↥Z_I, h j.1 (ψ ρ).1 = 0 := fun j ↦
      congrFun (congrArg Prod.snd (congrArg Prod.snd hroot)) j
    have hstat_ψ : IsPathStationary (sdpRegObj C (ε ρ)) g h ρ (ψ ρ).1 (s ρ) (t ρ) :=
      isPathStationary_of_pathSystemMap_eq_zero hρ_pos hpartEq hpartIn hNE hPE hNI hPI
        (fun i ↦ ⟨by linarith [(lt_div_iff₀ hρ_pos).1 (hlam_i i).1],
          by linarith [(div_lt_iff₀ hρ_pos).1 (hlam_i i).2]⟩)
        (fun j ↦ ⟨by linarith [(lt_div_iff₀ hρ_pos).1 (hom_i j).1],
          by linarith [(div_lt_iff₀ hρ_pos).1 (hom_i j).2]⟩)
        hroot
    have hP_r := sdpRegConvProgram_isConvexProgram C A b hε_r.le
    have hg_diff_r : ∀ i : Fin p, DifferentiableAt ℝ (g i) (ψ ρ).1 := fun i ↦
      ((affine_regularity_of_differentiableAt (hP₀.2.1 i).1 (hP₀.2.1 i).2
        (hg_diff i)).1.differentiable (by simp)) (ψ ρ).1
    have hmin_ψ : IsMinOn ((sdpRegConvProgram C A b (ε ρ)).exactPenalty ρ) Set.univ (ψ ρ).1 :=
      (isMinOn_penalized_iff_exists_isPathStationary hρ_pos.le hP_r.1
        (fun i ↦ (hP_r.2.1 i).1) (fun i ↦ (hP_r.2.1 i).2) hP_r.2.2
        ((contDiff_sdpRegObj C (ε ρ)).differentiable (by simp) (ψ ρ).1)
        hg_diff_r
        (fun j ↦ (by rw [Fin.eq_zero j]; exact hh_c2_r.differentiableAt (by norm_num)))).2
        ⟨s ρ, t ρ, hstat_ψ⟩
    have hstrict_r := (sdpRegConvProgram C A b (ε ρ)).strictConvexOn_exactPenalty_of_strictConvexOn
      (strictConvexOn_sdpRegObj C hε_r) hP_r.2.1 hP_r.2.2 hρ_pos.le
    have hx_eq : x ρ = (ψ ρ).1 :=
      hstrict_r.eq_of_isMinOn (hx_min ρ hρ_pos) hmin_ψ (mem_univ _) (mem_univ _)
    have hNE_eq : negEqSet g (x ρ) = N_E := by
      ext i; rw [hx_eq]; simp only [mem_negEqSet_iff]
      refine ⟨fun hlt ↦ ?_, fun hi ↦ hNE i hi⟩
      have hmem : i ∈ (N_E ∪ Z_E) ∪ P_E := by rw [hpartEq.2.2]; exact Finset.mem_univ i
      rcases Finset.mem_union.1 hmem with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · exact h1
        · linarith [hZE_val ⟨i, h2⟩]
      · linarith [hPE i h3]
    have hZE_eq : zeroEqSet g (x ρ) = Z_E := by
      ext i; rw [hx_eq]; simp only [mem_zeroEqSet_iff]
      refine ⟨fun heq ↦ ?_, fun hi ↦ hZE_val ⟨i, hi⟩⟩
      have hmem : i ∈ (N_E ∪ Z_E) ∪ P_E := by rw [hpartEq.2.2]; exact Finset.mem_univ i
      rcases Finset.mem_union.1 hmem with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · linarith [hNE i h1]
        · exact h2
      · linarith [hPE i h3]
    have hPE_eq : posEqSet g (x ρ) = P_E := by
      ext i; rw [hx_eq]; simp only [mem_posEqSet_iff]
      refine ⟨fun hgt ↦ ?_, fun hi ↦ hPE i hi⟩
      have hmem : i ∈ (N_E ∪ Z_E) ∪ P_E := by rw [hpartEq.2.2]; exact Finset.mem_univ i
      rcases Finset.mem_union.1 hmem with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · linarith [hNE i h1]
        · linarith [hZE_val ⟨i, h2⟩]
      · exact h3
    have hNI_eq : negIneqSet h (x ρ) = N_I := by
      ext j; rw [hx_eq]; simp only [mem_negIneqSet_iff]
      refine ⟨fun hlt ↦ ?_, fun hj ↦ hNI j hj⟩
      have hmem : j ∈ (N_I ∪ Z_I) ∪ P_I := by rw [hpartIn.2.2]; exact Finset.mem_univ j
      rcases Finset.mem_union.1 hmem with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · exact h1
        · linarith [hZI_val ⟨j, h2⟩]
      · linarith [hPI j h3]
    have hZI_eq : zeroIneqSet h (x ρ) = Z_I := by
      ext j; rw [hx_eq]; simp only [mem_zeroIneqSet_iff]
      refine ⟨fun heq ↦ ?_, fun hj ↦ hZI_val ⟨j, hj⟩⟩
      have hmem : j ∈ (N_I ∪ Z_I) ∪ P_I := by rw [hpartIn.2.2]; exact Finset.mem_univ j
      rcases Finset.mem_union.1 hmem with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · linarith [hNI j h1]
        · exact h2
      · linarith [hPI j h3]
    have hPI_eq : posIneqSet h (x ρ) = P_I := by
      ext j; rw [hx_eq]; simp only [mem_posIneqSet_iff]
      refine ⟨fun hgt ↦ ?_, fun hj ↦ hPI j hj⟩
      have hmem : j ∈ (N_I ∪ Z_I) ∪ P_I := by rw [hpartIn.2.2]; exact Finset.mem_univ j
      rcases Finset.mem_union.1 hmem with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · linarith [hNI j h1]
        · linarith [hZI_val ⟨j, h2⟩]
      · exact h3
    have hstat_x : IsPathStationary (sdpRegObj C (ε ρ)) g h ρ (x ρ) (s ρ) (t ρ) :=
      hx_eq ▸ hstat_ψ
    have hrk_act : (activeJacMatrix g h (x ρ)).HasFullRowRank := by
      rw [activeJacMatrix_def, hZE_eq, hZI_eq, hx_eq]
      exact hrk
    have huniq : ∀ s' t', IsPathStationary (sdpRegObj C (ε ρ)) g h ρ (x ρ) s' t' →
        s' = s ρ ∧ t' = t ρ := fun s' t' hst' ↦
      unique_coeffs_of_hasFullRowRank hρ_pos hst' hstat_x hrk_act
    exact ⟨hU₁, hρ_pos, hε_r, hx_eq, hstat_x, huniq,
      hNE_eq, hZE_eq, hPE_eq, hNI_eq, hZI_eq, hPI_eq⟩
  rcases _root_.mem_nhds_iff.1 hgood_ev with ⟨U, hU_sub, hU_open, hρ₀_U⟩
  have hΦ_eq_ψ : ∀ ρ ∈ U,
      (x ρ, fun i : ↥Z_E ↦ ρ * s ρ i.1, fun j : ↥Z_I ↦ ρ * t ρ j.1) = ψ ρ := fun ρ hρ ↦ by
    obtain ⟨_, hρ_pos, _, hx_eq, _, _, _, _, _, _, _, _⟩ := hU_sub hρ
    refine Prod.ext hx_eq (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
    · have hnotN : i.1 ∉ N_E := Finset.disjoint_right.1 hpartEq.1 i.2
      simp [s, hnotN, i.2, mul_div_cancel₀ _ hρ_pos.ne']
    · have hnotN : j.1 ∉ N_I := Finset.disjoint_right.1 hpartIn.1 j.2
      simp [t, hnotN, j.2, mul_div_cancel₀ _ hρ_pos.ne']
  have hΦ_c1 : ContDiffOn ℝ 1
      (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1)) U :=
    (hψ_c1.mono fun ρ hρ ↦ (hU_sub hρ).1).congr hΦ_eq_ψ
  have hΦ_deriv : HasDerivAt
      (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1))
      (deriv (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1)) ρ₀) ρ₀ :=
    ((hΦ_c1.differentiableOn one_ne_zero ρ₀ hρ₀_U).differentiableAt
      (hU_open.mem_nhds hρ₀_U)).hasDerivAt
  let dΦ := deriv (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1)) ρ₀
  have hst₀_eq : s₀ = s ρ₀ ∧ t₀ = t ρ₀ :=
    (hU_sub hρ₀_U).2.2.2.2.2.1 s₀ t₀ hstat₀
  refine ⟨U, hU_open, hρ₀_U, fun ρ hρ ↦ (hU_sub hρ).2.1, s, t,
    fun ρ hρ ↦ (hU_sub hρ).2.2.2.2, hΦ_c1, dΦ.1, dΦ.2.1, dΦ.2.2, hΦ_deriv, ?_⟩
  let p1 := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (LowerTriIndex n))
    ((↥Z_E → ℝ) × (↥Z_I → ℝ))
  let p23 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (LowerTriIndex n))
    ((↥Z_E → ℝ) × (↥Z_I → ℝ))
  let p2 := ContinuousLinearMap.fst ℝ (↥Z_E → ℝ) (↥Z_I → ℝ)
  let p3 := ContinuousLinearMap.snd ℝ (↥Z_E → ℝ) (↥Z_I → ℝ)
  have hx_d : HasDerivAt x dΦ.1 ρ₀ := p1.hasFDerivAt.comp_hasDerivAt ρ₀ hΦ_deriv
  have hΦ_23 := p23.hasFDerivAt.comp_hasDerivAt ρ₀ hΦ_deriv
  have hlam_d : HasDerivAt (fun r i ↦ r * s r i.1) dΦ.2.1 ρ₀ :=
    p2.hasFDerivAt.comp_hasDerivAt ρ₀ hΦ_23
  have hom_d : HasDerivAt (fun r j ↦ r * t r j.1) dΦ.2.2 ρ₀ :=
    p3.hasFDerivAt.comp_hasDerivAt ρ₀ hΦ_23
  have hode_alg := sdpRegPathODE_repaired_of_hasDerivAt C A b hρ₀ hε_pos hε_deriv
    hx_d hlam_d hom_d
    (Filter.Eventually.mono (hU_open.mem_nhds hρ₀_U) fun ρ hρ i hi ↦
      mem_zeroEqSet_iff.1 ((hU_sub hρ).2.2.2.2.2.2.2.1 ▸ hi))
    (Filter.Eventually.mono (hU_open.mem_nhds hρ₀_U) fun ρ hρ j hj ↦
      mem_zeroIneqSet_iff.1 ((hU_sub hρ).2.2.2.2.2.2.2.2.2.2.1 ▸ hj))
    (Filter.Eventually.mono (hU_open.mem_nhds hρ₀_U) fun ρ hρ ↦ (hU_sub hρ).2.2.2.2.1)
    hsimple hrank
  have hom₀_eq : (if 0 ∈ Z_I then ρ₀ * t ρ₀ 0 else 0) = om₀ := by
    dsimp only [om₀]; split_ifs with h0
    · rw [← hst₀_eq.2]
    · rfl
  dsimp only at hode_alg
  rwa [hom₀_eq] at hode_alg

/-- **Non-vanishing violated-regime eigenvalue Hessian witness**: at the concrete non-degenerate
`2 × 2` diagonal matrix `X₀ = diag(-1, 1)` (which has simple minimum eigenvalue `ν₁ = -1 < 0`),
the `(2, 1)`-entry of `d²(-ν₁)(x₀)` equals `1 ≠ 0`, so the violated-regime Hessian contribution
`-ρ d²ν₁(x) 1_{ν₁(X) < 0}` in `sdpRegHessianBlock` is strictly nonzero when `ρ ≠ 0`. -/
theorem exists_nondegenerate_sdp_line628_hessian_nonzero :
    ∃ (x₀ : EuclideanSpace ℝ (LowerTriIndex 2)) (i₀ : Fin 2) (kl : LowerTriIndex 2),
      Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) < 0 ∧
      (∀ j ≠ i₀,
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ <
          (Matrix.isHermitian_iff_isSymm.mpr
            (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues j) ∧
      Optimization.hessianMatrix (fun x : EuclideanSpace ℝ (LowerTriIndex 2) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ kl kl = 1 := by
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 0; 0, 1]
  let x₀ : EuclideanSpace ℝ (LowerTriIndex 2) := WithLp.toLp 2 (lowerTriVec X₀)
  have hX₀_symm : X₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hX₀ : symmOfLowerTriVec x₀.ofLp = X₀ := symmOfLowerTriVec_lowerTriVec hX₀_symm
  let hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)
  have heig : ∀ k : Fin 2, hH.eigenvalues k = -1 ∨ hH.eigenvalues k = 1 := fun k ↦ by
    have hspec : X₀ *ᵥ (hH.eigenvectorBasis k).ofLp =
        hH.eigenvalues k • (hH.eigenvectorBasis k).ofLp := by
      have hm := hH.mulVec_eigenvectorBasis k; rw [← hX₀]; exact hm
    have h0 := congrFun hspec 0; have h1 := congrFun hspec 1
    simp only [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hne : (hH.eigenvectorBasis k).ofLp 0 ≠ 0 ∨ (hH.eigenvectorBasis k).ofLp 1 ≠ 0 := by
      by_contra h; push Not at h
      have hn : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
      have hsq := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis k)
      rw [hn, one_pow, Fin.sum_univ_two, h.1, h.2] at hsq; norm_num at hsq
    rcases hne with hne0 | hne1
    · left; exact mul_left_cancel₀ hne0 (by linarith)
    · right; exact mul_left_cancel₀ hne1 (by linarith)
  have htr : hH.eigenvalues 0 + hH.eigenvalues 1 = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    have htr0 : (symmOfLowerTriVec x₀.ofLp).trace = 0 := by
      rw [hX₀]; simp [X₀, Matrix.trace, Fin.sum_univ_two]
    rw [htr0, Fin.sum_univ_two] at ht
    simpa using ht.symm
  have hex : ∃ i₀ j₀ : Fin 2, j₀ ≠ i₀ ∧ hH.eigenvalues i₀ = -1 ∧ hH.eigenvalues j₀ = 1 := by
    rcases heig 0 with h0 | h0
    · exact ⟨0, 1, by decide, h0, by linarith⟩
    · exact ⟨1, 0, by decide, by linarith, h0⟩
  rcases hex with ⟨i₀, j₀, hj₀_ne, hi₀_val, hj₀_val⟩
  have hother_val : ∀ j ≠ i₀, hH.eigenvalues j = 1 := fun j hj ↦ by
    have hij : j = j₀ := by fin_cases i₀ <;> fin_cases j₀ <;> fin_cases j <;> simp_all
    rw [hij, hj₀_val]
  have hsimple : ∀ j ≠ i₀, hH.eigenvalues i₀ < hH.eigenvalues j := fun j hj ↦ by
    rw [hi₀_val, hother_val j hj]; norm_num
  have hmin_neg : Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) < 0 := by
    rw [Matrix.minEigenvalue_eq_inf'_eigenvalues hH]
    exact (Finset.inf'_le hH.eigenvalues (Finset.mem_univ i₀)).trans_lt (by rw [hi₀_val]; norm_num)
  let kl : LowerTriIndex 2 := ⟨(1, 0), by decide⟩
  refine ⟨x₀, i₀, kl, hmin_neg, hsimple, ?_⟩
  rw [hessianMatrix_neg_minEigenvalue_of_simple hsimple kl kl]
  let u₀ := (hH.eigenvectorBasis i₀).ofLp
  let u₁ := (hH.eigenvectorBasis j₀).ofLp
  have hu0_spec : X₀ *ᵥ u₀ = (-1 : ℝ) • u₀ := by
    have hm := hH.mulVec_eigenvectorBasis i₀
    rw [← hX₀, ← hi₀_val]; exact hm
  have hu1_spec : X₀ *ᵥ u₁ = (1 : ℝ) • u₁ := by
    have hm := hH.mulVec_eigenvectorBasis j₀
    rw [← hX₀, ← hj₀_val]; exact hm
  have hu0_1 : u₀ 1 = 0 := by
    have := congrFun hu0_spec 1
    simp only [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hu1_0 : u₁ 0 = 0 := by
    have := congrFun hu1_spec 0
    simp only [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hu0_sq : u₀ 0 ^ 2 = 1 := by
    have hn : ‖hH.eigenvectorBasis i₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have hsq := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i₀)
    rw [hn, one_pow, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    change 1 = u₀ 0 ^ 2 + u₀ 1 ^ 2 at hsq; rw [hu0_1] at hsq; linarith
  have hu1_sq : u₁ 1 ^ 2 = 1 := by
    have hn : ‖hH.eigenvectorBasis j₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j₀
    have hsq := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis j₀)
    rw [hn, one_pow, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    change 1 = u₁ 0 ^ 2 + u₁ 1 ^ 2 at hsq; rw [hu1_0] at hsq; linarith
  have hmp : spectralMoorePenrose hH.eigenvectorBasis
      (fun m ↦ hH.eigenvalues i₀ - hH.eigenvalues m) =
      (-1 / 2 : ℝ) • Matrix.vecMulVec u₁ u₁ := by
    rw [spectralMoorePenrose_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [sub_self, ↓reduceIte, zero_smul, zero_add]
    have her : Finset.univ.erase i₀ = {j₀} := by
      fin_cases i₀ <;> fin_cases j₀ <;> first | exact absurd rfl hj₀_ne | decide
    rw [her, Finset.sum_singleton, hi₀_val, hj₀_val]
    have hnz : (-1 : ℝ) - 1 ≠ 0 := by norm_num
    simp [hnz, u₁]; norm_num
  rw [hmp, Matrix.smul_mulVec]
  have hbasis : lowerTriBasisMatrix kl *ᵥ u₀ = ![u₀ 1, u₀ 0] := by
    rw [lowerTriBasisMatrix_eq_single_add]
    simp only [kl, ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, ↓reduceIte,
      Matrix.add_mulVec, single_one_mulVec]
    ext a; fin_cases a <;> simp
  have hvec_mul : Matrix.vecMulVec u₁ u₁ *ᵥ (lowerTriBasisMatrix kl *ᵥ u₀) =
      (u₀ 0 * u₁ 1) • u₁ := by
    rw [hbasis]; ext a
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu1_0]; ring
  rw [hvec_mul, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hbasis1 : lowerTriBasisMatrix kl *ᵥ u₁ = ![u₁ 1, u₁ 0] := by
    rw [lowerTriBasisMatrix_eq_single_add]
    simp only [kl, ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, ↓reduceIte,
      Matrix.add_mulVec, single_one_mulVec]
    ext a; fin_cases a <;> simp
  rw [hbasis1, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdot : u₀ ⬝ᵥ ![u₁ 1, u₁ 0] = u₀ 0 * u₁ 1 := by
    simp [dotProduct, Fin.sum_univ_two, hu0_1]
  rw [hdot]
  ring_nf
  rw [hu0_sq, hu1_sq]
  norm_num

end RegularizedSDPPathODE

/-! ### 3. Exact `2 × 2` SDP Toy Example (Lines 642–659) -/

section SDPToyExample

/-- Cost matrix `C = [[0, 1/2], [1/2, 0]]` of the `2 × 2` SDP toy example. -/
def sdpToyC : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]

/-- Constraint matrices `A₀ = [[1, 0], [0, 0]]`, `A₁ = [[0, 0], [0, 1]]`. -/
def sdpToyA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 0, 0]
  | 1 => !![0, 0; 0, 1]

/-- Right-hand side vector `b = [1, 2]`. -/
def sdpToyb : Fin 2 → ℝ := ![1, 2]

/-- Exponential regularization schedule `ε(ρ) = exp(-ρ)`. -/
def sdpToyEps (ρ : ℝ) : ℝ := Real.exp (-ρ)

/-- Initial point `x(0) = lowerTriVec (-C)` corresponding to `X(0) = -C`. -/
def sdpToyX₀ : EuclideanSpace ℝ (LowerTriIndex 2) := WithLp.toLp 2 (lowerTriVec (-sdpToyC))

/-- Constrained optimal symmetric matrix `X* = [[1, -√2], [-√2, 2]]`. -/
def sdpToyXStarMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, -Real.sqrt 2; -Real.sqrt 2, 2]

/-- Lower-triangular coordinate point `x*` corresponding to `X*`. -/
def sdpToyXStar : EuclideanSpace ℝ (LowerTriIndex 2) :=
  WithLp.toLp 2 (lowerTriVec sdpToyXStarMat)

@[simp] theorem isSymm_sdpToyC : sdpToyC.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem isSymm_sdpToyXStarMat : sdpToyXStarMat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Initial optimality at `ρ = 0`: `X(0) = -C` uniquely minimizes `sdpRegObj C (exp 0)`. -/
theorem sdpToyX₀_isMinOn :
    IsMinOn (sdpRegObj sdpToyC (sdpToyEps 0)) Set.univ sdpToyX₀ ∧
      symmOfLowerTriVec sdpToyX₀.ofLp = -sdpToyC := by
  have hX : symmOfLowerTriVec sdpToyX₀.ofLp = -sdpToyC := by
    change symmOfLowerTriVec (lowerTriVec (-sdpToyC)) = -sdpToyC
    exact symmOfLowerTriVec_lowerTriVec isSymm_sdpToyC.neg
  refine ⟨?_, hX⟩
  rw [isMinOn_sdpRegObj_iff_eq_neg_inv_smul isSymm_sdpToyC (by simp [sdpToyEps])]
  simp [sdpToyEps, hX]

/-- Slater's condition holds for `sdpConvProgram sdpToyC sdpToyA sdpToyb` via `X = diag(1, 2)`. -/
theorem sdpToy_slater :
    TauCeti.HasSlaterCondition
      {x : EuclideanSpace ℝ (LowerTriIndex 2) |
        ∀ i, (sdpConvProgram sdpToyC sdpToyA sdpToyb).eqCon i x = 0}
      (sdpConvProgram sdpToyC sdpToyA sdpToyb).ineqCon := by
  let Xsl : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  have hXsl_symm : Xsl.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let xsl : EuclideanSpace ℝ (LowerTriIndex 2) := WithLp.toLp 2 (lowerTriVec Xsl)
  have hx_eq : symmOfLowerTriVec xsl.ofLp = Xsl := symmOfLowerTriVec_lowerTriVec hXsl_symm
  rw [TauCeti.hasSlaterCondition_iff]
  refine ⟨xsl, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;>
      simp [sdpConvProgram_eqCon, hx_eq, Xsl, sdpToyA, sdpToyb, Matrix.trace, Fin.sum_univ_two]
  · simp only [sdpConvProgram_ineqCon, hx_eq, neg_lt_zero]
    have hXsl_diag : Xsl = Matrix.diagonal ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Xsl]
    rw [hXsl_diag, Matrix.minEigenvalue_pos_iff_posDef (Matrix.isSymm_diagonal _)]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Positive semidefiniteness of `X* = [[1, -√2], [-√2, 2]]`. -/
theorem sdpToyXStar_posSemidef : sdpToyXStarMat.PosSemidef := by
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).2 ⟨isSymm_sdpToyXStarMat, fun v ↦ ?_⟩
  rw [star_trivial]
  have hval : v ⬝ᵥ (sdpToyXStarMat *ᵥ v) = (v 0 - Real.sqrt 2 * v 1) ^ 2 := by
    simp only [sdpToyXStarMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    ring_nf; rw [hsq2]; ring
  rw [hval]
  exact sq_nonneg _

/-- Primal feasibility of `x*` in `sdpConvProgram sdpToyC sdpToyA sdpToyb`. -/
theorem sdpToyXStar_isFeasible :
    (sdpConvProgram sdpToyC sdpToyA sdpToyb).IsFeasible sdpToyXStar := by
  have hX : symmOfLowerTriVec sdpToyXStar.ofLp = sdpToyXStarMat :=
    symmOfLowerTriVec_lowerTriVec isSymm_sdpToyXStarMat
  refine ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
  · fin_cases i <;>
      simp [sdpConvProgram_eqCon, hX, sdpToyXStarMat, sdpToyA, sdpToyb, Matrix.trace,
        Fin.sum_univ_two]
  · simp only [sdpConvProgram_ineqCon, hX]
    exact (neg_minEigenvalue_nonpos_iff_posSemidef isSymm_sdpToyXStarMat).mpr sdpToyXStar_posSemidef

/-- Exact optimal objective value `tr(C X*) = -√2`. -/
theorem sdpToyXStar_value :
    (sdpConvProgram sdpToyC sdpToyA sdpToyb).obj sdpToyXStar = -Real.sqrt 2 := by
  have hX : symmOfLowerTriVec sdpToyXStar.ofLp = sdpToyXStarMat :=
    symmOfLowerTriVec_lowerTriVec isSymm_sdpToyXStarMat
  simp only [sdpConvProgram_obj, hX, sdpToyC, sdpToyXStarMat, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **Matrix-level optimality and uniqueness** for the `2 × 2` toy SDP: for every `X ∈ S₊²`
satisfying `tr(A₁ X) = 1` and `tr(A₂ X) = 2`, `-√2 ≤ tr(C X)`, with equality iff `X = X*`. -/
theorem sdpToyXStar_optimal {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hpsd : X.PosSemidef) (h0 : (sdpToyA 0 * X).trace = 1) (h1 : (sdpToyA 1 * X).trace = 2) :
    -Real.sqrt 2 ≤ (sdpToyC * X).trace ∧
      ((sdpToyC * X).trace = -Real.sqrt 2 ↔ X = sdpToyXStarMat) := by
  have h00 : X 0 0 = 1 := by
    simpa [sdpToyA, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] using h0
  have h11 : X 1 1 = 2 := by
    simpa [sdpToyA, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] using h1
  have hsym : X 1 0 = X 0 1 := (hpsd.isHermitian.isSymm.apply 1 0).symm
  have htr : (sdpToyC * X).trace = X 0 1 := by
    simp only [sdpToyC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
    ring
  have hdet : X 0 1 ^ 2 ≤ 2 := by
    let v : Fin 2 → ℝ := ![2, -X 0 1]
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    rw [star_trivial] at hv
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h00, h11, hsym] at hv
    linarith
  have hle : -Real.sqrt 2 ≤ X 0 1 := by
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have habs : |X 0 1| ≤ Real.sqrt 2 :=
      le_of_sq_le_sq (by rw [sq_abs, hsqrt_sq]; exact hdet) (Real.sqrt_nonneg 2)
    exact (abs_le.mp habs).1
  refine ⟨htr ▸ hle, ?_⟩
  rw [htr]
  constructor
  · intro heq
    ext i j; fin_cases i <;> fin_cases j <;> simp [sdpToyXStarMat, h00, h11, hsym, heq]
  · rintro rfl; simp [sdpToyXStarMat]

/-- Lower-triangular coordinate optimality and uniqueness for `sdpToyXStar` in `sdpConvProgram`. -/
theorem sdpToyXStar_isMinOn_unique :
    IsMinOn (sdpConvProgram sdpToyC sdpToyA sdpToyb).obj
      (sdpConvProgram sdpToyC sdpToyA sdpToyb).feasibleSet sdpToyXStar ∧
      ∀ y ∈ (sdpConvProgram sdpToyC sdpToyA sdpToyb).feasibleSet,
        IsMinOn (sdpConvProgram sdpToyC sdpToyA sdpToyb).obj
          (sdpConvProgram sdpToyC sdpToyA sdpToyb).feasibleSet y → y = sdpToyXStar := by
  have hmin : IsMinOn (sdpConvProgram sdpToyC sdpToyA sdpToyb).obj
      (sdpConvProgram sdpToyC sdpToyA sdpToyb).feasibleSet sdpToyXStar := by
    intro y hy
    rcases hy with ⟨hy_eq, hy_in⟩
    let Y := symmOfLowerTriVec y.ofLp
    have hY_symm : Y.IsSymm := isSymm_symmOfLowerTriVec y.ofLp
    have hY_psd : Y.PosSemidef :=
      (neg_minEigenvalue_nonpos_iff_posSemidef hY_symm).mp (hy_in 0)
    have hY0 : (sdpToyA 0 * Y).trace = 1 := by
      have := hy_eq 0; simp [sdpConvProgram_eqCon, sdpToyb] at this; linarith
    have hY1 : (sdpToyA 1 * Y).trace = 2 := by
      have := hy_eq 1; simp [sdpConvProgram_eqCon, sdpToyb] at this; linarith
    rw [sdpToyXStar_value]
    exact (sdpToyXStar_optimal hY_psd hY0 hY1).1
  refine ⟨hmin, fun y hy hy_min ↦ ?_⟩
  have heq_val : (sdpConvProgram sdpToyC sdpToyA sdpToyb).obj y = -Real.sqrt 2 :=
    le_antisymm ((hy_min sdpToyXStar_isFeasible).trans sdpToyXStar_value.le)
      (sdpToyXStar_value ▸ hmin hy)
  rcases hy with ⟨hy_eq, hy_in⟩
  let Y := symmOfLowerTriVec y.ofLp
  have hY_symm : Y.IsSymm := isSymm_symmOfLowerTriVec y.ofLp
  have hY_psd : Y.PosSemidef :=
    (neg_minEigenvalue_nonpos_iff_posSemidef hY_symm).mp (hy_in 0)
  have hY0 : (sdpToyA 0 * Y).trace = 1 := by
    have := hy_eq 0; simp [sdpConvProgram_eqCon, sdpToyb] at this; linarith
  have hY1 : (sdpToyA 1 * Y).trace = 2 := by
    have := hy_eq 1; simp [sdpConvProgram_eqCon, sdpToyb] at this; linarith
  have hY_mat : Y = sdpToyXStarMat := (sdpToyXStar_optimal hY_psd hY0 hY1).2.mp heq_val
  ext ij
  have hlt := congrArg lowerTriVec hY_mat
  rw [lowerTriVec_symmOfLowerTriVec] at hlt
  exact congrFun hlt ij

end SDPToyExample

end Papers.arxiv_1201_3593

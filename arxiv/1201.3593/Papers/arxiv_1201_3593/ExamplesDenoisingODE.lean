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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_1201_3593.ExactPenalty
public import Papers.arxiv_1201_3593.ExamplesDenoising
public import Papers.arxiv_1201_3593.PathODE

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Path Following Examples Part 2C: Total-Variation Denoising Path ODE and Lasso Directions

Formalization under standard Lean axioms of the active-set Lasso path ODE and subspace-constrained
total-variation path ODE in Section 4, Example 4.7 (lines 707–729) of Hua Zhou and Kenneth Lange,
*Path Following in the Exact Penalty Method of Convex Programming* (`arXiv:1201.3593`).

## Main declarations

- `LassoFreeIdx`, `lassoFreeIdxEquivSubtype`, `lassoFreeCols`, `lassoReducedHessian`,
  `card_lassoFreeIdx_le_of_isUnit`: free active-set index structure `Z̄` (including the unpenalized
  last coordinate), reduced Hessian `B_{Z̄}ᵀ H B_{Z̄}`, and rank bound `|Z̄| ≤ m * n`.
- `lassoConvProgram`, `lassoDirectionsRHS`, `hasDerivAt_lassoDirections_of_stationarity`:
  exact-penalty `ConvProgram` formulation of the `x`-space Lasso objective and local `C¹`
  smoothness, active-set persistence, and exact active-set ODE
  `(dx_{Z̄}/dρ, dλ_Z/dρ) = lassoDirectionsRHS (d²f(Bx)) Z (x ρ₀)` via `solutionPath_hasDerivAt_ode`.
- `denoiseConvProgram`, `denoiseConvProgram_hasDerivAt_ode`: `ConvProgram` formulation of
  anisotropic TV denoising and local `C¹` path smoothness, active-set persistence, and path ODE
  via `solutionPath_hasDerivAt_ode`.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4, Example 4.7
(lines 707–729, Eq. (24)).

## Formalization notes

- In Example 4.7 (`arXiv:1201.3593`, lines 711–713), the unpenalized last coordinate of `x` belongs
  to `Z̄` (`LassoFreeIdx`), enters the ODE right-hand side with multiplier `0`, and invertibility
  of `B_{Z̄}ᵀ d²f(Bx) B_{Z̄}` requires `|Z̄| ≤ mn` (`card_lassoFreeIdx_le_of_isUnit`).
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators Gradient InnerProductSpace Matrix

namespace Papers.arxiv_1201_3593

/-! ### Active-Set Lasso Directions and TV Denoising Path ODE -/

section LassoDirectionsAndDenoiseODE

/-- Free-coordinate index structure `Z̄` (always containing the unpenalized last coordinate
`inr ()`) relative to active zero edge set `Z ⊆ TVEdge m n`. -/
@[ext]
structure LassoFreeIdx {m n : ℕ} (Z : Finset (TVEdge m n)) where
  /-- Underlying coordinate in `TVEdge m n ⊕ Unit`. -/
  val : TVEdge m n ⊕ Unit
  /-- Membership condition: edge coordinates lie outside `Z`; the unpenalized coordinate is always
  free. -/
  prop : match val with | Sum.inl e => e ∉ Z | Sum.inr () => True

/-- Decidable equality on `LassoFreeIdx Z` via `val`. -/
instance instDecidableEqLassoFreeIdx {m n : ℕ} (Z : Finset (TVEdge m n)) :
    DecidableEq (LassoFreeIdx Z)
  | ⟨v₁, _⟩, ⟨v₂, _⟩ =>
      if hv : v₁ = v₂ then
        isTrue (by subst hv; rfl)
      else
        isFalse (fun h ↦ hv (congrArg LassoFreeIdx.val h))

/-- Equivalence between `LassoFreeIdx Z` and the subtype `{j // ...}` for `Fintype`. -/
def lassoFreeIdxEquivSubtype {m n : ℕ} (Z : Finset (TVEdge m n)) :
    LassoFreeIdx Z ≃
      {j : TVEdge m n ⊕ Unit // match j with | Sum.inl e => e ∉ Z | Sum.inr () => True} where
  toFun j := ⟨j.val, j.prop⟩
  invFun j := ⟨j.1, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `LassoFreeIdx Z` induced from `lassoFreeIdxEquivSubtype Z`. -/
instance instFintypeLassoFreeIdx {m n : ℕ} (Z : Finset (TVEdge m n)) :
    Fintype (LassoFreeIdx Z) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype (TVEdge m n ⊕ Unit)
      (fun j ↦ match j with | Sum.inl e => e ∉ Z | Sum.inr () => True)
      (fun j ↦ match j with
        | Sum.inl e => inferInstanceAs (Decidable (e ∉ Z))
        | Sum.inr () => isTrue trivial)
      inferInstance)
    (lassoFreeIdxEquivSubtype Z).symm

/-- Submatrix `B_{Z̄}` selecting the free columns of `B = tvPseudoinv m n`. -/
def lassoFreeCols {m n : ℕ} (Z : Finset (TVEdge m n)) :
    Matrix (Fin m × Fin n) (LassoFreeIdx Z) ℝ :=
  (tvPseudoinv m n).submatrix id LassoFreeIdx.val

/-- Reduced Hessian matrix `B_{Z̄}ᵀ H B_{Z̄}` on the free active-set coordinates `Z̄`. -/
def lassoReducedHessian {m n : ℕ} (H : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (Z : Finset (TVEdge m n)) : Matrix (LassoFreeIdx Z) (LassoFreeIdx Z) ℝ :=
  (lassoFreeCols Z)ᵀ * H * lassoFreeCols Z

/-- Invertibility of `B_{Z̄}ᵀ H B_{Z̄}` forces `|Z̄| ≤ m * n`. -/
theorem card_lassoFreeIdx_le_of_isUnit {m n : ℕ} (H : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (Z : Finset (TVEdge m n)) (hunit : IsUnit (lassoReducedHessian H Z)) :
    Fintype.card (LassoFreeIdx Z) ≤ m * n := by
  classical
  let M := lassoReducedHessian H Z
  have hinj : Function.Injective (lassoFreeCols Z).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hMv : M *ᵥ v = 0 := by
      dsimp only [M, lassoReducedHessian]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show (lassoFreeCols Z) *ᵥ v = 0 from hv, Matrix.mulVec_zero, Matrix.mulVec_zero]
    have := congrArg (fun w ↦ M⁻¹ *ᵥ w) hMv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hle

/-- Right-hand side of the active-set Lasso path ODE `(dx_{Z̄}/dρ, dλ_Z/dρ)` with `dx_Z/dρ = 0`. -/
def lassoDirectionsRHS {m n : ℕ} (H : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (Z : Finset (TVEdge m n)) (x : TVEdge m n ⊕ Unit → ℝ) :
    (LassoFreeIdx Z → ℝ) × (↥Z → ℝ) :=
  let sgnFree : LassoFreeIdx Z → ℝ := fun j ↦ match j.val with
    | Sum.inl e => Real.sign (x (Sum.inl e))
    | Sum.inr () => 0
  let dxFree := -((lassoReducedHessian H Z)⁻¹ *ᵥ sgnFree)
  let B_Z : Matrix (Fin m × Fin n) ↥Z ℝ :=
    (tvPseudoinv m n).submatrix id (fun e : ↥Z ↦ Sum.inl e.1)
  let dlam := -((B_Zᵀ * H * lassoFreeCols Z) *ᵥ dxFree)
  (dxFree, dlam)

private lemma hasDerivAt_lassoDirections_of_differentiable {m n : ℕ}
    {f : (Fin m × Fin n → ℝ) → ℝ}
    {Z : Finset (TVEdge m n)}
    {x : ℝ → TVEdge m n ⊕ Unit → ℝ} {lam : ℝ → ↥Z → ℝ} {ρ₀ : ℝ}
    (hf_c2 : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
      (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ₀)))
    (hx_diff : DifferentiableAt ℝ x ρ₀)
    (hlam_diff : DifferentiableAt ℝ lam ρ₀)
    (hx_zero : ∀ᶠ ρ in 𝓝 ρ₀, ∀ e ∈ Z, x ρ (Sum.inl e) = 0)
    (hx_nz : ∀ e : TVEdge m n, e ∉ Z → x ρ₀ (Sum.inl e) ≠ 0)
    (hstat : ∀ᶠ ρ in 𝓝 ρ₀,
      ((tvPseudoinv m n)ᵀ *ᵥ
        (gradient (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
          (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ))).ofLp) +
        (fun j : TVEdge m n ⊕ Unit ↦ match j with
          | Sum.inl e => if h : e ∈ Z then lam ρ ⟨e, h⟩ else ρ * Real.sign (x ρ (Sum.inl e))
          | Sum.inr () => 0) = 0)
    (hunit : IsUnit (lassoReducedHessian
      (Optimization.hessianMatrix (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
        (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ₀))) Z)) :
    (fun j : LassoFreeIdx Z ↦ deriv x ρ₀ j.val) =
        (lassoDirectionsRHS
          (Optimization.hessianMatrix (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
            (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ₀))) Z (x ρ₀)).1 ∧
      deriv lam ρ₀ =
        (lassoDirectionsRHS
          (Optimization.hessianMatrix (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
            (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ₀))) Z (x ρ₀)).2 ∧
      ∀ e ∈ Z, deriv x ρ₀ (Sum.inl e) = 0 := by
  classical
  let φ : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun u ↦ f u.ofLp
  let uPath : ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun ρ ↦ WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ)
  let H := Optimization.hessianMatrix φ (uPath ρ₀)
  let B := tvPseudoinv m n
  let dx : TVEdge m n ⊕ Unit → ℝ := deriv x ρ₀
  have hx_comp_diff : ∀ j, DifferentiableAt ℝ (fun ρ ↦ x ρ j) ρ₀ := fun j ↦
    (hasDerivAt_pi.mp hx_diff.hasDerivAt j).differentiableAt
  have hu_deriv : HasDerivAt uPath (WithLp.toLp 2 (B *ᵥ dx)) ρ₀ := by
    let L : (TVEdge m n ⊕ Unit → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
      { toFun := fun v ↦ WithLp.toLp 2 (B *ᵥ v)
        map_add' := fun a b ↦ by ext p; simp [Matrix.mulVec_add]
        map_smul' := fun c a ↦ by ext p; simp [Matrix.mulVec_smul] }
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ρ₀ hx_diff.hasDerivAt
  have hgrad_deriv : HasDerivAt (fun ρ ↦ gradient φ (uPath ρ))
      (WithLp.toLp 2 (H *ᵥ (B *ᵥ dx))) ρ₀ := by
    have hg_fd : HasFDerivAt (gradient φ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin n))).symm.toContinuousLinearMap
          ∘L fderiv ℝ (fderiv ℝ φ) (uPath ρ₀)) (uPath ρ₀) := by
      have hfd2 := hf_c2.hasFDerivAt_fderiv le_rfl
      have hgrad_eq : gradient φ = fun u ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin n))).symm (fderiv ℝ φ u) :=
        funext fun u ↦ by rfl
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp
        (uPath ρ₀) hfd2
    have hcomp := hg_fd.comp_hasDerivAt ρ₀ hu_deriv
    refine hcomp.congr_deriv ?_
    ext p
    have hsym : H.IsSymm := Optimization.hessianMatrix_isSymm hf_c2
    change _ = ∑ q, H p q * (B *ᵥ dx) q
    have hbasis : WithLp.toLp 2 (B *ᵥ dx) =
        ∑ q : Fin m × Fin n, (B *ᵥ dx) q • EuclideanSpace.single q (1 : ℝ) := by
      ext r; simp [Pi.single_apply]
    have hrow : ∀ q : Fin m × Fin n,
        fderiv ℝ (fderiv ℝ φ) (uPath ρ₀) (EuclideanSpace.single q 1) (EuclideanSpace.single p 1) =
          H p q := fun q ↦ by
      change fderiv ℝ (fderiv ℝ φ) (uPath ρ₀) (EuclideanSpace.single q 1)
          (EuclideanSpace.single p 1) =
        Optimization.hessianMatrix φ (uPath ρ₀) p q
      rw [← Optimization.hessianMatrix_apply]
      exact (hsym.apply q p).symm
    have hinner : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin n))).symm
        (fderiv ℝ (fderiv ℝ φ) (uPath ρ₀) (WithLp.toLp 2 (B *ᵥ dx)))).ofLp p =
        fderiv ℝ (fderiv ℝ φ) (uPath ρ₀) (WithLp.toLp 2 (B *ᵥ dx))
          (EuclideanSpace.single p (1 : ℝ)) := by
      have hsp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin n))).apply_symm_apply
        (fderiv ℝ (fderiv ℝ φ) (uPath ρ₀) (WithLp.toLp 2 (B *ᵥ dx)))
      have happ := congrArg (fun f ↦ f (EuclideanSpace.single p (1 : ℝ))) hsp
      rw [InnerProductSpace.toDual_apply_apply] at happ
      rw [← happ, PiLp.inner_apply]
      simp [EuclideanSpace.single, RCLike.inner_apply, conj_trivial, PiLp.single_apply]
    change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin n))).symm
        (fderiv ℝ (fderiv ℝ φ) (uPath ρ₀) (WithLp.toLp 2 (B *ᵥ dx)))).ofLp p = _
    rw [hinner, hbasis, map_sum]
    simp only [map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]
  have hdx_zero : ∀ e ∈ Z, dx (Sum.inl e) = 0 := fun e he ↦ by
    have hev : (fun ρ ↦ x ρ (Sum.inl e)) =ᶠ[𝓝 ρ₀] 0 :=
      hx_zero.mono fun ρ hρ ↦ hρ e he
    have hd : HasDerivAt (fun ρ ↦ x ρ (Sum.inl e)) (dx (Sum.inl e)) ρ₀ :=
      hasDerivAt_pi.mp hx_diff.hasDerivAt (Sum.inl e)
    rw [← hd.deriv]
    simpa only [Pi.zero_def, deriv_const] using hev.deriv_eq
  have hdx_full : B *ᵥ dx = lassoFreeCols Z *ᵥ (fun j : LassoFreeIdx Z ↦ dx j.val) := by
    ext p
    simp only [Matrix.mulVec, dotProduct, lassoFreeCols, Matrix.submatrix_apply, id_eq]
    nth_rw 1 [Fintype.sum_sum_type]
    let e_inl : {e : TVEdge m n // e ∉ Z} ⊕ Unit ≃ LassoFreeIdx Z :=
      { toFun := Sum.elim (fun e ↦ ⟨Sum.inl e.1, e.2⟩) (fun _ ↦ ⟨Sum.inr (), trivial⟩)
        invFun := fun j ↦ match j with
          | ⟨Sum.inl e, he⟩ => Sum.inl ⟨e, he⟩
          | ⟨Sum.inr (), _⟩ => Sum.inr ()
        left_inv := fun z ↦ by rcases z with ⟨e, he⟩ | ⟨⟩ <;> rfl
        right_inv := fun j ↦ by rcases j with ⟨e | ⟨⟩, h⟩ <;> rfl }
    rw [← Equiv.sum_comp e_inl]
    nth_rw 2 [Fintype.sum_sum_type]
    simp only [e_inl, Equiv.coe_fn_mk]
    have hadd : (∑ x : TVEdge m n, B p (Sum.inl x) * dx (Sum.inl x)) =
        ∑ a : {e : TVEdge m n // e ∉ Z}, tvPseudoinv m n p (Sum.inl a.1) * dx (Sum.inl a.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : TVEdge m n ↦ e ∈ Z)]
      have hzero_sum : ∑ e ∈ Finset.univ.filter (fun e : TVEdge m n ↦ e ∈ Z),
          B p (Sum.inl e) * dx (Sum.inl e) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          rw [hdx_zero e (Finset.mem_filter.mp he).2, mul_zero]
      rw [hzero_sum, zero_add, ← Finset.sum_subtype_eq_sum_filter]
      refine Finset.sum_congr (by ext ⟨a, ha⟩; simp) fun _ _ ↦ rfl
    rw [hadd]
    rfl
  have hstat_ev_free : ∀ j : LassoFreeIdx Z,
      (fun ρ ↦ (Bᵀ *ᵥ (gradient φ (uPath ρ)).ofLp) j.val +
        ρ * (match j.val with
          | Sum.inl e => Real.sign (x ρ₀ (Sum.inl e))
          | Sum.inr () => 0)) =ᶠ[𝓝 ρ₀] 0 := by
    intro j
    rcases j with ⟨e | ⟨⟩, hj⟩
    · have hc : ContinuousAt (fun ρ ↦ x ρ (Sum.inl e)) ρ₀ :=
        (hx_comp_diff (Sum.inl e)).continuousAt
      have hsame : ∀ᶠ ρ in 𝓝 ρ₀, Real.sign (x ρ (Sum.inl e)) = Real.sign (x ρ₀ (Sum.inl e)) := by
        rcases lt_or_gt_of_ne (hx_nz e hj) with hlt | hgt
        · filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with ρ hρ
          rw [Real.sign_of_neg hρ, Real.sign_of_neg hlt]
        · filter_upwards [hc.eventually (Ioi_mem_nhds hgt)] with ρ hρ
          rw [Real.sign_of_pos hρ, Real.sign_of_pos hgt]
      filter_upwards [hstat, hsame] with ρ hρ hsign
      have hcomp := congrFun hρ (Sum.inl e)
      simpa [B, uPath, hj, hsign] using hcomp
    · filter_upwards [hstat] with ρ hρ
      simpa [B, uPath] using congrFun hρ (Sum.inr ())
  have hgrad_comp : HasDerivAt (fun ρ ↦ (Bᵀ *ᵥ (gradient φ (uPath ρ)).ofLp))
      (Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) ρ₀ := by
    let L : EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] (TVEdge m n ⊕ Unit → ℝ) :=
      { toFun := fun v ↦ Bᵀ *ᵥ v.ofLp
        map_add' := fun a b ↦ by ext j; simp [Matrix.mulVec_add]
        map_smul' := fun c a ↦ by ext j; simp [Matrix.mulVec_smul] }
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ρ₀ hgrad_deriv
  have hfree_eq : lassoReducedHessian H Z *ᵥ (fun j : LassoFreeIdx Z ↦ dx j.val) =
      -(fun j : LassoFreeIdx Z ↦ match j.val with
        | Sum.inl e => Real.sign (x ρ₀ (Sum.inl e))
        | Sum.inr () => 0) := by
    ext j
    have hd1 : HasDerivAt (fun ρ ↦ (Bᵀ *ᵥ (gradient φ (uPath ρ)).ofLp) j.val +
        ρ * (match j.val with | Sum.inl e => Real.sign (x ρ₀ (Sum.inl e)) | Sum.inr () => 0))
        ((Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) j.val +
          (match j.val with | Sum.inl e => Real.sign (x ρ₀ (Sum.inl e)) | Sum.inr () => 0)) ρ₀ :=
      (hasDerivAt_pi.mp hgrad_comp j.val).add (by simpa using (hasDerivAt_id ρ₀).mul_const _)
    have hz : ((Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) j.val +
        (match j.val with | Sum.inl e => Real.sign (x ρ₀ (Sum.inl e)) | Sum.inr () => 0)) = 0 := by
      have := (hstat_ev_free j).deriv_eq
      rw [hd1.deriv] at this
      simpa only [Pi.zero_def, deriv_const] using this
    have hmul : (lassoReducedHessian H Z *ᵥ (fun k : LassoFreeIdx Z ↦ dx k.val)) j =
        (Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) j.val := by
      have h1 : ((lassoFreeCols Z)ᵀ * H * lassoFreeCols Z) *ᵥ (fun k : LassoFreeIdx Z ↦ dx k.val) =
          ((lassoFreeCols Z)ᵀ * H) *ᵥ (lassoFreeCols Z *ᵥ (fun k : LassoFreeIdx Z ↦ dx k.val)) :=
        (Matrix.mulVec_mulVec (fun k : LassoFreeIdx Z ↦ dx k.val)
          ((lassoFreeCols Z)ᵀ * H) (lassoFreeCols Z)).symm
      have h2 : ((lassoFreeCols Z)ᵀ * H) *ᵥ (B *ᵥ dx) =
          (lassoFreeCols Z)ᵀ *ᵥ (H *ᵥ (B *ᵥ dx)) :=
        (Matrix.mulVec_mulVec (B *ᵥ dx) (lassoFreeCols Z)ᵀ H).symm
      change (((lassoFreeCols Z)ᵀ * H * lassoFreeCols Z) *ᵥ
        (fun k : LassoFreeIdx Z ↦ dx k.val)) j = _
      rw [h1, ← hdx_full, h2]
      rfl
    rw [hmul]; simp only [Pi.neg_apply]; linarith
  have hdx_free : (fun j : LassoFreeIdx Z ↦ dx j.val) =
      (lassoDirectionsRHS H Z (x ρ₀)).1 := by
    have := congrArg (fun w ↦ (lassoReducedHessian H Z)⁻¹ *ᵥ w) hfree_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 hunit), Matrix.one_mulVec, Matrix.mulVec_neg] at this
    exact this
  have hlam_eq : deriv lam ρ₀ = (lassoDirectionsRHS H Z (x ρ₀)).2 := by
    ext ⟨e, he⟩
    have hstat_z : (fun ρ ↦ (Bᵀ *ᵥ (gradient φ (uPath ρ)).ofLp) (Sum.inl e) +
        lam ρ ⟨e, he⟩) =ᶠ[𝓝 ρ₀] 0 :=
      hstat.mono fun ρ hρ ↦ by simpa [B, uPath, he] using congrFun hρ (Sum.inl e)
    have hlam_comp : HasDerivAt (fun ρ ↦ lam ρ ⟨e, he⟩) (deriv lam ρ₀ ⟨e, he⟩) ρ₀ :=
      hasDerivAt_pi.mp hlam_diff.hasDerivAt ⟨e, he⟩
    have hd_z : HasDerivAt (fun ρ ↦ (Bᵀ *ᵥ (gradient φ (uPath ρ)).ofLp) (Sum.inl e) +
        lam ρ ⟨e, he⟩) ((Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) (Sum.inl e) + deriv lam ρ₀ ⟨e, he⟩) ρ₀ :=
      (hasDerivAt_pi.mp hgrad_comp (Sum.inl e)).add hlam_comp
    have hz := hstat_z.deriv_eq
    rw [hd_z.deriv] at hz
    have hproj : (deriv lam ρ₀) ⟨e, he⟩ = deriv (fun ρ ↦ lam ρ ⟨e, he⟩) ρ₀ := by
      rw [hlam_comp.deriv]
    rw [hproj, show deriv (fun ρ ↦ lam ρ ⟨e, he⟩) ρ₀ =
        -((Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) (Sum.inl e)) by
      have hz0 : (Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) (Sum.inl e) + deriv lam ρ₀ ⟨e, he⟩ = 0 := by
        simpa only [Pi.zero_def, deriv_const] using hz
      rw [← hproj]; linarith]
    let B_Z : Matrix (Fin m × Fin n) ↥Z ℝ :=
      (tvPseudoinv m n).submatrix id (fun e : ↥Z ↦ Sum.inl e.1)
    have h1 : (B_Zᵀ * H * lassoFreeCols Z) *ᵥ (fun k : LassoFreeIdx Z ↦ dx k.val) =
        (B_Zᵀ * H) *ᵥ (lassoFreeCols Z *ᵥ (fun k : LassoFreeIdx Z ↦ dx k.val)) :=
      (Matrix.mulVec_mulVec (fun k : LassoFreeIdx Z ↦ dx k.val)
        (B_Zᵀ * H) (lassoFreeCols Z)).symm
    have h2 : (B_Zᵀ * H) *ᵥ (B *ᵥ dx) = B_Zᵀ *ᵥ (H *ᵥ (B *ᵥ dx)) :=
      (Matrix.mulVec_mulVec (B *ᵥ dx) B_Zᵀ H).symm
    change -((Bᵀ *ᵥ (H *ᵥ (B *ᵥ dx))) (Sum.inl e)) =
      (-((B_Zᵀ * H * lassoFreeCols Z) *ᵥ (lassoDirectionsRHS H Z (x ρ₀)).1)) ⟨e, he⟩
    rw [← hdx_free, h1, ← hdx_full, h2]
    rfl
  exact ⟨hdx_free, hlam_eq, hdx_zero⟩

/-- Exact-penalty `ConvProgram` formulation of the `x`-space Lasso objective
`f(B x) + ρ ∑_e |x_e|` on `EuclideanSpace ℝ (TVEdge m n ⊕ Unit)`. -/
def lassoConvProgram (m n : ℕ) (f : (Fin m × Fin n → ℝ) → ℝ) :
    ConvProgram (EuclideanSpace ℝ (TVEdge m n ⊕ Unit)) (TVEdge m n) Empty where
  obj y := f (tvPseudoinv m n *ᵥ y.ofLp)
  eqCon e y := y.ofLp (Sum.inl e)
  ineqCon := isEmptyElim

theorem lassoConvProgram_def (m n : ℕ) (f : (Fin m × Fin n → ℝ) → ℝ) :
    lassoConvProgram m n f =
      ⟨fun y ↦ f (tvPseudoinv m n *ᵥ y.ofLp),
       fun e y ↦ y.ofLp (Sum.inl e),
       isEmptyElim⟩ := rfl

private def decEqTVEdge (m n : ℕ) : DecidableEq (TVEdge m n) := inferInstance

private lemma lasso_isUnit_pathJacobian_of_reducedHessian {m n : ℕ}
    {f : (Fin m × Fin n → ℝ) → ℝ} {y₀ : EuclideanSpace ℝ (TVEdge m n ⊕ Unit)} {ρ₀ : ℝ}
    (hf_c2 : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
      (WithLp.toLp 2 (tvPseudoinv m n *ᵥ y₀.ofLp)))
    (hunit : IsUnit (lassoReducedHessian
      (Optimization.hessianMatrix (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
        (WithLp.toLp 2 (tvPseudoinv m n *ᵥ y₀.ofLp)))
      (zeroEqSet (lassoConvProgram m n f).eqCon y₀))) :
    let _ := decEqTVEdge m n
    IsUnit (pathJacobianMatrix
      (zeroEqSet (lassoConvProgram m n f).eqCon y₀) ∅ ∅
      (lassoConvProgram m n f).obj (lassoConvProgram m n f).eqCon
      (lassoConvProgram m n f).ineqCon ρ₀ y₀ isEmptyElim) := by
  intro _
  let P := lassoConvProgram m n f
  let Z := zeroEqSet P.eqCon y₀
  let φ : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun u ↦ f u.ofLp
  let u₀ : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 (tvPseudoinv m n *ᵥ y₀.ofLp)
  let H := Optimization.hessianMatrix φ u₀
  let B := tvPseudoinv m n
  have hobj_eq : P.obj = fun y ↦ φ (nullSpaceReparam 0 B y) := funext fun y ↦ by
    change f (B *ᵥ y.ofLp) = f (nullSpaceReparam 0 B y).ofLp
    congr 1; ext p; simp [nullSpaceReparam_apply]
  have hu₀_eq : nullSpaceReparam 0 B y₀ = u₀ := by
    ext p; simp [nullSpaceReparam_apply, u₀, B]
  have hobj_hess : Optimization.hessianMatrix P.obj y₀ = Bᵀ * H * B := by
    rw [hobj_eq]
    have hf_c2' : ContDiffAt ℝ 2 φ (nullSpaceReparam 0 B y₀) := by
      rw [hu₀_eq]; exact hf_c2
    simpa only [hu₀_eq] using hessianMatrix_comp_nullSpaceReparam (φ := φ) 0 B hf_c2'
  have heq_grad : ∀ e : TVEdge m n, gradient (P.eqCon e) y₀ =
      EuclideanSpace.single (Sum.inl e) (1 : ℝ) := fun e ↦ by
    have hfd : HasGradientAt (P.eqCon e) (EuclideanSpace.single (Sum.inl e) (1 : ℝ)) y₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      let L : EuclideanSpace ℝ (TVEdge m n ⊕ Unit) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl e)).comp
          (EuclideanSpace.equiv (TVEdge m n ⊕ Unit) ℝ).toContinuousLinearMap
      refine L.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp [L, EuclideanSpace.single, PiLp.single_apply, RCLike.inner_apply]
    exact hfd.gradient
  let Y : Matrix (TVEdge m n ⊕ Unit) (LassoFreeIdx Z) ℝ :=
    Matrix.of fun idx j ↦ if idx = j.val then 1 else 0
  let U_Z := activeJacMatrixOn Z (∅ : Finset Empty) P.eqCon P.ineqCon y₀
  have hUZ_entry : ∀ (r : ↥Z ⊕ ↥(∅ : Finset Empty)) (idx : TVEdge m n ⊕ Unit),
      U_Z r idx = match r with
        | Sum.inl e => if idx = Sum.inl e.1 then 1 else 0
        | Sum.inr j => j.1.elim := by
    rintro (e | j) idx
    · simp [U_Z, activeJacMatrixOn_def, heq_grad, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
    · exact j.1.elim
  have hUZ_rank : U_Z.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
    intro q₁ q₂ hq
    ext (e | j)
    · have h1 := congrFun hq (Sum.inl e.1)
      have hval : ∀ q : ↥Z ⊕ ↥(∅ : Finset Empty) → ℝ, (U_Zᵀ *ᵥ q) (Sum.inl e.1) = q (Sum.inl e) :=
        fun q ↦ by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
            Fintype.sum_empty, add_zero]
          rw [Finset.univ.sum_eq_single e]
          · rw [hUZ_entry (Sum.inl e) (Sum.inl e.1)]; simp
          · intro b _ hb
            rw [hUZ_entry (Sum.inl b) (Sum.inl e.1)]
            have hne : (Sum.inl e.1 : TVEdge m n ⊕ Unit) ≠ Sum.inl b.1 :=
              fun h ↦ hb (Subtype.ext (Sum.inl.inj h).symm)
            simp [hne]
          · simp
      rwa [hval q₁, hval q₂] at h1
    · exact j.1.elim
  have hUZY : U_Z * Y = 0 := by
    ext (e | j) k
    · simp only [Matrix.mul_apply, Matrix.zero_apply, hUZ_entry, Y, Matrix.of_apply]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      by_cases h1 : idx = Sum.inl e.1
      · subst h1
        have hk : Sum.inl e.1 ≠ k.val := by
          rcases k with ⟨ke | ⟨⟩, hke⟩
          · intro heq; exact hke (Sum.inl.inj heq ▸ e.2)
          · simp
        simp [hk]
      · simp [h1]
    · exact j.1.elim
  have hker : ∀ v : TVEdge m n ⊕ Unit → ℝ, U_Z *ᵥ v = 0 →
      ∃ w : LassoFreeIdx Z → ℝ, v = Y *ᵥ w := by
    intro v hv
    refine ⟨fun k ↦ v k.val, ?_⟩
    ext idx
    have hrhs : (Y *ᵥ fun k : LassoFreeIdx Z ↦ v k.val) idx =
        match idx with
        | Sum.inl e => if e ∈ Z then 0 else v (Sum.inl e)
        | Sum.inr () => v (Sum.inr ()) := by
      simp only [Matrix.mulVec, dotProduct, Y, Matrix.of_apply]
      rcases idx with e | ⟨⟩
      · dsimp only
        by_cases he : e ∈ Z
        · simp only [he, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : Sum.inl e ≠ k.val := by
            rcases k with ⟨ke | ⟨⟩, hke⟩
            · intro h; exact hke (Sum.inl.inj h ▸ he)
            · simp
          simp [hne]
        · simp only [he, ↓reduceIte]
          rw [Finset.univ.sum_eq_single ⟨Sum.inl e, he⟩]
          · simp
          · intro k _ hk
            have hne : Sum.inl e ≠ k.val := fun h ↦ hk (LassoFreeIdx.ext h.symm)
            simp [hne]
          · simp
      · dsimp only
        rw [Finset.univ.sum_eq_single ⟨Sum.inr (), trivial⟩]
        · simp
        · intro k _ hk
          have hne : (Sum.inr () : TVEdge m n ⊕ Unit) ≠ k.val :=
            fun h ↦ hk (LassoFreeIdx.ext h.symm)
          simp [hne]
        · simp
    rw [hrhs]
    rcases idx with e | ⟨⟩
    · dsimp only
      by_cases he : e ∈ Z
      · simp only [he, ↓reduceIte]
        have hrow := congrFun hv (Sum.inl ⟨e, he⟩)
        simp only [Matrix.mulVec, dotProduct, hUZ_entry] at hrow
        rw [Finset.univ.sum_eq_single (Sum.inl e)] at hrow
        · simpa using hrow
        · intro b _ hb; simp [hb]
        · simp
      · simp [he]
    · rfl
  have hBY : B * Y = lassoFreeCols Z := by
    ext p j
    simp [Matrix.mul_apply, Y, lassoFreeCols, B]
  have hpathH : pathHessianMatrix (∅ : Finset Empty) (∅ : Finset Empty) P.obj P.ineqCon ρ₀ y₀
      isEmptyElim = Bᵀ * H * B := by
    simp [pathHessianMatrix_def, hobj_hess]
  have hYHY : Yᵀ * (Bᵀ * H * B) * Y = lassoReducedHessian H Z := by
    calc Yᵀ * (Bᵀ * H * B) * Y
        = (B * Y)ᵀ * H * (B * Y) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = lassoReducedHessian H Z := by rw [hBY]; rfl
  rw [pathJacobianMatrix_def, hpathH]
  exact isUnit_stabilizedSaddleMatrix_of_nullSpace hUZ_rank hUZY hker (hYHY.symm ▸ hunit)

/-- **Local `C¹` smoothness, active-set persistence, and exact active-set Lasso path ODE**:
for a convex objective `f` that is `C²` at `B x(ρ₀)`, if `x : ℝ → TVEdge m n ⊕ Unit → ℝ` is
continuous near `ρ₀ > 0` and locally uniquely minimizes the `x`-space Lasso objective
`f(B y) + ρ ∑_e |y_e|` near `ρ₀` (`∀ᶠ ρ in 𝓝 ρ₀, ∀ y, IsMinOn ... y ↔ y = x ρ`), with stationary
multipliers `s₀` satisfying `-1 < s₀(e) < 1` on the active zero-edge set
`Z = {e | x_e(ρ₀) = 0}` and invertible reduced Hessian `IsUnit (B_{Z̄}ᵀ d²f(B x(ρ₀)) B_{Z̄})`, then
there exist an open neighborhood `U ⊆ (0, ∞)` of `ρ₀` and a unique `C¹` active multiplier path
`lam : ℝ → ↥Z → ℝ` on `U` such that `x` is `C¹` on `U`, the zero set `Z` and free-edge signs stay
constant on `U`, `dx_e/dρ = 0` for `e ∈ Z`, and
`(dx_{Z̄}/dρ, dλ_Z/dρ) = lassoDirectionsRHS (d²f(B x(ρ₀))) Z (x ρ₀)` at `ρ₀`. -/
theorem hasDerivAt_lassoDirections_of_stationarity {m n : ℕ}
    {f : (Fin m × Fin n → ℝ) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp))
    {x : ℝ → TVEdge m n ⊕ Unit → ℝ} {V : Set ℝ} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hV : V ∈ 𝓝 ρ₀)
    (hx_cont : ContinuousOn x V)
    (hx_uniq_min : ∀ᶠ ρ in 𝓝 ρ₀, ∀ y : TVEdge m n ⊕ Unit → ℝ,
      IsMinOn (fun z : TVEdge m n ⊕ Unit → ℝ ↦
        f (tvPseudoinv m n *ᵥ z) + ρ * ∑ e : TVEdge m n, |z (Sum.inl e)|) Set.univ y ↔ y = x ρ)
    (hf_c2 : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
      (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ₀)))
    {s₀ : TVEdge m n → ℝ}
    (hstat₀ : IsPathStationary (lassoConvProgram m n f).obj (lassoConvProgram m n f).eqCon
      (lassoConvProgram m n f).ineqCon ρ₀ (WithLp.toLp 2 (x ρ₀)) s₀ isEmptyElim)
    (hs₀_int : ∀ e ∈ zeroEqSet (lassoConvProgram m n f).eqCon (WithLp.toLp 2 (x ρ₀)),
      s₀ e ∈ Set.Ioo (-1) 1)
    (hunit : IsUnit (lassoReducedHessian
      (Optimization.hessianMatrix (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
        (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ₀)))
      (zeroEqSet (lassoConvProgram m n f).eqCon (WithLp.toLp 2 (x ρ₀))))) :
    let P := lassoConvProgram m n f
    let xE : ℝ → EuclideanSpace ℝ (TVEdge m n ⊕ Unit) := fun r ↦ WithLp.toLp 2 (x r)
    let Z := zeroEqSet P.eqCon (xE ρ₀)
    let H := Optimization.hessianMatrix (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
      (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ₀))
    ∃ (U : Set ℝ) (lam : ℝ → ↥Z → ℝ),
      IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ContDiffOn ℝ 1 x U ∧
      ContDiffOn ℝ 1 lam U ∧
      (∀ ρ ∈ U,
        zeroEqSet P.eqCon (xE ρ) = Z ∧
        negEqSet P.eqCon (xE ρ) = negEqSet P.eqCon (xE ρ₀) ∧
        posEqSet P.eqCon (xE ρ) = posEqSet P.eqCon (xE ρ₀) ∧
        (∀ e : ↥Z, lam ρ e ∈ Set.Ioo (-ρ) ρ) ∧
        ((tvPseudoinv m n)ᵀ *ᵥ
          (gradient (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
            (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ))).ofLp) +
          (fun j : TVEdge m n ⊕ Unit ↦ match j with
            | Sum.inl e => if h : e ∈ Z then lam ρ ⟨e, h⟩ else ρ * Real.sign (x ρ (Sum.inl e))
            | Sum.inr () => 0) = 0) ∧
      (fun j : LassoFreeIdx Z ↦ deriv x ρ₀ j.val) = (lassoDirectionsRHS H Z (x ρ₀)).1 ∧
      deriv lam ρ₀ = (lassoDirectionsRHS H Z (x ρ₀)).2 ∧
      (∀ e ∈ Z, deriv x ρ₀ (Sum.inl e) = 0) := by
  let _ := decEqTVEdge m n
  intro P xE Z H
  let φ : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun u ↦ f u.ofLp
  let B := tvPseudoinv m n
  let N_E := negEqSet P.eqCon (xE ρ₀)
  let P_E := posEqSet P.eqCon (xE ρ₀)
  have hP_obj_eq : P.obj = fun y ↦ φ (nullSpaceReparam 0 B y) := funext fun y ↦ by
    change f (B *ᵥ y.ofLp) = f (nullSpaceReparam 0 B y).ofLp
    congr 1; ext p; simp [nullSpaceReparam_apply]
  have hf_conv_P : ConvexOn ℝ Set.univ P.obj := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have hc := hf_conv.2 (mem_univ (WithLp.toLp 2 (B *ᵥ y₁.ofLp)))
      (mem_univ (WithLp.toLp 2 (B *ᵥ y₂.ofLp))) ha hb hab
    simpa only [P, lassoConvProgram, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul] using hc
  have hg_lin : ∀ e : TVEdge m n, ∃ L : EuclideanSpace ℝ (TVEdge m n ⊕ Unit) →L[ℝ] ℝ,
      ∀ y, P.eqCon e y = L y := fun e ↦
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl e)).comp
      (EuclideanSpace.equiv (TVEdge m n ⊕ Unit) ℝ).toContinuousLinearMap, fun _ ↦ rfl⟩
  have hg_conv : ∀ e, ConvexOn ℝ Set.univ (P.eqCon e) := fun e ↦ by
    rcases hg_lin e with ⟨L, hL⟩; rw [show P.eqCon e = L from funext hL]
    exact L.toLinearMap.convexOn convex_univ
  have hg_conc : ∀ e, ConcaveOn ℝ Set.univ (P.eqCon e) := fun e ↦ by
    rcases hg_lin e with ⟨L, hL⟩; rw [show P.eqCon e = L from funext hL]
    exact L.toLinearMap.concaveOn convex_univ
  have hg_diff : ∀ e, DifferentiableAt ℝ (P.eqCon e) (xE ρ₀) := fun e ↦ by
    rcases hg_lin e with ⟨L, hL⟩; rw [show P.eqCon e = L from funext hL]
    exact L.differentiableAt
  have hreparam_c2 : ContDiff ℝ 2 (nullSpaceReparam 0 B) := by
    have heq : nullSpaceReparam 0 B = fun y ↦ (0 : EuclideanSpace ℝ (Fin m × Fin n)) +
        nullSpaceReparamCLM B y := by ext y p; simp [nullSpaceReparam_apply]
    rw [heq]; exact contDiff_const.add (nullSpaceReparamCLM B).contDiff
  have hu₀_eq : nullSpaceReparam 0 B (xE ρ₀) = WithLp.toLp 2 (B *ᵥ x ρ₀) := by
    ext p; simp [nullSpaceReparam_apply, xE, B]
  have hf_c2_reparam : ContDiffAt ℝ 2 φ (nullSpaceReparam 0 B (xE ρ₀)) := by
    rw [hu₀_eq]; exact hf_c2
  have hP_c2 : ContDiffAt ℝ 2 P.obj (xE ρ₀) := by
    rw [hP_obj_eq]
    exact hf_c2_reparam.comp (xE ρ₀) hreparam_c2.contDiffAt
  have hxE_cont : ContinuousOn xE V :=
    (EuclideanSpace.equiv (TVEdge m n ⊕ Unit) ℝ).symm.continuous.comp_continuousOn hx_cont
  have hxE_min : ∀ᶠ ρ in 𝓝 ρ₀,
      IsMinOn (fun y ↦ P.obj y + ρ * ∑ e, |P.eqCon e y| + ρ * ∑ j, max 0 (P.ineqCon j y))
        Set.univ (xE ρ) := by
    filter_upwards [hx_uniq_min] with ρ hmin y _
    simpa [P, lassoConvProgram, xE] using (hmin (x ρ)).2 rfl (mem_univ y.ofLp)
  have hZI_empty : zeroIneqSet P.ineqCon (xE ρ₀) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j _ ↦ j.elim
  have hPI_empty : posIneqSet P.ineqCon (xE ρ₀) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j _ ↦ j.elim
  have hJ₀ : IsUnit (pathJacobianMatrix Z ∅ ∅ P.obj P.eqCon P.ineqCon ρ₀ (xE ρ₀) isEmptyElim) :=
    lasso_isUnit_pathJacobian_of_reducedHessian hf_c2 hunit
  have hJ₀_std : IsUnit (pathJacobianMatrix (zeroEqSet P.eqCon (xE ρ₀))
      (zeroIneqSet P.ineqCon (xE ρ₀)) (posIneqSet P.ineqCon (xE ρ₀))
      P.obj P.eqCon P.ineqCon ρ₀ (xE ρ₀) (fun j ↦ j.1.elim)) := by
    rw [hZI_empty, hPI_empty]
    exact hJ₀
  have hrank₀ : (activeJacMatrix P.eqCon P.ineqCon (xE ρ₀)).HasFullRowRank :=
    hasFullRowRank_activeJacMatrixOn_of_isUnit_pathJacobianMatrix hJ₀_std
  obtain ⟨U₀, hU₀_open, hρ₀_U₀, hU₀_pos, s, t, _, _, hstU₀⟩ :=
    existsUnique_continuousOn_coeffs_near hρ₀ hV hxE_cont hf_conv_P hg_conv hg_conc isEmptyElim
      (hP_c2.of_le one_le_two) hg_diff isEmptyElim hxE_min hrank₀
  have hst₀_eq : s₀ = s ρ₀ ∧ isEmptyElim = t ρ₀ := (hstU₀ ρ₀ hρ₀_U₀).2 s₀ isEmptyElim hstat₀
  let lam_s : ℝ → ↥Z → ℝ := fun r e ↦ r * s r e.1
  let omega_s : ℝ → ↥(∅ : Finset Empty) → ℝ := fun _ j ↦ j.1.elim
  let W := EuclideanSpace ℝ (TVEdge m n ⊕ Unit) × (↥Z → ℝ) × (↥(∅ : Finset Empty) → ℝ)
  let Φ : ℝ → W := fun r ↦ (xE r, lam_s r, omega_s r)
  let K : ℝ × W → W := pathSystemMap N_E Z P_E ∅ ∅ P.obj P.eqCon P.ineqCon
  have hK_c1 : ContDiffAt ℝ 1 K (ρ₀, Φ ρ₀) :=
    contDiffAt_pathSystemMap hP_c2 hg_conv hg_conc hg_diff isEmptyElim (lam_s ρ₀) (omega_s ρ₀)
  have hJ₀' :
      IsUnit (pathJacobianMatrix Z ∅ ∅ P.obj P.eqCon P.ineqCon ρ₀ (xE ρ₀) (omega_s ρ₀)) := by
    convert hJ₀ using 2; ext j; exact j.1.elim
  have hi₀ : (fderiv ℝ K (ρ₀, Φ ρ₀) ∘L ContinuousLinearMap.inr ℝ ℝ W).IsInvertible := by
    rw [fderiv_pathSystemMap_comp_inr hP_c2 hg_conv hg_conc hg_diff isEmptyElim
      (lam_s ρ₀) (omega_s ρ₀)]
    exact isInvertible_matrixToPathCLM_of_isUnit hJ₀'
  have hpartEq : Disjoint N_E Z ∧ Disjoint (N_E ∪ Z) P_E ∧ (N_E ∪ Z) ∪ P_E = Finset.univ := by
    refine ⟨Finset.disjoint_left.2 fun i h1 h2 ↦ by
        have := mem_negEqSet_iff.1 h1; have := mem_zeroEqSet_iff.1 h2; linarith,
      Finset.disjoint_left.2 fun i h1 h2 ↦ ?_, ?_⟩
    · rw [Finset.mem_union] at h1; have := mem_posEqSet_iff.1 h2
      rcases h1 with h1 | h1
      · have := mem_negEqSet_iff.1 h1; linarith
      · have := mem_zeroEqSet_iff.1 h1; linarith
    · ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases lt_trichotomy (P.eqCon i (xE ρ₀)) 0 with h' | h' | h'
      · exact Or.inl (Or.inl (mem_negEqSet_iff.2 h'))
      · exact Or.inl (Or.inr (mem_zeroEqSet_iff.2 h'))
      · exact Or.inr (mem_posEqSet_iff.2 h')
  have hpartIn : Disjoint (∅ : Finset Empty) ∅ ∧ Disjoint (∅ ∪ ∅) (∅ : Finset Empty) ∧
      ((∅ : Finset Empty) ∪ ∅) ∪ ∅ = Finset.univ := by
    refine ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_right _, ?_⟩
    ext j; exact j.elim
  have hK_root₀ : K (ρ₀, Φ ρ₀) = 0 :=
    pathSystemMap_eq_zero_of_isPathStationary (hstU₀ ρ₀ hρ₀_U₀).1 hpartEq hpartIn
      (fun i hi ↦ mem_negEqSet_iff.1 hi) (fun i hi ↦ mem_zeroEqSet_iff.1 hi)
      (fun i hi ↦ mem_posEqSet_iff.1 hi) (fun j _ ↦ j.elim) (fun j _ ↦ j.elim) (fun j _ ↦ j.elim)
  let S_K : Set (ℝ × W) := {p | ContDiffAt ℝ 1 K p ∧
    ContDiffAt ℝ 2 φ (WithLp.toLp 2 (B *ᵥ p.2.1.ofLp)) ∧ ContDiffAt ℝ 2 P.obj p.2.1}
  have hS_K_nhds : S_K ∈ 𝓝 (ρ₀, Φ ρ₀) := by
    have hK_nhds : ∀ᶠ p : ℝ × W in 𝓝 (ρ₀, Φ ρ₀), ContDiffAt ℝ 1 K p := hK_c1.eventually (by simp)
    have hP2 : ∀ᶠ p : ℝ × W in 𝓝 (ρ₀, Φ ρ₀), ContDiffAt ℝ 2 P.obj p.2.1 :=
      (continuousAt_fst.comp continuousAt_snd).eventually (hP_c2.eventually (by simp))
    have hφ2 : ∀ᶠ p : ℝ × W in 𝓝 (ρ₀, Φ ρ₀),
        ContDiffAt ℝ 2 φ (WithLp.toLp 2 (B *ᵥ p.2.1.ofLp)) := by
      have hc : ContinuousAt (fun p : ℝ × W ↦ nullSpaceReparam 0 B p.2.1) (ρ₀, Φ ρ₀) :=
        hreparam_c2.continuous.continuousAt.comp (continuousAt_fst.comp continuousAt_snd)
      have hev := hc.eventually ((hu₀_eq ▸ hf_c2).eventually (by simp))
      refine hev.mono fun p hp ↦ ?_
      have heq_u : nullSpaceReparam 0 B p.2.1 = WithLp.toLp 2 (B *ᵥ p.2.1.ofLp) := by
        ext q; simp [nullSpaceReparam_apply, B]
      exact heq_u ▸ hp
    filter_upwards [hK_nhds, hφ2, hP2] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  rcases _root_.mem_nhds_iff.1 hS_K_nhds with ⟨Ω, hΩ_sub, hΩ_open, hρ₀_Ω⟩
  have hK_on : ContDiffOn ℝ 1 K Ω := fun p hp ↦ (hΩ_sub hp).1.contDiffWithinAt
  obtain ⟨U₁, hU₁_open, hρ₀_U₁, hψ_c1⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hK_on hΩ_open hρ₀_Ω one_ne_zero hi₀
  let ψ : ℝ → W := (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).implicitFunction one_ne_zero hi₀
  have hψ_root : ∀ᶠ ρ in 𝓝 ρ₀, K (ρ, ψ ρ) = K (ρ₀, Φ ρ₀) :=
    (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).eventually_apply_implicitFunction one_ne_zero hi₀
  have hψ_self : ψ ρ₀ = Φ ρ₀ :=
    (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).implicitFunction_apply_self one_ne_zero hi₀
  have hψ_cont_at : ContinuousAt ψ ρ₀ := hψ_c1.continuousOn.continuousAt (hU₁_open.mem_nhds hρ₀_U₁)
  have hψ_tend : Tendsto (fun ρ ↦ (ρ, ψ ρ)) (𝓝 ρ₀) (𝓝 (ρ₀, Φ ρ₀)) := by
    have ht := (continuousAt_id.prodMk hψ_cont_at).tendsto
    rwa [hψ_self] at ht
  have hs_int₀ : ∀ e : ↥Z, s ρ₀ e.1 ∈ Set.Ioo (-1) 1 := fun e ↦ by
    rw [← hst₀_eq.1]; exact hs₀_int e.1 e.2
  have hψ_lam_int : ∀ᶠ ρ in 𝓝 ρ₀, ∀ e : ↥Z, (ψ ρ).2.1 e ∈ Set.Ioo (-ρ) ρ := by
    refine eventually_all.2 fun e ↦ ?_
    have hcont : ContinuousAt (fun ρ ↦ (ψ ρ).2.1 e / ρ) ρ₀ :=
      ((continuousAt_apply e _).comp (continuousAt_fst.comp (continuousAt_snd.comp hψ_cont_at))).div
        continuousAt_id hρ₀.ne'
    have hev_div : ∀ᶠ ρ in 𝓝 ρ₀, (ψ ρ).2.1 e / ρ ∈ Set.Ioo (-1) 1 := by
      refine hcont.eventually (isOpen_Ioo.mem_nhds ?_)
      have hx0 : (ψ ρ₀).2.1 e = ρ₀ * s ρ₀ e.1 := by
        simpa [Φ, lam_s] using congrArg (fun p : W ↦ p.2.1 e) hψ_self
      change (ψ ρ₀).2.1 e / ρ₀ ∈ Set.Ioo (-1) 1
      rw [hx0, mul_div_cancel_left₀ _ hρ₀.ne']
      exact hs_int₀ e
    filter_upwards [hev_div, Ioi_mem_nhds hρ₀] with ρ hdiv hρpos
    exact ⟨by linarith [(lt_div_iff₀ hρpos).1 hdiv.1],
      by linarith [(div_lt_iff₀ hρpos).1 hdiv.2]⟩
  have hψ_x_at : ContinuousAt (fun ρ ↦ (ψ ρ).1) ρ₀ := continuousAt_fst.comp hψ_cont_at
  have hg_cont : ∀ e, Continuous (P.eqCon e) := fun e ↦ by
    rcases hg_lin e with ⟨L, hL⟩; rw [show P.eqCon e = L from funext hL]; exact L.continuous
  have hψ_NE' : ∀ᶠ ρ in 𝓝 ρ₀, ∀ e ∈ N_E, P.eqCon e (ψ ρ).1 < 0 := by
    have h_all : ∀ e : TVEdge m n, e ∈ N_E → ∀ᶠ ρ in 𝓝 ρ₀, P.eqCon e (ψ ρ).1 < 0 := fun e he ↦
      ((hg_cont e).continuousAt.comp hψ_x_at).eventually
        (isOpen_Iio.mem_nhds (by simpa [hψ_self, Φ] using mem_negEqSet_iff.1 he))
    exact (eventually_all_finset N_E).2 h_all
  have hψ_PE' : ∀ᶠ ρ in 𝓝 ρ₀, ∀ e ∈ P_E, 0 < P.eqCon e (ψ ρ).1 := by
    have h_all : ∀ e : TVEdge m n, e ∈ P_E → ∀ᶠ ρ in 𝓝 ρ₀, 0 < P.eqCon e (ψ ρ).1 := fun e he ↦
      ((hg_cont e).continuousAt.comp hψ_x_at).eventually
        (isOpen_Ioi.mem_nhds (by simpa [hψ_self, Φ] using mem_posEqSet_iff.1 he))
    exact (eventually_all_finset P_E).2 h_all
  have hev_all : ∀ᶠ ρ in 𝓝 ρ₀, ρ ∈ U₀ ∧ ρ ∈ U₁ ∧ (ρ, ψ ρ) ∈ Ω ∧
      K (ρ, ψ ρ) = 0 ∧
      (∀ e : ↥Z, (ψ ρ).2.1 e ∈ Set.Ioo (-ρ) ρ) ∧
      (∀ e ∈ N_E, P.eqCon e (ψ ρ).1 < 0) ∧
      (∀ e ∈ P_E, 0 < P.eqCon e (ψ ρ).1) ∧
      (∀ y : TVEdge m n ⊕ Unit → ℝ,
        IsMinOn (fun z : TVEdge m n ⊕ Unit → ℝ ↦
          f (B *ᵥ z) + ρ * ∑ e : TVEdge m n, |z (Sum.inl e)|) Set.univ y ↔ y = x ρ) := by
    filter_upwards [hU₀_open.mem_nhds hρ₀_U₀, hU₁_open.mem_nhds hρ₀_U₁,
      hψ_tend.eventually (hΩ_open.mem_nhds hρ₀_Ω), hψ_root, hψ_lam_int, hψ_NE', hψ_PE',
      hx_uniq_min] with ρ hU0 hU1 hOm hKr hl hNE hPE huniq
    exact ⟨hU0, hU1, hOm, hKr.trans hK_root₀, hl, hNE, hPE, huniq⟩
  rcases _root_.mem_nhds_iff.1 hev_all with ⟨U, hU_sub, hU_open, hρ₀_U⟩
  have hx_eq_ψ : ∀ ρ ∈ U, (ψ ρ).1 = xE ρ := fun ρ hρ ↦ by
    obtain ⟨hU0, _, hOm, hKr, hl, hNE, hPE, huniq⟩ := hU_sub hρ
    have hρpos : 0 < ρ := hU₀_pos hU0
    have hstat_ψ := isPathStationary_of_pathSystemMap_eq_zero hρpos hpartEq hpartIn
      hNE hPE (fun j _ ↦ j.elim) (fun j _ ↦ j.elim)
      (fun e ↦ Ioo_subset_Icc_self (hl e)) (fun j ↦ j.1.elim) hKr
    have hg_diff_ψ : ∀ e, DifferentiableAt ℝ (P.eqCon e) (ψ ρ).1 := fun e ↦ by
      rcases hg_lin e with ⟨L, hL⟩; rw [show P.eqCon e = L from funext hL]; exact L.differentiableAt
    have hmin_ψ : IsMinOn
        (fun y ↦ P.obj y + ρ * ∑ e, |P.eqCon e y| + ρ * ∑ j, max 0 (P.ineqCon j y))
        Set.univ (ψ ρ).1 :=
      (isMinOn_penalized_iff_exists_isPathStationary hρpos.le hf_conv_P hg_conv hg_conc isEmptyElim
        ((hΩ_sub hOm).2.2.differentiableAt (by norm_num)) hg_diff_ψ isEmptyElim).2
        ⟨_, _, hstat_ψ⟩
    have hmin_raw : IsMinOn (fun z : TVEdge m n ⊕ Unit → ℝ ↦
        f (B *ᵥ z) + ρ * ∑ e : TVEdge m n, |z (Sum.inl e)|) Set.univ (ψ ρ).1.ofLp := by
      intro z _
      simpa [P, lassoConvProgram] using hmin_ψ (mem_univ (WithLp.toLp 2 z))
    exact WithLp.ofLp_injective _ ((huniq (ψ ρ).1.ofLp).1 hmin_raw)
  have hΦ_eq_ψ : ∀ ρ ∈ U, Φ ρ = ψ ρ := fun ρ hρ ↦ by
    obtain ⟨hU0, _, _, hKr, hl, hNE, hPE, _⟩ := hU_sub hρ
    have hρpos : 0 < ρ := hU₀_pos hU0
    have hxρ : (ψ ρ).1 = xE ρ := hx_eq_ψ ρ hρ
    have hstat_ψ := isPathStationary_of_pathSystemMap_eq_zero hρpos hpartEq hpartIn
      hNE hPE (fun j _ ↦ j.elim) (fun j _ ↦ j.elim)
      (fun e ↦ Ioo_subset_Icc_self (hl e)) (fun j ↦ j.1.elim) hKr
    let s_ψ : TVEdge m n → ℝ := fun e ↦
      if e ∈ N_E then -1 else if he : e ∈ Z then (ψ ρ).2.1 ⟨e, he⟩ / ρ else 1
    let t_ψ : Empty → ℝ := fun j ↦
      if j ∈ (∅ : Finset Empty) then 0
      else if hj : j ∈ (∅ : Finset Empty) then (ψ ρ).2.2 ⟨j, hj⟩ / ρ else 1
    have hstat_ψ' : IsPathStationary P.obj P.eqCon P.ineqCon ρ (xE ρ) s_ψ t_ψ := by
      rw [← hxρ]; exact hstat_ψ
    have hst_eq : s_ψ = s ρ ∧ t_ψ = t ρ := (hstU₀ ρ hU0).2 s_ψ t_ψ hstat_ψ'
    refine Prod.ext hxρ.symm (Prod.ext ?_ ?_)
    · ext e
      have hnotN : e.1 ∉ N_E := Finset.disjoint_right.1 hpartEq.1 e.2
      have hse : s_ψ e.1 = s ρ e.1 := congr_fun hst_eq.1 e.1
      simp only [s_ψ, hnotN, ↓reduceIte, e.2, ↓reduceDIte] at hse
      change ρ * s ρ e.1 = (ψ ρ).2.1 e
      rw [← hse, mul_div_cancel₀ _ hρpos.ne']
    · ext j; exact j.1.elim
  have hΦ_c1 : ContDiffOn ℝ 1 Φ U :=
    (hψ_c1.mono fun ρ hρ ↦ (hU_sub hρ).2.1).congr fun ρ hρ ↦ hΦ_eq_ψ ρ hρ
  have hxE_c1 : ContDiffOn ℝ 1 xE U :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (TVEdge m n ⊕ Unit)) _).contDiff.comp_contDiffOn
      hΦ_c1
  have hx_c1 : ContDiffOn ℝ 1 x U :=
    (EuclideanSpace.equiv (TVEdge m n ⊕ Unit) ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn
      hxE_c1
  let p23 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (TVEdge m n ⊕ Unit))
    ((↥Z → ℝ) × (↥(∅ : Finset Empty) → ℝ))
  let p2 := ContinuousLinearMap.fst ℝ (↥Z → ℝ) (↥(∅ : Finset Empty) → ℝ)
  have hlam_c1 : ContDiffOn ℝ 1 lam_s U :=
    p2.contDiff.comp_contDiffOn (p23.contDiff.comp_contDiffOn hΦ_c1)
  have hU_pos : U ⊆ Set.Ioi 0 := fun ρ hρ ↦ hU₀_pos (hU_sub hρ).1
  have hU_props : ∀ ρ ∈ U,
      zeroEqSet P.eqCon (xE ρ) = Z ∧
      negEqSet P.eqCon (xE ρ) = N_E ∧
      posEqSet P.eqCon (xE ρ) = P_E ∧
      (∀ e : ↥Z, lam_s ρ e ∈ Set.Ioo (-ρ) ρ) ∧
      ((tvPseudoinv m n)ᵀ *ᵥ
        (gradient φ (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ))).ofLp) +
        (fun j : TVEdge m n ⊕ Unit ↦ match j with
          | Sum.inl e => if h : e ∈ Z then lam_s ρ ⟨e, h⟩ else ρ * Real.sign (x ρ (Sum.inl e))
          | Sum.inr () => 0) = 0 := by
    intro ρ hρ
    obtain ⟨hU0, _, hOm, hKr, hl, hNE, hPE, _⟩ := hU_sub hρ
    have hρpos : 0 < ρ := hU₀_pos hU0
    have hxρ : (ψ ρ).1 = xE ρ := hx_eq_ψ ρ hρ
    have hΦψ : Φ ρ = ψ ρ := hΦ_eq_ψ ρ hρ
    rw [pathSystemMap_eq_zero_iff] at hKr
    rcases hKr with ⟨hgrad_sys, hgZ, _⟩
    have hgZ' : ∀ e ∈ Z, P.eqCon e (xE ρ) = 0 := fun e he ↦ hxρ ▸ hgZ ⟨e, he⟩
    have hNE' : ∀ e ∈ N_E, P.eqCon e (xE ρ) < 0 := fun e he ↦ hxρ ▸ hNE e he
    have hPE' : ∀ e ∈ P_E, 0 < P.eqCon e (xE ρ) := fun e he ↦ hxρ ▸ hPE e he
    have hmemEq : ∀ e : TVEdge m n, e ∈ N_E ∨ e ∈ Z ∨ e ∈ P_E := fun e ↦ by
      have hu : e ∈ (N_E ∪ Z) ∪ P_E := hpartEq.2.2 ▸ Finset.mem_univ e
      simpa only [Finset.mem_union, or_assoc] using hu
    have hZ_eq : zeroEqSet P.eqCon (xE ρ) = Z := by
      ext e; simp only [mem_zeroEqSet_iff]; constructor
      · intro h0; rcases hmemEq e with h1 | h2 | h3
        · exact absurd (hNE' e h1) (by linarith)
        · exact h2
        · exact absurd (hPE' e h3) (by linarith)
      · exact hgZ' e
    have hNE_eq : negEqSet P.eqCon (xE ρ) = N_E := by
      ext e; simp only [mem_negEqSet_iff]; constructor
      · intro hlt; rcases hmemEq e with h1 | h2 | h3
        · exact h1
        · exact absurd (hgZ' e h2) (ne_of_lt hlt)
        · exact absurd (hPE' e h3) (not_lt_of_gt hlt)
      · exact hNE' e
    have hPE_eq : posEqSet P.eqCon (xE ρ) = P_E := by
      ext e; simp only [mem_posEqSet_iff]; constructor
      · intro hgt; rcases hmemEq e with h1 | h2 | h3
        · exact absurd (hNE' e h1) (not_lt_of_gt hgt)
        · exact absurd (hgZ' e h2) (ne_of_gt hgt)
        · exact h3
      · exact hPE' e
    have hl' : ∀ e : ↥Z, lam_s ρ e ∈ Set.Ioo (-ρ) ρ := fun e ↦ by
      have heq_l : lam_s ρ e = (ψ ρ).2.1 e := congrArg (fun p : W ↦ p.2.1 e) hΦψ
      rw [heq_l]; exact hl e
    refine ⟨hZ_eq, hNE_eq, hPE_eq, hl', ?_⟩
    have hφ_diff : DifferentiableAt ℝ φ (nullSpaceReparam 0 B (xE ρ)) := by
      have heq_u : nullSpaceReparam 0 B (xE ρ) = WithLp.toLp 2 (B *ᵥ (ψ ρ).1.ofLp) := by
        rw [hxρ]; ext q; simp [nullSpaceReparam_apply, xE, B]
      rw [heq_u]
      exact (hΩ_sub hOm).2.1.differentiableAt (by norm_num)
    have hgrad_P : (gradient P.obj (xE ρ)).ofLp =
        Bᵀ *ᵥ (gradient φ (WithLp.toLp 2 (B *ᵥ x ρ))).ofLp := by
      rw [hP_obj_eq, gradient_comp_nullSpaceReparam (φ := φ) 0 B hφ_diff]
      congr 2; ext q; simp [nullSpaceReparam_apply, xE, B]
    have heq_grad : ∀ e : TVEdge m n, gradient (P.eqCon e) (xE ρ) =
        EuclideanSpace.single (Sum.inl e) (1 : ℝ) := fun e ↦ by
      have hfd : HasGradientAt (P.eqCon e) (EuclideanSpace.single (Sum.inl e) (1 : ℝ)) (xE ρ) := by
        rw [hasGradientAt_iff_hasFDerivAt]
        let L : EuclideanSpace ℝ (TVEdge m n ⊕ Unit) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl e)).comp
            (EuclideanSpace.equiv (TVEdge m n ⊕ Unit) ℝ).toContinuousLinearMap
        refine L.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
        simp [L, EuclideanSpace.single, PiLp.single_apply, RCLike.inner_apply]
      exact hfd.gradient
    have hKr' : gradient P.obj (xE ρ) + ρ • inactiveGradSumOn N_E P_E ∅ P.eqCon P.ineqCon (xE ρ) +
        (∑ i : ↥Z, lam_s ρ i • gradient (P.eqCon i.1) (xE ρ)) + 0 = 0 := by
      have h21 : (ψ ρ).2.1 = lam_s ρ := (congrArg (fun p : W ↦ p.2.1) hΦψ).symm
      have hempty_sum :
          ∑ j : ↥(∅ : Finset Empty), (ψ ρ).2.2 j • gradient (P.ineqCon j.1) (ψ ρ).1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ j.1.elim
      rw [hempty_sum] at hgrad_sys
      rw [hxρ, h21] at hgrad_sys
      exact hgrad_sys
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (TVEdge m n ⊕ Unit) ↦ v.ofLp j) hKr'
    simp only [add_zero, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_zero,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply, hgrad_P,
      inactiveGradSumOn_def, Finset.sum_empty, WithLp.ofLp_neg, Pi.neg_apply, heq_grad,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul] at hj ⊢
    rcases j with e | ⟨⟩
    · by_cases heZ : e ∈ Z
      · have hnotN : e ∉ N_E := Finset.disjoint_right.1 hpartEq.1 heZ
        have hnotP : e ∉ P_E := fun hp ↦
          Finset.disjoint_left.1 hpartEq.2.1 (Finset.mem_union_right _ heZ) hp
        have hsN :
            ∑ i ∈ N_E, (if Sum.inl e = (Sum.inl i : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : e ≠ i := fun h ↦ hnotN (h ▸ hi); simp [hne]
        have hsP :
            ∑ i ∈ P_E, (if Sum.inl e = (Sum.inl i : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : e ≠ i := fun h ↦ hnotP (h ▸ hi); simp [hne]
        have hsZ : ∑ i : ↥Z, lam_s ρ i *
            (if Sum.inl e = (Sum.inl i.1 : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) =
            lam_s ρ ⟨e, heZ⟩ := by
          rw [Finset.univ.sum_eq_single ⟨e, heZ⟩]
          · simp
          · intro b _ hb
            have hne : e ≠ b.1 := fun h ↦ hb (Subtype.ext h.symm); simp [hne]
          · simp
        rw [hsN, hsP, hsZ] at hj
        simp only [heZ, ↓reduceDIte]; linarith
      · have hsZ : ∑ i : ↥Z, lam_s ρ i *
            (if Sum.inl e = (Sum.inl i.1 : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hne : e ≠ i.1 := fun h ↦ heZ (h ▸ i.2); simp [hne]
        rcases hmemEq e with heN | heZ' | heP
        · have hnotP : e ∉ P_E := Finset.disjoint_left.1 hpartEq.2.1 (Finset.mem_union_left _ heN)
          have hsN : ∑ i ∈ N_E,
              (if Sum.inl e = (Sum.inl i : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single_of_mem e heN]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
          have hsP : ∑ i ∈ P_E,
              (if Sum.inl e = (Sum.inl i : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : e ≠ i := fun h ↦ hnotP (h ▸ hi); simp [hne]
          have hsign : Real.sign (x ρ (Sum.inl e)) = -1 :=
            Real.sign_of_neg (hNE' e heN)
          rw [hsN, hsP, hsZ] at hj
          simp only [heZ, ↓reduceDIte, hsign]; linarith
        · exact absurd heZ' heZ
        · have hnotN : e ∉ N_E := fun hn ↦
            Finset.disjoint_left.1 hpartEq.2.1 (Finset.mem_union_left _ hn) heP
          have hsN : ∑ i ∈ N_E,
              (if Sum.inl e = (Sum.inl i : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : e ≠ i := fun h ↦ hnotN (h ▸ hi); simp [hne]
          have hsP : ∑ i ∈ P_E,
              (if Sum.inl e = (Sum.inl i : TVEdge m n ⊕ Unit) then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single_of_mem e heP]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
          have hsign : Real.sign (x ρ (Sum.inl e)) = 1 :=
            Real.sign_of_pos (hPE' e heP)
          rw [hsN, hsP, hsZ] at hj
          simp only [heZ, ↓reduceDIte, hsign]; linarith
    · simp at hj ⊢; linarith
  have hx_diff₀ : DifferentiableAt ℝ x ρ₀ :=
    (hx_c1.differentiableOn one_ne_zero ρ₀ hρ₀_U).differentiableAt (hU_open.mem_nhds hρ₀_U)
  have hlam_diff₀ : DifferentiableAt ℝ lam_s ρ₀ :=
    (hlam_c1.differentiableOn one_ne_zero ρ₀ hρ₀_U).differentiableAt (hU_open.mem_nhds hρ₀_U)
  have hx_zero_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ e ∈ Z, x ρ (Sum.inl e) = 0 := by
    filter_upwards [hU_open.mem_nhds hρ₀_U] with ρ hρU e he
    have he0 : P.eqCon e (xE ρ) = 0 := mem_zeroEqSet_iff.1 ((hU_props ρ hρU).1.symm ▸ he)
    exact he0
  have hx_nz₀ : ∀ e : TVEdge m n, e ∉ Z → x ρ₀ (Sum.inl e) ≠ 0 := fun e he h0 ↦
    he (mem_zeroEqSet_iff.2 h0)
  have hstat_ev : ∀ᶠ ρ in 𝓝 ρ₀,
      ((tvPseudoinv m n)ᵀ *ᵥ
        (gradient φ (WithLp.toLp 2 (tvPseudoinv m n *ᵥ x ρ))).ofLp) +
        (fun j : TVEdge m n ⊕ Unit ↦ match j with
          | Sum.inl e => if h : e ∈ Z then lam_s ρ ⟨e, h⟩ else ρ * Real.sign (x ρ (Sum.inl e))
          | Sum.inr () => 0) = 0 := by
    filter_upwards [hU_open.mem_nhds hρ₀_U] with ρ hρU
    exact (hU_props ρ hρU).2.2.2.2
  have hode := hasDerivAt_lassoDirections_of_differentiable hf_c2 hx_diff₀ hlam_diff₀
    hx_zero_ev hx_nz₀ hstat_ev hunit
  exact ⟨U, lam_s, hU_open, hρ₀_U, hU_pos, hx_c1, hlam_c1, hU_props, hode.1, hode.2.1, hode.2.2⟩

/-- `ConvProgram` formulation of anisotropic TV denoising `min_u f(u) + ρ ‖D u‖₁`. -/
def denoiseConvProgram (m n : ℕ) (f : (Fin m × Fin n → ℝ) → ℝ) :
    ConvProgram (EuclideanSpace ℝ (Fin m × Fin n)) (TVEdge m n) Empty where
  obj u := f u.ofLp
  eqCon e u := (tvDiffMatrix m n *ᵥ u.ofLp) e
  ineqCon := isEmptyElim

theorem denoiseConvProgram_def (m n : ℕ) (f : (Fin m × Fin n → ℝ) → ℝ) :
    denoiseConvProgram m n f =
      ⟨fun u ↦ f u.ofLp, fun e u ↦ (tvDiffMatrix m n *ᵥ u.ofLp) e, isEmptyElim⟩ := rfl

private lemma denoiseConvProgram_eqCon_linear (m n : ℕ) (f : (Fin m × Fin n → ℝ) → ℝ)
    (e : TVEdge m n) :
    ∃ L : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ,
      ∀ u, (denoiseConvProgram m n f).eqCon e u = L u := by
  let L0 : EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (tvDiffMatrix m n *ᵥ u.ofLp) e
      map_add' := fun a b ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c a ↦ by simp [Matrix.mulVec_smul] }
  exact ⟨L0.toContinuousLinearMap, fun _ ↦ rfl⟩

/-- **Local `C¹` smoothness, active-set persistence, and path ODE for anisotropic TV denoising**:
when `f` is strictly convex, coercive, and `C²`, any primal minimizer path `u(ρ)` of
`denoiseAnisoObj f ρ` (and its lifted path `x(ρ) = V u(ρ)`) is `C¹` on an open neighborhood `U` of
`ρ₀ > 0`, preserves the active zero-difference set `Z` and signs on `U`, and satisfies the
exact-penalty path ODE via `solutionPath_hasDerivAt_ode`. -/
theorem denoiseConvProgram_hasDerivAt_ode {m n : ℕ}
    {f : (Fin m × Fin n → ℝ) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp))
    (hf_strict : StrictConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp))
    (hf_coerc : Tendsto (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
      (cocompact (EuclideanSpace ℝ (Fin m × Fin n))) atTop)
    {u : ℝ → Fin m × Fin n → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hf_c2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ f z.ofLp)
      (WithLp.toLp 2 (u ρ₀)))
    (hu_min : ∀ ρ > 0, IsMinOn (denoiseAnisoObj f ρ) Set.univ (u ρ))
    {s₀ : TVEdge m n → ℝ}
    (hstat₀ : IsPathStationary (denoiseConvProgram m n f).obj (denoiseConvProgram m n f).eqCon
      (denoiseConvProgram m n f).ineqCon ρ₀ (WithLp.toLp 2 (u ρ₀)) s₀ isEmptyElim)
    (hs₀_int : ∀ e ∈ zeroEqSet (denoiseConvProgram m n f).eqCon (WithLp.toLp 2 (u ρ₀)),
      s₀ e ∈ Set.Ioo (-1) 1)
    (hrank₀ : (activeJacMatrix (denoiseConvProgram m n f).eqCon
      (denoiseConvProgram m n f).ineqCon (WithLp.toLp 2 (u ρ₀))).HasFullRowRank)
    (hH_pd : (Optimization.hessianMatrix (fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ f z.ofLp)
      (WithLp.toLp 2 (u ρ₀))).PosDef) :
    let P := denoiseConvProgram m n f
    let uE : ℝ → EuclideanSpace ℝ (Fin m × Fin n) := fun r ↦ WithLp.toLp 2 (u r)
    let N_E := negEqSet P.eqCon (uE ρ₀)
    let Z_E := zeroEqSet P.eqCon (uE ρ₀)
    let P_E := posEqSet P.eqCon (uE ρ₀)
    ∃ U : Set ℝ, IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ContDiffOn ℝ 1 uE U ∧
      ContDiffOn ℝ 1 (fun r ↦ tvAugMatrix m n *ᵥ u r) U ∧
      ∃ s : ℝ → TVEdge m n → ℝ,
        (∀ ρ ∈ U, IsPathStationary P.obj P.eqCon P.ineqCon ρ (uE ρ) (s ρ) isEmptyElim ∧
          negEqSet P.eqCon (uE ρ) = N_E ∧ zeroEqSet P.eqCon (uE ρ) = Z_E ∧
          posEqSet P.eqCon (uE ρ) = P_E ∧
          HasDerivAt (fun r ↦ (uE r, fun e : ↥Z_E ↦ r * s r e.1,
              (isEmptyElim : ↥(∅ : Finset Empty) → ℝ)))
            (pathODERHS N_E Z_E P_E ∅ ∅ P.obj P.eqCon P.ineqCon ρ (uE ρ) isEmptyElim) ρ) ∧
        ContDiffOn ℝ 1 (fun r ↦ (uE r, fun e : ↥Z_E ↦ r * s r e.1,
          (isEmptyElim : ↥(∅ : Finset Empty) → ℝ))) U := by
  let _ := decEqTVEdge m n
  intro P uE N_E Z_E P_E
  have hg_lin : ∀ e : TVEdge m n, ∃ L : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ,
      ∀ z, P.eqCon e z = L z := fun e ↦ denoiseConvProgram_eqCon_linear m n f e
  have hP_conv : P.IsConvexProgram := by
    refine ⟨hf_conv, fun e ↦ ?_, isEmptyElim⟩
    rcases hg_lin e with ⟨L, hL⟩
    have heq : P.eqCon e = L := funext hL
    rw [heq]; exact ⟨L.toLinearMap.convexOn convex_univ, L.toLinearMap.concaveOn convex_univ⟩
  have hg_conc : ∀ e : TVEdge m n, ConcaveOn ℝ Set.univ (P.eqCon e) := fun e ↦ (hP_conv.2.1 e).2
  have hg_diff : ∀ e : TVEdge m n, DifferentiableAt ℝ (P.eqCon e) (uE ρ₀) := fun e ↦ by
    rcases hg_lin e with ⟨L, hL⟩
    have heq : P.eqCon e = L := funext hL
    rw [heq]; exact L.differentiableAt
  have hminE : ∀ ρ > 0, IsMinOn (P.exactPenalty ρ) Set.univ (uE ρ) := fun ρ hρ z _ ↦ by
    have hz := hu_min ρ hρ (mem_univ z.ofLp)
    change P.exactPenalty ρ (uE ρ) ≤ P.exactPenalty ρ z
    simpa [ConvProgram.exactPenalty_def, P, denoiseConvProgram, uE,
      denoiseAnisoObj_def, anisotropicTV_def] using hz
  have hZI_empty : zeroIneqSet P.ineqCon (uE ρ₀) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j _ ↦ j.elim
  have hPI_empty : posIneqSet P.ineqCon (uE ρ₀) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j _ ↦ j.elim
  have hJ₀ : IsUnit (pathJacobianMatrix (zeroEqSet P.eqCon (uE ρ₀))
      (zeroIneqSet P.ineqCon (uE ρ₀)) (posIneqSet P.ineqCon (uE ρ₀))
      P.obj P.eqCon P.ineqCon ρ₀ (uE ρ₀)
      (fun j : ↥(zeroIneqSet P.ineqCon (uE ρ₀)) ↦ ρ₀ * (isEmptyElim : Empty → ℝ) j.1)) := by
    rw [pathJacobianMatrix_def]
    refine Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank ?_ Matrix.PosSemidef.zero hrank₀
    rw [hZI_empty, hPI_empty]
    have hH_pd' : (Optimization.hessianMatrix P.obj (uE ρ₀)).PosDef := hH_pd
    simpa [pathHessianMatrix_def] using hH_pd'
  have hf_c2_P : ContDiffAt ℝ 2 P.obj (uE ρ₀) := hf_c2
  obtain ⟨U, hU_open, hρ₀_U, hU_pos, s, t, hU_prop, hΦ_c1⟩ :=
    solutionPath_hasDerivAt_ode hρ₀ hP_conv.1 (fun e ↦ (hP_conv.2.1 e).1) hg_conc hP_conv.2.2
      hf_c2_P hg_diff isEmptyElim
      (fun ρ hρ ↦ by
        have hc := P.isCoercive_exactPenalty_of_isCoercive_obj hρ.le hf_coerc
        rwa [ConvProgram.exactPenalty_def] at hc)
      (fun ρ hρ ↦ by
        have hs := P.strictConvexOn_exactPenalty_of_strictConvexOn hf_strict hP_conv.2.1
          hP_conv.2.2 hρ.le
        rwa [ConvProgram.exactPenalty_def] at hs)
      (fun ρ hρ ↦ by
        have hm := hminE ρ hρ
        rwa [ConvProgram.exactPenalty_def] at hm)
      hstat₀ hs₀_int (fun j _ ↦ j.elim) hJ₀
  have huE_c1 : ContDiffOn ℝ 1 uE U :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m × Fin n)) _).contDiff.comp_contDiffOn hΦ_c1
  let Vmap : EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] (TVEdge m n ⊕ Unit → ℝ) :=
    { toFun := fun z ↦ tvAugMatrix m n *ᵥ z.ofLp
      map_add' := fun a b ↦ by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun c a ↦ by ext j; simp [Matrix.mulVec_smul] }
  have hx_c1 : ContDiffOn ℝ 1 (fun r ↦ tvAugMatrix m n *ᵥ u r) U :=
    Vmap.toContinuousLinearMap.contDiff.comp_contDiffOn huE_c1
  refine ⟨U, hU_open, hρ₀_U, hU_pos, huE_c1, hx_c1, s, fun ρ hρ ↦ ?_, ?_⟩
  · have hp := hU_prop ρ hρ
    have hst_eq : t ρ = isEmptyElim := funext fun j ↦ j.elim
    refine ⟨hst_eq ▸ hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
    have hd := hp.2.2.2.2.2.2.2.2.2.2.2
    rw [hZI_empty, hPI_empty] at hd
    have hd' : HasDerivAt
        (fun r ↦ (uE r, fun e : ↥Z_E ↦ r * s r e.1, (isEmptyElim : ↥(∅ : Finset Empty) → ℝ)))
        (pathODERHS N_E Z_E P_E ∅ ∅ P.obj P.eqCon P.ineqCon ρ (uE ρ) fun j ↦ ρ * t ρ j.1) ρ :=
      hd.congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ j.1.elim)))
    convert hd' using 2
    ext j; exact j.1.elim
  · rw [hZI_empty] at hΦ_c1
    refine hΦ_c1.congr fun r _ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ j.1.elim))

end LassoDirectionsAndDenoiseODE

end arxiv_1201_3593

end Papers

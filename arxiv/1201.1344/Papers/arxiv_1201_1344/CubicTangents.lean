module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_1201_1344.ConicAndCurveInvariants
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Cubic Tangents, Flexes, Tangent Conics, and Residual Definitions

This module formalizes under standard Lean axioms the projective differential-algebraic theory of
nonsingular points, tangent lines, projective coordinate actions, cubic tangent residuals, flexes,
and curve tangency used in Section 4 of Zhongxuan Luo, *"An Invariant of Algebraic Curves from the
Pascal Theorem"*, `arXiv:1201.1344v1`.

## Main declarations

- **Gradients and directional derivatives**:
  `Papers.arxiv_1201_1344.gradPoly`, `gradPoly_smul`, `dotProduct_gradPoly_eq_mul_eval`,
  `gradPoly_linearSubst`, `coeff_restrictToLine_pred_one`, `coeff_restrictToLine_one_pred`.
- **Projective coordinate action**:
  `projAction`, `projAction_mk`, `projAction_inv_left`, `projAction_inv_right`,
  `projAction_injective`, `mem_dualLine_projAction_iff`, `isCollinear_projAction_iff`,
  `mem_curveZeroLocus_linearSubst_iff`, `restrictToLine_linearSubst`,
  `isLineIntersections_linearSubst_iff`.
- **Nonsingular points, tangent lines, residuals, flexes, and tangency**:
  `IsNonsingularPoint`, `isNonsingularPoint_mk_iff`, `isNonsingularPoint_linearSubst_iff`,
  `tangentLine`, `mem_dualLine_tangentLine`, `tangentLine_mk`, `tangentLine_linearSubst`,
  `conic_tangent_isLineIntersections`, `existsUnique_cubic_tangent_intersections`,
  `IsTangentResidual`, `IsCubicFlex`, `AreCurvesTangentAt`, `areCurvesTangentAt_linearSubst_iff`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section TangentsAndResiduals

variable {K : Type*} [Field K]

/-- Formal gradient vector `(∂F/∂X₀, ∂F/∂X₁, ∂F/∂X₂)` of a ternary polynomial `F` evaluated at
`v : Fin 3 → K`. -/
noncomputable def gradPoly (F : MvPolynomial (Fin 3) K) (v : Fin 3 → K) : Fin 3 → K :=
  fun i ↦ MvPolynomial.eval v (MvPolynomial.pderiv i F)

/-- Unfolding equation for `gradPoly`. -/
theorem gradPoly_def (F : MvPolynomial (Fin 3) K) (v : Fin 3 → K) :
    gradPoly F v = fun i ↦ MvPolynomial.eval v (MvPolynomial.pderiv i F) := by rfl

/-- Coordinate evaluation of `gradPoly`. -/
@[simp, grind =]
theorem gradPoly_apply (F : MvPolynomial (Fin 3) K) (v : Fin 3 → K) (i : Fin 3) :
    gradPoly F v i = MvPolynomial.eval v (MvPolynomial.pderiv i F) := by rfl

/-- Partial derivatives of a homogeneous degree-`n` polynomial (`n ≥ 1`) are homogeneous of degree
`n - 1`. -/
theorem isHomogeneous_pderiv {σ : Type*} {P : MvPolynomial σ K} {n : ℕ}
    (hP : P.IsHomogeneous n) (hn : 1 ≤ n) (i : σ) :
    (MvPolynomial.pderiv i P).IsHomogeneous (n - 1) := by
  classical
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum P.support _ (n - 1) fun s hs ↦ ?_
  rw [MvPolynomial.pderiv_monomial]
  by_cases hsi : s i = 0
  · simpa [hsi] using MvPolynomial.isHomogeneous_zero _ _ _
  · refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hdeg : s.degree = n := by
      simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using
        hP (MvPolynomial.mem_support_iff.mp hs)
    have hle : Finsupp.single i 1 ≤ s := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Finsupp.single_eq_of_ne hji]
    have hsum : (s - Finsupp.single i 1).degree + (Finsupp.single i 1).degree = s.degree := by
      rw [← map_add, tsub_add_cancel_of_le hle]
    simp only [Finsupp.degree_single] at hsum; omega

/-- Scaling covariance of `gradPoly` for a homogeneous polynomial of degree `n ≥ 1`. -/
theorem gradPoly_smul {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n) (hn : 1 ≤ n)
    (c : K) (v : Fin 3 → K) :
    gradPoly F (c • v) = c ^ (n - 1) • gradPoly F v := by
  ext i; simp only [gradPoly_apply, Pi.smul_apply, smul_eq_mul]
  exact (isHomogeneous_pderiv hF hn i).eval_smul c v

/-- Euler's homogeneous function identity for `gradPoly`:
`∑ i, v i * eval v (pderiv i F) = n * eval v F` for any homogeneous degree-`n` polynomial `F`. -/
theorem dotProduct_gradPoly_eq_mul_eval {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) (v : Fin 3 → K) :
    dotProduct v (gradPoly F v) = (n : K) * MvPolynomial.eval v F := by
  have hpoly : (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i F) = (n : K) • F := by
    classical
    conv_lhs => rw [F.as_sum]
    conv_rhs => rw [F.as_sum, Finset.smul_sum]
    simp_rw [map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp_rw [MvPolynomial.X_mul_pderiv_monomial, ← Finset.sum_smul]
    have hdeg : ∑ i : Fin 3, s i = n := by
      have hd := hF (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply] at hd; simpa [Finsupp.sum_fintype] using hd
    rw [hdeg, ← Nat.cast_smul_eq_nsmul K]
  simpa [dotProduct, gradPoly_apply, map_sum, map_mul, smul_eq_mul] using
    congrArg (MvPolynomial.eval v) hpoly

/-- Additivity of `gradPoly` in the polynomial argument. -/
theorem gradPoly_add (F G : MvPolynomial (Fin 3) K) (v : Fin 3 → K) :
    gradPoly (F + G) v = gradPoly F v + gradPoly G v := by
  ext i; simp [gradPoly_apply]

/-- Scalar multiplication rule for `gradPoly`. -/
theorem gradPoly_C_mul (c : K) (F : MvPolynomial (Fin 3) K) (v : Fin 3 → K) :
    gradPoly (MvPolynomial.C c * F) v = c • gradPoly F v := by
  ext i; simp [gradPoly_apply]

/-- Product rule for `gradPoly`. -/
theorem gradPoly_mul (F G : MvPolynomial (Fin 3) K) (v : Fin 3 → K) :
    gradPoly (F * G) v =
      MvPolynomial.eval v G • gradPoly F v + MvPolynomial.eval v F • gradPoly G v := by
  ext i
  simp only [gradPoly_apply, MvPolynomial.pderiv_mul, map_add, map_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- The gradient of the linear form `linePoly a` is the constant representative `a.rep`. -/
theorem gradPoly_linePoly (a : ℙ K (Fin 3 → K)) (v : Fin 3 → K) :
    gradPoly (linePoly a) v = a.rep := by
  ext i
  simp only [gradPoly_apply, linePoly_def, map_sum, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, mul_zero, map_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Chain rule for `gradPoly` under a linear change of coordinates `MvPolynomial.linearSubst M`. -/
theorem gradPoly_linearSubst (M : Matrix (Fin 3) (Fin 3) K) (F : MvPolynomial (Fin 3) K)
    (v : Fin 3 → K) :
    gradPoly (MvPolynomial.linearSubst M F) v = Mᵀ *ᵥ gradPoly F (M *ᵥ v) := by
  ext j
  simp only [gradPoly_apply, MvPolynomial.pderiv_linearSubst, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_linearSubst, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]

/-- Directional derivative identity on lines: for a homogeneous polynomial `F` of degree `n ≥ 1`,
the coefficient of `X₀^(n-1) * X₁` in `restrictToLine u v F` equals `dotProduct v (gradPoly F u)`.
-/
theorem coeff_restrictToLine_pred_one {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) (hn : 1 ≤ n) (u v : Fin 3 → K) :
    (restrictToLine u v F).coeff (Finsupp.single 0 (n - 1) + Finsupp.single 1 1) =
      dotProduct v (gradPoly F u) := by
  let P := restrictToLine u v F
  have hderiv_hom := isHomogeneous_pderiv (isHomogeneous_restrictToLine (u := u) (v := v) hF) hn 1
  have hcoeff : (MvPolynomial.pderiv (1 : Fin 2) P).coeff (Finsupp.single 0 (n - 1)) =
      P.coeff (Finsupp.single 0 (n - 1) + Finsupp.single 1 1) := by
    rw [MvPolynomial.coeff_pderiv]; simp
  have heval : (MvPolynomial.pderiv (1 : Fin 2) P).coeff (Finsupp.single 0 (n - 1)) =
      MvPolynomial.eval ![1, 0] (MvPolynomial.pderiv 1 P) := by
    rw [hderiv_hom.coeff_single_eq_eval 0,
      show (Pi.single 0 (1 : K) : Fin 2 → K) = ![1, 0] from by ext i; fin_cases i <;> simp]
  have hpderiv : MvPolynomial.pderiv (1 : Fin 2) P =
      ∑ i : Fin 3, restrictToLine u v (MvPolynomial.pderiv i F) * MvPolynomial.C (v i) := by
    dsimp only [P]; rw [restrictToLine_def, MvPolynomial.pderiv_aeval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← restrictToLine_def]; congr 1
    simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [← hcoeff, heval, hpderiv, map_sum]
  simp only [map_mul, eval_restrictToLine, one_smul, zero_smul, add_zero, MvPolynomial.eval_C,
    dotProduct, gradPoly_apply, mul_comm]

/-- Symmetric directional derivative identity on lines: for a homogeneous polynomial `F` of degree
`n ≥ 1`, the coefficient of `X₀ * X₁^(n-1)` in `restrictToLine u v F` equals
`dotProduct u (gradPoly F v)`. -/
theorem coeff_restrictToLine_one_pred {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) (hn : 1 ≤ n) (u v : Fin 3 → K) :
    (restrictToLine u v F).coeff (Finsupp.single 0 1 + Finsupp.single 1 (n - 1)) =
      dotProduct u (gradPoly F v) := by
  let P := restrictToLine u v F
  have hderiv_hom := isHomogeneous_pderiv (isHomogeneous_restrictToLine (u := u) (v := v) hF) hn 0
  have hcoeff : (MvPolynomial.pderiv (0 : Fin 2) P).coeff (Finsupp.single 1 (n - 1)) =
      P.coeff (Finsupp.single 0 1 + Finsupp.single 1 (n - 1)) := by
    rw [MvPolynomial.coeff_pderiv, add_comm]; simp
  have heval : (MvPolynomial.pderiv (0 : Fin 2) P).coeff (Finsupp.single 1 (n - 1)) =
      MvPolynomial.eval ![0, 1] (MvPolynomial.pderiv 0 P) := by
    rw [hderiv_hom.coeff_single_eq_eval 1,
      show (Pi.single 1 (1 : K) : Fin 2 → K) = ![0, 1] from by ext i; fin_cases i <;> simp]
  have hpderiv : MvPolynomial.pderiv (0 : Fin 2) P =
      ∑ i : Fin 3, restrictToLine u v (MvPolynomial.pderiv i F) * MvPolynomial.C (u i) := by
    dsimp only [P]; rw [restrictToLine_def, MvPolynomial.pderiv_aeval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← restrictToLine_def]; congr 1
    simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rw [← hcoeff, heval, hpderiv, map_sum]
  simp only [map_mul, eval_restrictToLine, zero_smul, one_smul, zero_add, MvPolynomial.eval_C,
    dotProduct, gradPoly_apply, mul_comm]

private lemma mulVec_ne_zero_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    {v : Fin 3 → K} (hv : v ≠ 0) : M *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
  have h1 := congrArg (M⁻¹ *ᵥ ·) h0
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1

private lemma det_inv_ne_zero {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) : M⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM

/-- Action of an invertible `3 × 3` matrix `M` (`M.det ≠ 0`) on `ℙ K (Fin 3 → K)`. -/
noncomputable def projAction (M : Matrix (Fin 3) (Fin 3) K) (hM : M.det ≠ 0)
    (p : ℙ K (Fin 3 → K)) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K (M *ᵥ p.rep) (mulVec_ne_zero_of_det_ne_zero hM p.rep_ne_zero)

/-- Unfolding equation for `projAction`. -/
theorem projAction_def (M : Matrix (Fin 3) (Fin 3) K) (hM : M.det ≠ 0) (p : ℙ K (Fin 3 → K))
    (hp : M *ᵥ p.rep ≠ 0) :
    projAction M hM p = Projectivization.mk K (M *ᵥ p.rep) hp := by rfl

/-- Explicit representative formula for `projAction` on `Projectivization.mk`. -/
theorem projAction_mk (M : Matrix (Fin 3) (Fin 3) K) (hM : M.det ≠ 0) {v : Fin 3 → K}
    (hv : v ≠ 0) (hMv : M *ᵥ v ≠ 0) :
    projAction M hM (Projectivization.mk K v hv) = Projectivization.mk K (M *ᵥ v) hMv := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [projAction_def M hM _
      (mulVec_ne_zero_of_det_ne_zero hM (Projectivization.mk K v hv).rep_ne_zero),
    Projectivization.mk_eq_mk_iff']
  exact ⟨(c : K), by rw [← hc, Units.smul_def, Matrix.mulVec_smul]⟩

/-- Left inverse cancellation for `projAction` using `M⁻¹`. -/
theorem projAction_inv_left {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (hMinv : M⁻¹.det ≠ 0) (p : ℙ K (Fin 3 → K)) :
    projAction M⁻¹ hMinv (projAction M hM p) = p := by
  have hMp := mulVec_ne_zero_of_det_ne_zero hM p.rep_ne_zero
  rw [projAction_def M hM p hMp, projAction_mk M⁻¹ hMinv hMp
      (mulVec_ne_zero_of_det_ne_zero hMinv hMp)]
  conv_rhs => rw [← p.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by
    rw [one_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit, Matrix.one_mulVec]⟩

/-- Right inverse cancellation for `projAction` using `M⁻¹`. -/
theorem projAction_inv_right {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (hMinv : M⁻¹.det ≠ 0) (p : ℙ K (Fin 3 → K)) :
    projAction M hM (projAction M⁻¹ hMinv p) = p := by
  have hMp := mulVec_ne_zero_of_det_ne_zero hMinv p.rep_ne_zero
  rw [projAction_def M⁻¹ hMinv p hMp, projAction_mk M hM hMp
      (mulVec_ne_zero_of_det_ne_zero hM hMp)]
  conv_rhs => rw [← p.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by
    rw [one_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.isUnit, Matrix.one_mulVec]⟩

/-- `projAction M hM` is injective for every invertible matrix `M`. -/
theorem projAction_injective {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) :
    Function.Injective (projAction M hM) := fun p q hpq ↦ by
  have h1 := congrArg (projAction M⁻¹ (det_inv_ne_zero hM)) hpq
  rwa [projAction_inv_left, projAction_inv_left] at h1

/-- Point-line duality covariance under `projAction`: `M · p ∈ dualLine l ↔ p ∈ dualLine (Mᵀ · l)`.
-/
theorem mem_dualLine_projAction_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (hMt : Mᵀ.det ≠ 0) {p l : ℙ K (Fin 3 → K)} :
    projAction M hM p ∈ dualLine l ↔ p ∈ dualLine (projAction Mᵀ hMt l) := by
  rw [projAction_def M hM p (mulVec_ne_zero_of_det_ne_zero hM p.rep_ne_zero),
    projAction_def Mᵀ hMt l (mulVec_ne_zero_of_det_ne_zero hMt l.rep_ne_zero),
    mk_mem_dualLine_iff, mem_dualLine_mk_iff, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Collinearity of three points is invariant under `projAction M hM`. -/
theorem isCollinear_projAction_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    {p₁ p₂ p₃ : ℙ K (Fin 3 → K)} :
    Projectivization.IsCollinear
        ({projAction M hM p₁, projAction M hM p₂, projAction M hM p₃} :
          Set (ℙ K (Fin 3 → K))) ↔
      Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))) := by
  rw [projAction_def M hM p₁ (mulVec_ne_zero_of_det_ne_zero hM p₁.rep_ne_zero),
    projAction_def M hM p₂ (mulVec_ne_zero_of_det_ne_zero hM p₂.rep_ne_zero),
    projAction_def M hM p₃ (mulVec_ne_zero_of_det_ne_zero hM p₃.rep_ne_zero),
    isCollinear_triple_mk_iff, isCollinear_triple_iff_det_eq_zero]
  have hmul : Matrix.of ![M *ᵥ p₁.rep, M *ᵥ p₂.rep, M *ᵥ p₃.rep] =
      Matrix.of ![p₁.rep, p₂.rep, p₃.rep] * Mᵀ := by
    ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_eq_zero, or_iff_left hM]

/-- Curve zero-locus covariance under `MvPolynomial.linearSubst M`. -/
theorem mem_curveZeroLocus_linearSubst_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n) {p : ℙ K (Fin 3 → K)} :
    p ∈ curveZeroLocus (MvPolynomial.linearSubst M F) ↔
      projAction M hM p ∈ curveZeroLocus F := by
  rw [mem_curveZeroLocus_iff_eval_rep (hF.linearSubst M),
    projAction_def M hM p (mulVec_ne_zero_of_det_ne_zero hM p.rep_ne_zero),
    mem_curveZeroLocus_mk_iff hF, MvPolynomial.eval_linearSubst]

/-- `restrictToLine` commutes with `MvPolynomial.linearSubst M` by acting on the spanning vectors.
-/
theorem restrictToLine_linearSubst (M : Matrix (Fin 3) (Fin 3) K) (u v : Fin 3 → K)
    (F : MvPolynomial (Fin 3) K) :
    restrictToLine u v (MvPolynomial.linearSubst M F) =
      restrictToLine (M *ᵥ u) (M *ᵥ v) F := by
  rw [restrictToLine_def, restrictToLine_def]
  let f : Fin 3 → MvPolynomial (Fin 2) K :=
    fun m ↦ MvPolynomial.C (u m) * MvPolynomial.X 0 + MvPolynomial.C (v m) * MvPolynomial.X 1
  change ((MvPolynomial.aeval f).comp (MvPolynomial.linearSubst M)) F = _
  refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun k ↦ ?_)) F
  rw [AlgHom.comp_apply, MvPolynomial.linearSubst_X, MvPolynomial.aeval_X, map_sum]
  calc ∑ j : Fin 3, MvPolynomial.aeval f (MvPolynomial.C (M k j) * MvPolynomial.X j)
      = ∑ j : Fin 3, (MvPolynomial.C (M k j * u j) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (M k j * v j) * MvPolynomial.X 1) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
          simp only [f, mul_add, ← mul_assoc, ← map_mul]
    _ = MvPolynomial.C ((M *ᵥ u) k) * MvPolynomial.X 0 +
          MvPolynomial.C ((M *ᵥ v) k) * MvPolynomial.X 1 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum]; rfl

private lemma isLineIntersections_of_linearSubst {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (hMt : Mᵀ.det ≠ 0) {l : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K} {n : ℕ}
    {p : Fin n → ℙ K (Fin 3 → K)}
    (hi : IsLineIntersections (projAction Mᵀ hMt l) (MvPolynomial.linearSubst M F) p) :
    IsLineIntersections l F (fun i ↦ projAction M hM (p i)) := by
  rw [isLineIntersections_iff_exists_basis] at hi ⊢
  obtain ⟨hmem, u₀, v₀, hu₀, hv₀, huv₀, hl₀, c, α, β, hne, hc, hp_eq, hfac⟩ := hi
  have hMu := mulVec_ne_zero_of_det_ne_zero hM hu₀
  have hMv := mulVec_ne_zero_of_det_ne_zero hM hv₀
  have hMuv : Projectivization.mk K (M *ᵥ u₀) hMu ≠ Projectivization.mk K (M *ᵥ v₀) hMv := by
    rw [← projAction_mk M hM hu₀ hMu, ← projAction_mk M hM hv₀ hMv]
    exact (projAction_injective hM).ne huv₀
  have hMu_mem : Projectivization.mk K (M *ᵥ u₀) hMu ∈ dualLine l := by
    rw [← projAction_mk M hM hu₀ hMu, mem_dualLine_projAction_iff hM hMt, hl₀]
    exact left_mem_dualLine_joinLine huv₀
  have hMv_mem : Projectivization.mk K (M *ᵥ v₀) hMv ∈ dualLine l := by
    rw [← projAction_mk M hM hv₀ hMv, mem_dualLine_projAction_iff hM hMt, hl₀]
    exact right_mem_dualLine_joinLine huv₀
  have hl' : l = joinLine hMuv := eq_joinLine_of_mem hMuv hMu_mem hMv_mem
  have hne' : ∀ i, α i • (M *ᵥ u₀) + β i • (M *ᵥ v₀) ≠ 0 := fun i ↦ by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    exact mulVec_ne_zero_of_det_ne_zero hM (hne i)
  refine ⟨fun i ↦ (mem_dualLine_projAction_iff hM hMt).mpr (hmem i),
    M *ᵥ u₀, M *ᵥ v₀, hMu, hMv, hMuv, hl', c, α, β, hne', hc, fun i ↦ ?_, ?_⟩
  · rw [hp_eq i, projAction_mk M hM (hne i) (mulVec_ne_zero_of_det_ne_zero hM (hne i)),
      Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]⟩
  · rwa [← restrictToLine_linearSubst]

/-- Multiplicity-aware line intersections are covariant under invertible `M`. -/
theorem isLineIntersections_linearSubst_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (hMt : Mᵀ.det ≠ 0) {l : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K} {n : ℕ}
    {p : Fin n → ℙ K (Fin 3 → K)} :
    IsLineIntersections (projAction Mᵀ hMt l) (MvPolynomial.linearSubst M F) p ↔
      IsLineIntersections l F (fun i ↦ projAction M hM (p i)) := by
  refine ⟨isLineIntersections_of_linearSubst hM hMt, fun hi ↦ ?_⟩
  obtain ⟨N, hN, hMN, hNM⟩ :
      ∃ (N : Matrix (Fin 3) (Fin 3) K), N.det ≠ 0 ∧ M * N = 1 ∧ N * M = 1 :=
    ⟨M⁻¹, det_inv_ne_zero hM, Matrix.mul_nonsing_inv M hM.isUnit,
      Matrix.nonsing_inv_mul M hM.isUnit⟩
  have hNt : Nᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hl_back : l = projAction Nᵀ hNt (projAction Mᵀ hMt l) := by
    have h1 := mulVec_ne_zero_of_det_ne_zero hMt l.rep_ne_zero
    rw [projAction_def Mᵀ hMt l h1, projAction_mk Nᵀ hNt h1 (mulVec_ne_zero_of_det_ne_zero hNt h1)]
    conv_lhs => rw [← l.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by
      rw [one_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMN, Matrix.transpose_one,
        Matrix.one_mulVec]⟩
  have hF_back : F = MvPolynomial.linearSubst N (MvPolynomial.linearSubst M F) := by
    rw [← MvPolynomial.linearSubst_mul_apply, hMN, MvPolynomial.linearSubst_one, AlgHom.id_apply]
  have hres := isLineIntersections_of_linearSubst hN hNt (hl_back ▸ hF_back ▸ hi)
  have hp_eq : (fun i ↦ projAction N hN (projAction M hM (p i))) = p := funext fun i ↦ by
    have h1 := mulVec_ne_zero_of_det_ne_zero hM (p i).rep_ne_zero
    rw [projAction_def M hM (p i) h1, projAction_mk N hN h1 (mulVec_ne_zero_of_det_ne_zero hN h1)]
    conv_rhs => rw [← (p i).mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by
      rw [one_smul, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]⟩
  rwa [hp_eq] at hres

/-- A projective point `p` is a nonsingular point of the plane curve `F` if `p` lies on
`curveZeroLocus F` and the gradient `gradPoly F p.rep` is nonzero. -/
@[expose] def IsNonsingularPoint (F : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K)) : Prop :=
  p ∈ curveZeroLocus F ∧ gradPoly F p.rep ≠ 0

/-- Unfolding equation for `IsNonsingularPoint`. -/
theorem isNonsingularPoint_def (F : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    IsNonsingularPoint F p = (p ∈ curveZeroLocus F ∧ gradPoly F p.rep ≠ 0) := rfl

/-- Equivalence unfolding `IsNonsingularPoint`. -/
@[simp, grind =]
theorem isNonsingularPoint_iff {F : MvPolynomial (Fin 3) K} {p : ℙ K (Fin 3 → K)} :
    IsNonsingularPoint F p ↔ p ∈ curveZeroLocus F ∧ gradPoly F p.rep ≠ 0 := Iff.rfl

/-- Representative-independent criterion for `IsNonsingularPoint` on a homogeneous polynomial
`F` of degree `n ≥ 1`. -/
theorem isNonsingularPoint_mk_iff {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) (hn : 1 ≤ n) {v : Fin 3 → K} (hv : v ≠ 0) :
    IsNonsingularPoint F (Projectivization.mk K v hv) ↔
      MvPolynomial.eval v F = 0 ∧ gradPoly F v ≠ 0 := by
  rw [isNonsingularPoint_iff, mem_curveZeroLocus_mk_iff hF hv]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  refine and_congr_right fun _ ↦ ?_
  rw [← hc, Units.smul_def, gradPoly_smul hF hn, smul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pow_ne_zero _ c.ne_zero, h⟩⟩

/-- Scaling `F` by a nonzero constant preserves `IsNonsingularPoint`. -/
theorem isNonsingularPoint_C_mul_iff {F : MvPolynomial (Fin 3) K} {c : K} (hc : c ≠ 0)
    {p : ℙ K (Fin 3 → K)} :
    IsNonsingularPoint (MvPolynomial.C c * F) p ↔ IsNonsingularPoint F p := by
  rw [isNonsingularPoint_iff, isNonsingularPoint_iff, curveZeroLocus_C_mul F hc, gradPoly_C_mul,
    smul_ne_zero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩

/-- Covariance of `IsNonsingularPoint` under an invertible linear coordinate substitution `M`. -/
theorem isNonsingularPoint_linearSubst_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n) (hn : 1 ≤ n)
    {p : ℙ K (Fin 3 → K)} :
    IsNonsingularPoint (MvPolynomial.linearSubst M F) p ↔
      IsNonsingularPoint F (projAction M hM p) := by
  rw [isNonsingularPoint_iff, mem_curveZeroLocus_linearSubst_iff hM hF,
    projAction_def M hM p (mulVec_ne_zero_of_det_ne_zero hM p.rep_ne_zero),
    isNonsingularPoint_mk_iff hF hn, mem_curveZeroLocus_mk_iff hF, gradPoly_linearSubst]
  have hMt : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  exact and_congr_right fun _ ↦ ⟨fun h h0 ↦ h (by simp [h0]), mulVec_ne_zero_of_det_ne_zero hMt⟩

/-- The projective tangent line to the curve `F` at a nonsingular point `p`, represented in dual
homogeneous coordinates by `gradPoly F p.rep`. -/
noncomputable def tangentLine (F : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K))
    (hp : IsNonsingularPoint F p) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K (gradPoly F p.rep) hp.2

/-- Unfolding equation for `tangentLine`. -/
theorem tangentLine_def (F : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K))
    (hp : IsNonsingularPoint F p) :
    tangentLine F p hp = Projectivization.mk K (gradPoly F p.rep) hp.2 := by rfl

/-- Every nonsingular point `p` of a homogeneous curve `F` lies on its tangent line
`tangentLine F p hp`. -/
theorem mem_dualLine_tangentLine {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    {p : ℙ K (Fin 3 → K)} (hp : IsNonsingularPoint F p) :
    p ∈ dualLine (tangentLine F p hp) := by
  rw [tangentLine_def, mem_dualLine_mk_iff, dotProduct_comm,
    dotProduct_gradPoly_eq_mul_eval hF, (mem_curveZeroLocus_iff_eval_rep hF).mp hp.1, mul_zero]

/-- Representative-independent formula for `tangentLine` on `Projectivization.mk K v hv`. -/
theorem tangentLine_mk {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n) (hn : 1 ≤ n)
    {v : Fin 3 → K} (hv : v ≠ 0) (hp : IsNonsingularPoint F (Projectivization.mk K v hv)) :
    tangentLine F (Projectivization.mk K v hv) hp =
      Projectivization.mk K (gradPoly F v) ((isNonsingularPoint_mk_iff hF hn hv).mp hp).2 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [tangentLine_def, Projectivization.mk_eq_mk_iff']
  exact ⟨(c : K) ^ (n - 1), by rw [← hc, Units.smul_def, gradPoly_smul hF hn]⟩

/-- Scaling `F` by a constant preserves `tangentLine` at any point nonsingular for both curves. -/
theorem tangentLine_C_mul {F : MvPolynomial (Fin 3) K} {c : K} {p : ℙ K (Fin 3 → K)}
    (hp : IsNonsingularPoint F p) (hp' : IsNonsingularPoint (MvPolynomial.C c * F) p) :
    tangentLine (MvPolynomial.C c * F) p hp' = tangentLine F p hp := by
  rw [tangentLine_def, tangentLine_def, Projectivization.mk_eq_mk_iff']
  exact ⟨c, (gradPoly_C_mul c F p.rep).symm⟩

/-- Covariance of `tangentLine` under an invertible linear coordinate substitution `M`. -/
theorem tangentLine_linearSubst {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (hMt : Mᵀ.det ≠ 0) {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n) (hn : 1 ≤ n)
    {p : ℙ K (Fin 3 → K)} (hpG : IsNonsingularPoint (MvPolynomial.linearSubst M F) p)
    (hpF : IsNonsingularPoint F (projAction M hM p)) :
    tangentLine (MvPolynomial.linearSubst M F) p hpG =
      projAction Mᵀ hMt (tangentLine F (projAction M hM p) hpF) := by
  have hMp := mulVec_ne_zero_of_det_ne_zero hM p.rep_ne_zero
  have hpF' : IsNonsingularPoint F (Projectivization.mk K (M *ᵥ p.rep) hMp) := by
    rwa [← projAction_def M hM p hMp]
  have hgrad := ((isNonsingularPoint_mk_iff hF hn hMp).mp hpF').2
  have htg : tangentLine F (projAction M hM p) hpF =
      Projectivization.mk K (gradPoly F (M *ᵥ p.rep)) hgrad := by
    simpa only [projAction_def M hM p hMp] using tangentLine_mk hF hn hMp hpF'
  rw [tangentLine_def, htg, projAction_mk Mᵀ hMt hgrad (mulVec_ne_zero_of_det_ne_zero hMt hgrad),
    Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, gradPoly_linearSubst]⟩

/-- Every point `p` on a projective line `a` can be paired with another point on `a` to form a
basis spanning `a`. -/
theorem exists_basis_with_point {a p : ℙ K (Fin 3 → K)} (hpa : p ∈ dualLine a) :
    ∃ (v : Fin 3 → K) (hv : v ≠ 0)
      (hpv : Projectivization.mk K p.rep p.rep_ne_zero ≠ Projectivization.mk K v hv),
      a = joinLine hpv := by
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀, ha₀⟩ := exists_joinLine_eq a
  by_cases hpu : p = Projectivization.mk K u₀ hu₀
  · have hpv : Projectivization.mk K p.rep p.rep_ne_zero ≠ Projectivization.mk K v₀ hv₀ := by
      rw [Projectivization.mk_rep, hpu]; exact huv₀
    exact ⟨v₀, hv₀, hpv, eq_joinLine_of_mem hpv
      (by simpa [Projectivization.mk_rep] using hpa) (ha₀ ▸ right_mem_dualLine_joinLine huv₀)⟩
  · have hpu' : Projectivization.mk K p.rep p.rep_ne_zero ≠ Projectivization.mk K u₀ hu₀ := by
      rwa [Projectivization.mk_rep]
    exact ⟨u₀, hu₀, hpu', eq_joinLine_of_mem hpu'
      (by simpa [Projectivization.mk_rep] using hpa) (ha₀ ▸ left_mem_dualLine_joinLine huv₀)⟩

private lemma finTwo_homog_deg {P : MvPolynomial (Fin 2) K} {n : ℕ}
    (hP : P.IsHomogeneous n) {s : Fin 2 →₀ ℕ} (hs : s ∈ P.support) : s 0 + s 1 = n := by
  have hd := hP (MvPolynomial.mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hd
  simpa using hd

private lemma finTwo_monomial_eq (c : K) (a b : ℕ) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]

private lemma finTwo_deg2_of_vanish {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous 2)
    (h20 : P.coeff (Finsupp.single 0 2) = 0)
    (h11 : P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0) :
    P = MvPolynomial.C (P.coeff (Finsupp.single 1 2)) * MvPolynomial.X 1 ^ 2 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_eq_single (Finsupp.single 1 2)]
  · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  · intro s hs hne
    have hdeg := finTwo_homog_deg hP hs
    have h0 : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by omega
    rcases h0 with h | h | h
    · exact (hne (by ext i; fin_cases i <;> simp [h]; omega)).elim
    · have hseq : s = Finsupp.single 0 1 + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp [h]; omega
      exact (MvPolynomial.mem_support_iff.mp hs (hseq ▸ h11)).elim
    · have hseq : s = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [h]; omega
      exact (MvPolynomial.mem_support_iff.mp hs (hseq ▸ h20)).elim
  · intro hnot; rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]

/-- A homogeneous binary cubic whose `X₀^3` and `X₀^2 X₁` coefficients vanish factors through
`X₁^2`. -/
theorem finTwo_deg3_of_vanish {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous 3)
    (h30 : P.coeff (Finsupp.single 0 3) = 0)
    (h21 : P.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 0) :
    P = MvPolynomial.C (P.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
        MvPolynomial.C (P.coeff (Finsupp.single 1 3)) * MvPolynomial.X 1 ^ 3 := by
  classical
  let s12 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  let s03 : Fin 2 →₀ ℕ := Finsupp.single 1 3
  have hsub : P.support ⊆ {s12, s03} := fun s hs ↦ by
    have hdeg := finTwo_homog_deg hP hs
    have h0 : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 ∨ s 0 = 3 := by omega
    rcases h0 with h | h | h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
        (by ext i; fin_cases i <;> simp [s03, h]; omega))
    · exact Finset.mem_insert.mpr (Or.inl
        (by ext i; fin_cases i <;> simp [s12, h]; omega))
    · have hseq : s = Finsupp.single 0 2 + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp [h]; omega
      exact (MvPolynomial.mem_support_iff.mp hs (hseq ▸ h21)).elim
    · have hseq : s = Finsupp.single 0 3 := by ext i; fin_cases i <;> simp [h]; omega
      exact (MvPolynomial.mem_support_iff.mp hs (hseq ▸ h30)).elim
  have hne : s12 ≠ s03 := fun h ↦ by have := DFunLike.congr_fun h 0; simp [s12, s03] at this
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_subset hsub (fun s _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns]),
    Finset.sum_pair hne, finTwo_monomial_eq, pow_one]
  congr 1
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]

/-- Multiplicity-2 tangency for conics: if `p` is a nonsingular point of a conic `Q` whose tangent
line `l` is not a component of `Q`, then `l` meets `Q` with multiplicity `2` at `p`. -/
theorem conic_tangent_isLineIntersections {Q : MvPolynomial (Fin 3) K} (hQ : Q.IsHomogeneous 2)
    {p : ℙ K (Fin 3 → K)} (hp : IsNonsingularPoint Q p)
    (hnl : ¬ IsLineComponent (tangentLine Q p hp) Q) :
    IsLineIntersections (tangentLine Q p hp) Q ![p, p] := by
  let l := tangentLine Q p hp
  have hnl' : ¬ IsLineComponent l Q := hnl
  have hpl : p ∈ dualLine l := mem_dualLine_tangentLine hQ hp
  obtain ⟨v, hv, hpv, hl⟩ := exists_basis_with_point hpl
  have hP0 : restrictToLine p.rep v Q ≠ 0 := fun h0 ↦
    hnl' (hl ▸ (restrictToLine_eq_zero_iff_isLineComponent p.rep_ne_zero hv hpv Q).mp h0)
  have h20 : (restrictToLine p.rep v Q).coeff (Finsupp.single 0 2) = 0 := by
    rw [coeff_X0_pow_restrictToLine hQ, (mem_curveZeroLocus_iff_eval_rep hQ).mp hp.1]
  have hv_mem : Projectivization.mk K v hv ∈ dualLine l := hl ▸ right_mem_dualLine_joinLine hpv
  have h11 : (restrictToLine p.rep v Q).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
    rw [coeff_restrictToLine_pred_one hQ (by decide : 1 ≤ 2), dotProduct_comm]
    exact (mk_mem_dualLine_mk_iff hp.2 hv).mp hv_mem
  have hPeq := finTwo_deg2_of_vanish (isHomogeneous_restrictToLine (u := p.rep) (v := v) hQ) h20 h11
  set c := (restrictToLine p.rep v Q).coeff (Finsupp.single 1 2)
  have hc : c ≠ 0 := fun h0 ↦ hP0 (by rw [hPeq, h0, map_zero, zero_mul])
  refine isLineIntersections_iff_exists_basis.mpr
    ⟨fun i ↦ by fin_cases i <;> exact hpl, p.rep, v, p.rep_ne_zero, hv, hpv, hl,
      c, ![1, 1], ![0, 0], fun i ↦ by fin_cases i <;> simpa using p.rep_ne_zero, hc,
      fun i ↦ by fin_cases i <;> simp [Projectivization.mk_rep], ?_⟩
  rw [hPeq, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul, map_one, one_mul,
    zero_sub]; ring

/-- Existence and uniqueness of the tangent residual for cubics: if `p` is a nonsingular point of a
cubic `F` whose tangent line `l` is not a component of `F`, then there exists a unique point `q`
satisfying `IsLineIntersections l F ![p, p, q]`. -/
theorem existsUnique_cubic_tangent_intersections {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) {p : ℙ K (Fin 3 → K)} (hp : IsNonsingularPoint F p)
    (hnl : ¬ IsLineComponent (tangentLine F p hp) F) :
    ∃! q : ℙ K (Fin 3 → K), IsLineIntersections (tangentLine F p hp) F ![p, p, q] := by
  let l := tangentLine F p hp
  have hnl' : ¬ IsLineComponent l F := hnl
  have hpl : p ∈ dualLine l := mem_dualLine_tangentLine hF hp
  obtain ⟨v, hv, hpv, hl⟩ := exists_basis_with_point hpl
  have hP0 : restrictToLine p.rep v F ≠ 0 := fun h0 ↦
    hnl' (hl ▸ (restrictToLine_eq_zero_iff_isLineComponent p.rep_ne_zero hv hpv F).mp h0)
  have h30 : (restrictToLine p.rep v F).coeff (Finsupp.single 0 3) = 0 := by
    rw [coeff_X0_pow_restrictToLine hF, (mem_curveZeroLocus_iff_eval_rep hF).mp hp.1]
  have hv_mem : Projectivization.mk K v hv ∈ dualLine l := hl ▸ right_mem_dualLine_joinLine hpv
  have h21 : (restrictToLine p.rep v F).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
    rw [coeff_restrictToLine_pred_one hF (by decide : 1 ≤ 3), dotProduct_comm]
    exact (mk_mem_dualLine_mk_iff hp.2 hv).mp hv_mem
  have hPeq := finTwo_deg3_of_vanish (isHomogeneous_restrictToLine (u := p.rep) (v := v) hF) h30 h21
  set a := (restrictToLine p.rep v F).coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
  set b := (restrictToLine p.rep v F).coeff (Finsupp.single 1 3)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0; exact hP0 (by rw [hPeq, h0.1, h0.2]; simp)
  have hli : LinearIndependent K ![p.rep, v] := by
    rw [LinearIndependent.pair_iff' p.rep_ne_zero]
    intro t ht; apply hpv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
  have hqne : (-b) • p.rep + a • v ≠ 0 := fun h0 ↦ by
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![-b, a]
      (by simpa [Fin.sum_univ_two] using h0)
    rcases hab with ha | hb
    · exact ha (hcoeff 1)
    · exact hb (neg_eq_zero.mp (hcoeff 0))
  let q := Projectivization.mk K ((-b) • p.rep + a • v) hqne
  have hql : q ∈ dualLine l := by
    have hp_sub : p.rep ∈ (dualLine l).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ p.rep_ne_zero).mpr
        (by simpa [Projectivization.mk_rep] using hpl)
    have hv_sub : v ∈ (dualLine l).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ hv).mpr hv_mem
    exact (Projectivization.Subspace.mem_submodule_iff _ hqne).mp
      ((dualLine l).submodule.add_mem ((dualLine l).submodule.smul_mem _ hp_sub)
        ((dualLine l).submodule.smul_mem _ hv_sub))
  refine ⟨q, ?_, ?_⟩
  · refine isLineIntersections_iff_exists_basis.mpr
      ⟨fun i ↦ by fin_cases i <;> [exact hpl; exact hpl; exact hql],
        p.rep, v, p.rep_ne_zero, hv, hpv, hl, 1, ![1, 1, -b], ![0, 0, a],
        fun i ↦ by fin_cases i <;> [simpa using p.rep_ne_zero;
          simpa using p.rep_ne_zero; exact hqne],
        one_ne_zero, fun i ↦ by fin_cases i <;> simp [Projectivization.mk_rep, q], ?_⟩
    rw [hPeq, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul,
      map_one, one_mul, zero_sub, map_neg]; ring
  · intro q' hq'
    obtain ⟨c', α', β', hne', hc', hpeq', hfac'⟩ := hq'.2 p.rep v p.rep_ne_zero hv hpv hl
    have hβ_zero : ∀ j : Fin 3, ![p, p, q'] j = p → β' j = 0 ∧ α' j ≠ 0 := fun j hj ↦ by
      have heq := hpeq' j; rw [hj] at heq
      conv_lhs at heq => rw [← p.mk_rep]
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
      have h0 : (t * α' j - 1) • p.rep + (t * β' j) • v = 0 := by
        have ht' : t • (α' j • p.rep + β' j • v) = p.rep := ht
        rw [smul_add, smul_smul, smul_smul] at ht'
        rw [sub_smul, one_smul, sub_add_eq_add_sub, ht', sub_self]
      have hcoef := Fintype.linearIndependent_iff.mp hli ![t * α' j - 1, t * β' j]
        (by simpa [Fin.sum_univ_two] using h0)
      have ht_ne : t ≠ 0 := fun ht0 ↦ p.rep_ne_zero (by rw [← ht, ht0, zero_smul])
      have hβj : β' j = 0 := (mul_eq_zero.mp (hcoef 1)).resolve_left ht_ne
      exact ⟨hβj, fun hα ↦ hne' j (by simp [hα, hβj])⟩
    obtain ⟨hβ0, _⟩ := hβ_zero 0 rfl; obtain ⟨hβ1, _⟩ := hβ_zero 1 rfl
    have hlin : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C b * MvPolynomial.X 1
        = MvPolynomial.C (c' * α' 0 * α' 1) * (MvPolynomial.C (β' 2) * MvPolynomial.X 0 -
            MvPolynomial.C (α' 2) * MvPolynomial.X 1) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (1 : Fin 2))) ?_
      have h1 : MvPolynomial.X (1 : Fin 2) ^ 2 * (MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b * MvPolynomial.X 1) = restrictToLine p.rep v F := by rw [hPeq]; ring
      rw [h1, hfac', Fin.prod_univ_three]
      simp only [hβ0, hβ1, map_zero, zero_mul, zero_sub, map_mul]; ring
    have ha_eq : a = c' * α' 0 * α' 1 * β' 2 := by
      simpa using congrArg (MvPolynomial.eval ![1, 0]) hlin
    have hb_eq : b = -(c' * α' 0 * α' 1 * α' 2) := by
      simpa [mul_neg] using congrArg (MvPolynomial.eval ![0, 1]) hlin
    have hq'_eq : q' = Projectivization.mk K (α' 2 • p.rep + β' 2 • v) (hne' 2) := hpeq' 2
    rw [hq'_eq, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨c' * α' 0 * α' 1, by rw [smul_add, smul_smul, smul_smul, ha_eq, hb_eq, neg_neg]⟩

/-- Predicate expressing that `q` is the tangent residual of the cubic `F` at the nonsingular point
`p`, i.e., `tangentLine F p hp` meets `F` at `![p, p, q]` counted with multiplicity. -/
@[expose] def IsTangentResidual (F : MvPolynomial (Fin 3) K) (p q : ℙ K (Fin 3 → K)) : Prop :=
  ∃ hp : IsNonsingularPoint F p, IsLineIntersections (tangentLine F p hp) F ![p, p, q]

/-- Unfolding equation for `IsTangentResidual`. -/
theorem isTangentResidual_def (F : MvPolynomial (Fin 3) K) (p q : ℙ K (Fin 3 → K)) :
    IsTangentResidual F p q =
      ∃ hp : IsNonsingularPoint F p, IsLineIntersections (tangentLine F p hp) F ![p, p, q] := rfl

/-- Equivalence unfolding `IsTangentResidual`. -/
@[simp, grind =]
theorem isTangentResidual_iff {F : MvPolynomial (Fin 3) K} {p q : ℙ K (Fin 3 → K)} :
    IsTangentResidual F p q ↔
      ∃ hp : IsNonsingularPoint F p, IsLineIntersections (tangentLine F p hp) F ![p, p, q] :=
  Iff.rfl

/-- If `IsTangentResidual F p q`, then `p` is a nonsingular point of `F`. -/
theorem IsTangentResidual.isNonsingularPoint {F : MvPolynomial (Fin 3) K} {p q : ℙ K (Fin 3 → K)}
    (h : IsTangentResidual F p q) : IsNonsingularPoint F p := h.1

/-- If `IsTangentResidual F p q`, then `q` lies on the tangent line to `F` at `p`. -/
theorem IsTangentResidual.mem_tangentLine {F : MvPolynomial (Fin 3) K} {p q : ℙ K (Fin 3 → K)}
    (h : IsTangentResidual F p q) (hp : IsNonsingularPoint F p) :
    q ∈ dualLine (tangentLine F p hp) := h.2.1 2

/-- If `IsTangentResidual F p q` for a homogeneous cubic `F`, then `q ∈ curveZeroLocus F`. -/
theorem IsTangentResidual.mem_curveZeroLocus {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    {p q : ℙ K (Fin 3 → K)} (h : IsTangentResidual F p q) : q ∈ curveZeroLocus F :=
  h.2.mem_curveZeroLocus hF 2

/-- If `IsTangentResidual F p q`, the tangent line at `p` is not a line component of `F`. -/
theorem IsTangentResidual.not_isLineComponent {F : MvPolynomial (Fin 3) K} {p q : ℙ K (Fin 3 → K)}
    (h : IsTangentResidual F p q) (hp : IsNonsingularPoint F p) :
    ¬ IsLineComponent (tangentLine F p hp) F := h.2.not_isLineComponent

/-- Uniqueness of the tangent residual of a cubic at a nonsingular point. -/
theorem IsTangentResidual.unique {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    {p q₁ q₂ : ℙ K (Fin 3 → K)} (h₁ : IsTangentResidual F p q₁) (h₂ : IsTangentResidual F p q₂) :
    q₁ = q₂ := by
  obtain ⟨hp, hi₁⟩ := h₁; obtain ⟨_, hi₂⟩ := h₂
  obtain ⟨_, _, huniq⟩ := existsUnique_cubic_tangent_intersections hF hp hi₁.not_isLineComponent
  exact (huniq q₁ hi₁).trans (huniq q₂ hi₂).symm

/-- Covariance of `IsTangentResidual` under an invertible linear coordinate substitution `M`. -/
theorem isTangentResidual_linearSubst_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3) {p q : ℙ K (Fin 3 → K)} :
    IsTangentResidual (MvPolynomial.linearSubst M F) p q ↔
      IsTangentResidual F (projAction M hM p) (projAction M hM q) := by
  have hMt : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hvec : (fun i : Fin 3 ↦ projAction M hM (![p, p, q] i)) =
      ![projAction M hM p, projAction M hM p, projAction M hM q] := by ext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨hpG, hiG⟩
    have hpF := (isNonsingularPoint_linearSubst_iff hM hF (by decide : 1 ≤ 3)).mp hpG
    refine ⟨hpF, ?_⟩
    rwa [tangentLine_linearSubst hM hMt hF (by decide : 1 ≤ 3) hpG hpF,
      isLineIntersections_linearSubst_iff hM hMt, hvec] at hiG
  · rintro ⟨hpF, hiF⟩
    have hpG := (isNonsingularPoint_linearSubst_iff hM hF (by decide : 1 ≤ 3)).mpr hpF
    refine ⟨hpG, ?_⟩
    rwa [tangentLine_linearSubst hM hMt hF (by decide : 1 ≤ 3) hpG hpF,
      isLineIntersections_linearSubst_iff hM hMt, hvec]

/-- A point `p` is an inflection point (flex) of a cubic `F` if `p` is its own tangent residual,
i.e., its tangent line meets `F` with multiplicity `3` at `p`. -/
@[expose] def IsCubicFlex (F : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K)) : Prop :=
  IsTangentResidual F p p

/-- Unfolding equation for `IsCubicFlex`. -/
theorem isCubicFlex_def (F : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    IsCubicFlex F p = IsTangentResidual F p p := rfl

/-- Equivalence unfolding `IsCubicFlex`. -/
@[simp, grind =]
theorem isCubicFlex_iff {F : MvPolynomial (Fin 3) K} {p : ℙ K (Fin 3 → K)} :
    IsCubicFlex F p ↔ IsTangentResidual F p p := Iff.rfl

/-- Two plane curves `F` and `G` are tangent at `p` if `p` is a nonsingular point of both curves
and they share the same tangent line at `p`. -/
@[expose] def AreCurvesTangentAt (F G : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K)) : Prop :=
  ∃ (hF : IsNonsingularPoint F p) (hG : IsNonsingularPoint G p),
    tangentLine F p hF = tangentLine G p hG

/-- Unfolding equation for `AreCurvesTangentAt`. -/
theorem areCurvesTangentAt_def (F G : MvPolynomial (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    AreCurvesTangentAt F G p =
      ∃ (hF : IsNonsingularPoint F p) (hG : IsNonsingularPoint G p),
        tangentLine F p hF = tangentLine G p hG := rfl

/-- Equivalence unfolding `AreCurvesTangentAt`. -/
@[simp, grind =]
theorem areCurvesTangentAt_iff {F G : MvPolynomial (Fin 3) K} {p : ℙ K (Fin 3 → K)} :
    AreCurvesTangentAt F G p ↔
      ∃ (hF : IsNonsingularPoint F p) (hG : IsNonsingularPoint G p),
        tangentLine F p hF = tangentLine G p hG := Iff.rfl

/-- Covariance of `AreCurvesTangentAt` under an invertible linear coordinate substitution `M`. -/
theorem areCurvesTangentAt_linearSubst_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hm : 1 ≤ m)
    (hG : G.IsHomogeneous n) (hn : 1 ≤ n) {p : ℙ K (Fin 3 → K)} :
    AreCurvesTangentAt (MvPolynomial.linearSubst M F) (MvPolynomial.linearSubst M G) p ↔
      AreCurvesTangentAt F G (projAction M hM p) := by
  have hMt : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  constructor
  · rintro ⟨hpFM, hpGM, htan⟩
    have hpF := (isNonsingularPoint_linearSubst_iff hM hF hm).mp hpFM
    have hpG := (isNonsingularPoint_linearSubst_iff hM hG hn).mp hpGM
    refine ⟨hpF, hpG, projAction_injective hMt ?_⟩
    rw [← tangentLine_linearSubst hM hMt hF hm hpFM hpF,
      ← tangentLine_linearSubst hM hMt hG hn hpGM hpG, htan]
  · rintro ⟨hpF, hpG, htan⟩
    have hpFM := (isNonsingularPoint_linearSubst_iff hM hF hm).mpr hpF
    have hpGM := (isNonsingularPoint_linearSubst_iff hM hG hn).mpr hpG
    refine ⟨hpFM, hpGM, ?_⟩
    rw [tangentLine_linearSubst hM hMt hF hm hpFM hpF,
      tangentLine_linearSubst hM hMt hG hn hpGM hpG, htan]

end TangentsAndResiduals

end Papers.arxiv_1201_1344

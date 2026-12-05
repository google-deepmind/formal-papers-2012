module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.SeqInductiveLimit
public import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Hom.ContinuousEvalConst
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Core Definitions and Inductive System for arXiv:1212.6809

Defines the canonical $C^*$-algebra identifications, pointwise determinant map, simple-spectrum
predicate, matrix-algebra unitaries, and Goodearl-type sequential inductive system of
Qingfei Pan and Kun Wang, *About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`).

## Main declarations

- `matrixContinuousEquiv`: canonical unital $*$-isomorphism
  $M_n(C(X, \mathbb{C})) \simeq C(X, M_n(\mathbb{C}))$ (isometric for compact $X$).
- `evalMatrix`: pointwise matrix evaluation $M \mapsto M(x) \in M_n(\mathbb{C})$.
- `detMap`: continuous determinant map $U(M_n(C(X, \mathbb{C}))) \to C(X, S^1)$.
- `HasNoRepeatedEigenvalues`: simple-spectrum predicate on $M_n(\mathbb{C})$.
- `expLinearFun`, `expLinearUnitary`: linear-phase unitaries $t \mapsto e^{i t \alpha}$ in
  $C([0,1], \mathbb{C})$.
- `diagUnitary`, `diagAffineUnitary`, `ex1Unitary`, `uEps`: diagonal unitaries in
  $M_m(C([0,1], \mathbb{C}))$.
- `ex2Algebra`, `ex2ZeroEquiv`, `ex2SuccEquiv`, `ex2Size`, `ex2EvalConst`, `ex2StepMap`,
  `ex2Connect`, `ex2Limit`, `ex2Embed`, `cstarMatrixFlattenEquiv`, `ex2FlatEquiv`,
  `ex2RemarkUnitary`, `ex2RemarkUnitaryEps`:
  the inductive limit $C^*$-algebra $A = \varinjlim (A_n, \varphi_{n, n+1})$ and its stage
  identifications and flattening equivalences.

## Source correspondence

`main.tex` (`arXiv:1212.6809`):
- Section 2, Definition 2.1 (lines 111--113): `detMap`.
- Section 2, Lemma `\label{ex0}` (line 126): `expLinearFun`, `expLinearUnitary`.
- Section 3, Example `\label{Ex1}` (lines 380--391): `ex1Unitary`, `detMap_ex1Unitary`,
  `ex1Unitary_mem_pathComponentOne`.
- Section 3, Example `\label{Ex2}` (lines 407--426): `ex2Algebra`, `ex2StepMap`, `ex2Limit`,
  `ex2Embed`, `ex2FlatEquiv`.
- Section 3, Theorem `\label{th2}` (lines 444--455): `uEps`.
- Section 3, Remark 3.16 (lines 532--542): `ex2RemarkUnitary`, `ex2RemarkUnitaryEps`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Topology unitInterval Matrix

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Matrix Continuous-Function Identification and Evaluation -/

section MatrixContinuous

private lemma continuous_entry_of_cstarMatrix {X : Type*} [TopologicalSpace X] {n : ℕ}
    (F : C(X, CStarMatrix (Fin n) (Fin n) ℂ)) (i j : Fin n) :
    Continuous fun x : X ↦ (F x : CStarMatrix (Fin n) (Fin n) ℂ) i j := by
  let proj : CStarMatrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp
      ((ContinuousLinearMap.proj (R := ℂ) i).comp
        (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := ℂ)).symm.toContinuousLinearMap)
  exact proj.continuous.comp F.continuous

/-- Canonical unital $*$-isomorphism between $M_n(C(X, \mathbb{C}))$ and
$C(X, M_n(\mathbb{C}))$ for a topological space `X`. -/
def matrixContinuousEquiv (X : Type*) [TopologicalSpace X] (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) C(X, ℂ) ≃⋆ₐ[ℂ] C(X, CStarMatrix (Fin n) (Fin n) ℂ) where
  toFun M :=
    { toFun := fun x ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ M i j x)
      continuous_toFun :=
        (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := ℂ)).continuous.comp
          (continuous_pi fun i ↦ continuous_pi fun j ↦ (M i j).continuous) }
  invFun F :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      { toFun := fun x ↦ F x i j
        continuous_toFun := continuous_entry_of_cstarMatrix F i j })
  left_inv M := by
    ext i j x
    rfl
  right_inv F := by
    ext x i j
    rfl
  map_mul' M N := by
    ext x i j
    simp [CStarMatrix.mul_apply, ContinuousMap.mul_apply]
    rfl
  map_add' M N := by
    ext x i j
    rfl
  map_smul' c M := by
    ext x i j
    rfl
  map_star' M := by
    ext x i j
    rfl

@[simp]
lemma matrixContinuousEquiv_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) (i j : Fin n) :
    matrixContinuousEquiv X n M x i j = M i j x := by rfl

@[simp]
lemma matrixContinuousEquiv_symm_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (F : C(X, CStarMatrix (Fin n) (Fin n) ℂ)) (i j : Fin n) (x : X) :
    (matrixContinuousEquiv X n).symm F i j x = F x i j := by rfl

/-- The $*$-isomorphism `matrixContinuousEquiv X n` is an isometry when `X` is compact. -/
theorem isometry_matrixContinuousEquiv (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) : Isometry (matrixContinuousEquiv X n) := by
  let f : CStarMatrix (Fin n) (Fin n) C(X, ℂ) →⋆ₙₐ[ℂ]
      C(X, CStarMatrix (Fin n) (Fin n) ℂ) :=
    (matrixContinuousEquiv X n).toNonUnitalStarAlgHom
  exact NonUnitalStarAlgHom.isometry f (matrixContinuousEquiv X n).injective

variable {X : Type*} [TopologicalSpace X]

@[simp]
theorem norm_matrixContinuousEquiv [CompactSpace X] {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) :
    ‖matrixContinuousEquiv X n M‖ = ‖M‖ :=
  (isometry_matrixContinuousEquiv X n).norm_map_of_map_zero (map_zero _) M

/-- Pointwise evaluation of a matrix of continuous functions `M ∈ M_n(C(X, ℂ))` at `x ∈ X`,
valued in `Matrix (Fin n) (Fin n) ℂ`. -/
def evalMatrix {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ M i j x

lemma evalMatrix_def {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    evalMatrix M x = Matrix.of fun i j ↦ M i j x := by rfl

@[simp]
lemma evalMatrix_apply {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) (i j : Fin n) :
    evalMatrix M x i j = M i j x := by rfl

lemma evalMatrix_eq_ofMatrix_symm {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    evalMatrix M x = CStarMatrix.ofMatrix.symm (matrixContinuousEquiv X n M x) := by
  ext i j
  rfl

lemma ofMatrix_evalMatrix {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    CStarMatrix.ofMatrix (evalMatrix M x) = matrixContinuousEquiv X n M x := by
  rw [evalMatrix_eq_ofMatrix_symm, Equiv.apply_symm_apply]

@[simp]
lemma evalMatrix_one {n : ℕ} (x : X) :
    evalMatrix (1 : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) x = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [evalMatrix_apply]
  · simp [evalMatrix_apply, h]

@[simp]
lemma evalMatrix_mul {n : ℕ} (M N : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    evalMatrix (M * N) x = evalMatrix M x * evalMatrix N x := by
  ext i j
  simp [evalMatrix_apply, CStarMatrix.mul_apply, Matrix.mul_apply]

@[simp]
lemma evalMatrix_star {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    evalMatrix (star M) x = (evalMatrix M x)ᴴ := by
  ext i j
  simp [evalMatrix_apply, CStarMatrix.star_apply, Matrix.conjTranspose_apply]

@[simp]
lemma evalMatrix_sub {n : ℕ} (M N : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    evalMatrix (M - N) x = evalMatrix M x - evalMatrix N x := by
  ext i j
  simp [evalMatrix_apply]

/-- Evaluating a unitary element of $M_n(C(X, \mathbb{C}))$ at any point `x ∈ X` yields a
unitary matrix in `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem evalMatrix_mem_unitaryGroup {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) (x : X) :
    evalMatrix u.1 x ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h : star u.1 * u.1 = 1 := u.2.1
  calc
    (evalMatrix u.1 x)ᴴ * evalMatrix u.1 x
      = evalMatrix (star u.1 * u.1) x := by rw [evalMatrix_mul, evalMatrix_star]
    _ = evalMatrix 1 x := by rw [h]
    _ = 1 := evalMatrix_one x

/-- Pointwise operator-norm bound `‖CStarMatrix.ofMatrix (evalMatrix M x)‖ ≤ ‖M‖`. -/
theorem norm_ofMatrix_evalMatrix_le [CompactSpace X] {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) (x : X) :
    ‖CStarMatrix.ofMatrix (evalMatrix M x)‖ ≤ ‖M‖ := by
  rw [ofMatrix_evalMatrix, ← norm_matrixContinuousEquiv M]
  exact ContinuousMap.norm_coe_le_norm (matrixContinuousEquiv X n M) x

/-- Pointwise norm characterization on compact `X`: `‖M‖ ≤ c` iff every pointwise operator norm
is at most `c`. -/
theorem norm_le_iff_forall_evalMatrix [CompactSpace X] {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) {c : ℝ} (hc : 0 ≤ c) :
    ‖M‖ ≤ c ↔ ∀ x : X, ‖CStarMatrix.ofMatrix (evalMatrix M x)‖ ≤ c := by
  rw [← norm_matrixContinuousEquiv M, ContinuousMap.norm_le _ hc]
  simp_rw [ofMatrix_evalMatrix]

/-! ### Section 2: Pointwise Determinant Map and Simple-Spectrum Predicate -/

private lemma norm_det_eq_one_of_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U.det‖ = 1 := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdet : star U.det * U.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, h1, Matrix.det_one]
  have hsq : ‖U.det‖ ^ 2 = 1 := by
    have hnorm : ‖star U.det * U.det‖ = 1 := by rw [hdet, norm_one]
    simpa [norm_mul, norm_star, sq] using hnorm
  nlinarith [norm_nonneg U.det]

/-- Pointwise determinant map $\det : U(M_n(C(X, \mathbb{C}))) \to C(X, S^1)$, mapping a
unitary $u$ to the continuous circle-valued function $x \mapsto \det(u(x))$. -/
def detMap {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) : C(X, Circle) where
  toFun x :=
    ⟨(evalMatrix u.1 x).det,
      mem_sphere_zero_iff_norm.mpr
        (norm_det_eq_one_of_mem_unitaryGroup (evalMatrix_mem_unitaryGroup u x))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcont : Continuous fun x : X ↦ evalMatrix u.1 x :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (u.1 i j).continuous
    exact hcont.matrix_det

@[simp]
lemma detMap_apply {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) (x : X) :
    (detMap u x : ℂ) = (evalMatrix u.1 x).det := by rfl

@[simp]
lemma detMap_one {n : ℕ} (x : X) :
    detMap (1 : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) x = 1 := by
  ext
  simp [detMap_apply, evalMatrix_one]

@[simp]
lemma detMap_mul {n : ℕ} (u v : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) (x : X) :
    detMap (u * v) x = detMap u x * detMap v x := by
  ext
  simp [detMap_apply, evalMatrix_mul, Matrix.det_mul]

/-- A complex $n \times n$ matrix has no repeated eigenvalues iff the multiset of roots of its
characteristic polynomial has no duplicates. -/
def HasNoRepeatedEigenvalues {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  M.charpoly.roots.Nodup

lemma hasNoRepeatedEigenvalues_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    HasNoRepeatedEigenvalues M = M.charpoly.roots.Nodup := by rfl

@[simp]
lemma hasNoRepeatedEigenvalues_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    HasNoRepeatedEigenvalues M ↔ M.charpoly.roots.Nodup := Iff.rfl

/-- A diagonal complex matrix has no repeated eigenvalues iff its diagonal entries are
pairwise distinct. -/
theorem hasNoRepeatedEigenvalues_diagonal_iff {n : ℕ} (d : Fin n → ℂ) :
    HasNoRepeatedEigenvalues (Matrix.diagonal d) ↔ Function.Injective d := by
  have hmap : (Finset.univ.val.map fun i ↦ Polynomial.X - Polynomial.C (d i)) =
      (Finset.univ.val.map d).map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a) :=
    (Multiset.map_map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a) d Finset.univ.val).symm
  rw [hasNoRepeatedEigenvalues_iff, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
    hmap, Polynomial.roots_multiset_prod_X_sub_C]
  exact Multiset.nodup_map_iff_inj_on Finset.univ.nodup |>.trans
    ⟨fun h i j hij ↦ h i (Finset.mem_univ i) j (Finset.mem_univ j) hij,
      fun h i _ j _ hij ↦ h hij⟩

/-- Unitary conjugation preserves `HasNoRepeatedEigenvalues`. -/
theorem hasNoRepeatedEigenvalues_conj_unitary {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    HasNoRepeatedEigenvalues (U * M * star U) ↔ HasNoRepeatedEigenvalues M := by
  have hU_inv : IsUnit U.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have := norm_det_eq_one_of_mem_unitaryGroup hU
    simp [h0] at this
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := Matrix.nonsingInvUnit U hU_inv
  have hu : (u : Matrix (Fin n) (Fin n) ℂ) = U := rfl
  have hstar : star U = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    have hmul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    calc
      star U = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (U * star U) := by
        rw [← Matrix.mul_assoc, ← hu, Units.inv_mul, Matrix.one_mul]
      _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by rw [hmul, Matrix.mul_one]
  rw [hasNoRepeatedEigenvalues_iff, hasNoRepeatedEigenvalues_iff, hstar, ← hu]
  have hcp : ((u : Matrix (Fin n) (Fin n) ℂ) * M *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)).charpoly = M.charpoly :=
    Matrix.charpoly_units_conj u M
  rw [hcp]

/-- A unitary matrix has no repeated eigenvalues iff it is unitarily diagonalizable with
pairwise distinct diagonal entries. -/
theorem hasNoRepeatedEigenvalues_iff_exists_unitary_diag {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    HasNoRepeatedEigenvalues M ↔
      ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℂ,
        Function.Injective d ∧ M = U * Matrix.diagonal d * star U := by
  constructor
  · intro hno
    have hnorm : IsStarNormal M := by
      constructor
      have h1 : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
      have h2 : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hM
      exact h1.trans h2.symm
    obtain ⟨U, hU, d, rfl⟩ :=
      (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star M).mp hnorm
    exact ⟨U, hU, d, (hasNoRepeatedEigenvalues_diagonal_iff d).mp
      ((hasNoRepeatedEigenvalues_conj_unitary hU).mp hno), rfl⟩
  · rintro ⟨U, hU, d, hd, rfl⟩
    exact (hasNoRepeatedEigenvalues_conj_unitary hU).mpr
      ((hasNoRepeatedEigenvalues_diagonal_iff d).mpr hd)

end MatrixContinuous

/-! ### Section 3: Linear-Phase and Diagonal Unitaries (`Ex1` and `uEps`) -/

section DiagonalUnitaries

/-- The continuous function $t \mapsto \exp(i t \alpha)$ on $[0, 1]$. -/
def expLinearFun (α : ℝ) : C(unitInterval, ℂ) where
  toFun t := Complex.exp (Complex.I * ((t : ℝ) : ℂ) * (α : ℂ))
  continuous_toFun := by
    refine Complex.continuous_exp.comp ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
      continuous_const

@[simp]
lemma expLinearFun_apply (α : ℝ) (t : unitInterval) :
    expLinearFun α t = Complex.exp (Complex.I * ((t : ℝ) : ℂ) * (α : ℂ)) := by rfl

/-- Self-adjoint linear phase function $t \mapsto t \alpha$ in `selfAdjoint C(unitInterval, ℂ)`. -/
def linearSelfAdjoint (α : ℝ) : selfAdjoint C(unitInterval, ℂ) :=
  ⟨{ toFun := fun t ↦ (((t : ℝ) * α : ℝ) : ℂ)
     continuous_toFun :=
       Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const) },
   by
     rw [selfAdjoint.mem_iff]
     ext t
     simp⟩

@[simp]
lemma linearSelfAdjoint_apply (α : ℝ) (t : unitInterval) :
    (linearSelfAdjoint α : C(unitInterval, ℂ)) t = (((t : ℝ) * α : ℝ) : ℂ) := by rfl

/-- The unitary element $t \mapsto \exp(i t \alpha)$ in `unitary C(unitInterval, ℂ)`. -/
def expLinearUnitary (α : ℝ) : unitary C(unitInterval, ℂ) :=
  selfAdjoint.expUnitary (linearSelfAdjoint α)

lemma expLinearUnitary_def (α : ℝ) :
    expLinearUnitary α = selfAdjoint.expUnitary (linearSelfAdjoint α) := by rfl

@[simp]
lemma expLinearUnitary_apply (α : ℝ) (t : unitInterval) :
    (expLinearUnitary α : C(unitInterval, ℂ)) t =
      Complex.exp (Complex.I * ((t : ℝ) : ℂ) * (α : ℂ)) := by
  have heval : ((selfAdjoint.expUnitary (linearSelfAdjoint α) : C(unitInterval, ℂ)) t) =
      NormedSpace.exp (Complex.I • ((linearSelfAdjoint α : C(unitInterval, ℂ)) t)) := by
    let ev : C(unitInterval, ℂ) →⋆ₐ[ℂ] ℂ := ContinuousMap.evalStarAlgHom ℂ ℂ t
    have hcont : Continuous ev := continuous_eval_const t
    let +nondep : NormedAlgebra ℚ C(unitInterval, ℂ) := .restrictScalars ℚ ℂ _
    have h := NormedSpace.map_exp ev hcont (Complex.I • (linearSelfAdjoint α : _))
    simpa [ev, selfAdjoint.expUnitary] using h
  rw [expLinearUnitary_def, heval, linearSelfAdjoint_apply, Complex.exp_eq_exp_ℂ]
  congr 1
  simp [smul_eq_mul, mul_assoc]

/-- `expLinearUnitary α` lies in the identity path component of `unitary C(unitInterval, ℂ)`. -/
theorem expLinearUnitary_mem_pathComponentOne (α : ℝ) :
    expLinearUnitary α ∈ Subgroup.pathComponentOne (unitary C(unitInterval, ℂ)) := by
  change Joined (1 : unitary C(unitInterval, ℂ)) (expLinearUnitary α)
  exact selfAdjoint.joined_one_expUnitary (linearSelfAdjoint α)

/-- Diagonal unitary matrix in $U(M_n(C(X, \mathbb{C})))$ built from `n` scalar unitaries. -/
def diagUnitary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (d : Fin n → unitary C(X, ℂ)) : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ)) :=
  ⟨CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ (d i : C(X, ℂ))), by
    rw [Unitary.mem_iff]
    constructor
    · ext i j x
      by_cases hij : i = j
      · subst hij
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.diagonal]
      · simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.diagonal, hij, Ne.symm hij]
    · ext i j x
      by_cases hij : i = j
      · subst hij
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.diagonal]
      · simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.diagonal, hij, Ne.symm hij]⟩

@[simp]
lemma diagUnitary_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (d : Fin n → unitary C(X, ℂ)) (i j : Fin n) :
    (diagUnitary d : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) i j =
      if i = j then (d i : C(X, ℂ)) else 0 := by
  by_cases h : i = j <;> simp [diagUnitary, Matrix.diagonal, h]

lemma detMap_diagUnitary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (d : Fin n → unitary C(X, ℂ)) (x : X) :
    (detMap (diagUnitary d) x : ℂ) = ∏ i : Fin n, (d i : C(X, ℂ)) x := by
  rw [detMap_apply]
  have hdiag : evalMatrix (diagUnitary d : _) x =
      Matrix.diagonal fun i ↦ (d i : C(X, ℂ)) x := by
    ext i j
    by_cases h : i = j <;> simp [evalMatrix_apply, diagUnitary_apply, Matrix.diagonal, h]
  rw [hdiag, Matrix.det_diagonal]

/-- Diagonal self-adjoint matrix in $M_n(C(X, \mathbb{C}))$ built from `n` self-adjoint
entries. -/
def diagSelfAdjoint {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : Fin n → selfAdjoint C(X, ℂ)) :
    selfAdjoint (CStarMatrix (Fin n) (Fin n) C(X, ℂ)) :=
  ⟨CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ (h i : C(X, ℂ))), by
    rw [selfAdjoint.mem_iff]
    ext i j x
    by_cases hij : i = j
    · subst hij
      simp [CStarMatrix.star_apply, Matrix.diagonal]
    · simp [CStarMatrix.star_apply, Matrix.diagonal, hij, Ne.symm hij]⟩

@[simp]
lemma diagSelfAdjoint_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : Fin n → selfAdjoint C(X, ℂ)) (i j : Fin n) :
    (diagSelfAdjoint h : CStarMatrix (Fin n) (Fin n) C(X, ℂ)) i j =
      if i = j then (h i : C(X, ℂ)) else 0 := by
  by_cases hij : i = j <;> simp [diagSelfAdjoint, Matrix.diagonal, hij]

/-- The exponential of a diagonal self-adjoint matrix equals `diagUnitary` of the
exponentials. -/
theorem expUnitary_diagSelfAdjoint {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    (h : Fin n → selfAdjoint C(X, ℂ)) :
    selfAdjoint.expUnitary (diagSelfAdjoint h) =
      diagUnitary (fun i ↦ selfAdjoint.expUnitary (h i)) := by
  ext i j x
  let ev : CStarMatrix (Fin n) (Fin n) C(X, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M ↦ matrixContinuousEquiv X n M x
      map_one' := by
        ext a b
        by_cases hab : a = b <;> simp [hab, CStarMatrix.one_apply]
      map_mul' := fun M N ↦ by
        ext a b
        simp [CStarMatrix.mul_apply]
      map_zero' := by ext a b; rfl
      map_add' := fun M N ↦ by ext a b; rfl
      commutes' := fun c ↦ by
        ext a b
        by_cases hab : a = b <;>
          simp [Algebra.algebraMap_eq_smul_one, hab]
      map_star' := fun M ↦ by
        ext a b
        simp [CStarMatrix.star_apply] }
  let +nondep : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) C(X, ℂ)) :=
    .restrictScalars ℚ ℂ _
  have hev_bound : ∀ M : CStarMatrix (Fin n) (Fin n) C(X, ℂ), ‖ev M‖ ≤ 1 * ‖M‖ := fun M ↦ by
    simpa [ev] using
      (ContinuousMap.norm_coe_le_norm (matrixContinuousEquiv X n M) x).trans_eq
        (norm_matrixContinuousEquiv M)
  have h1 := NormedSpace.map_exp ev (AddMonoidHomClass.continuous_of_bound ev 1 hev_bound)
    (Complex.I • (diagSelfAdjoint h : CStarMatrix (Fin n) (Fin n) C(X, ℂ)))
  have h2 : ev (Complex.I • (diagSelfAdjoint h : CStarMatrix (Fin n) (Fin n) C(X, ℂ))) =
      CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ Complex.I * (h k : C(X, ℂ)) x) := by
    ext a b
    by_cases hab : a = b <;>
      simp [ev, diagSelfAdjoint, Matrix.diagonal, hab]
  have h3 : NormedSpace.exp
      (CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ Complex.I * (h k : C(X, ℂ)) x)) =
      CStarMatrix.ofMatrix
        (Matrix.diagonal fun k ↦ NormedSpace.exp (Complex.I * (h k : C(X, ℂ)) x)) := by
    let φ : (Fin n → ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
      { toFun := fun v ↦ CStarMatrix.ofMatrix (Matrix.diagonal v)
        map_one' := by
          ext a b
          by_cases hab : a = b <;> simp [Matrix.diagonal, hab, CStarMatrix.one_apply]
        map_mul' := fun v w ↦ by
          ext a b
          by_cases hab : a = b
          · subst hab; simp [CStarMatrix.mul_apply, Matrix.diagonal]
          · simp [CStarMatrix.mul_apply, Matrix.diagonal, hab]
        map_zero' := by ext a b; simp [Matrix.diagonal]
        map_add' := fun v w ↦ by
          ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
        commutes' := fun c ↦ by
          ext a b
          by_cases hab : a = b <;>
            simp [Matrix.diagonal, hab, Algebra.algebraMap_eq_smul_one]
        map_star' := fun v ↦ by
          ext a b
          by_cases hab : a = b
          · subst hab; simp [CStarMatrix.star_apply, Matrix.diagonal]
          · simp [CStarMatrix.star_apply, Matrix.diagonal, hab, Ne.symm hab] }
    have hφ_cont : Continuous φ :=
      (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := ℂ)).continuous.comp
        (continuous_pi fun a ↦ continuous_pi fun b ↦ by
          by_cases hab : a = b
          · subst hab; simpa [Matrix.diagonal] using continuous_apply a
          · simpa [Matrix.diagonal, hab] using continuous_const)
    let +nondep : NormedAlgebra ℚ (Fin n → ℂ) := .restrictScalars ℚ ℂ _
    have hmap := NormedSpace.map_exp φ hφ_cont (fun k ↦ Complex.I * (h k : C(X, ℂ)) x)
    have hpi : NormedSpace.exp (fun k ↦ Complex.I * (h k : C(X, ℂ)) x) =
        fun k ↦ NormedSpace.exp (Complex.I * (h k : C(X, ℂ)) x) := by
      ext k
      simp
    rw [hpi] at hmap
    exact hmap.symm
  have hlhs : ((selfAdjoint.expUnitary (diagSelfAdjoint h) :
      CStarMatrix (Fin n) (Fin n) C(X, ℂ)) i j x) =
      (ev (selfAdjoint.expUnitary (diagSelfAdjoint h) : _)) i j := rfl
  conv_lhs => rw [hlhs, selfAdjoint.expUnitary_coe, h1, h2, h3]
  by_cases hij : i = j
  · subst hij
    have hev_i : (NormedSpace.exp (Complex.I • (h i : C(X, ℂ)))) x =
        NormedSpace.exp (Complex.I * (h i : C(X, ℂ)) x) := by
      let +nondep : NormedAlgebra ℚ C(X, ℂ) := .restrictScalars ℚ ℂ _
      have hm := NormedSpace.map_exp (ContinuousMap.evalStarAlgHom ℂ ℂ x)
        (continuous_eval_const x) (Complex.I • (h i : C(X, ℂ)))
      simpa [smul_eq_mul] using hm
    simp [diagUnitary_apply, Matrix.diagonal, hev_i]
  · simp [diagUnitary_apply, Matrix.diagonal, hij]

/-- Diagonal affine-phase unitary in $U(M_m(C([0,1], \mathbb{C})))$ with entry `0` equal to
$e^{-2\pi i t ((m-1)/m - \varepsilon)}$ and all remaining entries equal to
$e^{2\pi i t (1/m - \varepsilon)}$. -/
def diagAffineUnitary (m : ℕ) (ε : ℝ) :
    unitary (CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) :=
  diagUnitary fun i : Fin m ↦
    if i.val = 0 then
      expLinearUnitary (-2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - ε))
    else
      expLinearUnitary (2 * Real.pi * (1 / (m : ℝ) - ε))

lemma diagAffineUnitary_def (m : ℕ) (ε : ℝ) :
    diagAffineUnitary m ε = diagUnitary fun i : Fin m ↦
      if i.val = 0 then
        expLinearUnitary (-2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - ε))
      else
        expLinearUnitary (2 * Real.pi * (1 / (m : ℝ) - ε)) := by rfl

@[simp]
lemma diagAffineUnitary_apply (m : ℕ) (ε : ℝ) (i j : Fin m) :
    (diagAffineUnitary m ε : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) i j =
      if i = j then
        if i.val = 0 then
          (expLinearUnitary (-2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - ε)) :
            C(unitInterval, ℂ))
        else
          (expLinearUnitary (2 * Real.pi * (1 / (m : ℝ) - ε)) : C(unitInterval, ℂ))
      else 0 := by
  by_cases h : i = j
  · subst h
    simp only [diagAffineUnitary_def, diagUnitary_apply, ↓reduceIte]
    split_ifs <;> rfl
  · simp [diagAffineUnitary_def, diagUnitary_apply, h]

/-- `diagAffineUnitary m ε` is a single unitary exponential, hence lies in the identity path
component of $U(M_m(C([0,1], \mathbb{C})))$. -/
theorem diagAffineUnitary_mem_pathComponentOne (m : ℕ) (ε : ℝ) :
    diagAffineUnitary m ε ∈
      Subgroup.pathComponentOne
        (unitary (CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ))) := by
  have heq : diagAffineUnitary m ε = selfAdjoint.expUnitary (diagSelfAdjoint fun i : Fin m ↦
      if i.val = 0 then
        linearSelfAdjoint (-2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - ε))
      else
        linearSelfAdjoint (2 * Real.pi * (1 / (m : ℝ) - ε))) := by
    rw [expUnitary_diagSelfAdjoint, diagAffineUnitary_def]
    congr 1
    funext i
    split_ifs <;> rfl
  rw [heq]
  change Joined (1 : unitary (CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ))) _
  exact selfAdjoint.joined_one_expUnitary _

/-- For `m ≥ 1`, `diagAffineUnitary m 0` has pointwise determinant `1`. -/
theorem detMap_diagAffineUnitary_zero {m : ℕ} (hm : 1 ≤ m) (t : unitInterval) :
    detMap (diagAffineUnitary m 0) t = 1 := by
  ext
  rw [diagAffineUnitary_def, detMap_diagUnitary, Circle.coe_one]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i0 : Fin m := ⟨0, hm⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have h0 :
      (if i0.val = 0 then
        expLinearUnitary (-2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - 0))
      else
        expLinearUnitary (2 * Real.pi * (1 / (m : ℝ) - 0)) :
          unitary C(unitInterval, ℂ)).1 t =
      Complex.exp (Complex.I * (t : ℝ) * (-2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ)))) := by
    simp [i0, expLinearUnitary_apply]
  have hrest : ∀ i ∈ Finset.univ.erase i0,
      (if i.val = 0 then
        expLinearUnitary (-2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - 0))
      else
        expLinearUnitary (2 * Real.pi * (1 / (m : ℝ) - 0)) :
          unitary C(unitInterval, ℂ)).1 t =
      Complex.exp (Complex.I * (t : ℝ) * (2 * Real.pi * (1 / (m : ℝ)))) := by
    intro i hi
    have hne : i.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
    simp [hne, expLinearUnitary_apply]
  rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  have hcast : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hsum : Complex.I * ((t : ℝ) : ℂ) * (-2 * (Real.pi : ℂ) *
        ((((m : ℝ) : ℂ) - 1) / ((m : ℝ) : ℂ))) +
      ((m - 1 : ℕ) : ℂ) * (Complex.I * ((t : ℝ) : ℂ) *
        (2 * (Real.pi : ℂ) * (1 / ((m : ℝ) : ℂ)))) = 0 := by
    rw [hcast]
    push_cast
    field_simp [hm0]
    ring
  rw [hsum, Complex.exp_zero]

/-- The $10 \times 10$ counterexample unitary $u \in U(M_{10}(C([0,1], \mathbb{C})))$ of
Example `\label{Ex1}`. -/
def ex1Unitary : unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) :=
  diagAffineUnitary 10 0

lemma ex1Unitary_def : ex1Unitary = diagAffineUnitary 10 0 := by rfl

/-- The pointwise determinant of `ex1Unitary` is identically `1`. -/
theorem detMap_ex1Unitary (t : unitInterval) : detMap ex1Unitary t = 1 :=
  detMap_diagAffineUnitary_zero (by omega) t

/-- `ex1Unitary` is homotopic to `1` in $U(M_{10}(C([0,1], \mathbb{C})))$. -/
theorem ex1Unitary_mem_pathComponentOne :
    ex1Unitary ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))) :=
  diagAffineUnitary_mem_pathComponentOne 10 0

/-- The $\varepsilon$-perturbed $10 \times 10$ unitary $u_\varepsilon$ of Theorem `\label{th2}`. -/
def uEps (ε : ℝ) : unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) :=
  diagAffineUnitary 10 ε

lemma uEps_def (ε : ℝ) : uEps ε = diagAffineUnitary 10 ε := by rfl

/-- `uEps ε` lies in the identity path component of $U(M_{10}(C([0,1], \mathbb{C})))$. -/
theorem uEps_mem_pathComponentOne (ε : ℝ) :
    uEps ε ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))) :=
  diagAffineUnitary_mem_pathComponentOne 10 ε

end DiagonalUnitaries

/-! ### Section 4: Goodearl-Type Simple Inductive Limit System (`Ex2`) -/

section InductiveSystem

/-- Stage-$n$ matrix algebra $A_{n+1}$ in Example `\label{Ex2}`:
$A_1 = M_{10}(C([0,1], \mathbb{C}))$ and $A_{n+2} = M_{10^{k_n}}(A_{n+1})$. -/
@[expose]
def ex2Algebra (k : ℕ → ℕ) : ℕ → Type
  | 0 => CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)
  | n + 1 => CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n)) (ex2Algebra k n)

/-- Canonical unital $C^*$-algebra structure on every stage `ex2Algebra k n`. -/
instance instCStarAlgebraEx2Algebra (k : ℕ → ℕ) (n : ℕ) : CStarAlgebra (ex2Algebra k n) :=
  Nat.rec
    (inferInstanceAs (CStarAlgebra (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))))
    (fun m (ih : CStarAlgebra (ex2Algebra k m)) ↦
      let _ : CStarAlgebra (ex2Algebra k m) := ih
      let _ : PartialOrder (ex2Algebra k m) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (ex2Algebra k m) := CStarAlgebra.spectralOrderedRing _
      inferInstanceAs
        (CStarAlgebra (CStarMatrix (Fin (10 ^ k m)) (Fin (10 ^ k m)) (ex2Algebra k m))))
    n

/-- Canonical spectral partial order on every stage `ex2Algebra k n`. -/
instance instPartialOrderEx2Algebra (k : ℕ → ℕ) (n : ℕ) : PartialOrder (ex2Algebra k n) :=
  CStarAlgebra.spectralOrder _

/-- Canonical `StarOrderedRing` structure on every stage `ex2Algebra k n`. -/
instance instStarOrderedRingEx2Algebra (k : ℕ → ℕ) (n : ℕ) : StarOrderedRing (ex2Algebra k n) :=
  CStarAlgebra.spectralOrderedRing _

/-- Canonical unital $*$-isomorphism identifying stage `0` of `ex2Algebra` with
$M_{10}(C([0,1], \mathbb{C}))$. -/
@[expose]
def ex2ZeroEquiv (k : ℕ → ℕ) :
    ex2Algebra k 0 ≃⋆ₐ[ℂ] CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ) where
  toFun M := M
  invFun M := M
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Canonical unital $*$-isomorphism identifying stage `n + 1` of `ex2Algebra` with
$M_{10^{k_n}}(A_{n+1})$. -/
@[expose]
def ex2SuccEquiv (k : ℕ → ℕ) (n : ℕ) :
    ex2Algebra k (n + 1) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n)) (ex2Algebra k n) where
  toFun M := M
  invFun M := M
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma ex2ZeroEquiv_apply (k : ℕ → ℕ) (M : ex2Algebra k 0) (i j : Fin 10) :
    ex2ZeroEquiv k M i j = M i j := by rfl

lemma ex2ZeroEquiv_symm_apply (k : ℕ → ℕ) (M : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))
    (i j : Fin 10) :
    (ex2ZeroEquiv k).symm M i j = M i j := by rfl

lemma ex2SuccEquiv_apply (k : ℕ → ℕ) (n : ℕ) (M : ex2Algebra k (n + 1)) (i j : Fin (10 ^ k n)) :
    ex2SuccEquiv k n M i j = M i j := by rfl

lemma ex2SuccEquiv_symm_apply (k : ℕ → ℕ) (n : ℕ)
    (M : CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n)) (ex2Algebra k n))
    (i j : Fin (10 ^ k n)) :
    (ex2SuccEquiv k n).symm M i j = M i j := by rfl

/-- `ex2ZeroEquiv k` is an isometry. -/
theorem isometry_ex2ZeroEquiv (k : ℕ → ℕ) : Isometry (ex2ZeroEquiv k) :=
  NonUnitalStarAlgHom.isometry (ex2ZeroEquiv k).toNonUnitalStarAlgHom
    (ex2ZeroEquiv k).injective

@[simp]
lemma norm_ex2ZeroEquiv (k : ℕ → ℕ) (M : ex2Algebra k 0) :
    ‖ex2ZeroEquiv k M‖ = ‖M‖ :=
  (isometry_ex2ZeroEquiv k).norm_map_of_map_zero (map_zero _) M

@[simp]
lemma norm_ex2ZeroEquiv_symm (k : ℕ → ℕ)
    (M : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) :
    ‖(ex2ZeroEquiv k).symm M‖ = ‖M‖ := by
  simpa using (norm_ex2ZeroEquiv k ((ex2ZeroEquiv k).symm M)).symm

/-- `ex2SuccEquiv k n` is an isometry. -/
theorem isometry_ex2SuccEquiv (k : ℕ → ℕ) (n : ℕ) : Isometry (ex2SuccEquiv k n) :=
  NonUnitalStarAlgHom.isometry (ex2SuccEquiv k n).toNonUnitalStarAlgHom
    (ex2SuccEquiv k n).injective

@[simp]
lemma norm_ex2SuccEquiv (k : ℕ → ℕ) (n : ℕ) (M : ex2Algebra k (n + 1)) :
    ‖ex2SuccEquiv k n M‖ = ‖M‖ :=
  (isometry_ex2SuccEquiv k n).norm_map_of_map_zero (map_zero _) M

@[simp]
lemma norm_ex2SuccEquiv_symm (k : ℕ → ℕ) (n : ℕ)
    (M : CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n)) (ex2Algebra k n)) :
    ‖(ex2SuccEquiv k n).symm M‖ = ‖M‖ := by
  simpa using (norm_ex2SuccEquiv k n ((ex2SuccEquiv k n).symm M)).symm

lemma ex2Algebra_zero_ext {k : ℕ → ℕ} {M N : ex2Algebra k 0}
    (h : ∀ i j : Fin 10, M i j = N i j) : M = N :=
  (ex2ZeroEquiv k).injective (CStarMatrix.ext h)

lemma ex2Algebra_succ_ext {k : ℕ → ℕ} {n : ℕ} {M N : ex2Algebra k (n + 1)}
    (h : ∀ i j : Fin (10 ^ k n), M i j = N i j) : M = N :=
  (ex2SuccEquiv k n).injective (CStarMatrix.ext h)

@[simp]
lemma ex2Algebra_zero_zero_apply (k : ℕ → ℕ) (i j : Fin 10) :
    (0 : ex2Algebra k 0) i j = 0 := by
  change (ex2ZeroEquiv k 0) i j = 0
  rw [map_zero, CStarMatrix.zero_apply]

@[simp]
lemma ex2Algebra_zero_one_apply_eq (k : ℕ → ℕ) (i : Fin 10) :
    (1 : ex2Algebra k 0) i i = 1 := by
  change (ex2ZeroEquiv k 1) i i = 1
  rw [map_one, CStarMatrix.one_apply_eq]

@[simp]
lemma ex2Algebra_zero_one_apply_ne (k : ℕ → ℕ) {i j : Fin 10} (h : i ≠ j) :
    (1 : ex2Algebra k 0) i j = 0 := by
  change (ex2ZeroEquiv k 1) i j = 0
  rw [map_one, CStarMatrix.one_apply_ne h]

@[simp]
lemma ex2Algebra_zero_add_apply (k : ℕ → ℕ) (M N : ex2Algebra k 0) (i j : Fin 10) :
    (M + N) i j = M i j + N i j := by
  change (ex2ZeroEquiv k (M + N)) i j = _
  rw [map_add, CStarMatrix.add_apply]
  rfl

@[simp]
lemma ex2Algebra_zero_sub_apply (k : ℕ → ℕ) (M N : ex2Algebra k 0) (i j : Fin 10) :
    (M - N) i j = M i j - N i j := by
  change (ex2ZeroEquiv k (M - N)) i j = _
  rw [map_sub, CStarMatrix.sub_apply]
  rfl

@[simp]
lemma ex2Algebra_zero_neg_apply (k : ℕ → ℕ) (M : ex2Algebra k 0) (i j : Fin 10) :
    (-M) i j = -M i j := by
  change (ex2ZeroEquiv k (-M)) i j = _
  rw [map_neg, CStarMatrix.neg_apply]
  rfl

@[simp]
lemma ex2Algebra_zero_smul_apply (k : ℕ → ℕ) (c : ℂ) (M : ex2Algebra k 0) (i j : Fin 10) :
    (c • M) i j = c • M i j := by
  change (ex2ZeroEquiv k (c • M)) i j = _
  rw [map_smul, CStarMatrix.smul_apply]
  rfl

lemma ex2Algebra_zero_mul_apply (k : ℕ → ℕ) (M N : ex2Algebra k 0) (i j : Fin 10) :
    (M * N) i j = ∑ r : Fin 10, M i r * N r j := by
  change (ex2ZeroEquiv k (M * N)) i j = _
  rw [map_mul, CStarMatrix.mul_apply]
  rfl

lemma ex2Algebra_zero_star_apply (k : ℕ → ℕ) (M : ex2Algebra k 0) (i j : Fin 10) :
    (star M) i j = star (M j i) := by
  change (ex2ZeroEquiv k (star M)) i j = _
  rw [map_star, CStarMatrix.star_apply]
  rfl

@[simp]
lemma ex2Algebra_succ_zero_apply (k : ℕ → ℕ) (n : ℕ) (i j : Fin (10 ^ k n)) :
    (0 : ex2Algebra k (n + 1)) i j = 0 := by
  change (ex2SuccEquiv k n 0) i j = 0
  rw [map_zero, CStarMatrix.zero_apply]

@[simp]
lemma ex2Algebra_succ_one_apply_eq (k : ℕ → ℕ) (n : ℕ) (i : Fin (10 ^ k n)) :
    (1 : ex2Algebra k (n + 1)) i i = 1 := by
  change (ex2SuccEquiv k n 1) i i = 1
  rw [map_one, CStarMatrix.one_apply_eq]

@[simp]
lemma ex2Algebra_succ_one_apply_ne (k : ℕ → ℕ) (n : ℕ) {i j : Fin (10 ^ k n)} (h : i ≠ j) :
    (1 : ex2Algebra k (n + 1)) i j = 0 := by
  change (ex2SuccEquiv k n 1) i j = 0
  rw [map_one, CStarMatrix.one_apply_ne h]

@[simp]
lemma ex2Algebra_succ_add_apply (k : ℕ → ℕ) (n : ℕ) (M N : ex2Algebra k (n + 1))
    (i j : Fin (10 ^ k n)) :
    (M + N) i j = M i j + N i j := by
  change (ex2SuccEquiv k n (M + N)) i j = _
  rw [map_add, CStarMatrix.add_apply]
  rfl

@[simp]
lemma ex2Algebra_succ_sub_apply (k : ℕ → ℕ) (n : ℕ) (M N : ex2Algebra k (n + 1))
    (i j : Fin (10 ^ k n)) :
    (M - N) i j = M i j - N i j := by
  change (ex2SuccEquiv k n (M - N)) i j = _
  rw [map_sub, CStarMatrix.sub_apply]
  rfl

@[simp]
lemma ex2Algebra_succ_neg_apply (k : ℕ → ℕ) (n : ℕ) (M : ex2Algebra k (n + 1))
    (i j : Fin (10 ^ k n)) :
    (-M) i j = -M i j := by
  change (ex2SuccEquiv k n (-M)) i j = _
  rw [map_neg, CStarMatrix.neg_apply]
  rfl

@[simp]
lemma ex2Algebra_succ_smul_apply (k : ℕ → ℕ) (n : ℕ) (c : ℂ) (M : ex2Algebra k (n + 1))
    (i j : Fin (10 ^ k n)) :
    (c • M) i j = c • M i j := by
  change (ex2SuccEquiv k n (c • M)) i j = _
  rw [map_smul, CStarMatrix.smul_apply]
  rfl

lemma ex2Algebra_succ_mul_apply (k : ℕ → ℕ) (n : ℕ) (M N : ex2Algebra k (n + 1))
    (i j : Fin (10 ^ k n)) :
    (M * N) i j = ∑ r : Fin (10 ^ k n), M i r * N r j := by
  change (ex2SuccEquiv k n (M * N)) i j = _
  rw [map_mul, CStarMatrix.mul_apply]
  rfl

lemma ex2Algebra_succ_star_apply (k : ℕ → ℕ) (n : ℕ) (M : ex2Algebra k (n + 1))
    (i j : Fin (10 ^ k n)) :
    (star M) i j = star (M j i) := by
  change (ex2SuccEquiv k n (star M)) i j = _
  rw [map_star, CStarMatrix.star_apply]
  rfl

/-- Total matrix dimension $L_n = 10 \prod_{i=0}^{n-1} 10^{k_i}$ of stage `ex2Algebra k n`. -/
@[expose]
def ex2Size (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 10
  | n + 1 => 10 ^ k n * ex2Size k n

@[simp]
lemma ex2Size_zero (k : ℕ → ℕ) : ex2Size k 0 = 10 := by rfl

@[simp]
lemma ex2Size_succ (k : ℕ → ℕ) (n : ℕ) :
    ex2Size k (n + 1) = 10 ^ k n * ex2Size k n := by rfl

lemma ex2Size_pos (k : ℕ → ℕ) (n : ℕ) : 0 < ex2Size k n := by
  induction n with
  | zero => norm_num [ex2Size_zero]
  | succ n ih => exact Nat.mul_pos (by positivity) ih

private lemma ofMatrix_diagonal_apply {m A : Type*} [DecidableEq m] [Zero A]
    (d : m → A) (i j : m) :
    CStarMatrix.ofMatrix (Matrix.diagonal d) i j = if i = j then d i else 0 :=
  Matrix.diagonal_apply d i j

private def ex2EvalConstScalar (t : unitInterval) :
    C(unitInterval, ℂ) →⋆ₐ[ℂ] C(unitInterval, ℂ) where
  toFun g := ContinuousMap.const unitInterval (g t)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private def ex2EvalConstSucc {m : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (φ : A →⋆ₐ[ℂ] A) :
    CStarMatrix (Fin m) (Fin m) A →⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A where
  toFun M := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ φ (M i j))
  map_one' := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_mul' M N := by
    refine CStarMatrix.ext fun i j ↦ ?_
    simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_zero' := by
    refine CStarMatrix.ext fun i j ↦ ?_
    simp
  map_add' M N := by
    refine CStarMatrix.ext fun i j ↦ ?_
    simp
  commutes' c := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [h, Algebra.algebraMap_eq_smul_one]
  map_star' M := by
    refine CStarMatrix.ext fun i j ↦ ?_
    simp [CStarMatrix.star_apply, map_star]

/-- Entrywise constant evaluation $f \mapsto f(t)$ as a unital $*$-endomorphism of
`ex2Algebra k n`. -/
def ex2EvalConst (k : ℕ → ℕ) (t : unitInterval) (n : ℕ) :
    ex2Algebra k n →⋆ₐ[ℂ] ex2Algebra k n :=
  match n with
  | 0 =>
    ((ex2ZeroEquiv k).symm.toStarAlgHom.comp (ex2EvalConstSucc (ex2EvalConstScalar t))).comp
      (ex2ZeroEquiv k).toStarAlgHom
  | n + 1 =>
    ((ex2SuccEquiv k n).symm.toStarAlgHom.comp (ex2EvalConstSucc (ex2EvalConst k t n))).comp
      (ex2SuccEquiv k n).toStarAlgHom

@[simp]
lemma ex2EvalConst_zero_apply (k : ℕ → ℕ) (t : unitInterval) (M : ex2Algebra k 0)
    (i j : Fin 10) (s : unitInterval) :
    ex2EvalConst k t 0 M i j s = M i j t := by rfl

@[simp]
lemma ex2EvalConst_succ_apply (k : ℕ → ℕ) (t : unitInterval) (n : ℕ)
    (M : ex2Algebra k (n + 1)) (i j : Fin (10 ^ k n)) :
    ex2EvalConst k t (n + 1) M i j = ex2EvalConst k t n (M i j) := by rfl

@[simp]
lemma ex2ZeroEquiv_ex2EvalConst (k : ℕ → ℕ) (t : unitInterval) (M : ex2Algebra k 0)
    (i j : Fin 10) (s : unitInterval) :
    ex2ZeroEquiv k (ex2EvalConst k t 0 M) i j s = ex2ZeroEquiv k M i j t := by rfl

@[simp]
lemma ex2SuccEquiv_ex2EvalConst (k : ℕ → ℕ) (t : unitInterval) (n : ℕ)
    (M : ex2Algebra k (n + 1)) (i j : Fin (10 ^ k n)) :
    ex2SuccEquiv k n (ex2EvalConst k t (n + 1) M) i j =
      ex2EvalConst k t n (ex2SuccEquiv k n M i j) := by rfl

private def ex2StepMapAux (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) :
    ex2Algebra k n →⋆ₐ[ℂ] CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n)) (ex2Algebra k n) where
  toFun f :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin (10 ^ k n) ↦
      if i.val + 1 < 10 ^ k n then f else ex2EvalConst k (x n) n f)
  map_one' := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [ofMatrix_diagonal_apply, ↓reduceIte, CStarMatrix.one_apply_eq]
      split_ifs <;> simp
    · rw [ofMatrix_diagonal_apply, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
        CStarMatrix.one_apply_ne h]
  map_mul' f g := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [ofMatrix_diagonal_apply, ↓reduceIte, CStarMatrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        split_ifs <;> simp
      · intro r _ hri
        rw [ite_eq_right_iff.mpr (fun h' ↦ (hri h'.symm).elim), zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp only [ofMatrix_diagonal_apply, h, ↓reduceIte, CStarMatrix.mul_apply]
      refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
      by_cases hri : i = r
      · subst hri
        rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ (hri h').elim), zero_mul]
  map_zero' := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [ofMatrix_diagonal_apply, ↓reduceIte, CStarMatrix.zero_apply]
      split_ifs <;> simp
    · rw [ofMatrix_diagonal_apply, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
        CStarMatrix.zero_apply]
  map_add' f g := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [ofMatrix_diagonal_apply, ↓reduceIte, CStarMatrix.add_apply]
      split_ifs <;> simp
    · rw [ofMatrix_diagonal_apply, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
        CStarMatrix.add_apply, ofMatrix_diagonal_apply,
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), ofMatrix_diagonal_apply,
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), add_zero]
  commutes' c := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [CStarMatrix.algebraMap_apply, ofMatrix_diagonal_apply, ↓reduceIte]
      split_ifs
      · rfl
      · exact AlgHomClass.commutes (ex2EvalConst k (x n) n) c
    · rw [CStarMatrix.algebraMap_apply, ofMatrix_diagonal_apply,
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
  map_star' f := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [ofMatrix_diagonal_apply, ↓reduceIte, CStarMatrix.star_apply]
      by_cases hlt : i.val + 1 < 10 ^ k n
      · simp [hlt]
      · simp [hlt, map_star]
    · rw [CStarMatrix.star_apply, ofMatrix_diagonal_apply,
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), ofMatrix_diagonal_apply,
        ite_eq_right_iff.mpr (fun h' ↦ (h h'.symm).elim), star_zero]

/-- Connecting unital $*$-homomorphism $\varphi_{n, n+1} : A_{n+1} \to A_{n+2}$ of Example
`\label{Ex2}`, placing `f` in the first $10^{k_n} - 1$ diagonal blocks and the constant
evaluation `f(x_n)` in the final diagonal block. -/
def ex2StepMap (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) :
    ex2Algebra k n →⋆ₐ[ℂ] ex2Algebra k (n + 1) :=
  (ex2SuccEquiv k n).symm.toStarAlgHom.comp (ex2StepMapAux x k n)

@[simp]
lemma ex2SuccEquiv_ex2StepMap (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) (f : ex2Algebra k n) :
    ex2SuccEquiv k n (ex2StepMap x k n f) =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin (10 ^ k n) ↦
        if i.val + 1 < 10 ^ k n then f else ex2EvalConst k (x n) n f) := by
  exact (ex2SuccEquiv k n).apply_symm_apply _

@[simp]
lemma ex2StepMap_apply (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) (f : ex2Algebra k n)
    (i j : Fin (10 ^ k n)) :
    ex2StepMap x k n f i j =
      if i = j then (if i.val + 1 < 10 ^ k n then f else ex2EvalConst k (x n) n f) else 0 :=
  ofMatrix_diagonal_apply _ i j

/-- Each connecting map `ex2StepMap x k n` is injective whenever `1 ≤ k n`. -/
theorem ex2StepMap_injective (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) (hk : 1 ≤ k n) :
    Function.Injective (ex2StepMap x k n) := by
  intro f g hfg
  have h10 : 2 ≤ 10 ^ k n := by
    calc
      2 ≤ 10 ^ 1 := by decide
      _ ≤ 10 ^ k n := Nat.pow_le_pow_right (by decide) hk
  let i0 : Fin (10 ^ k n) := ⟨0, by omega⟩
  have h00 : ex2StepMap x k n f i0 i0 = ex2StepMap x k n g i0 i0 := by rw [hfg]
  have hlt : i0.val + 1 < 10 ^ k n := by simp [i0]; omega
  simpa [ex2StepMap_apply, hlt] using h00

/-- Iterated connecting unital $*$-homomorphism $\varphi_{m, n} : A_{m+1} \to A_{n+1}$. -/
def ex2Connect (x : ℕ → unitInterval) (k : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ex2Algebra k m →⋆ₐ[ℂ] ex2Algebra k n :=
  CStarAlgebra.seqConnect (ex2StepMap x k) hmn

lemma ex2Connect_def (x : ℕ → unitInterval) (k : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ex2Connect x k hmn = CStarAlgebra.seqConnect (ex2StepMap x k) hmn := by rfl

/-- The sequential inductive limit $C^*$-algebra $A = \varinjlim (A_n, \varphi_{n, n+1})$ of
Example `\label{Ex2}`. -/
abbrev ex2Limit (x : ℕ → unitInterval) (k : ℕ → ℕ) : Type :=
  CStarAlgebra.SeqInductiveLimit (ex2StepMap x k)

/-- Canonical stage embedding $\varphi_{n+1, \infty} : A_{n+1} \to A$. -/
def ex2Embed (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) :
    ex2Algebra k n →⋆ₐ[ℂ] ex2Limit x k :=
  CStarAlgebra.SeqInductiveLimit.embed (ex2StepMap x k) n

lemma ex2Embed_def (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) :
    ex2Embed x k n = CStarAlgebra.SeqInductiveLimit.embed (ex2StepMap x k) n := by rfl

private lemma cstarMatrix_sum_apply {m n A ι : Type*} [AddCommMonoid A]
    (s : Finset ι) (f : ι → CStarMatrix m n A) (i : m) (j : n) :
    (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Flattening isomorphism $M_p(M_q(R)) \simeq⋆ₐ[ℂ] M_{p q}(R)$ via `finProdFinEquiv`. -/
def cstarMatrixFlattenEquiv (p q : ℕ) (R : Type*) [CStarAlgebra R] :
    CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) R) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (p * q)) (Fin (p * q)) R where
  toFun M := CStarMatrix.ofMatrix (Matrix.of fun r s ↦
    M (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1
      (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2)
  invFun N := CStarMatrix.ofMatrix (Matrix.of fun a b ↦
    CStarMatrix.ofMatrix (Matrix.of fun c d ↦
      N (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d))))
  left_inv M := by
    ext a b c d
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
  right_inv N := by
    ext r s
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, finProdFinEquiv.apply_symm_apply]
  map_mul' M N := by
    ext r s
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rw [cstarMatrix_sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [finProdFinEquiv.symm_apply_apply, CStarMatrix.mul_apply]
  map_add' M N := by ext r s; simp
  map_smul' c M := by ext r s; simp
  map_star' M := by ext r s; simp [CStarMatrix.star_apply]

@[simp]
lemma cstarMatrixFlattenEquiv_apply {p q : ℕ} {R : Type*} [CStarAlgebra R]
    (M : CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) R))
    (a b : Fin p) (c d : Fin q) :
    cstarMatrixFlattenEquiv p q R M (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) =
      M a b c d := by
  change M (finProdFinEquiv.symm (finProdFinEquiv (a, c))).1
      (finProdFinEquiv.symm (finProdFinEquiv (b, d))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a, c))).2
      (finProdFinEquiv.symm (finProdFinEquiv (b, d))).2 = M a b c d
  rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- Canonical unital $*$-isomorphism flattening `ex2Algebra k n` onto
$M_{L_n}(C([0,1], \mathbb{C}))$. -/
def ex2FlatEquiv (k : ℕ → ℕ) (n : ℕ) :
    ex2Algebra k n ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (ex2Size k n)) (Fin (ex2Size k n)) C(unitInterval, ℂ) :=
  match n with
  | 0 => StarAlgEquiv.refl ℂ _
  | n + 1 =>
    let ih := ex2FlatEquiv k n
    let mapMat : CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n)) (ex2Algebra k n) ≃⋆ₐ[ℂ]
        CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n))
          (CStarMatrix (Fin (ex2Size k n)) (Fin (ex2Size k n)) C(unitInterval, ℂ)) :=
      { toFun := fun M ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ih (M i j))
        invFun := fun N ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ih.symm (N i j))
        left_inv := fun M ↦ by ext i j; simp
        right_inv := fun N ↦ by ext i j; simp
        map_mul' := fun M N ↦ by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
        map_add' := fun M N ↦ by ext i j; simp
        map_smul' := fun c M ↦ by ext i j; simp
        map_star' := fun M ↦ by ext i j; simp [CStarMatrix.star_apply, map_star] }
    (ex2SuccEquiv k n).trans
      (mapMat.trans (cstarMatrixFlattenEquiv (10 ^ k n) (ex2Size k n) C(unitInterval, ℂ)))

lemma ex2FlatEquiv_zero (k : ℕ → ℕ) (M : ex2Algebra k 0) :
    ex2FlatEquiv k 0 M = M := by rfl

@[simp]
lemma ex2FlatEquiv_zero_apply (k : ℕ → ℕ) (M : ex2Algebra k 0) (r s : Fin (ex2Size k 0)) :
    ex2FlatEquiv k 0 M r s =
      ex2ZeroEquiv k M (Fin.cast (ex2Size_zero k) r) (Fin.cast (ex2Size_zero k) s) := by
  rfl

@[simp]
lemma ex2FlatEquiv_succ_apply (k : ℕ → ℕ) (n : ℕ) (M : ex2Algebra k (n + 1))
    (a b : Fin (10 ^ k n)) (c d : Fin (ex2Size k n)) :
    ex2FlatEquiv k (n + 1) M (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) =
      ex2FlatEquiv k n (M a b) c d := by
  change (cstarMatrixFlattenEquiv (10 ^ k n) (ex2Size k n) C(unitInterval, ℂ))
    (CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ex2FlatEquiv k n (M i j)))
    (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) = ex2FlatEquiv k n (M a b) c d
  rw [cstarMatrixFlattenEquiv_apply]
  rfl

/-- Flattening intertwines `ex2EvalConst k t n` with entrywise evaluation at `t`. -/
theorem ex2FlatEquiv_ex2EvalConst (k : ℕ → ℕ) (t : unitInterval) :
    ∀ (n : ℕ) (f : ex2Algebra k n) (r s : Fin (ex2Size k n)) (u : unitInterval),
      ex2FlatEquiv k n (ex2EvalConst k t n f) r s u = ex2FlatEquiv k n f r s t
  | 0, f, r, s, u => by rfl
  | n + 1, f, r, s, u => by
    obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, d⟩, rfl⟩ := finProdFinEquiv.surjective s
    rw [ex2FlatEquiv_succ_apply, ex2FlatEquiv_succ_apply, ex2EvalConst_succ_apply]
    exact ex2FlatEquiv_ex2EvalConst k t n (f a b) c d u

/-- Scalar embedding $C([0,1], \mathbb{C}) \to⋆ₐ[ℂ] A_{n+1}$ placing `g` on the scalar
diagonal. -/
def ex2ScalarHom (k : ℕ → ℕ) (n : ℕ) : C(unitInterval, ℂ) →⋆ₐ[ℂ] ex2Algebra k n :=
  (ex2FlatEquiv k n).symm.toStarAlgHom.comp
    { toFun := fun g ↦ CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin (ex2Size k n) ↦ g)
      map_one' := by
        ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h, CStarMatrix.one_apply]
      map_mul' := fun g₁ g₂ ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp [CStarMatrix.mul_apply, Matrix.diagonal]
        · simp [CStarMatrix.mul_apply, Matrix.diagonal, h]
      map_zero' := by ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
      map_add' := fun g₁ g₂ ↦ by ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
      commutes' := fun c ↦ by
        ext i j; by_cases h : i = j <;>
          simp [Algebra.algebraMap_eq_smul_one, Matrix.diagonal, h]
      map_star' := fun g ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp [CStarMatrix.star_apply, Matrix.diagonal]
        · simp [CStarMatrix.star_apply, Matrix.diagonal, h, Ne.symm h] }

@[simp]
lemma ex2FlatEquiv_ex2ScalarHom (k : ℕ → ℕ) (n : ℕ) (g : C(unitInterval, ℂ))
    (i j : Fin (ex2Size k n)) :
    ex2FlatEquiv k n (ex2ScalarHom k n g) i j = if i = j then g else 0 := by
  by_cases h : i = j <;> simp [ex2ScalarHom, Matrix.diagonal, h]

private def ex2RemarkUnitaryEpsAux (k : ℕ → ℕ) (n : ℕ) (ε : ℝ) :
    unitary (CStarMatrix (Fin (10 ^ k n)) (Fin (10 ^ k n)) (ex2Algebra k n)) :=
  ⟨CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin (10 ^ k n) ↦
    ex2ScalarHom k n <|
      if i.val = 0 then
        (expLinearUnitary (-2 * Real.pi * (((10 ^ k n : ℝ) - 1) / (10 ^ k n : ℝ) - ε)) :
          C(unitInterval, ℂ))
      else
        (expLinearUnitary (2 * Real.pi * (1 / (10 ^ k n : ℝ) - ε)) :
          C(unitInterval, ℂ))),
   by
     rw [Unitary.mem_iff]
     constructor
     · refine CStarMatrix.ext fun i j ↦ ?_
       by_cases h : i = j
       · subst h
         simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, ofMatrix_diagonal_apply,
           CStarMatrix.one_apply_eq]
         rw [Finset.sum_eq_single i]
         · simp only [↓reduceIte]
           rw [← map_star, ← map_mul]
           split_ifs
           · rw [Unitary.coe_star_mul_self, map_one]
           · rw [Unitary.coe_star_mul_self, map_one]
         · intro r _ hri
           rw [ite_eq_right_iff.mpr (fun h' ↦ (hri h').elim), mul_zero]
         · intro hi; exact (hi (Finset.mem_univ i)).elim
       · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, ofMatrix_diagonal_apply,
           CStarMatrix.one_apply_ne h]
         refine Finset.sum_eq_zero fun r _ ↦ ?_
         by_cases hri : r = i
         · subst hri
           rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), mul_zero]
         · rw [ite_eq_right_iff.mpr (fun h' ↦ (hri h').elim), star_zero, zero_mul]
     · refine CStarMatrix.ext fun i j ↦ ?_
       by_cases h : i = j
       · subst h
         simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, ofMatrix_diagonal_apply,
           CStarMatrix.one_apply_eq]
         rw [Finset.sum_eq_single i]
         · simp only [↓reduceIte]
           rw [← map_star, ← map_mul]
           split_ifs
           · rw [(expLinearUnitary _).2.2, map_one]
           · rw [(expLinearUnitary _).2.2, map_one]
         · intro r _ hri
           rw [ite_eq_right_iff.mpr (fun h' ↦ (hri h'.symm).elim), star_zero, mul_zero]
         · intro hi; exact (hi (Finset.mem_univ i)).elim
       · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, ofMatrix_diagonal_apply,
           CStarMatrix.one_apply_ne h]
         refine Finset.sum_eq_zero fun r _ ↦ ?_
         by_cases hri : i = r
         · subst hri
           simp [Ne.symm h]
         · rw [ite_eq_right_iff.mpr (fun h' ↦ (hri h').elim), zero_mul]⟩

/-- Perturbed Remark 3.16 unitary at stage `n + 1`: the $10^{k_n} \times 10^{k_n}$ diagonal
matrix over `ex2Algebra k n` whose `(0, 0)` block is
$e^{-2\pi i t ((10^{k_n}-1)/10^{k_n}-\varepsilon)} 1$ and whose remaining blocks are
$e^{2\pi i t (1/10^{k_n}-\varepsilon)} 1$. -/
def ex2RemarkUnitaryEps (k : ℕ → ℕ) (n : ℕ) (ε : ℝ) : unitary (ex2Algebra k (n + 1)) :=
  let u := ex2RemarkUnitaryEpsAux k n ε
  ⟨(ex2SuccEquiv k n).symm u.1, by
    rw [Unitary.mem_iff]
    constructor <;> · rw [← map_star, ← map_mul]; simp⟩

@[simp]
lemma ex2SuccEquiv_ex2RemarkUnitaryEps (k : ℕ → ℕ) (n : ℕ) (ε : ℝ) :
    ex2SuccEquiv k n (ex2RemarkUnitaryEps k n ε : ex2Algebra k (n + 1)) =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin (10 ^ k n) ↦
        ex2ScalarHom k n <|
          if i.val = 0 then
            (expLinearUnitary (-2 * Real.pi * (((10 ^ k n : ℝ) - 1) / (10 ^ k n : ℝ) - ε)) :
              C(unitInterval, ℂ))
          else
            (expLinearUnitary (2 * Real.pi * (1 / (10 ^ k n : ℝ) - ε)) :
              C(unitInterval, ℂ))) := by
  exact (ex2SuccEquiv k n).apply_symm_apply _

@[simp]
lemma ex2RemarkUnitaryEps_apply (k : ℕ → ℕ) (n : ℕ) (ε : ℝ) (i j : Fin (10 ^ k n)) :
    (ex2RemarkUnitaryEps k n ε : ex2Algebra k (n + 1)) i j =
      if i = j then
        ex2ScalarHom k n <|
          if i.val = 0 then
            (expLinearUnitary (-2 * Real.pi * (((10 ^ k n : ℝ) - 1) / (10 ^ k n : ℝ) - ε)) :
              C(unitInterval, ℂ))
          else
            (expLinearUnitary (2 * Real.pi * (1 / (10 ^ k n : ℝ) - ε)) :
              C(unitInterval, ℂ))
      else 0 :=
  ofMatrix_diagonal_apply _ i j

/-- The Remark 3.16 unitary at stage `n + 1` (with `ε = 0`). -/
def ex2RemarkUnitary (k : ℕ → ℕ) (n : ℕ) : unitary (ex2Algebra k (n + 1)) :=
  ex2RemarkUnitaryEps k n 0

lemma ex2RemarkUnitary_def (k : ℕ → ℕ) (n : ℕ) :
    ex2RemarkUnitary k n = ex2RemarkUnitaryEps k n 0 := by rfl

end InductiveSystem

end Papers.arxiv_1212_6809

end

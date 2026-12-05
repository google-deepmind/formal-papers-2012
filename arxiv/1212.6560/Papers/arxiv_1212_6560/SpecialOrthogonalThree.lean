module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Zeki Okuyucu, Ö. Gökmen Yıldız, Murat
   Tosun, "Spinor Frenet Equations in Three Dimensional Lie Groups", arXiv:1212.6560,
   https://arxiv.org/abs/1212.6560, DOI: https://doi.org/10.1007/s00006-016-0651-4. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1212_6560.SpinorFrenet
public import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Bi-Invariant Frenet Geometry and Spinor Frenet Equations on $SO(3)$

This module constructs the concrete three-dimensional special orthogonal Lie group $SO(3)$, its
standard bi-invariant Riemannian metric, its Lie-group torsion $\tau_G = 1/2$, its spinor Frenet
differential equation, and an explicit non-degenerate curved unit-speed composite-rotation witness
on $SO(3)$, following Section 3 of O. Zeki Okuyucu, Ö. Gökmen Yıldız, and Murat Tosun, *Spinor
Frenet equations in three dimensional Lie groups* (`arXiv:1212.6560v1`):

1. **Smooth three-dimensional Lie group carrier for $SO(3)$**: realizes `SO3Group` as the closed
   subgroup `SO3Subgroup` of `(Matrix (Fin 3) (Fin 3) ℝ)ˣ` cut out by the positive-definite form
   `realCliffordForm 3 0`, equips it with Cartan closed-subgroup manifold and Lie-group structures
   modelled on `SO3LieModel`, constructs `so3GroupContinuousMulEquiv` onto
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, establishes the Lie-algebra isomorphism
   `so3TangentLieEquiv` onto `LieAlgebra.Orthogonal.so (Fin 3) ℝ`, and proves that
   `Lie.adjointContinuousLinearMap` acts by matrix conjugation $A \mapsto g A g^{-1}$.
2. **Standard bi-invariant metric, standard basis, and $\tau_G = 1/2$**: transports the
   normalized trace inner product $\langle A, B \rangle_{\mathfrak{so}(3)} = \frac{1}{2}
   \mathrm{tr}(A^\top B)$ across `so3TangentLieEquiv` to define `so3BiInvariantMetric`, proves
   bi-invariance (`isBiInvariantRiemannianMetric_so3BiInvariantMetric`), lifts the standard
   infinitesimal rotation generators $(E_1, E_2, E_3)$ to `so3OrthonormalBasis`, and proves
   $\tau_G = 1/2$ on $(E_1, E_2, E_3)$, on every right-handed orthonormal frame, and along every
   $C^3$ unit-speed curve of positive geodesic curvature.
3. **Spinor Frenet equation on $SO(3)$**: establishes the bidirectional equivalence between the
   covariant (and left-trivialized) Frenet system on `SO3Group` and the single complex spinor
   equation $\phi'(s) = -\frac{i(\tau - 1/2)}{2}\phi(s) + \frac{\kappa}{2}\widehat{\phi(s)}$,
   together with smooth local unit spinor lifts along $C^3$ unit-speed curves.
4. **Concrete tilted-rotation witness**: defines `so3TiltedRotationCurve` on `SO3Group` via
   $R_z(\frac{4}{5}s) R_x(\frac{3}{5}s)$, proving $C^\infty$ smoothness, unit speed
   $\|\alpha'(s)\| = 1$, constant positive geodesic curvature $\kappa(s) = \frac{12}{25}$,
   $\tau_G(s) = \frac{1}{2}$, and existence of a smooth local unit spinor solution of the $SO(3)$
   spinor Frenet equation.

## Main declarations

* `Papers.«arxiv-1212.6560».SO3Subgroup`, `Papers.«arxiv-1212.6560».SO3LieModel`,
  `Papers.«arxiv-1212.6560».SO3Group`, `Papers.«arxiv-1212.6560».so3GroupContinuousMulEquiv`,
  `Papers.«arxiv-1212.6560».so3TangentLieEquiv`,
  `Papers.«arxiv-1212.6560».coe_so3TangentLieEquiv_adjointContinuousLinearMap`.
* `Papers.«arxiv-1212.6560».so3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».isBiInvariantRiemannianMetric_so3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».so3OrthonormalBasis`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_so3OrthonormalBasis`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_so3_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_so3`.
* `Papers.«arxiv-1212.6560».lie_frenet_so3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».covariant_frenet_so3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».spinor_frenet_so3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_so3`.
* `Papers.«arxiv-1212.6560».so3TiltedRotationCurve`,
  `Papers.«arxiv-1212.6560».contMDiff_so3TiltedRotationCurve`,
  `Papers.«arxiv-1212.6560».norm_curveVelocity_so3TiltedRotationCurve`,
  `Papers.«arxiv-1212.6560».lieCurvature_so3TiltedRotationCurve`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_so3TiltedRotationCurve`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_so3TiltedRotationCurve`.

## Source correspondence

In `main.tex` (`arXiv:1212.6560v1`):
* `\label{rem 3.1}` (item ii): `Papers.«arxiv-1212.6560».so3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».isBiInvariantRiemannianMetric_so3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_so3OrthonormalBasis`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_so3_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_so3`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_so3TiltedRotationCurve`.
* `\label{cor 3.2}`: `Papers.«arxiv-1212.6560».lie_frenet_so3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».covariant_frenet_so3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».spinor_frenet_so3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_so3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_so3TiltedRotationCurve`.
-/

public section

noncomputable section

namespace Papers.arxiv_1212_6560

open TauCeti.Manifold TauCeti.Lie InnerProductGeometry Matrix Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Matrix.Norms.Operator RealInnerProductSpace Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-! ### 1. Lie Algebra $\mathfrak{so}(3)$ and Smooth 3D Lie Group Carrier `SO3Group` -/

/-- The special orthogonal subgroup $SO(3) \subset GL(3, \mathbb{R})$ realized as the range of
`QuadraticMap.specialOrthogonalToGeneralLinear` on the positive-definite form
`realCliffordForm 3 0`. -/
def SO3Subgroup : Subgroup (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (show QuadraticForm ℝ (Fin 3 → ℝ) from TauCeti.realCliffordForm 3 0))

/-- Model vector space for `SO3Group`: the ambient Lie subalgebra of `SO3Subgroup` inside
`LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ`. -/
abbrev SO3LieModel : Type :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) SO3Subgroup).toSubmodule

/-- Concrete smooth Lie group carrier for the three-dimensional special orthogonal group $SO(3)$,
realized as the closed subgroup `SO3Subgroup` of `(Matrix (Fin 3) (Fin 3) ℝ)ˣ`. -/
abbrev SO3Group : Type := ↥SO3Subgroup

/-- Cached normed additive group structure on `SO3LieModel`. -/
instance instNormedAddCommGroupSO3LieModel : NormedAddCommGroup SO3LieModel := inferInstance

/-- Cached real normed vector space structure on `SO3LieModel`. -/
instance instNormedSpaceSO3LieModel : NormedSpace ℝ SO3LieModel := inferInstance

/-- Finite-dimensionality of `SO3LieModel` over `ℝ`. -/
instance instFiniteDimensionalSO3LieModel : FiniteDimensional ℝ SO3LieModel := by
  let _ : LieGroup 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) 1 (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    LieGroup.of_le (m := 1) (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (n := ∞) (by simp)
        (1 : (Matrix (Fin 3) (Fin 3) ℝ)ˣ))
  infer_instance

/-- Completeness of the finite-dimensional model space `SO3LieModel`. -/
instance instCompleteSpaceSO3LieModel : CompleteSpace SO3LieModel :=
  FiniteDimensional.completeSpace ℝ SO3LieModel

/-- Closedness of `SO3Subgroup` in `(Matrix (Fin 3) (Fin 3) ℝ)ˣ`. -/
theorem isClosed_SO3Subgroup : IsClosed (SO3Subgroup : Set (Matrix (Fin 3) (Fin 3) ℝ)ˣ) := by
  rw [SO3Subgroup, MonoidHom.coe_range]
  exact TauCeti.QuadraticMap.isClosed_range_specialOrthogonalToGeneralLinear_realCliffordForm 3

/-- Embedded Lie-subgroup structure on `SO3Group` inside `(Matrix (Fin 3) (Fin 3) ℝ)ˣ` obtained
from Cartan's closed-subgroup theorem. -/
def so3EmbeddedLieSubgroupData :
    TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      SO3Subgroup SO3LieModel :=
  let _ : T2Space (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ))
    isClosed_SO3Subgroup

/-- Closed-subgroup smooth manifold charts on `SO3Group` modelled on `SO3LieModel`. -/
instance instChartedSpaceSO3Group : ChartedSpace SO3LieModel SO3Group :=
  so3EmbeddedLieSubgroupData.chartedSpace

/-- Smooth ($C^\infty$) real Lie-group structure on `SO3Group`. -/
instance instLieGroupSO3Group : LieGroup 𝓘(ℝ, SO3LieModel) ∞ SO3Group :=
  so3EmbeddedLieSubgroupData.lieGroup

/-- `minSmoothness ℝ 3` Lie-group instance on `SO3Group`, enabling direct synthesis of `LieRing`
and `LieAlgebra ℝ` on `GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group` without local instances. -/
instance instLieGroupMinSmoothnessSO3Group :
    LieGroup 𝓘(ℝ, SO3LieModel) (minSmoothness ℝ 3) SO3Group :=
  LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)

/-- $C^1$ real Lie-group structure on `SO3Group`, enabling direct synthesis of $C^1$ Lie-group and
left-invariant vector-field operations without local instances. -/
instance instLieGroupOneSO3Group : LieGroup 𝓘(ℝ, SO3LieModel) 1 SO3Group :=
  LieGroup.of_le (m := 1) (n := ∞) (by simp)

/-- Smooth manifold structure ($C^\infty$) on `SO3Group`. -/
instance instIsManifoldInftySO3Group : IsManifold 𝓘(ℝ, SO3LieModel) ∞ SO3Group := inferInstance

/-- $C^1$ manifold structure on `SO3Group`. -/
instance instIsManifoldOneSO3Group : IsManifold 𝓘(ℝ, SO3LieModel) 1 SO3Group :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Hausdorff separation on `SO3Group`. -/
instance instT2SpaceSO3Group : T2Space SO3Group :=
  ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, SO3LieModel) ∞

/-- An invertible $3 \times 3$ real matrix lies in `SO3Subgroup` if and only if its underlying
matrix lies in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem mem_SO3Subgroup_iff (U : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
    U ∈ SO3Subgroup ↔ (U : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [SO3Subgroup]
  exact TauCeti.QuadraticMap.mem_range_specialOrthogonalToGeneralLinear_realCliffordForm_iff 3 U

/-- Explicit topological group isomorphism identifying `SO3Group` with
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
def so3GroupContinuousMulEquiv : SO3Group ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun g := ⟨((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ),
    (mem_SO3Subgroup_iff g.1).mp g.2⟩
  invFun A := ⟨Unitary.toUnits (⟨(A : Matrix (Fin 3) (Fin 3) ℝ), A.prop.1⟩ :
      Matrix.orthogonalGroup (Fin 3) ℝ), (mem_SO3Subgroup_iff _).mpr A.prop⟩
  left_inv g := Subtype.ext (Units.ext (Unitary.val_toUnits_apply _))
  right_inv A := Subtype.ext (by dsimp only; exact Unitary.val_toUnits_apply _)
  map_mul' _ _ := Subtype.ext rfl
  continuous_toFun :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (Unitary.continuous_toUnits.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

@[simp]
theorem coe_so3GroupContinuousMulEquiv (g : SO3Group) :
    ((so3GroupContinuousMulEquiv g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) =
      ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [so3GroupContinuousMulEquiv]
  rfl

@[simp]
theorem coe_so3GroupContinuousMulEquiv_symm (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (((so3GroupContinuousMulEquiv.symm A : SO3Group) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
      Matrix (Fin 3) (Fin 3) ℝ) =
      (A : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [so3GroupContinuousMulEquiv]
  exact Unitary.val_toUnits_apply _

/-- The underlying matrix of any element of `SO3Group` belongs to
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
@[simp]
theorem coe_so3Group_mem_specialOrthogonalGroup (g : SO3Group) :
    ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (mem_SO3Subgroup_iff g.1).mp g.2

/-- For every $g \in \mathrm{SO3Group}$, $g^\top g = I_3$. -/
@[simp, grind =]
theorem transpose_mul_coe_so3Group (g : SO3Group) :
    ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (coe_so3Group_mem_specialOrthogonalGroup g).1

/-- For every $g \in \mathrm{SO3Group}$, $g g^\top = I_3$. -/
@[simp, grind =]
theorem coe_so3Group_mul_transpose (g : SO3Group) :
    ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (coe_so3Group_mem_specialOrthogonalGroup g).1

/-- Coercing the group inverse $g^{-1} \in \mathrm{SO3Group}$ to $3 \times 3$ matrices yields the
transpose $g^\top$. -/
theorem coe_inv_so3Group_eq_transpose (g : SO3Group) :
    (((g⁻¹ : SO3Group) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) =
      ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  have hmem : ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) ∈
      unitary (Matrix (Fin 3) (Fin 3) ℝ) :=
    (coe_so3Group_mem_specialOrthogonalGroup g).1
  rw [Subgroup.coe_inv]
  have hstar := (Units.mem_unitary_iff_star_eq_inv.mp hmem).symm
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using hstar

/-- Compactness of `SO3Group`, inherited from `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
instance instCompactSpaceSO3Group : CompactSpace SO3Group :=
  let _ : CompactSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).symm
      |>.compactSpace
  so3GroupContinuousMulEquiv.symm.compactSpace

section TangentLieEquiv

private local instance (priority := 100) : LieRing (Matrix (Fin 3) (Fin 3) ℝ) :=
  LieRing.ofAssociativeRing

private local instance (priority := 100) : LieAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  LieAlgebra.ofAssociativeAlgebra

private theorem map_unitsLieAlgebraLieEquiv_lieSubalgebraOfSubgroup :
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) SO3Subgroup).map
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℝ)).toLieHom =
      LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [SO3Subgroup]
  ext A; rw [LieSubalgebra.mem_map]; constructor
  · rintro ⟨y, hy, rfl⟩
    change (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℝ)) y ∈
      LieAlgebra.Orthogonal.so (Fin 3) ℝ
    rwa [← TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_realCliffordForm_lieSubalgebra_iff_mem_so 3,
      LieEquiv.symm_apply_apply]
  · intro hA
    refine ⟨(TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℝ)).symm A, ?_,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℝ)).apply_symm_apply A⟩
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_realCliffordForm_lieSubalgebra_iff_mem_so
      3 A).mpr hA

private def so3SubalgebraLieEquivSo :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) SO3Subgroup ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  LieEquiv.ofSubalgebras
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) SO3Subgroup)
    (LieAlgebra.Orthogonal.so (Fin 3) ℝ)
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℝ))
    map_unitsLieAlgebraLieEquiv_lieSubalgebraOfSubgroup

/-- Explicit Lie-algebra isomorphism identifying `GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group` with
`LieAlgebra.Orthogonal.so (Fin 3) ℝ` (skew-symmetric $3 \times 3$ real matrices with commutator
bracket). -/
def so3TangentLieEquiv :
    GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  let _ : T2Space (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
  ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, SO3LieModel)) (G := SO3Group)
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, SO3LieModel)) (n := ∞) (by simp)
        (1 : SO3Group))).symm.trans
    so3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup).trans
    so3SubalgebraLieEquivSo

/-- Underlying matrix of `so3TangentLieEquiv u` equals the identity differential of the subgroup
inclusion `SO3Group →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ` applied to `u`. -/
theorem coe_so3TangentLieEquiv_eq_groupLieAlgebraMap
    (u : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group) :
    ((so3TangentLieEquiv u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (show Matrix (Fin 3) (Fin 3) ℝ from
        SO3Subgroup.subtype.groupLieAlgebraMap
          𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) u) := by
  let _ : T2Space (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
  let h₁ := ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, SO3LieModel)) (n := ∞) (by simp) (1 : SO3Group)
  let e₁ := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, SO3LieModel))
    (G := SO3Group) h₁
  have hval :
      ((so3TangentLieEquiv u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      unitsLieAlgebraEquiv (R := Matrix (Fin 3) (Fin 3) ℝ)
        (lieMap so3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u)) := by
    change ((LieEquiv.ofSubalgebras
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) SO3Subgroup)
        (LieAlgebra.Orthogonal.so (Fin 3) ℝ)
        (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℝ))
        map_unitsLieAlgebraLieEquiv_lieSubalgebraOfSubgroup
        (so3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup (e₁.symm u))) :
          Matrix (Fin 3) (Fin 3) ℝ) = _
    rw [LieEquiv.ofSubalgebras_apply,
      so3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply,
      so3EmbeddedLieSubgroupData.lieMapSubtypeVal_apply, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
  have hlie := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap
    so3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u)
  rw [e₁.apply_symm_apply] at hlie
  have hleft : unitsLieAlgebraEquiv (R := Matrix (Fin 3) (Fin 3) ℝ)
      (lieMap so3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u)) =
      (show Matrix (Fin 3) (Fin 3) ℝ from leftInvariantDerivationLieEquivGroupLieAlgebra
        (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (n := ∞) (by simp)
          (1 : (Matrix (Fin 3) (Fin 3) ℝ)ˣ))
        (lieMap so3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u))) := by
    rw [unitsLieAlgebraEquiv_apply, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  have hfun : (so3EmbeddedLieSubgroupData.subtypeVal : SO3Group → (Matrix (Fin 3) (Fin 3) ℝ)ˣ) =
      SO3Subgroup.subtype := funext so3EmbeddedLieSubgroupData.subtypeVal_apply
  have hmap : mfderiv 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
        so3EmbeddedLieSubgroupData.subtypeVal (1 : SO3Group) u =
      (SO3Subgroup.subtype.groupLieAlgebraMap
        𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) u := by
    rw [SO3Subgroup.subtype.groupLieAlgebraMap_apply 𝓘(ℝ, SO3LieModel) u]
    exact congrArg (fun L ↦ L (u : TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)))
      (mfderiv_congr (I := 𝓘(ℝ, SO3LieModel)) (I' := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ))
        (x := (1 : SO3Group)) hfun)
  exact hval.trans <| hleft.trans <| congrArg
    (fun z : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ ↦
      show Matrix (Fin 3) (Fin 3) ℝ from z)
    (hlie.trans hmap)

/-- Underlying matrix of `so3TangentLieEquiv u` equals the vector-valued manifold derivative at
`1` of the ambient inclusion `g ↦ ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ)`.
-/
theorem coe_so3TangentLieEquiv_eq_mvfderiv_coe
    (u : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group) :
    ((so3TangentLieEquiv u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      mvfderiv 𝓘(ℝ, SO3LieModel)
        (fun g : SO3Group ↦ ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ))
        (1 : SO3Group) u := by
  let _ : T2Space (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
  have hsub : MDifferentiableAt 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (fun g : SO3Group ↦ (g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ)) (1 : SO3Group) :=
    so3EmbeddedLieSubgroupData.contMDiff_subtypeVal.contMDiffAt.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (Units.val : (Matrix (Fin 3) (Fin 3) ℝ)ˣ → Matrix (Fin 3) (Fin 3) ℝ)
      (1 : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :=
    (Units.contMDiff_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, SO3LieModel))
    (I' := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (I'' := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ))
    (1 : SO3Group) hval hsub rfl u
  rw [Function.comp_def] at hcomp
  let ξ := mfderiv 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
    (fun g : SO3Group ↦ (g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ)) (1 : SO3Group) u
  have h1 : mvfderiv 𝓘(ℝ, SO3LieModel)
      (fun g : SO3Group ↦ ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ))
      (1 : SO3Group) u =
      mvfderiv 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
        (Units.val : (Matrix (Fin 3) (Fin 3) ℝ)ˣ → Matrix (Fin 3) (Fin 3) ℝ)
        (1 : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) ξ := by
    rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, ← mvfderiv_apply_eq_mfderiv_apply]
  have h2 : mvfderiv 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
        (Units.val : (Matrix (Fin 3) (Fin 3) ℝ)ˣ → Matrix (Fin 3) (Fin 3) ℝ)
        (1 : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) ξ = (show Matrix (Fin 3) (Fin 3) ℝ from ξ) :=
    (congrArg (fun L ↦ L ξ) (Units.mvfderiv_val (1 : (Matrix (Fin 3) (Fin 3) ℝ)ˣ))).trans rfl
  have h3 : (show Matrix (Fin 3) (Fin 3) ℝ from ξ) = (show Matrix (Fin 3) (Fin 3) ℝ from
      (SO3Subgroup.subtype.groupLieAlgebraMap
        𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) u) :=
    congrArg
      (fun z : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ ↦
        show Matrix (Fin 3) (Fin 3) ℝ from z)
      (SO3Subgroup.subtype.groupLieAlgebraMap_apply 𝓘(ℝ, SO3LieModel) u).symm
  exact (coe_so3TangentLieEquiv_eq_groupLieAlgebraMap u).trans (h1.trans (h2.trans h3)).symm

/-- On `SO3Group`, `adjointContinuousLinearMap g` acts in `LieAlgebra.Orthogonal.so (Fin 3) ℝ`
coordinates by matrix conjugation $A \mapsto g A g^{-1}$. -/
theorem coe_so3TangentLieEquiv_adjointContinuousLinearMap
    (g : SO3Group) (u : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group) :
    ((so3TangentLieEquiv (adjointContinuousLinearMap g u) :
        LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) *
        (((g⁻¹ : SO3Group) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [coe_so3TangentLieEquiv_eq_groupLieAlgebraMap, coe_so3TangentLieEquiv_eq_groupLieAlgebraMap]
  let ξ : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    (SO3Subgroup.subtype.groupLieAlgebraMap
      𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) u
  let x : Matrix (Fin 3) (Fin 3) ℝ := ξ
  have hnat :=
    SO3Subgroup.subtype.groupLieAlgebraMap_adjointContinuousLinearMap
      (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (J := 𝓘(ℝ, SO3LieModel)) g u
  have h1 := congrArg
    (fun z : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ ↦
      show Matrix (Fin 3) (Fin 3) ℝ from z) hnat
  have h2 := congrArg
    (fun z : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ ↦
      show Matrix (Fin 3) (Fin 3) ℝ from z)
    (TauCeti.Lie.tangentAd_apply (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ))
      (g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) ξ).symm
  exact h1.trans (h2.trans
    (TauCeti.Lie.tangentAd_units (R := Matrix (Fin 3) (Fin 3) ℝ)
      (g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) x))

end TangentLieEquiv

/-! ### 2. Standard Bi-Invariant Metric, Orthonormal Basis, and $\tau_G = 1/2$ on $SO(3)$ -/

private def so3IdentityBilinForm :
    LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group) where
  toFun u :=
    { toFun := fun v ↦
        (1 / 2 : ℝ) * Matrix.trace
          ((so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
            (so3TangentLieEquiv v : Matrix (Fin 3) (Fin 3) ℝ))
      map_add' := fun v w ↦ by
        simp only [map_add, AddMemClass.coe_add, Matrix.trace_add, mul_add]
      map_smul' := fun c v ↦ by
        simp only [map_smul, SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul,
          RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [map_add, AddMemClass.coe_add, Matrix.transpose_add, Matrix.add_mul,
      Matrix.trace_add, mul_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [map_smul, SetLike.val_smul, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.trace_smul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      smul_eq_mul]
    ring

/-- Continuous symmetric positive-definite bilinear form on `GroupLieAlgebra 𝓘(ℝ, SO3LieModel)
SO3Group` pulling back the normalized trace inner product
$\langle A, B \rangle_{\mathfrak{so}(3)} = \frac{1}{2}\mathrm{tr}(A^\top B)$ along
`so3TangentLieEquiv`. -/
def so3IdentityInner :
    GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group →L[ℝ] ℝ :=
  so3IdentityBilinForm.toContinuousBilinearMap

@[simp, grind =]
theorem so3IdentityInner_apply (u v : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group) :
    so3IdentityInner u v =
      (1 / 2 : ℝ) * Matrix.trace
        ((so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          (so3TangentLieEquiv v : Matrix (Fin 3) (Fin 3) ℝ)) := by
  simp only [so3IdentityInner, LinearMap.toContinuousBilinearMap_apply]; rfl

/-- Symmetry of `so3IdentityInner`. -/
theorem so3IdentityInner_symm (u v : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group) :
    so3IdentityInner u v = so3IdentityInner v u := by
  rw [so3IdentityInner_apply, so3IdentityInner_apply]
  congr 1
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Strict positive-definiteness of `so3IdentityInner`. -/
theorem so3IdentityInner_pos (u : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3Group) (hu : u ≠ 0) :
    0 < so3IdentityInner u u := by
  rw [so3IdentityInner_apply]
  set A : Matrix (Fin 3) (Fin 3) ℝ := (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ)
  have hA : A ≠ 0 := by
    intro h0
    apply hu
    apply EquivLike.injective so3TangentLieEquiv
    rw [map_zero]
    exact Subtype.ext h0
  have htr : Matrix.trace (Aᵀ * A) = ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ∑ j : Fin 3, (A i j) ^ 2 := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
  have hsum_nonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := Finset.sum_nonneg hnonneg
  have hsum_ne : (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2) ≠ 0 := by
    intro h0
    apply hA
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (A i k)).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  rw [htr]
  have hpos : 0 < ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := lt_of_le_of_ne hsum_nonneg hsum_ne.symm
  linarith

/-- Standard smooth bi-invariant Riemannian metric on `SO3Group`, constructed as the
left-invariant extension of the normalized trace inner product
$\langle A, B \rangle_{\mathfrak{so}(3)} = \frac{1}{2}\mathrm{tr}(A^\top B)$ on
`LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
def so3BiInvariantMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, SO3LieModel) ∞ SO3LieModel
      (fun x : SO3Group ↦ TangentSpace 𝓘(ℝ, SO3LieModel) x) :=
  TauCeti.leftInvariantMetric (I := 𝓘(ℝ, SO3LieModel)) (G := SO3Group)
    (m := ∞) (n := ∞) (by simp) so3IdentityInner so3IdentityInner_symm so3IdentityInner_pos

/-- Definitional unfolding of `so3BiInvariantMetric`. -/
theorem so3BiInvariantMetric_def :
    so3BiInvariantMetric = TauCeti.leftInvariantMetric (I := 𝓘(ℝ, SO3LieModel)) (G := SO3Group)
      (m := ∞) (n := ∞) (by simp) so3IdentityInner so3IdentityInner_symm so3IdentityInner_pos := by
  rfl

/-- The standard left-invariant metric `so3BiInvariantMetric` on `SO3Group` is bi-invariant. -/
theorem isBiInvariantRiemannianMetric_so3BiInvariantMetric :
    TauCeti.IsBiInvariantRiemannianMetric so3BiInvariantMetric := by
  rw [so3BiInvariantMetric_def, TauCeti.isBiInvariantRiemannianMetric_leftInvariantMetric_iff]
  intro g u v
  rw [so3IdentityInner_apply, so3IdentityInner_apply,
    coe_so3TangentLieEquiv_adjointContinuousLinearMap,
    coe_so3TangentLieEquiv_adjointContinuousLinearMap,
    coe_inv_so3Group_eq_transpose]
  set G : Matrix (Fin 3) (Fin 3) ℝ :=
    ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ)
  set A : Matrix (Fin 3) (Fin 3) ℝ := (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ)
  set B : Matrix (Fin 3) (Fin 3) ℝ := (so3TangentLieEquiv v : Matrix (Fin 3) (Fin 3) ℝ)
  congr 1
  calc
    Matrix.trace ((G * A * Gᵀ)ᵀ * (G * B * Gᵀ))
      = Matrix.trace (G * Aᵀ * (Gᵀ * G) * B * Gᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.trace ((G * Aᵀ * B) * Gᵀ) := by
          rw [transpose_mul_coe_so3Group g]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.trace (Gᵀ * (G * Aᵀ * B)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Gᵀ * G) * Aᵀ * B) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Aᵀ * B) := by rw [transpose_mul_coe_so3Group g, Matrix.one_mul]

/-- Canonical Riemannian bundle structure on `SO3Group` induced by `so3BiInvariantMetric`. -/
instance instRiemannianBundleSO3Group :
    RiemannianBundle (fun x : SO3Group ↦ TangentSpace 𝓘(ℝ, SO3LieModel) x) :=
  ⟨so3BiInvariantMetric.toRiemannianMetric⟩

/-- Smooth ($C^\infty$) Riemannian bundle structure on `SO3Group` from `so3BiInvariantMetric`. -/
instance instIsContMDiffRiemannianBundleInftySO3Group :
    IsContMDiffRiemannianBundle 𝓘(ℝ, SO3LieModel) ∞ SO3LieModel
      (fun x : SO3Group ↦ TangentSpace 𝓘(ℝ, SO3LieModel) x) :=
  Bundle.instIsContMDiffRiemannianBundle so3BiInvariantMetric

/-- $C^1$ Riemannian bundle structure on `SO3Group`, enabling direct synthesis of Levi-Civita and
Frenet invariants without local instances. -/
instance instIsContMDiffRiemannianBundleOneSO3Group :
    IsContMDiffRiemannianBundle 𝓘(ℝ, SO3LieModel) 1 SO3LieModel
      (fun x : SO3Group ↦ TangentSpace 𝓘(ℝ, SO3LieModel) x) :=
  instIsContMDiffRiemannianBundleInftySO3Group.of_le (by simp)

/-- At `1 : SO3Group`, `inner ℝ` agrees with $\frac{1}{2}\mathrm{tr}(A^\top B)$ along
`so3TangentLieEquiv`. -/
theorem inner_so3_tangentSpace_one (u v : TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)) :
    inner ℝ u v =
      (1 / 2 : ℝ) * Matrix.trace
        ((so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          (so3TangentLieEquiv v : Matrix (Fin 3) (Fin 3) ℝ)) := by
  change so3BiInvariantMetric.inner (1 : SO3Group) u v = _
  rw [so3BiInvariantMetric_def, TauCeti.leftInvariantMetric_inner_one, so3IdentityInner_apply]

private theorem so3_inner_mulInvariantVectorField (x : SO3Group)
    (a b : TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)) :
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b :=
  inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric
    isBiInvariantRiemannianMetric_so3BiInvariantMetric x a b

private theorem so3_lieInvariant_inner :
    LinearMap.BilinForm.lieInvariant (TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group))
      (innerₗ (TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group))) :=
  lieInvariant_inner_of_isBiInvariantRiemannianMetric
    isBiInvariantRiemannianMetric_so3BiInvariantMetric

private def so3GenMat1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, -1; 0, 1, 0]

private def so3GenMat2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, 0, 0; -1, 0, 0]

private def so3GenMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 0]

private theorem so3GenMat1_mem_so : so3GenMat1 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3GenMat1]

private theorem so3GenMat2_mem_so : so3GenMat2 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3GenMat2]

private theorem so3GenMat3_mem_so : so3GenMat3 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3GenMat3]

private def so3Gen1 : LieAlgebra.Orthogonal.so (Fin 3) ℝ := ⟨so3GenMat1, so3GenMat1_mem_so⟩
private def so3Gen2 : LieAlgebra.Orthogonal.so (Fin 3) ℝ := ⟨so3GenMat2, so3GenMat2_mem_so⟩
private def so3Gen3 : LieAlgebra.Orthogonal.so (Fin 3) ℝ := ⟨so3GenMat3, so3GenMat3_mem_so⟩

private theorem mem_so_fin3_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ↔
      A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧
      A 0 1 = -A 1 0 ∧ A 2 0 = -A 0 2 ∧ A 1 2 = -A 2 1 := by
  rw [LieAlgebra.Orthogonal.mem_so]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := congrFun (congrFun h 0) 0; simp at h0; linarith
    · have h1 := congrFun (congrFun h 1) 1; simp at h1; linarith
    · have h2 := congrFun (congrFun h 2) 2; simp at h2; linarith
    · have h01 := congrFun (congrFun h 0) 1; simp at h01; linarith
    · have h20 := congrFun (congrFun h 2) 0; simp at h20; linarith
    · have h12 := congrFun (congrFun h 1) 2; simp at h12; linarith
  · rintro ⟨h00, h11, h22, h01, h20, h12⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h01, h20, h12]

private theorem trace_transpose_mul_self_of_mem_so {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    Matrix.trace (Aᵀ * A) = 2 * ((A 2 1) ^ 2 + (A 0 2) ^ 2 + (A 1 0) ^ 2) := by
  rcases (mem_so_fin3_iff A).mp hA with ⟨h00, h11, h22, h01, h20, h12⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, h00, h11, h22, h01, h20, h12]
  ring

/-- Linear isometry equivalence identifying $T_1(SO(3))$ with $\mathbb{R}^3$ via the
$(E_1, E_2, E_3)$ infinitesimal-rotation coordinates of `so3TangentLieEquiv`. -/
def so3TangentLinearIsometryEquiv :
    TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2
    ![(so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 2 1,
      (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 0 2,
      (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 1 0]
  invFun v := so3TangentLieEquiv.symm
    (v.ofLp 0 • so3Gen1 + v.ofLp 1 • so3Gen2 + v.ofLp 2 • so3Gen3)
  left_inv u := by
    apply EquivLike.injective so3TangentLieEquiv
    dsimp only
    rw [so3TangentLieEquiv.apply_symm_apply]
    apply Subtype.ext
    rcases (mem_so_fin3_iff (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ)).mp
      (so3TangentLieEquiv u).2 with ⟨h00, h11, h22, h01, h20, h12⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [so3Gen1, so3Gen2, so3Gen3, so3GenMat1, so3GenMat2, so3GenMat3,
        h00, h11, h22, h01, h20, h12]
  right_inv v := by
    ext i; dsimp only; rw [so3TangentLieEquiv.apply_symm_apply]
    fin_cases i <;>
      simp [so3Gen1, so3Gen2, so3Gen3, so3GenMat1, so3GenMat2, so3GenMat3]
  map_add' u v := by
    ext i; simp only [map_add, AddMemClass.coe_add, Matrix.add_apply, PiLp.add_apply]
    fin_cases i <;> simp
  map_smul' c u := by
    ext i
    simp only [map_smul, SetLike.val_smul, Matrix.smul_apply, RingHom.id_apply, PiLp.smul_apply,
      smul_eq_mul]
    fin_cases i <;> simp
  norm_map' u := by
    dsimp only
    have hlhs : ‖WithLp.toLp 2
        ![(so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 2 1,
          (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 0 2,
          (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 1 0]‖ ^ 2 =
        (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 +
          (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 +
          (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hrhs : ‖u‖ ^ 2 =
        (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 +
          (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 +
          (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 := by
      rw [norm_eq_sqrt_real_inner, Real.sq_sqrt real_inner_self_nonneg,
        inner_so3_tangentSpace_one,
        trace_transpose_mul_self_of_mem_so (so3TangentLieEquiv u).2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hlhs.trans hrhs.symm)

/-- Standard orthonormal basis $(E_1, E_2, E_3)$ of $T_1(SO(3))$ obtained by lifting the
infinitesimal rotation generators around the $x$-, $y$-, and $z$-axes along
`so3TangentLieEquiv.symm`. -/
def so3OrthonormalBasis :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)) :=
  .ofRepr so3TangentLinearIsometryEquiv

@[simp]
theorem so3OrthonormalBasis_repr :
    so3OrthonormalBasis.repr = so3TangentLinearIsometryEquiv := by rfl

/-- Coordinates of $u \in T_1(SO(3))$ in `so3OrthonormalBasis` are the $(E_1, E_2, E_3)$
components of `so3TangentLieEquiv u`. -/
theorem so3OrthonormalBasis_repr_apply (u : TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)) :
    so3OrthonormalBasis.repr u = WithLp.toLp 2
      ![(so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 2 1,
        (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 0 2,
        (so3TangentLieEquiv u : Matrix (Fin 3) (Fin 3) ℝ) 1 0] := by rfl

private theorem coe_so3TangentLieEquiv_so3OrthonormalBasis_apply (k : Fin 3) :
    (so3TangentLieEquiv (so3OrthonormalBasis k) : Matrix (Fin 3) (Fin 3) ℝ) =
      (![so3GenMat1, so3GenMat2, so3GenMat3] k) := by
  rw [← so3OrthonormalBasis.repr_symm_single, so3OrthonormalBasis_repr]
  change (so3TangentLieEquiv (so3TangentLieEquiv.symm _) : Matrix (Fin 3) (Fin 3) ℝ) = _
  rw [so3TangentLieEquiv.apply_symm_apply]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [so3Gen1, so3Gen2, so3Gen3, so3GenMat1, so3GenMat2, so3GenMat3]

@[simp, grind =]
theorem coe_so3TangentLieEquiv_so3OrthonormalBasis_zero :
    (so3TangentLieEquiv (so3OrthonormalBasis 0) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![0, 0, 0; 0, 0, -1; 0, 1, 0] :=
  coe_so3TangentLieEquiv_so3OrthonormalBasis_apply 0

@[simp, grind =]
theorem coe_so3TangentLieEquiv_so3OrthonormalBasis_one :
    (so3TangentLieEquiv (so3OrthonormalBasis 1) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![0, 0, 1; 0, 0, 0; -1, 0, 0] :=
  coe_so3TangentLieEquiv_so3OrthonormalBasis_apply 1

@[simp, grind =]
theorem coe_so3TangentLieEquiv_so3OrthonormalBasis_two :
    (so3TangentLieEquiv (so3OrthonormalBasis 2) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![0, -1, 0; 1, 0, 0; 0, 0, 0] :=
  coe_so3TangentLieEquiv_so3OrthonormalBasis_apply 2

/-- On `SO3Group` with its standard bi-invariant metric, the standard basis
`so3OrthonormalBasis` = $(E_1, E_2, E_3)$ has Lie-group torsion $\tau_G = 1/2$, reflecting
$[E_1, E_2] = E_3$. -/
@[simp, grind =]
theorem lieGroupTorsion_so3OrthonormalBasis :
    lieGroupTorsion (so3OrthonormalBasis 0) (so3OrthonormalBasis 1) (so3OrthonormalBasis 2) =
      1 / 2 := by
  rw [lieGroupTorsion_def, inner_so3_tangentSpace_one]
  have hlie := so3TangentLieEquiv.map_lie (so3OrthonormalBasis 0) (so3OrthonormalBasis 1)
  have hbr :
      ((⁅so3TangentLieEquiv (so3OrthonormalBasis 0),
          so3TangentLieEquiv (so3OrthonormalBasis 1)⁆ :
          LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        (so3TangentLieEquiv (so3OrthonormalBasis 0) : Matrix (Fin 3) (Fin 3) ℝ) *
          (so3TangentLieEquiv (so3OrthonormalBasis 1) : Matrix (Fin 3) (Fin 3) ℝ) -
        (so3TangentLieEquiv (so3OrthonormalBasis 1) : Matrix (Fin 3) (Fin 3) ℝ) *
          (so3TangentLieEquiv (so3OrthonormalBasis 0) : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  rw [hlie, hbr, coe_so3TangentLieEquiv_so3OrthonormalBasis_zero,
    coe_so3TangentLieEquiv_so3OrthonormalBasis_one,
    coe_so3TangentLieEquiv_so3OrthonormalBasis_two, Matrix.trace]
  simp [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- Every right-handed orthonormal frame $(T, N, B)$ of $T_1(SO(3))$ (with respect to the standard
$(E_1, E_2, E_3)$ orientation) has Lie-group torsion $\tau_G(T, N, B) = 1/2$. -/
theorem lieGroupTorsion_so3_of_isRightHandedFrame3
    {T N B : TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)}
    (hf : InnerProductGeometry.IsRightHandedFrame3
      (so3OrthonormalBasis.repr T) (so3OrthonormalBasis.repr N) (so3OrthonormalBasis.repr B)) :
    lieGroupTorsion T N B = 1 / 2 := by
  rw [lieGroupTorsion_eq_of_isRightHandedFrame3 so3_lieInvariant_inner so3OrthonormalBasis hf,
    lieGroupTorsion_so3OrthonormalBasis]

/-- Along any $C^3$ unit-speed curve $\alpha \colon \mathbb{R} \to SO(3)$ at a point $s$ with
positive geodesic curvature $\kappa(s) > 0$, the Lie-group torsion equals $1/2$. -/
theorem curveLieGroupTorsion_so3 {α : ℝ → SO3Group} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) 3 α)
    (hunit : ∀ r, ‖curveVelocity 𝓘(ℝ, SO3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, SO3LieModel) α s) :
    curveLieGroupTorsion so3OrthonormalBasis α s = 1 / 2 := by
  rw [curveLieGroupTorsion_eq_basis_of_contMDiff so3_inner_mulInvariantVectorField
    so3_lieInvariant_inner so3OrthonormalBasis hα hunit hκ, lieGroupTorsion_so3OrthonormalBasis]

/-- Local open-neighborhood form of `curveLieGroupTorsion_so3`. -/
theorem curveLieGroupTorsion_so3_of_contMDiffOn {α : ℝ → SO3Group} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) 2 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity 𝓘(ℝ, SO3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, SO3LieModel) α s) :
    curveLieGroupTorsion so3OrthonormalBasis α s = 1 / 2 := by
  rw [curveLieGroupTorsion_eq_basis so3_inner_mulInvariantVectorField
    so3_lieInvariant_inner so3OrthonormalBasis hα hU hs hunit hκ,
    lieGroupTorsion_so3OrthonormalBasis]

/-! ### 3. Spinor Frenet Equations on $SO(3)$ -/

/-- **Left-trivialized Spinor–Frenet equivalence on $SO(3)$**: if a spinor curve $\phi$
differentiable at $s$ with unit Hermitian norm at $s$ represents the moving triad $(N, B, T)$ in
`so3OrthonormalBasis` coordinates on a neighborhood of $s$, then the left-trivialized Frenet system
on $T_1(SO(3))$ holds at $s$ if and only if
$\phi'(s) = -\frac{i(\tau - 1/2)}{2}\phi(s) + \frac{\kappa}{2}\widehat{\phi(s)}$. -/
theorem lie_frenet_so3_iff_spinor_deriv
    {T N B : ℝ → TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
      (so3OrthonormalBasis.repr (N r)) (so3OrthonormalBasis.repr (B r))
      (so3OrthonormalBasis.repr (T r)))
    (hunit : spinorNormSq (ϕ s) = 1) :
    (deriv T s = κ • N s ∧
      deriv N s = (-κ) • T s + (τ - lieGroupTorsion (T s) (N s) (B s)) • B s ∧
      deriv B s = (-(τ - lieGroupTorsion (T s) (N s) (B s))) • N s) ↔
      deriv ϕ s = (-(Complex.I * (((τ - (1 / 2 : ℝ) : ℝ) : ℂ) / 2))) • ϕ s +
        ((κ : ℂ) / 2) • spinorMate (ϕ s) := by
  have hf := (SpinorRepresentsTriad.isRightHandedFrame3_of_spinorNormSq_eq_one hrep.self_of_nhds
  hunit).2
  rw [lieGroupTorsion_so3_of_isRightHandedFrame3 hf]
  exact lie_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq
    (I := 𝓘(ℝ, SO3LieModel)) (G := SO3Group)
    so3_lieInvariant_inner so3OrthonormalBasis
    lieGroupTorsion_so3OrthonormalBasis hϕ
    (hrep.mono fun _ hr ↦ spinorRepresentsLieTriad_iff.mpr hr) hunit

/-- **Covariant Spinor–Frenet equivalence on $SO(3)$**: along a differentiable curve
$\alpha \colon \mathbb{R} \to SO(3)$ with $T(s) = \mathrm{lieCurveVelocity}\;\alpha(s)$, if a
spinor curve $\phi$ differentiable at $s$ with unit Hermitian norm at $s$ represents $(N, B, T)$ in
`so3OrthonormalBasis` coordinates near $s$, then the Levi-Civita covariant Frenet equations hold
at $s$ if and only if
$\phi'(s) = -\frac{i(\tau - 1/2)}{2}\phi(s) + \frac{\kappa}{2}\widehat{\phi(s)}$. -/
theorem covariant_frenet_so3_iff_spinor_deriv
    {α : ℝ → SO3Group} {T N B : ℝ → TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3Group)}
    {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ} (hα : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) α s)
    (hTs : T s = lieCurveVelocity 𝓘(ℝ, SO3LieModel) α s) (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
      (so3OrthonormalBasis.repr (N r)) (so3OrthonormalBasis.repr (B r))
      (so3OrthonormalBasis.repr (T r)))
    (hunit : spinorNormSq (ϕ s) = 1) :
    (CovariantDerivative.alongCurve
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SO3LieModel) SO3Group) α
        (fun r ↦ mulInvariantVectorField (T r) (α r)) s = κ • mulInvariantVectorField (N s) (α s) ∧
      CovariantDerivative.alongCurve
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SO3LieModel) SO3Group) α
        (fun r ↦ mulInvariantVectorField (N r) (α r)) s =
          (-κ) • mulInvariantVectorField (T s) (α s) + τ • mulInvariantVectorField (B s) (α s) ∧
      CovariantDerivative.alongCurve
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SO3LieModel) SO3Group) α
        (fun r ↦ mulInvariantVectorField (B r) (α r)) s =
          (-τ) • mulInvariantVectorField (N s) (α s)) ↔
      deriv ϕ s = (-(Complex.I * (((τ - (1 / 2 : ℝ) : ℝ) : ℂ) / 2))) • ϕ s +
        ((κ : ℂ) / 2) • spinorMate (ϕ s) :=
  covariant_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq so3_inner_mulInvariantVectorField
    so3_lieInvariant_inner so3OrthonormalBasis lieGroupTorsion_so3OrthonormalBasis hα hTs hϕ
    (hrep.mono fun _ hr ↦ spinorRepresentsLieTriad_iff.mpr hr) hunit

/-- **Spinor Frenet equation for a $C^3$ unit-speed curve in $SO(3)$**: along any $C^3$ unit-speed
curve $\alpha \colon \mathbb{R} \to SO(3)$ with $\kappa(s) > 0$, any spinor curve $\phi$
differentiable at $s$ with unit Hermitian norm at $s$ representing `(lieNormal, lieBinormal,
lieTangent)` in `so3OrthonormalBasis` coordinates near $s$ satisfies
$\phi'(s) = -\frac{i(\tau(s) - 1/2)}{2}\phi(s) + \frac{\kappa(s)}{2}\widehat{\phi(s)}$. -/
theorem spinor_frenet_so3 {α : ℝ → SO3Group} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) 3 α)
    (hunit_α : ∀ r, ‖curveVelocity 𝓘(ℝ, SO3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, SO3LieModel) α s) (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
      (so3OrthonormalBasis.repr (lieNormal 𝓘(ℝ, SO3LieModel) α r))
      (so3OrthonormalBasis.repr (lieBinormal so3OrthonormalBasis α r))
      (so3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, SO3LieModel) α r)))
    (hunit_ϕ : spinorNormSq (ϕ s) = 1) :
    deriv ϕ s =
      (-(Complex.I * (((lieTorsion so3OrthonormalBasis α s - (1 / 2 : ℝ) : ℝ) : ℂ) / 2))) • ϕ s +
        ((lieCurvature 𝓘(ℝ, SO3LieModel) α s : ℂ) / 2) • spinorMate (ϕ s) := by
  refine (covariant_frenet_so3_iff_spinor_deriv (hα.contMDiffAt.mdifferentiableAt (by norm_num))
    (lieTangent_def 𝓘(ℝ, SO3LieModel) α s) hϕ hrep hunit_ϕ).mp ?_
  exact covariant_lie_frenet_equations_of_contMDiff so3_inner_mulInvariantVectorField
    so3_lieInvariant_inner so3OrthonormalBasis hα hunit_α hκ

/-- **Existence of a $C^1$ unit spinor solution to the $SO(3)$ spinor Frenet equation**: every $C^3$
unit-speed curve $\alpha \colon \mathbb{R} \to SO(3)$ with $\kappa(s) > 0$ admits a local $C^1$ unit
spinor curve $\phi$ representing `(lieNormal, lieBinormal, lieTangent)` near $s$ and satisfying
$\phi'(s) = -\frac{i(\tau(s) - 1/2)}{2}\phi(s) + \frac{\kappa(s)}{2}\widehat{\phi(s)}$. -/
theorem exists_contDiffAt_spinor_frenet_so3 {α : ℝ → SO3Group} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) 3 α)
    (hunit_α : ∀ r, ‖curveVelocity 𝓘(ℝ, SO3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, SO3LieModel) α s) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ 1 ϕ s ∧
      (∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
        (so3OrthonormalBasis.repr (lieNormal 𝓘(ℝ, SO3LieModel) α r))
        (so3OrthonormalBasis.repr (lieBinormal so3OrthonormalBasis α r))
        (so3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, SO3LieModel) α r)) ∧
        spinorNormSq (ϕ r) = 1) ∧
      deriv ϕ s =
        (-(Complex.I *
            (((lieTorsion so3OrthonormalBasis α s - (1 / 2 : ℝ) : ℝ) : ℂ) / 2))) • ϕ s +
          ((lieCurvature 𝓘(ℝ, SO3LieModel) α s : ℂ) / 2) •
            spinorMate (ϕ s) := by
  rcases exists_contDiffAt_spinor_frenet_of_arcLength_curve_of_contMDiff
    so3_inner_mulInvariantVectorField so3_lieInvariant_inner so3OrthonormalBasis hα hunit_α hκ with
    ⟨ϕ, hcd, hrep, heq⟩
  rw [curveLieGroupTorsion_so3 hα hunit_α hκ] at heq
  exact ⟨ϕ, hcd, hrep.mono fun _ hr ↦ ⟨spinorRepresentsLieTriad_iff.mp hr.1, hr.2⟩, heq⟩

/-! ### 4. Matrix Formula for Left-Trivialized Velocity and Concrete Tilted-Rotation Witness -/

/-- For any differentiable curve $\alpha \colon \mathbb{R} \to SO(3)$, the left-trivialized
velocity `lieCurveVelocity 𝓘(ℝ, SO3LieModel) α r` corresponds under `so3TangentLieEquiv` to
$\alpha(r)^{-1} \alpha'(r) \in \mathfrak{so}(3)$. -/
theorem coe_so3TangentLieEquiv_lieCurveVelocity {α : ℝ → SO3Group} {r : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) α r) :
    ((so3TangentLieEquiv (lieCurveVelocity 𝓘(ℝ, SO3LieModel) α r) :
        LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (((α r)⁻¹ : SO3Group) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) *
        deriv (fun t ↦ (((α t : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ))) r := by
  let _ : T2Space (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
  let ι : SO3Group → Matrix (Fin 3) (Fin 3) ℝ :=
    fun g ↦ ((g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ)
  have hι_smooth : ContMDiff 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ ι :=
    Units.contMDiff_val.comp so3EmbeddedLieSubgroupData.contMDiff_subtypeVal
  have hL : MDifferentiableAt 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, SO3LieModel) ((α r)⁻¹ * ·) (α r) :=
    (contMDiff_mul_left (I := 𝓘(ℝ, SO3LieModel)) (G := SO3Group)
      (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hι1 : MDifferentiableAt 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ι (1 : SO3Group) :=
    hι_smooth.contMDiffAt.mdifferentiableAt (by simp)
  let oneR : TangentSpace 𝓘(ℝ, ℝ) r := (1 : ℝ)
  have hcomp1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, SO3LieModel))
    (I'' := 𝓘(ℝ, SO3LieModel)) r hL hα rfl oneR
  have hcomp2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, SO3LieModel))
    (I'' := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) r hι1 (hL.comp r hα) (inv_mul_cancel (α r)) oneR
  have h1 :
      ((so3TangentLieEquiv (lieCurveVelocity 𝓘(ℝ, SO3LieModel) α r) :
          LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (show Matrix (Fin 3) (Fin 3) ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
        (ι ∘ (((α r)⁻¹ * ·) ∘ α)) r oneR) := by
    rw [coe_so3TangentLieEquiv_eq_mvfderiv_coe, mvfderiv_apply_eq_mfderiv_apply,
      lieCurveVelocity_def, leftTrivialize_def, curveVelocity_apply]
    exact congrArg (fun z ↦ show Matrix (Fin 3) (Fin 3) ℝ from z)
      ((congrArg (mfderiv 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ι (1 : SO3Group))
        hcomp1.symm).trans hcomp2.symm)
  have h2 := (mvfderiv_apply_eq_mfderiv_apply (I := 𝓘(ℝ, ℝ))
    (ι ∘ (((α r)⁻¹ * ·) ∘ α)) r oneR).symm
  have hfun : ι ∘ (((α r)⁻¹ * ·) ∘ α) = fun t ↦ ι (α r)⁻¹ * ι (α t) := by
    funext t; simp only [Function.comp_apply, Subgroup.coe_mul, Units.val_mul, ι]
  have hγ_diff : DifferentiableAt ℝ (fun t ↦ ι (α t)) r :=
    ((hι_smooth.contMDiffAt.mdifferentiableAt (by simp)).comp r hα).differentiableAt
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ) (ι (α r)⁻¹)
  have hfderiv : HasFDerivAt (fun t ↦ ι (α r)⁻¹ * ι (α t))
      (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun t ↦ ι (α t)) r))) r :=
    L.hasFDerivAt.comp r hγ_diff.hasDerivAt.hasFDerivAt
  have h3 : mvfderiv 𝓘(ℝ, ℝ) (ι ∘ (((α r)⁻¹ * ·) ∘ α)) r oneR =
      ι (α r)⁻¹ * deriv (fun t ↦ ι (α t)) r := by
    rw [hfun, TauCeti.mvfderiv_eq_fderiv_apply, hfderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, oneR,
      one_smul, L, ContinuousLinearMap.mul_apply']
  exact h1.trans (h2.trans h3)

private def rotZMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

private def rotXMat (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos ψ, -Real.sin ψ; 0, Real.sin ψ, Real.cos ψ]

private theorem rotZMat_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZMat θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]
  · simp only [rotZMat, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    linear_combination Real.cos_sq_add_sin_sq θ

private theorem rotXMat_mem_specialOrthogonalGroup (ψ : ℝ) :
    rotXMat ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq ψ]
  · simp only [rotXMat, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    linear_combination Real.cos_sq_add_sin_sq ψ

private def so3TiltedRotationMat (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotZMat ((4 / 5 : ℝ) * s) * rotXMat ((3 / 5 : ℝ) * s)

private theorem so3TiltedRotationMat_eq (s : ℝ) :
    so3TiltedRotationMat s =
      !![Real.cos ((4 / 5 : ℝ) * s),
          -Real.sin ((4 / 5 : ℝ) * s) * Real.cos ((3 / 5 : ℝ) * s),
          Real.sin ((4 / 5 : ℝ) * s) * Real.sin ((3 / 5 : ℝ) * s);
         Real.sin ((4 / 5 : ℝ) * s),
          Real.cos ((4 / 5 : ℝ) * s) * Real.cos ((3 / 5 : ℝ) * s),
          -Real.cos ((4 / 5 : ℝ) * s) * Real.sin ((3 / 5 : ℝ) * s);
         0, Real.sin ((3 / 5 : ℝ) * s), Real.cos ((3 / 5 : ℝ) * s)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [so3TiltedRotationMat, rotZMat, rotXMat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem so3TiltedRotationMat_mem_specialOrthogonalGroup (s : ℝ) :
    so3TiltedRotationMat s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (rotZMat_mem_specialOrthogonalGroup ((4 / 5 : ℝ) * s))
    (rotXMat_mem_specialOrthogonalGroup ((3 / 5 : ℝ) * s))

/-- Concrete smooth tilted-rotation curve $\alpha \colon \mathbb{R} \to SO(3)$ given by
$\alpha(s) = R_z(\frac{4}{5}s) R_x(\frac{3}{5}s)$. -/
def so3TiltedRotationCurve (s : ℝ) : SO3Group :=
  so3GroupContinuousMulEquiv.symm
    ⟨so3TiltedRotationMat s, so3TiltedRotationMat_mem_specialOrthogonalGroup s⟩

/-- Definitional unfolding of `so3TiltedRotationCurve` as a $3 \times 3$ rotation matrix. -/
@[simp, grind =]
theorem coe_so3TiltedRotationCurve (s : ℝ) :
    (((so3TiltedRotationCurve s : SO3Group) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
      Matrix (Fin 3) (Fin 3) ℝ) =
      !![Real.cos ((4 / 5 : ℝ) * s),
          -Real.sin ((4 / 5 : ℝ) * s) * Real.cos ((3 / 5 : ℝ) * s),
          Real.sin ((4 / 5 : ℝ) * s) * Real.sin ((3 / 5 : ℝ) * s);
         Real.sin ((4 / 5 : ℝ) * s),
          Real.cos ((4 / 5 : ℝ) * s) * Real.cos ((3 / 5 : ℝ) * s),
          -Real.cos ((4 / 5 : ℝ) * s) * Real.sin ((3 / 5 : ℝ) * s);
         0, Real.sin ((3 / 5 : ℝ) * s), Real.cos ((3 / 5 : ℝ) * s)] := by
  rw [so3TiltedRotationCurve, coe_so3GroupContinuousMulEquiv_symm]
  exact so3TiltedRotationMat_eq s

private def so3MatrixCLE : (Fin 3 → Fin 3 → ℝ) ≃L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := Matrix.of
      invFun := fun M i j ↦ M i j
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem contDiff_so3TiltedRotationMat : ContDiff ℝ ∞ so3TiltedRotationMat := by
  have hθ : ContDiff ℝ ∞ (fun s : ℝ ↦ (4 / 5 : ℝ) * s) := contDiff_const.mul contDiff_id
  have hψ : ContDiff ℝ ∞ (fun s : ℝ ↦ (3 / 5 : ℝ) * s) := contDiff_const.mul contDiff_id
  have hcθ := Real.contDiff_cos.comp hθ
  have hsθ := Real.contDiff_sin.comp hθ
  have hcψ := Real.contDiff_cos.comp hψ
  have hsψ := Real.contDiff_sin.comp hψ
  have hf : ContDiff ℝ ∞ (fun s (i : Fin 3) (j : Fin 3) ↦ so3TiltedRotationMat s i j) := by
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    have heq : (fun s ↦ so3TiltedRotationMat s i j) =
        (fun s ↦ (!![Real.cos ((4 / 5 : ℝ) * s),
            -Real.sin ((4 / 5 : ℝ) * s) * Real.cos ((3 / 5 : ℝ) * s),
            Real.sin ((4 / 5 : ℝ) * s) * Real.sin ((3 / 5 : ℝ) * s);
           Real.sin ((4 / 5 : ℝ) * s),
            Real.cos ((4 / 5 : ℝ) * s) * Real.cos ((3 / 5 : ℝ) * s),
            -Real.cos ((4 / 5 : ℝ) * s) * Real.sin ((3 / 5 : ℝ) * s);
           0, Real.sin ((3 / 5 : ℝ) * s), Real.cos ((3 / 5 : ℝ) * s)] :
          Matrix (Fin 3) (Fin 3) ℝ) i j) :=
      funext fun s ↦ congrFun (congrFun (so3TiltedRotationMat_eq s) i) j
    rw [heq]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact hcθ
    · exact hsθ.neg.mul hcψ
    · exact hsθ.mul hsψ
    · exact hsθ
    · exact hcθ.mul hcψ
    · exact hcθ.neg.mul hsψ
    · exact contDiff_const
    · exact hsψ
    · exact hcψ
  exact so3MatrixCLE.contDiff.comp hf

/-- Smoothness ($C^\infty$) of `so3TiltedRotationCurve` as a curve in the Lie group `SO3Group`. -/
theorem contMDiff_so3TiltedRotationCurve :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) ∞ so3TiltedRotationCurve := by
  rw [so3EmbeddedLieSubgroupData.isSmoothEmbedding_subtypeVal.contMDiff_iff_comp]
  have hfun : (Units.val : (Matrix (Fin 3) (Fin 3) ℝ)ˣ → Matrix (Fin 3) (Fin 3) ℝ) ∘
      ((fun g : SO3Group ↦ (g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ)) ∘ so3TiltedRotationCurve) =
      so3TiltedRotationMat :=
    funext fun s ↦ by
      simp only [Function.comp_apply, so3TiltedRotationCurve, coe_so3GroupContinuousMulEquiv_symm]
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  rw [hfun]
  exact contDiff_so3TiltedRotationMat.contMDiff

private theorem hasDerivAt_fin3_mat {f : ℝ → Fin 3 → Fin 3 → ℝ} {f' : Fin 3 → Fin 3 → ℝ} {r : ℝ}
    (h : ∀ i j, HasDerivAt (fun t ↦ f t i j) (f' i j) r) :
    HasDerivAt f f' r := by
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦
    HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) fun j _ ↦
      (((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)).hasFDerivAt
          |>.comp_hasDerivAt r (h i j))
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Pi.single_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Pi.single_apply]

private theorem hasDerivAt_so3TiltedRotationMat (r : ℝ) :
    HasDerivAt so3TiltedRotationMat
      (so3TiltedRotationMat r *
        ((3 / 5 : ℝ) • so3GenMat1 +
          ((4 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * r)) • so3GenMat2 +
          ((4 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * r)) • so3GenMat3)) r := by
  have hθ : HasDerivAt (fun t : ℝ ↦ (4 / 5 : ℝ) * t) (4 / 5 : ℝ) r :=
    ((hasDerivAt_id' r).const_mul (4 / 5 : ℝ)).congr_deriv (mul_one _)
  have hψ : HasDerivAt (fun t : ℝ ↦ (3 / 5 : ℝ) * t) (3 / 5 : ℝ) r :=
    ((hasDerivAt_id' r).const_mul (3 / 5 : ℝ)).congr_deriv (mul_one _)
  have hcθ := hθ.cos
  have hsθ := hθ.sin
  have hcψ := hψ.cos
  have hsψ := hψ.sin
  set D : Matrix (Fin 3) (Fin 3) ℝ :=
    so3TiltedRotationMat r *
      ((3 / 5 : ℝ) • so3GenMat1 +
        ((4 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * r)) • so3GenMat2 +
        ((4 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * r)) • so3GenMat3)
  have hdf : HasDerivAt (fun t (i : Fin 3) (j : Fin 3) ↦ so3TiltedRotationMat t i j)
      (fun (i : Fin 3) (j : Fin 3) ↦ D i j) r := by
    refine hasDerivAt_fin3_mat fun i j ↦ ?_
    have hfun : (fun t ↦ so3TiltedRotationMat t i j) =
        (fun t ↦ (!![Real.cos ((4 / 5 : ℝ) * t),
            -Real.sin ((4 / 5 : ℝ) * t) * Real.cos ((3 / 5 : ℝ) * t),
            Real.sin ((4 / 5 : ℝ) * t) * Real.sin ((3 / 5 : ℝ) * t);
           Real.sin ((4 / 5 : ℝ) * t),
            Real.cos ((4 / 5 : ℝ) * t) * Real.cos ((3 / 5 : ℝ) * t),
            -Real.cos ((4 / 5 : ℝ) * t) * Real.sin ((3 / 5 : ℝ) * t);
           0, Real.sin ((3 / 5 : ℝ) * t), Real.cos ((3 / 5 : ℝ) * t)] :
          Matrix (Fin 3) (Fin 3) ℝ) i j) :=
      funext fun t ↦ congrFun (congrFun (so3TiltedRotationMat_eq t) i) j
    rw [hfun]
    have hcs := Real.cos_sq_add_sin_sq ((3 / 5 : ℝ) * r)
    fin_cases i <;> fin_cases j <;>
      simp only [D, so3TiltedRotationMat_eq, so3GenMat1, so3GenMat2, so3GenMat3,
        Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, smul_eq_mul, neg_mul]
    · exact hcθ.congr_deriv
        (by linear_combination (4 / 5 : ℝ) * Real.sin ((4 / 5 : ℝ) * r) * hcs)
    · exact ((hsθ.mul hcψ).neg).congr_deriv (by ring)
    · exact (hsθ.mul hsψ).congr_deriv (by ring)
    · exact hsθ.congr_deriv
        (by linear_combination -(4 / 5 : ℝ) * Real.cos ((4 / 5 : ℝ) * r) * hcs)
    · exact (hcθ.mul hcψ).congr_deriv (by ring)
    · exact ((hcθ.mul hsψ).neg).congr_deriv (by ring)
    · exact (hasDerivAt_const r (0 : ℝ)).congr_deriv (by ring)
    · exact hsψ.congr_deriv (by nlinarith [hcs])
    · exact hcψ.congr_deriv (by nlinarith [hcs])
  exact so3MatrixCLE.hasFDerivAt.comp_hasDerivAt r hdf

/-- Explicit matrix coordinates of the left-trivialized velocity of `so3TiltedRotationCurve`. -/
theorem coe_so3TangentLieEquiv_lieCurveVelocity_so3TiltedRotationCurve (r : ℝ) :
    ((so3TangentLieEquiv (lieCurveVelocity 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve r) :
        LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (3 / 5 : ℝ) • !![0, 0, 0; 0, 0, -1; 0, 1, 0] +
        ((4 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * r)) • !![0, 0, 1; 0, 0, 0; -1, 0, 0] +
        ((4 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * r)) • !![0, -1, 0; 1, 0, 0; 0, 0, 0] := by
  rw [coe_so3TangentLieEquiv_lieCurveVelocity
    (contMDiff_so3TiltedRotationCurve.contMDiffAt.mdifferentiableAt (by simp)),
    coe_inv_so3Group_eq_transpose]
  have hfun :
      (fun t ↦ (((so3TiltedRotationCurve t : SO3Group) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
        Matrix (Fin 3) (Fin 3) ℝ)) = so3TiltedRotationMat :=
    funext fun t ↦ by
      simp only [so3TiltedRotationCurve, coe_so3GroupContinuousMulEquiv_symm]
  have hcoe :
      (((so3TiltedRotationCurve r : SO3Group) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
        Matrix (Fin 3) (Fin 3) ℝ) = so3TiltedRotationMat r := by
    simp only [so3TiltedRotationCurve, coe_so3GroupContinuousMulEquiv_symm]
  rw [hfun, (hasDerivAt_so3TiltedRotationMat r).deriv, hcoe, ← Matrix.mul_assoc]
  have horth : (so3TiltedRotationMat r)ᵀ * so3TiltedRotationMat r = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (so3TiltedRotationMat_mem_specialOrthogonalGroup r).1
  rw [horth, Matrix.one_mul]
  rfl

/-- Explicit $(E_1, E_2, E_3)$ coordinates of `lieTangent` along `so3TiltedRotationCurve`. -/
theorem repr_lieTangent_so3TiltedRotationCurve (r : ℝ) :
    so3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve r) =
      WithLp.toLp 2 ![3 / 5, (4 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * r),
        (4 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * r)] := by
  rw [lieTangent_def, so3OrthonormalBasis_repr_apply,
    coe_so3TangentLieEquiv_lieCurveVelocity_so3TiltedRotationCurve]
  ext i; fin_cases i <;> simp

/-- `so3TiltedRotationCurve` has unit speed $\|\alpha'(s)\| = 1$ at every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem norm_curveVelocity_so3TiltedRotationCurve (s : ℝ) :
    ‖curveVelocity 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve s‖ = 1 := by
  rw [← norm_lieCurveVelocity so3_inner_mulInvariantVectorField so3TiltedRotationCurve s,
    ← so3OrthonormalBasis.repr.norm_map, ← lieTangent_def, repr_lieTangent_so3TiltedRotationCurve]
  have hsq : ‖WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * s),
      (4 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * s)]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq ((3 / 5 : ℝ) * s)
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * s),
    (4 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * s)])]

/-- `so3TiltedRotationCurve` has constant Riemannian geodesic curvature
$\kappa(s) = \frac{12}{25}$ at every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem lieCurvature_so3TiltedRotationCurve (s : ℝ) :
    lieCurvature 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve s = 12 / 25 := by
  have hα2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) 2 so3TiltedRotationCurve :=
    contMDiff_so3TiltedRotationCurve.of_le (by simp)
  have hα3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, SO3LieModel) 3 so3TiltedRotationCurve :=
    contMDiff_so3TiltedRotationCurve.of_le (by simp)
  rw [lieCurvature_eq_norm_deriv_lieTangent_of_contMDiff so3_inner_mulInvariantVectorField
      so3_lieInvariant_inner hα2 s, ← so3OrthonormalBasis.repr.norm_map]
  have hψ : HasDerivAt (fun r : ℝ ↦ (3 / 5 : ℝ) * r) (3 / 5 : ℝ) s :=
    ((hasDerivAt_id' s).const_mul (3 / 5 : ℝ)).congr_deriv (mul_one _)
  have h1 : HasDerivAt (fun r : ℝ ↦ (4 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * r))
      ((12 / 25 : ℝ) * Real.cos ((3 / 5 : ℝ) * s)) s :=
    ((hψ.sin).const_mul (4 / 5 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ (4 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * r))
      (-(12 / 25 : ℝ) * Real.sin ((3 / 5 : ℝ) * s)) s :=
    ((hψ.cos).const_mul (4 / 5 : ℝ)).congr_deriv (by ring)
  have hlin := ((hasDerivAt_const s (3 / 5 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) |>.add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hrepr_deriv : HasDerivAt
      (fun r ↦ so3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve r))
      (WithLp.toLp 2 ![0, (12 / 25 : ℝ) * Real.cos ((3 / 5 : ℝ) * s),
        -(12 / 25 : ℝ) * Real.sin ((3 / 5 : ℝ) * s)]) s := by
    refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rw [repr_lieTangent_so3TiltedRotationCurve]; ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  have hTdiff : DifferentiableAt ℝ (lieTangent 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve) s :=
    (contDiffAt_lieTangent_of_contMDiff hα3 s).differentiableAt one_ne_zero
  let reprCLM := so3OrthonormalBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hmap_deriv :
      so3OrthonormalBasis.repr (deriv (lieTangent 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve) s) =
        WithLp.toLp 2 ![0, (12 / 25 : ℝ) * Real.cos ((3 / 5 : ℝ) * s),
          -(12 / 25 : ℝ) * Real.sin ((3 / 5 : ℝ) * s)] :=
    (reprCLM.hasFDerivAt.comp_hasDerivAt s hTdiff.hasDerivAt).unique hrepr_deriv
  rw [hmap_deriv]
  have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), (12 / 25 : ℝ) * Real.cos ((3 / 5 : ℝ) * s),
      -(12 / 25 : ℝ) * Real.sin ((3 / 5 : ℝ) * s)]‖ ^ 2 = (12 / 25 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (144 / 625 : ℝ) * Real.cos_sq_add_sin_sq ((3 / 5 : ℝ) * s)
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (12 / 25 : ℝ) * Real.cos ((3 / 5 : ℝ) * s),
    -(12 / 25 : ℝ) * Real.sin ((3 / 5 : ℝ) * s)])]

/-- Strict positivity of the geodesic curvature of `so3TiltedRotationCurve` at every
$s \in \mathbb{R}$. -/
theorem lieCurvature_so3TiltedRotationCurve_pos (s : ℝ) :
    0 < lieCurvature 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve s := by
  rw [lieCurvature_so3TiltedRotationCurve]; norm_num

/-- `so3TiltedRotationCurve` has Lie-group torsion $\tau_G(s) = 1/2$ at every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem curveLieGroupTorsion_so3TiltedRotationCurve (s : ℝ) :
    curveLieGroupTorsion so3OrthonormalBasis so3TiltedRotationCurve s = 1 / 2 :=
  curveLieGroupTorsion_so3 (contMDiff_so3TiltedRotationCurve.of_le (by simp))
    norm_curveVelocity_so3TiltedRotationCurve (lieCurvature_so3TiltedRotationCurve_pos s)

/-- Concrete non-vacuity witness: at every $s \in \mathbb{R}$, `so3TiltedRotationCurve` admits a
$C^1$ unit spinor lift representing its Frenet triad in $SO(3)$ and satisfying the $SO(3)$ spinor
Frenet differential equation with geodesic curvature $\kappa(s) = \frac{12}{25}$. -/
theorem exists_contDiffAt_spinor_frenet_so3TiltedRotationCurve (s : ℝ) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ 1 ϕ s ∧
      (∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
        (so3OrthonormalBasis.repr (lieNormal 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve r))
        (so3OrthonormalBasis.repr (lieBinormal so3OrthonormalBasis so3TiltedRotationCurve r))
        (so3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, SO3LieModel) so3TiltedRotationCurve r)) ∧
        spinorNormSq (ϕ r) = 1) ∧
      deriv ϕ s =
        (-(Complex.I *
            (((lieTorsion so3OrthonormalBasis so3TiltedRotationCurve s -
                (1 / 2 : ℝ) : ℝ) : ℂ) / 2))) • ϕ s +
          ((12 / 25 : ℂ) / 2) • spinorMate (ϕ s) := by
  rcases exists_contDiffAt_spinor_frenet_so3 (contMDiff_so3TiltedRotationCurve.of_le (by simp))
    norm_curveVelocity_so3TiltedRotationCurve (lieCurvature_so3TiltedRotationCurve_pos s) with
    ⟨ϕ, hcd, hrep, heq⟩
  rw [lieCurvature_so3TiltedRotationCurve] at heq
  exact ⟨ϕ, hcd, hrep, by simpa using heq⟩

end Papers.arxiv_1212_6560

end

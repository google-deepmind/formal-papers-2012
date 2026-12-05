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

public import Papers.arxiv_1212_6560.BiInvariantFrenet
public import Papers.arxiv_1212_6560.SpinorTriad
public import TauCeti.Algebra.Quaternion.Basic
public import TauCeti.Analysis.Quaternion.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic

import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Bi-Invariant Frenet Geometry and Spinor Frenet Equations on the Three-Sphere $S^3$

This module constructs the concrete three-dimensional Lie group $S^3 \subset \mathbb{H}$ of unit
quaternions, its canonical round bi-invariant Riemannian metric, its Lie-group torsion $\tau_G = 1$,
its spinor Frenet differential equation, and an explicit non-degenerate curved unit-speed latitude
circle witness on $S^3$, following Section 3 of O. Zeki Okuyucu, Ö. Gökmen Yıldız, and Murat Tosun,
*Spinor Frenet equations in three dimensional Lie groups* (`arXiv:1212.6560v1`):

1. **Smooth three-dimensional Lie group carrier for $S^3$**: realizes
`Papers.«arxiv-1212.6560».S3Group` as
   the closed unitary subgroup `unitarySubgroup (Quaternion ℝ)ˣ` equipped with its Cartan
   closed-subgroup manifold and Lie-group structures modelled on
   `Papers.«arxiv-1212.6560».S3LieModel`,
   constructs `Papers.«arxiv-1212.6560».s3GroupHomeomorphSphere` onto the unit sphere $S^3 \subset
   \mathbb{H}$, establishes the Lie-algebra isomorphism `Papers.«arxiv-1212.6560».s3TangentLieEquiv`
   onto
   `skewAdjoint (Quaternion ℝ)`, and proves that `Lie.adjointContinuousLinearMap` acts by
   quaternion conjugation $u \mapsto q u q^{-1}$.
2. **Round bi-invariant metric, standard basis, and $\tau_G = 1$**: transports the Euclidean
   quaternionic inner product $\langle X, Y \rangle_{\mathbb{H}} = \mathrm{Re}(X \overline{Y})$
   across `s3TangentLieEquiv` to define `Papers.«arxiv-1212.6560».s3BiInvariantMetric`, proves
   bi-invariance
   (`Papers.«arxiv-1212.6560».isBiInvariantRiemannianMetric_s3BiInvariantMetric`), lifts
   $(\mathbf{i},
   \mathbf{j}, \mathbf{k})$ to `Papers.«arxiv-1212.6560».s3OrthonormalBasis`, and proves $\tau_G =
   1$ on
   $(\mathbf{i}, \mathbf{j}, \mathbf{k})$, on every right-handed orthonormal frame, and along every
   $C^3$ unit-speed curve of positive geodesic curvature.
3. **Concrete latitude circle witness**: defines `Papers.«arxiv-1212.6560».s3LatitudeCurve` on
`S3Group` by
   $q(s) = \langle \frac{3}{5}\cos(\frac{5}{3}s), \frac{3}{5}\sin(\frac{5}{3}s), \frac{4}{5},
   0 \rangle$, proving $C^\infty$ smoothness, unit speed $\|\alpha'(s)\| = 1$, constant positive
   geodesic curvature $\kappa(s) = \frac{4}{3}$, and $\tau_G(s) = 1$.
4. **Spinor Frenet equation on $S^3$**: establishes the bidirectional equivalence between the
   covariant (and left-trivialized) Frenet system on `S3Group` and the single complex spinor
   equation $\phi'(s) = -\frac{i(\tau - 1)}{2}\phi(s) + \frac{\kappa}{2}\widehat{\phi(s)}$, together
   with smooth local unit spinor lifts along $C^3$ unit-speed curves and `s3LatitudeCurve`.

## Main declarations

* `Papers.«arxiv-1212.6560».S3LieModel`, `Papers.«arxiv-1212.6560».S3Group`,
  `Papers.«arxiv-1212.6560».s3GroupHomeomorphSphere`, `Papers.«arxiv-1212.6560».s3TangentLieEquiv`,
  `Papers.«arxiv-1212.6560».coe_s3TangentLieEquiv_adjointContinuousLinearMap`.
* `Papers.«arxiv-1212.6560».s3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».isBiInvariantRiemannianMetric_s3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».s3OrthonormalBasis`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_s3OrthonormalBasis`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_s3_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_s3`.
* `Papers.«arxiv-1212.6560».s3LatitudeCurve`, `Papers.«arxiv-1212.6560».contMDiff_s3LatitudeCurve`,
  `Papers.«arxiv-1212.6560».norm_curveVelocity_s3LatitudeCurve`,
  `Papers.«arxiv-1212.6560».lieCurvature_s3LatitudeCurve`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_s3LatitudeCurve`.
* `Papers.«arxiv-1212.6560».lie_frenet_s3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».covariant_frenet_s3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».spinor_frenet_s3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_s3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_s3LatitudeCurve`.

## Source correspondence

In `main.tex` (`arXiv:1212.6560v1`):
* `\label{rem 3.1}` (item iii): `Papers.«arxiv-1212.6560».s3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».isBiInvariantRiemannianMetric_s3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_s3OrthonormalBasis`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_s3_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_s3`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_s3LatitudeCurve`.
* `\label{cor 3.3}`: `Papers.«arxiv-1212.6560».lie_frenet_s3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».covariant_frenet_s3_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».spinor_frenet_s3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_s3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_s3LatitudeCurve`.
-/

public section

open Bundle Filter InnerProductGeometry Manifold Metric Set TauCeti.Lie TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1212_6560

/-! ### 1. Lie Algebra of Skew-Adjoint Quaternions and Smooth 3D Lie Group Carrier `S3Group` -/

/-- A quaternion $q \in \mathbb{H}$ is skew-adjoint ($\overline{q} = -q$) if and only if its real
part vanishes ($q.\mathrm{re} = 0$). -/
@[simp, grind =]
theorem mem_skewAdjoint_quaternion_iff (q : Quaternion ℝ) :
    q ∈ skewAdjoint (Quaternion ℝ) ↔ q.re = 0 := by
  rw [skewAdjoint.mem_iff, Quaternion.ext_iff]
  simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, and_true]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Closure of `skewAdjoint (Quaternion ℝ)` under the associative commutator $x y - y x$. -/
theorem commutator_mem_skewAdjoint_quaternion (x y : skewAdjoint (Quaternion ℝ)) :
    (x : Quaternion ℝ) * (y : Quaternion ℝ) - (y : Quaternion ℝ) * (x : Quaternion ℝ) ∈
      skewAdjoint (Quaternion ℝ) := by
  rw [skewAdjoint.mem_iff, star_sub, star_mul, star_mul, skewAdjoint.star_val_eq,
    skewAdjoint.star_val_eq, neg_mul_neg, neg_mul_neg, neg_sub]

/-- Commutator bracket $[x, y] = x y - y x$ on `skewAdjoint (Quaternion ℝ)`
($\mathrm{Im}\;\mathbb{H} \cong \mathfrak{sp}(1)$). -/
instance instBracketSkewAdjointQuaternion :
    Bracket (skewAdjoint (Quaternion ℝ)) (skewAdjoint (Quaternion ℝ)) where
  bracket x y := ⟨(x : Quaternion ℝ) * (y : Quaternion ℝ) -
    (y : Quaternion ℝ) * (x : Quaternion ℝ), commutator_mem_skewAdjoint_quaternion x y⟩

@[simp, grind =]
theorem coe_bracket_skewAdjoint_quaternion (x y : skewAdjoint (Quaternion ℝ)) :
    ((⁅x, y⁆ : skewAdjoint (Quaternion ℝ)) : Quaternion ℝ) =
      (x : Quaternion ℝ) * (y : Quaternion ℝ) - (y : Quaternion ℝ) * (x : Quaternion ℝ) := by rfl

/-- Commutator Lie-ring structure on `skewAdjoint (Quaternion ℝ)`. -/
instance instLieRingSkewAdjointQuaternion : LieRing (skewAdjoint (Quaternion ℝ)) where
  add_lie x y z := Subtype.ext <| by
    simp only [coe_bracket_skewAdjoint_quaternion, AddMemClass.coe_add]; noncomm_ring
  lie_add x y z := Subtype.ext <| by
    simp only [coe_bracket_skewAdjoint_quaternion, AddMemClass.coe_add]; noncomm_ring
  lie_self x := Subtype.ext <| by simp only [coe_bracket_skewAdjoint_quaternion, sub_self]; rfl
  leibniz_lie x y z := Subtype.ext <| by
    simp only [coe_bracket_skewAdjoint_quaternion, AddMemClass.coe_add]; noncomm_ring

/-- Real Lie-algebra structure on `skewAdjoint (Quaternion ℝ)`. -/
instance instLieAlgebraSkewAdjointQuaternion : LieAlgebra ℝ (skewAdjoint (Quaternion ℝ)) where
  lie_smul r x y := Subtype.ext <| by
    simp only [coe_bracket_skewAdjoint_quaternion, skewAdjoint.val_smul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_sub]

/-- Model vector space for `S3Group`: the ambient Lie subalgebra of
`unitarySubgroup (Quaternion ℝ)ˣ` inside
`LeftInvariantDerivation 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ`. -/
abbrev S3LieModel : Type :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Quaternion ℝ)) (unitarySubgroup (Quaternion ℝ)ˣ)).toSubmodule

/-- Concrete smooth Lie group carrier for the unit three-sphere $S^3 \subset \mathbb{H}$, realized
as the closed unitary subgroup `unitarySubgroup (Quaternion ℝ)ˣ` of unit quaternions. -/
abbrev S3Group : Type := ↥(unitarySubgroup (Quaternion ℝ)ˣ)

/-- Cached normed additive group structure on `S3LieModel`. -/
instance instNormedAddCommGroupS3LieModel : NormedAddCommGroup S3LieModel := inferInstance

/-- Cached real normed vector space structure on `S3LieModel`. -/
instance instNormedSpaceS3LieModel : NormedSpace ℝ S3LieModel := inferInstance

/-- Finite-dimensionality of `S3LieModel` over `ℝ`. -/
instance instFiniteDimensionalS3LieModel : FiniteDimensional ℝ S3LieModel := by
  let _ : LieGroup 𝓘(ℝ, Quaternion ℝ) 1 (Quaternion ℝ)ˣ :=
    LieGroup.of_le (m := 1) (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Quaternion ℝ)) (n := ∞) (by simp)
        (1 : (Quaternion ℝ)ˣ))
  infer_instance

/-- Completeness of the finite-dimensional model space `S3LieModel`. -/
instance instCompleteSpaceS3LieModel : CompleteSpace S3LieModel :=
  FiniteDimensional.completeSpace ℝ S3LieModel

/-- Embedded Lie-subgroup structure on `S3Group` inside `(Quaternion ℝ)ˣ` obtained from Cartan's
closed-subgroup theorem. -/
def s3EmbeddedLieSubgroupData :
    TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Quaternion ℝ)
      (unitarySubgroup (Quaternion ℝ)ˣ) S3LieModel :=
  let _ : T2Space (Quaternion ℝ)ˣ := ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Quaternion ℝ) ∞
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Quaternion ℝ))
    (TauCeti.isClosed_unitarySubgroup_units (Quaternion ℝ))

/-- Closed-subgroup smooth manifold charts on `S3Group` modelled on `S3LieModel`. -/
instance instChartedSpaceS3Group : ChartedSpace S3LieModel S3Group :=
  s3EmbeddedLieSubgroupData.chartedSpace

/-- Smooth ($C^\infty$) real Lie-group structure on `S3Group`. -/
instance instLieGroupS3Group : LieGroup 𝓘(ℝ, S3LieModel) ∞ S3Group :=
  s3EmbeddedLieSubgroupData.lieGroup

/-- `minSmoothness ℝ 3` Lie-group instance on `S3Group`, enabling direct synthesis of `LieRing` and
`LieAlgebra ℝ` on `GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group` without local instances. -/
instance instLieGroupMinSmoothnessS3Group :
    LieGroup 𝓘(ℝ, S3LieModel) (minSmoothness ℝ 3) S3Group :=
  LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)

/-- $C^1$ real Lie-group structure on `S3Group`, enabling direct synthesis of $C^1$ Lie-group and
left-invariant vector-field operations without local instances. -/
instance instLieGroupOneS3Group : LieGroup 𝓘(ℝ, S3LieModel) 1 S3Group :=
  LieGroup.of_le (m := 1) (n := ∞) (by simp)

/-- Smooth manifold structure ($C^\infty$) on `S3Group`. -/
instance instIsManifoldInftyS3Group : IsManifold 𝓘(ℝ, S3LieModel) ∞ S3Group := inferInstance

/-- $C^1$ manifold structure on `S3Group`. -/
instance instIsManifoldOneS3Group : IsManifold 𝓘(ℝ, S3LieModel) 1 S3Group :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Hausdorff separation on `S3Group`. -/
instance instT2SpaceS3Group : T2Space S3Group :=
  ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, S3LieModel) ∞

/-- A quaternion lies in `unitary (Quaternion ℝ)` if and only if it has unit Euclidean norm. -/
theorem mem_unitary_quaternion_iff_norm_eq_one (q : Quaternion ℝ) :
    q ∈ unitary (Quaternion ℝ) ↔ ‖q‖ = 1 := by
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, and_self,
    ← Quaternion.coe_one, Quaternion.coe_inj, Quaternion.normSq_eq_norm_mul_self]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg q], fun h ↦ by rw [h, mul_one]⟩

/-- Homeomorphism identifying `unitary (Quaternion ℝ)` with the Euclidean unit sphere in
`Quaternion ℝ`. -/
def unitaryQuaternionHomeomorphSphere :
    unitary (Quaternion ℝ) ≃ₜ Metric.sphere (0 : Quaternion ℝ) 1 where
  toFun u :=
    ⟨u.1, mem_sphere_zero_iff_norm.mpr ((mem_unitary_quaternion_iff_norm_eq_one u.1).mp u.2)⟩
  invFun x :=
    ⟨x.1, (mem_unitary_quaternion_iff_norm_eq_one x.1).mpr (mem_sphere_zero_iff_norm.mp x.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Explicit homeomorphism identifying `S3Group` with the unit three-sphere
`Metric.sphere (0 : Quaternion ℝ) 1` inside $\mathbb{H}$. -/
def s3GroupHomeomorphSphere : S3Group ≃ₜ Metric.sphere (0 : Quaternion ℝ) 1 :=
  (TauCeti.unitarySubgroupUnitsHomeomorph (Quaternion ℝ)).trans unitaryQuaternionHomeomorphSphere

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».s3GroupHomeomorphSphere`. -/
theorem s3GroupHomeomorphSphere_def :
    s3GroupHomeomorphSphere = (TauCeti.unitarySubgroupUnitsHomeomorph (Quaternion ℝ)).trans
      unitaryQuaternionHomeomorphSphere := by rfl

@[simp, grind =]
theorem coe_s3GroupHomeomorphSphere (q : S3Group) :
    ((s3GroupHomeomorphSphere q : Metric.sphere (0 : Quaternion ℝ) 1) : Quaternion ℝ) =
      ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by
  rw [s3GroupHomeomorphSphere_def, Homeomorph.trans_apply,
    TauCeti.unitarySubgroupUnitsHomeomorph_apply]
  exact unitarySubgroupUnitsEquiv_apply_coe q

/-- Multiplication in `S3Group` corresponds under `s3GroupHomeomorphSphere` to quaternion
multiplication on the unit sphere $S^3 \subset \mathbb{H}$. -/
theorem coe_s3GroupHomeomorphSphere_mul (p q : S3Group) :
    ((s3GroupHomeomorphSphere (p * q) : Metric.sphere (0 : Quaternion ℝ) 1) : Quaternion ℝ) =
      (s3GroupHomeomorphSphere p : Quaternion ℝ) * (s3GroupHomeomorphSphere q : Quaternion ℝ) := by
  simp

@[simp, grind =]
theorem coe_s3GroupHomeomorphSphere_symm (x : Metric.sphere (0 : Quaternion ℝ) 1) :
    (((s3GroupHomeomorphSphere.symm x : S3Group) : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      (x : Quaternion ℝ) := by
  rw [s3GroupHomeomorphSphere_def, Homeomorph.symm_trans_apply,
    TauCeti.unitarySubgroupUnitsHomeomorph_symm_apply,
    TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply, Unitary.val_toUnits_apply]
  rfl

/-- Every element of `S3Group` coerces to a unit-norm quaternion in $\mathbb{H}$. -/
@[simp, grind =]
theorem norm_coe_s3Group (q : S3Group) : ‖((q : (Quaternion ℝ)ˣ) : Quaternion ℝ)‖ = 1 := by
  rw [← coe_s3GroupHomeomorphSphere]
  exact mem_sphere_zero_iff_norm.mp (s3GroupHomeomorphSphere q).2

/-- Coercing the inverse in `S3Group` to $\mathbb{H}$ yields the quaternion conjugate `star`. -/
theorem coe_inv_s3Group_eq_star (q : S3Group) :
    (((q⁻¹ : S3Group) : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      star ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by
  have hmem : ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ) ∈ unitary (Quaternion ℝ) :=
    TauCeti.mem_unitary_units_iff.mp (mem_unitarySubgroup_iff.mp q.2)
  rw [Subgroup.coe_inv]
  exact (Units.mem_unitary_iff_star_eq_inv.mp hmem).symm

/-- Compactness of `S3Group`, inherited from the compact unit sphere $S^3 \subset \mathbb{H}$. -/
instance instCompactSpaceS3Group : CompactSpace S3Group :=
  let _ : CompactSpace (Metric.sphere (0 : Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  s3GroupHomeomorphSphere.symm.compactSpace

section TangentLieEquiv

private local instance (priority := 100) : LieRing (Quaternion ℝ) := LieRing.ofAssociativeRing
private local instance (priority := 100) : LieAlgebra ℝ (Quaternion ℝ) :=
  LieAlgebra.ofAssociativeAlgebra

private def skewAdjointQuaternionLieSubalgebra : LieSubalgebra ℝ (Quaternion ℝ) :=
  { skewAdjoint.submodule ℝ (Quaternion ℝ) with
    lie_mem' := fun {x y} hx hy ↦ commutator_mem_skewAdjoint_quaternion ⟨x, hx⟩ ⟨y, hy⟩ }

private def skewAdjointQuaternionSubalgebraLieEquiv :
    skewAdjointQuaternionLieSubalgebra ≃ₗ⁅ℝ⁆ skewAdjoint (Quaternion ℝ) where
  toFun x := ⟨x.1, show x.1 ∈ skewAdjoint (Quaternion ℝ) from x.2⟩
  invFun x := ⟨x.1, show x.1 ∈ skewAdjointQuaternionLieSubalgebra from x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := Subtype.ext rfl

private theorem map_unitsLieAlgebraLieEquiv_lieSubalgebraOfSubgroup :
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Quaternion ℝ))
        (unitarySubgroup (Quaternion ℝ)ˣ)).map
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Quaternion ℝ)).toLieHom =
      skewAdjointQuaternionLieSubalgebra := by
  ext x; rw [LieSubalgebra.mem_map]; constructor
  · rintro ⟨y, hy, rfl⟩
    change (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Quaternion ℝ)) y ∈ skewAdjoint (Quaternion ℝ)
    rwa [← TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint,
      LieEquiv.symm_apply_apply]
  · intro hx
    refine ⟨(TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Quaternion ℝ)).symm x, ?_,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Quaternion ℝ)).apply_symm_apply x⟩
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint
      x).mpr hx

private def s3SubalgebraLieEquivSkewAdjoint :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Quaternion ℝ))
      (unitarySubgroup (Quaternion ℝ)ˣ) ≃ₗ⁅ℝ⁆ skewAdjoint (Quaternion ℝ) :=
  (LieEquiv.ofSubalgebras
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Quaternion ℝ))
      (unitarySubgroup (Quaternion ℝ)ˣ))
    skewAdjointQuaternionLieSubalgebra (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Quaternion ℝ))
    map_unitsLieAlgebraLieEquiv_lieSubalgebraOfSubgroup).trans
    skewAdjointQuaternionSubalgebraLieEquiv

/-- Explicit Lie-algebra isomorphism identifying `GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group` with
`skewAdjoint (Quaternion ℝ)` ($\mathrm{Im}\;\mathbb{H}$ with commutator bracket). -/
def s3TangentLieEquiv :
    GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group ≃ₗ⁅ℝ⁆ skewAdjoint (Quaternion ℝ) :=
  let _ : T2Space (Quaternion ℝ)ˣ := ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Quaternion ℝ) ∞
  ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, S3LieModel)) (G := S3Group)
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, S3LieModel)) (n := ∞) (by simp)
        (1 : S3Group))).symm.trans
    s3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup).trans
    s3SubalgebraLieEquivSkewAdjoint

/-- Underlying quaternion of `s3TangentLieEquiv u` equals the identity differential of the subgroup
inclusion `S3Group →* (Quaternion ℝ)ˣ` applied to `u`. -/
theorem coe_s3TangentLieEquiv_eq_groupLieAlgebraMap
    (u : GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group) :
    ((s3TangentLieEquiv u : skewAdjoint (Quaternion ℝ)) : Quaternion ℝ) =
      (show Quaternion ℝ from (unitarySubgroup (Quaternion ℝ)ˣ).subtype.groupLieAlgebraMap
        𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ) u) := by
  let _ : T2Space (Quaternion ℝ)ˣ := ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Quaternion ℝ) ∞
  let h₁ := ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, S3LieModel)) (n := ∞) (by simp) (1 : S3Group)
  let e₁ := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, S3LieModel)) (G := S3Group) h₁
  have hval : ((s3TangentLieEquiv u : skewAdjoint (Quaternion ℝ)) : Quaternion ℝ) =
      unitsLieAlgebraEquiv (R := Quaternion ℝ)
        (lieMap s3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u)) := by
    change ((LieEquiv.ofSubalgebras
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Quaternion ℝ))
          (unitarySubgroup (Quaternion ℝ)ˣ))
        skewAdjointQuaternionLieSubalgebra (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Quaternion ℝ))
        map_unitsLieAlgebraLieEquiv_lieSubalgebraOfSubgroup
        (s3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup (e₁.symm u))) : Quaternion ℝ) = _
    rw [LieEquiv.ofSubalgebras_apply,
      s3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply,
      s3EmbeddedLieSubgroupData.lieMapSubtypeVal_apply, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
  have hlie := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap
    s3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u)
  rw [e₁.apply_symm_apply] at hlie
  have hleft : unitsLieAlgebraEquiv (R := Quaternion ℝ)
      (lieMap s3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u)) =
      (show Quaternion ℝ from leftInvariantDerivationLieEquivGroupLieAlgebra
        (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Quaternion ℝ)) (n := ∞) (by simp)
          (1 : (Quaternion ℝ)ˣ))
        (lieMap s3EmbeddedLieSubgroupData.subtypeVal (e₁.symm u))) := by
    rw [unitsLieAlgebraEquiv_apply, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  have hfun : (s3EmbeddedLieSubgroupData.subtypeVal : S3Group → (Quaternion ℝ)ˣ) =
      (unitarySubgroup (Quaternion ℝ)ˣ).subtype := funext s3EmbeddedLieSubgroupData.subtypeVal_apply
  have hmap : mfderiv 𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ)
        s3EmbeddedLieSubgroupData.subtypeVal (1 : S3Group) u =
      ((unitarySubgroup (Quaternion ℝ)ˣ).subtype.groupLieAlgebraMap
        𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ)) u := by
    rw [(unitarySubgroup (Quaternion ℝ)ˣ).subtype.groupLieAlgebraMap_apply 𝓘(ℝ, S3LieModel) u]
    exact congrArg (fun L ↦ L (u : TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)))
      (mfderiv_congr (I := 𝓘(ℝ, S3LieModel)) (I' := 𝓘(ℝ, Quaternion ℝ)) (x := (1 : S3Group)) hfun)
  exact hval.trans <| hleft.trans <| congrArg
    (fun z : GroupLieAlgebra 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ ↦ show Quaternion ℝ from z)
    (hlie.trans hmap)

/-- Underlying quaternion of `s3TangentLieEquiv u` equals the vector-valued manifold derivative at
`1` of the ambient inclusion `q ↦ ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ)`. -/
theorem coe_s3TangentLieEquiv_eq_mvfderiv_coe (u : GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group) :
    ((s3TangentLieEquiv u : skewAdjoint (Quaternion ℝ)) : Quaternion ℝ) =
      mvfderiv 𝓘(ℝ, S3LieModel)
        (fun q : S3Group ↦ ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ)) (1 : S3Group) u := by
  let _ : T2Space (Quaternion ℝ)ˣ := ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Quaternion ℝ) ∞
  have hsub : MDifferentiableAt 𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ)
      (fun q : S3Group ↦ (q : (Quaternion ℝ)ˣ)) (1 : S3Group) :=
    s3EmbeddedLieSubgroupData.contMDiff_subtypeVal.contMDiffAt.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, Quaternion ℝ) 𝓘(ℝ, Quaternion ℝ)
      (Units.val : (Quaternion ℝ)ˣ → Quaternion ℝ) (1 : (Quaternion ℝ)ˣ) :=
    (Units.contMDiff_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, S3LieModel)) (I' := 𝓘(ℝ, Quaternion ℝ))
    (I'' := 𝓘(ℝ, Quaternion ℝ)) (1 : S3Group) hval hsub rfl u
  rw [Function.comp_def] at hcomp
  let ξ := mfderiv 𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ)
    (fun q : S3Group ↦ (q : (Quaternion ℝ)ˣ)) (1 : S3Group) u
  have h1 : mvfderiv 𝓘(ℝ, S3LieModel)
      (fun q : S3Group ↦ ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ)) (1 : S3Group) u =
      mvfderiv 𝓘(ℝ, Quaternion ℝ) (Units.val : (Quaternion ℝ)ˣ → Quaternion ℝ)
        (1 : (Quaternion ℝ)ˣ) ξ := by
    rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, ← mvfderiv_apply_eq_mfderiv_apply]
  have h2 : mvfderiv 𝓘(ℝ, Quaternion ℝ) (Units.val : (Quaternion ℝ)ˣ → Quaternion ℝ)
        (1 : (Quaternion ℝ)ˣ) ξ = (show Quaternion ℝ from ξ) :=
    (congrArg (fun L ↦ L ξ) (Units.mvfderiv_val (1 : (Quaternion ℝ)ˣ))).trans rfl
  have h3 : (show Quaternion ℝ from ξ) = (show Quaternion ℝ from
      ((unitarySubgroup (Quaternion ℝ)ˣ).subtype.groupLieAlgebraMap
        𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ)) u) :=
    congrArg (fun z : GroupLieAlgebra 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ ↦ show Quaternion ℝ from z)
      ((unitarySubgroup (Quaternion ℝ)ˣ).subtype.groupLieAlgebraMap_apply 𝓘(ℝ, S3LieModel) u).symm
  exact (coe_s3TangentLieEquiv_eq_groupLieAlgebraMap u).trans (h1.trans (h2.trans h3)).symm

/-- On `S3Group`, `Lie.adjointContinuousLinearMap q` acts in `skewAdjoint (Quaternion ℝ)`
coordinates by quaternion conjugation $u \mapsto q u q^{-1}$. -/
theorem coe_s3TangentLieEquiv_adjointContinuousLinearMap
    (q : S3Group) (u : GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group) :
    ((s3TangentLieEquiv (adjointContinuousLinearMap q u)) : Quaternion ℝ) =
      ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ) * (s3TangentLieEquiv u : Quaternion ℝ) *
        (((q⁻¹ : S3Group) : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by
  rw [coe_s3TangentLieEquiv_eq_groupLieAlgebraMap, coe_s3TangentLieEquiv_eq_groupLieAlgebraMap]
  let ξ : GroupLieAlgebra 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ :=
    ((unitarySubgroup (Quaternion ℝ)ˣ).subtype.groupLieAlgebraMap
      𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ)) u
  let x : Quaternion ℝ := ξ
  have hnat :=
    ((unitarySubgroup (Quaternion ℝ)ˣ).subtype).groupLieAlgebraMap_adjointContinuousLinearMap
      (I := 𝓘(ℝ, Quaternion ℝ)) (J := 𝓘(ℝ, S3LieModel)) q u
  have h1 := congrArg (fun z : GroupLieAlgebra 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ ↦
    show Quaternion ℝ from z) hnat
  have h2 := congrArg (fun z : GroupLieAlgebra 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ ↦
    show Quaternion ℝ from z)
    (TauCeti.Lie.tangentAd_apply (I := 𝓘(ℝ, Quaternion ℝ)) (q : (Quaternion ℝ)ˣ) ξ).symm
  exact h1.trans (h2.trans
    (TauCeti.Lie.tangentAd_units (R := Quaternion ℝ) (q : (Quaternion ℝ)ˣ) x))

end TangentLieEquiv

/-! ### 2. Canonical Bi-Invariant Metric, Standard Orthonormal Basis, and $\tau_G = 1$ on $S^3$ -/

private def s3IdentityBilinForm :
    LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group) where
  toFun u :=
    { toFun := fun v ↦ inner ℝ (s3TangentLieEquiv u : Quaternion ℝ)
        (s3TangentLieEquiv v : Quaternion ℝ)
      map_add' := fun v w ↦ by simp only [map_add, AddMemClass.coe_add, inner_add_right]
      map_smul' := fun c v ↦ by
        simp only [map_smul, skewAdjoint.val_smul, real_inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [map_add, AddMemClass.coe_add, inner_add_left, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [map_smul, skewAdjoint.val_smul, real_inner_smul_left, RingHom.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]

/-- Continuous symmetric positive-definite bilinear form on `GroupLieAlgebra 𝓘(ℝ, S3LieModel)
S3Group` pulling back the Euclidean quaternionic inner product along `s3TangentLieEquiv`. -/
def s3IdentityInner :
    GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group →L[ℝ] ℝ :=
  s3IdentityBilinForm.toContinuousBilinearMap

@[simp, grind =]
theorem s3IdentityInner_apply (u v : GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group) :
    s3IdentityInner u v =
      inner ℝ (s3TangentLieEquiv u : Quaternion ℝ) (s3TangentLieEquiv v : Quaternion ℝ) := by
  simp only [s3IdentityInner, LinearMap.toContinuousBilinearMap_apply]; rfl

/-- Symmetry of `s3IdentityInner`. -/
theorem s3IdentityInner_symm (u v : GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group) :
    s3IdentityInner u v = s3IdentityInner v u := by
  rw [s3IdentityInner_apply, s3IdentityInner_apply, real_inner_comm]

/-- Strict positive-definiteness of `s3IdentityInner`. -/
theorem s3IdentityInner_pos (u : GroupLieAlgebra 𝓘(ℝ, S3LieModel) S3Group) (hu : u ≠ 0) :
    0 < s3IdentityInner u u := by
  rw [s3IdentityInner_apply]
  refine real_inner_self_pos.mpr fun h0 ↦ hu (EquivLike.injective s3TangentLieEquiv ?_)
  rw [map_zero]; exact Subtype.ext h0

/-- Canonical round smooth bi-invariant Riemannian metric on `S3Group`, constructed as the
left-invariant extension of the Euclidean quaternionic inner product on
`skewAdjoint (Quaternion ℝ)`. -/
def s3BiInvariantMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, S3LieModel) ∞ S3LieModel
      (fun x : S3Group ↦ TangentSpace 𝓘(ℝ, S3LieModel) x) :=
  TauCeti.leftInvariantMetric (I := 𝓘(ℝ, S3LieModel)) (G := S3Group)
    (m := ∞) (n := ∞) (by simp) s3IdentityInner s3IdentityInner_symm s3IdentityInner_pos

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».s3BiInvariantMetric`. -/
theorem s3BiInvariantMetric_def :
    s3BiInvariantMetric = TauCeti.leftInvariantMetric (I := 𝓘(ℝ, S3LieModel)) (G := S3Group)
      (m := ∞) (n := ∞) (by simp) s3IdentityInner s3IdentityInner_symm s3IdentityInner_pos := by rfl

/-- The round left-invariant metric `s3BiInvariantMetric` on `S3Group` is bi-invariant. -/
theorem isBiInvariantRiemannianMetric_s3BiInvariantMetric :
    TauCeti.IsBiInvariantRiemannianMetric s3BiInvariantMetric := by
  rw [s3BiInvariantMetric_def, TauCeti.isBiInvariantRiemannianMetric_leftInvariantMetric_iff]
  intro q u v
  rw [s3IdentityInner_apply, s3IdentityInner_apply,
    coe_s3TangentLieEquiv_adjointContinuousLinearMap,
    coe_s3TangentLieEquiv_adjointContinuousLinearMap]
  set Q : Quaternion ℝ := ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ)
  set Qinv : Quaternion ℝ := (((q⁻¹ : S3Group) : (Quaternion ℝ)ˣ) : Quaternion ℝ)
  set X : Quaternion ℝ := (s3TangentLieEquiv u : Quaternion ℝ)
  set Y : Quaternion ℝ := (s3TangentLieEquiv v : Quaternion ℝ)
  have hnorm (W : Quaternion ℝ) : ‖Q * W * Qinv‖ = ‖W‖ := by
    rw [norm_mul, norm_mul, norm_coe_s3Group q, norm_coe_s3Group q⁻¹, one_mul, mul_one]
  have hadd : Q * X * Qinv + Q * Y * Qinv = Q * (X + Y) * Qinv := by noncomm_ring
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two X Y,
    hadd, hnorm (X + Y), hnorm X, hnorm Y]

/-- Canonical Riemannian bundle structure on `S3Group` induced by `s3BiInvariantMetric`. -/
instance instRiemannianBundleS3Group :
    RiemannianBundle (fun x : S3Group ↦ TangentSpace 𝓘(ℝ, S3LieModel) x) :=
  ⟨s3BiInvariantMetric.toRiemannianMetric⟩

/-- Smooth ($C^\infty$) Riemannian bundle structure on `S3Group` from `s3BiInvariantMetric`. -/
instance instIsContMDiffRiemannianBundleInftyS3Group :
    IsContMDiffRiemannianBundle 𝓘(ℝ, S3LieModel) ∞ S3LieModel
      (fun x : S3Group ↦ TangentSpace 𝓘(ℝ, S3LieModel) x) :=
  Bundle.instIsContMDiffRiemannianBundle s3BiInvariantMetric

/-- $C^1$ Riemannian bundle structure on `S3Group`, enabling direct synthesis of Levi-Civita and
Frenet invariants without local instances. -/
instance instIsContMDiffRiemannianBundleOneS3Group :
    IsContMDiffRiemannianBundle 𝓘(ℝ, S3LieModel) 1 S3LieModel
      (fun x : S3Group ↦ TangentSpace 𝓘(ℝ, S3LieModel) x) :=
  instIsContMDiffRiemannianBundleInftyS3Group.of_le (by simp)

/-- At `1 : S3Group`, `inner ℝ` agrees with the Euclidean quaternion inner product along
`s3TangentLieEquiv`. -/
theorem inner_s3_tangentSpace_one (u v : TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)) :
    inner ℝ u v =
      inner ℝ (s3TangentLieEquiv u : Quaternion ℝ) (s3TangentLieEquiv v : Quaternion ℝ) := by
  change s3BiInvariantMetric.inner (1 : S3Group) u v = _
  rw [s3BiInvariantMetric_def, TauCeti.leftInvariantMetric_inner_one, s3IdentityInner_apply]

/-- At `1 : S3Group`, the Riemannian norm agrees with the Euclidean quaternion norm along
`s3TangentLieEquiv`. -/
theorem norm_s3_tangentSpace_one (u : TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)) :
    ‖u‖ = ‖(s3TangentLieEquiv u : Quaternion ℝ)‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_s3_tangentSpace_one]

private theorem s3_inner_mulInvariantVectorField (x : S3Group)
    (a b : TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)) :
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b :=
  inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric
    isBiInvariantRiemannianMetric_s3BiInvariantMetric x a b

private theorem s3_lieInvariant_inner :
    LinearMap.BilinForm.lieInvariant (TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group))
      (innerₗ (TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group))) :=
  lieInvariant_inner_of_isBiInvariantRiemannianMetric
    isBiInvariantRiemannianMetric_s3BiInvariantMetric

/-- Linear isometry equivalence identifying $T_1(S^3)$ with $\mathbb{R}^3$ via the $(\mathbf{i},
\mathbf{j}, \mathbf{k})$ coordinates of `s3TangentLieEquiv`. -/
def s3TangentLinearIsometryEquiv :
    TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 ![(s3TangentLieEquiv u : Quaternion ℝ).imI,
    (s3TangentLieEquiv u : Quaternion ℝ).imJ, (s3TangentLieEquiv u : Quaternion ℝ).imK]
  invFun v := s3TangentLieEquiv.symm
    ⟨⟨0, v.ofLp 0, v.ofLp 1, v.ofLp 2⟩, by rw [mem_skewAdjoint_quaternion_iff]⟩
  left_inv u := by
    apply EquivLike.injective s3TangentLieEquiv; dsimp only; rw [s3TangentLieEquiv.apply_symm_apply]
    apply Subtype.ext
    have hre := (mem_skewAdjoint_quaternion_iff _).mp (s3TangentLieEquiv u).2
    ext <;> simp [hre]
  right_inv v := by ext i; dsimp only; rw [s3TangentLieEquiv.apply_symm_apply]; fin_cases i <;> simp
  map_add' u v := by
    ext i; simp only [map_add, AddMemClass.coe_add, PiLp.add_apply]; fin_cases i <;> simp
  map_smul' c u := by
    ext i
    simp only [map_smul, skewAdjoint.val_smul, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  norm_map' u := by
    dsimp only
    have hre := (mem_skewAdjoint_quaternion_iff _).mp (s3TangentLieEquiv u).2
    have hlhs : ‖WithLp.toLp 2 ![(s3TangentLieEquiv u : Quaternion ℝ).imI,
        (s3TangentLieEquiv u : Quaternion ℝ).imJ,
        (s3TangentLieEquiv u : Quaternion ℝ).imK]‖ ^ 2 =
        (s3TangentLieEquiv u : Quaternion ℝ).imI ^ 2 +
          (s3TangentLieEquiv u : Quaternion ℝ).imJ ^ 2 +
          (s3TangentLieEquiv u : Quaternion ℝ).imK ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hrhs : ‖u‖ ^ 2 = (s3TangentLieEquiv u : Quaternion ℝ).imI ^ 2 +
        (s3TangentLieEquiv u : Quaternion ℝ).imJ ^ 2 +
        (s3TangentLieEquiv u : Quaternion ℝ).imK ^ 2 := by
      rw [norm_s3_tangentSpace_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_def', hre]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hlhs.trans hrhs.symm)

/-- Standard orthonormal basis of $T_1(S^3)$ obtained by lifting the imaginary quaternion units
$\mathbf{i} = \langle 0, 1, 0, 0 \rangle$, $\mathbf{j} = \langle 0, 0, 1, 0 \rangle$, and
$\mathbf{k} = \langle 0, 0, 0, 1 \rangle$ in `skewAdjoint (Quaternion ℝ)` along
`s3TangentLieEquiv.symm`. -/
def s3OrthonormalBasis : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)) :=
  .ofRepr s3TangentLinearIsometryEquiv

@[simp]
theorem s3OrthonormalBasis_repr : s3OrthonormalBasis.repr = s3TangentLinearIsometryEquiv := by rfl

/-- Coordinates of $u \in T_1(S^3)$ in `s3OrthonormalBasis` are the $(\mathbf{i}, \mathbf{j},
\mathbf{k})$ components of `s3TangentLieEquiv u`. -/
theorem s3OrthonormalBasis_repr_apply (u : TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)) :
    s3OrthonormalBasis.repr u = WithLp.toLp 2 ![(s3TangentLieEquiv u : Quaternion ℝ).imI,
      (s3TangentLieEquiv u : Quaternion ℝ).imJ,
      (s3TangentLieEquiv u : Quaternion ℝ).imK] := by rfl

@[simp, grind =]
theorem coe_s3TangentLieEquiv_s3OrthonormalBasis_zero :
    (s3TangentLieEquiv (s3OrthonormalBasis 0) : Quaternion ℝ) = ⟨0, 1, 0, 0⟩ := by
  rw [← s3OrthonormalBasis.repr_symm_single, s3OrthonormalBasis_repr]
  change (s3TangentLieEquiv (s3TangentLieEquiv.symm _) : Quaternion ℝ) = _
  rw [s3TangentLieEquiv.apply_symm_apply]; ext <;> simp

@[simp, grind =]
theorem coe_s3TangentLieEquiv_s3OrthonormalBasis_one :
    (s3TangentLieEquiv (s3OrthonormalBasis 1) : Quaternion ℝ) = ⟨0, 0, 1, 0⟩ := by
  rw [← s3OrthonormalBasis.repr_symm_single, s3OrthonormalBasis_repr]
  change (s3TangentLieEquiv (s3TangentLieEquiv.symm _) : Quaternion ℝ) = _
  rw [s3TangentLieEquiv.apply_symm_apply]; ext <;> simp

@[simp, grind =]
theorem coe_s3TangentLieEquiv_s3OrthonormalBasis_two :
    (s3TangentLieEquiv (s3OrthonormalBasis 2) : Quaternion ℝ) = ⟨0, 0, 0, 1⟩ := by
  rw [← s3OrthonormalBasis.repr_symm_single, s3OrthonormalBasis_repr]
  change (s3TangentLieEquiv (s3TangentLieEquiv.symm _) : Quaternion ℝ) = _
  rw [s3TangentLieEquiv.apply_symm_apply]; ext <;> simp

/-- Explicit lift formula for the first basis vector $\mathbf{i}$ of `s3OrthonormalBasis`. -/
theorem s3OrthonormalBasis_zero :
    s3OrthonormalBasis 0 =
      s3TangentLieEquiv.symm ⟨⟨0, 1, 0, 0⟩, by rw [mem_skewAdjoint_quaternion_iff]⟩ := by
  apply EquivLike.injective s3TangentLieEquiv; apply Subtype.ext
  rw [coe_s3TangentLieEquiv_s3OrthonormalBasis_zero, s3TangentLieEquiv.apply_symm_apply]

/-- Explicit lift formula for the second basis vector $\mathbf{j}$ of `s3OrthonormalBasis`. -/
theorem s3OrthonormalBasis_one :
    s3OrthonormalBasis 1 =
      s3TangentLieEquiv.symm ⟨⟨0, 0, 1, 0⟩, by rw [mem_skewAdjoint_quaternion_iff]⟩ := by
  apply EquivLike.injective s3TangentLieEquiv; apply Subtype.ext
  rw [coe_s3TangentLieEquiv_s3OrthonormalBasis_one, s3TangentLieEquiv.apply_symm_apply]

/-- Explicit lift formula for the third basis vector $\mathbf{k}$ of `s3OrthonormalBasis`. -/
theorem s3OrthonormalBasis_two :
    s3OrthonormalBasis 2 =
      s3TangentLieEquiv.symm ⟨⟨0, 0, 0, 1⟩, by rw [mem_skewAdjoint_quaternion_iff]⟩ := by
  apply EquivLike.injective s3TangentLieEquiv; apply Subtype.ext
  rw [coe_s3TangentLieEquiv_s3OrthonormalBasis_two, s3TangentLieEquiv.apply_symm_apply]

/-- On `S3Group` with its round bi-invariant metric, the standard basis
`s3OrthonormalBasis` = $(\mathbf{i}, \mathbf{j}, \mathbf{k})$ has Lie-group torsion $\tau_G = 1$,
reflecting $[\mathbf{i}, \mathbf{j}] = \mathbf{i}\mathbf{j} - \mathbf{j}\mathbf{i} =
2\mathbf{k}$. -/
@[simp, grind =]
theorem lieGroupTorsion_s3OrthonormalBasis :
    lieGroupTorsion (s3OrthonormalBasis 0) (s3OrthonormalBasis 1) (s3OrthonormalBasis 2) = 1 := by
  rw [lieGroupTorsion_def, inner_s3_tangentSpace_one]
  have hlie := s3TangentLieEquiv.map_lie (s3OrthonormalBasis 0) (s3OrthonormalBasis 1)
  rw [hlie, coe_bracket_skewAdjoint_quaternion, coe_s3TangentLieEquiv_s3OrthonormalBasis_zero,
    coe_s3TangentLieEquiv_s3OrthonormalBasis_one, coe_s3TangentLieEquiv_s3OrthonormalBasis_two,
    Quaternion.inner_def]
  norm_num

/-- Every right-handed orthonormal frame $(T, N, B)$ of $T_1(S^3)$ (with respect to the standard
$(\mathbf{i}, \mathbf{j}, \mathbf{k})$ orientation) has Lie-group torsion $\tau_G(T, N, B) = 1$. -/
theorem lieGroupTorsion_s3_of_isRightHandedFrame3
    {T N B : TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)}
    (hf : InnerProductGeometry.IsRightHandedFrame3
      (s3OrthonormalBasis.repr T) (s3OrthonormalBasis.repr N) (s3OrthonormalBasis.repr B)) :
    lieGroupTorsion T N B = 1 := by
  rw [lieGroupTorsion_eq_of_isRightHandedFrame3 s3_lieInvariant_inner s3OrthonormalBasis hf,
    lieGroupTorsion_s3OrthonormalBasis]

/-- Along any $C^3$ unit-speed curve $\alpha \colon \mathbb{R} \to S^3$ at a point $s$ with
positive geodesic curvature $\kappa(s) > 0$, the Lie-group torsion equals $1$. -/
theorem curveLieGroupTorsion_s3 {α : ℝ → S3Group} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) 3 α)
    (hunit : ∀ r, ‖curveVelocity 𝓘(ℝ, S3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, S3LieModel) α s) :
    curveLieGroupTorsion s3OrthonormalBasis α s = 1 := by
  rw [curveLieGroupTorsion_eq_basis_of_contMDiff s3_inner_mulInvariantVectorField
    s3_lieInvariant_inner s3OrthonormalBasis hα hunit hκ, lieGroupTorsion_s3OrthonormalBasis]

/-- Local open-neighborhood form of `curveLieGroupTorsion_s3`. -/
theorem curveLieGroupTorsion_s3_of_contMDiffOn {α : ℝ → S3Group} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) 2 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity 𝓘(ℝ, S3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, S3LieModel) α s) :
    curveLieGroupTorsion s3OrthonormalBasis α s = 1 := by
  rw [curveLieGroupTorsion_eq_basis s3_inner_mulInvariantVectorField
    s3_lieInvariant_inner s3OrthonormalBasis hα hU hs hunit hκ, lieGroupTorsion_s3OrthonormalBasis]

/-! ### 3. Quaternion Formula for Left-Trivialized Velocity and Concrete Latitude Curve Witness -/

/-- For any differentiable curve $\alpha \colon \mathbb{R} \to S^3$, the left-trivialized velocity
`lieCurveVelocity 𝓘(ℝ, S3LieModel) α r` corresponds under `s3TangentLieEquiv` to
$\overline{\alpha(r)} \cdot \alpha'(r) \in \mathbb{H}$. -/
theorem coe_s3TangentLieEquiv_lieCurveVelocity {α : ℝ → S3Group} {r : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) α r) :
    (s3TangentLieEquiv (lieCurveVelocity 𝓘(ℝ, S3LieModel) α r) : Quaternion ℝ) =
      star (((α r : (Quaternion ℝ)ˣ) : Quaternion ℝ)) *
        deriv (fun t ↦ (((α t : (Quaternion ℝ)ˣ) : Quaternion ℝ))) r := by
  let _ : T2Space (Quaternion ℝ)ˣ := ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Quaternion ℝ) ∞
  let ι : S3Group → Quaternion ℝ := fun q ↦ ((q : (Quaternion ℝ)ˣ) : Quaternion ℝ)
  have hι_smooth : ContMDiff 𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ) ∞ ι :=
    Units.contMDiff_val.comp s3EmbeddedLieSubgroupData.contMDiff_subtypeVal
  have hL : MDifferentiableAt 𝓘(ℝ, S3LieModel) 𝓘(ℝ, S3LieModel) ((α r)⁻¹ * ·) (α r) :=
    (contMDiff_mul_left (I := 𝓘(ℝ, S3LieModel)) (G := S3Group)
      (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hι1 : MDifferentiableAt 𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ) ι (1 : S3Group) :=
    hι_smooth.contMDiffAt.mdifferentiableAt (by simp)
  let oneR : TangentSpace 𝓘(ℝ, ℝ) r := (1 : ℝ)
  have hcomp1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, S3LieModel))
    (I'' := 𝓘(ℝ, S3LieModel)) r hL hα rfl oneR
  have hcomp2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, S3LieModel))
    (I'' := 𝓘(ℝ, Quaternion ℝ)) r hι1 (hL.comp r hα) (inv_mul_cancel (α r)) oneR
  have h1 : (s3TangentLieEquiv (lieCurveVelocity 𝓘(ℝ, S3LieModel) α r) : Quaternion ℝ) =
      (show Quaternion ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Quaternion ℝ)
        (ι ∘ (((α r)⁻¹ * ·) ∘ α)) r oneR) := by
    rw [coe_s3TangentLieEquiv_eq_mvfderiv_coe, mvfderiv_apply_eq_mfderiv_apply,
      lieCurveVelocity_def, leftTrivialize_def, curveVelocity_apply]
    exact congrArg (fun z ↦ show Quaternion ℝ from z)
      ((congrArg (mfderiv 𝓘(ℝ, S3LieModel) 𝓘(ℝ, Quaternion ℝ) ι (1 : S3Group)) hcomp1.symm).trans
        hcomp2.symm)
  have h2 := (mvfderiv_apply_eq_mfderiv_apply (I := 𝓘(ℝ, ℝ))
    (ι ∘ (((α r)⁻¹ * ·) ∘ α)) r oneR).symm
  have hfun : ι ∘ (((α r)⁻¹ * ·) ∘ α) = fun t ↦ star (ι (α r)) * ι (α t) := by
    funext t; simp only [Function.comp_apply, Subgroup.coe_mul, Units.val_mul, ι,
      coe_inv_s3Group_eq_star]
  have hγ_diff : DifferentiableAt ℝ (fun t ↦ ι (α t)) r :=
    ((hι_smooth.contMDiffAt.mdifferentiableAt (by simp)).comp r hα).differentiableAt
  let L : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
    ContinuousLinearMap.mul ℝ (Quaternion ℝ) (star (ι (α r)))
  have hfderiv : HasFDerivAt (fun t ↦ star (ι (α r)) * ι (α t))
      (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun t ↦ ι (α t)) r))) r :=
    L.hasFDerivAt.comp r hγ_diff.hasDerivAt.hasFDerivAt
  have h3 : mvfderiv 𝓘(ℝ, ℝ) (ι ∘ (((α r)⁻¹ * ·) ∘ α)) r oneR =
      star (((α r : (Quaternion ℝ)ˣ) : Quaternion ℝ)) *
        deriv (fun t ↦ (((α t : (Quaternion ℝ)ˣ) : Quaternion ℝ))) r := by
    rw [hfun, TauCeti.mvfderiv_eq_fderiv_apply, hfderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, oneR,
      one_smul, L, ContinuousLinearMap.mul_apply', ι]
  exact h1.trans (h2.trans h3)

private def s3LatitudeQuat (s : ℝ) : Quaternion ℝ :=
  ⟨(3 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s), (3 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s), 4 / 5, 0⟩

private theorem s3LatitudeQuat_mem_unitary (s : ℝ) : s3LatitudeQuat s ∈ unitary (Quaternion ℝ) := by
  rw [mem_unitary_quaternion_iff_norm_eq_one]
  have hsq : Quaternion.normSq (s3LatitudeQuat s) = 1 := by
    rw [Quaternion.normSq_def']; dsimp only [s3LatitudeQuat]
    linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq ((5 / 3 : ℝ) * s)
  rw [Quaternion.normSq_eq_norm_mul_self] at hsq
  nlinarith [norm_nonneg (s3LatitudeQuat s)]

/-- Concrete smooth latitude circle curve $\alpha \colon \mathbb{R} \to S^3$ given in quaternion
coordinates by
$\alpha(s) = \langle \frac{3}{5}\cos(\frac{5}{3}s), \frac{3}{5}\sin(\frac{5}{3}s), \frac{4}{5},
0 \rangle$. -/
def s3LatitudeCurve (s : ℝ) : S3Group :=
  ⟨Unitary.toUnits ⟨s3LatitudeQuat s, s3LatitudeQuat_mem_unitary s⟩,
    mem_unitarySubgroup_iff.mpr (TauCeti.mem_unitary_units_iff.mpr (s3LatitudeQuat_mem_unitary s))⟩

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».s3LatitudeCurve` in quaternion coordinates.
-/
@[simp, grind =]
theorem coe_s3LatitudeCurve (s : ℝ) :
    (((s3LatitudeCurve s : S3Group) : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      ⟨(3 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s), (3 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s),
        4 / 5, 0⟩ := by rfl

private theorem contDiff_s3LatitudeQuat : ContDiff ℝ ∞ s3LatitudeQuat := by
  let e4 : Quaternion ℝ ≃L[ℝ] (Fin 4 → ℝ) :=
    Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin 4) ℝ)
  have hcoord : ContDiff ℝ ∞ (fun s : ℝ ↦ ![(3 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
      (3 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s), 4 / 5, 0]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const
    · exact contDiff_const
  have heq : (fun s ↦ e4.symm ![(3 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
      (3 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s), 4 / 5, 0]) = s3LatitudeQuat := by
    funext s; ext <;> simp [e4, s3LatitudeQuat]
  rw [← heq]; exact e4.symm.contDiff.comp hcoord

/-- Smoothness ($C^\infty$) of `s3LatitudeCurve` as a curve in the Lie group `S3Group`. -/
theorem contMDiff_s3LatitudeCurve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) ∞ s3LatitudeCurve := by
  rw [s3EmbeddedLieSubgroupData.isSmoothEmbedding_subtypeVal.contMDiff_iff_comp]
  exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    contDiff_s3LatitudeQuat.contMDiff

private theorem hasDerivAt_s3LatitudeQuat (r : ℝ) :
    HasDerivAt s3LatitudeQuat
      ⟨-Real.sin ((5 / 3 : ℝ) * r), Real.cos ((5 / 3 : ℝ) * r), 0, 0⟩ r := by
  have hθ : HasDerivAt (fun t : ℝ ↦ (5 / 3 : ℝ) * t) (5 / 3 : ℝ) r :=
    ((hasDerivAt_id' r).const_mul (5 / 3 : ℝ)).congr_deriv (mul_one _)
  have h0 := ((hθ.cos).const_mul (3 / 5 : ℝ)).congr_deriv
    (by ring : _ = -Real.sin ((5 / 3 : ℝ) * r))
  have h1 := ((hθ.sin).const_mul (3 / 5 : ℝ)).congr_deriv (by ring : _ = Real.cos ((5 / 3 : ℝ) * r))
  have hlin := ((h0.smul_const (1 : Quaternion ℝ)).add
    (h1.smul_const (⟨0, 1, 0, 0⟩ : Quaternion ℝ))).add
    (hasDerivAt_const r (⟨0, 0, 4 / 5, 0⟩ : Quaternion ℝ))
  refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · ext <;> simp [s3LatitudeQuat]
  · ext <;> simp

/-- Explicit quaternion coordinates of the left-trivialized velocity of `s3LatitudeCurve`. -/
theorem coe_s3TangentLieEquiv_lieCurveVelocity_s3LatitudeCurve (r : ℝ) :
    (s3TangentLieEquiv (lieCurveVelocity 𝓘(ℝ, S3LieModel) s3LatitudeCurve r) : Quaternion ℝ) =
      ⟨0, 3 / 5, (4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * r),
        (4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * r)⟩ := by
  rw [coe_s3TangentLieEquiv_lieCurveVelocity
    (contMDiff_s3LatitudeCurve.contMDiffAt.mdifferentiableAt (by simp))]
  have hd : deriv (fun t ↦ (((s3LatitudeCurve t : S3Group) : (Quaternion ℝ)ˣ) : Quaternion ℝ)) r =
      ⟨-Real.sin ((5 / 3 : ℝ) * r), Real.cos ((5 / 3 : ℝ) * r), 0, 0⟩ :=
    (hasDerivAt_s3LatitudeQuat r).deriv
  rw [hd, coe_s3LatitudeCurve]
  have hcs := Real.cos_sq_add_sin_sq ((5 / 3 : ℝ) * r)
  ext
  · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]; ring
  · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]; linear_combination (3 / 5 : ℝ) * hcs
  · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]; ring
  · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]; ring

/-- Explicit $(\mathbf{i}, \mathbf{j}, \mathbf{k})$ coordinates of `lieTangent` along
`s3LatitudeCurve`. -/
theorem repr_lieTangent_s3LatitudeCurve (r : ℝ) :
    s3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, S3LieModel) s3LatitudeCurve r) =
      WithLp.toLp 2 ![3 / 5, (4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * r),
        (4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * r)] := by
  rw [lieTangent_def, s3OrthonormalBasis_repr_apply,
    coe_s3TangentLieEquiv_lieCurveVelocity_s3LatitudeCurve]

/-- `s3LatitudeCurve` has unit speed $\|\alpha'(s)\| = 1$ at every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem norm_curveVelocity_s3LatitudeCurve (s : ℝ) :
    ‖curveVelocity 𝓘(ℝ, S3LieModel) s3LatitudeCurve s‖ = 1 := by
  rw [← norm_lieCurveVelocity s3_inner_mulInvariantVectorField s3LatitudeCurve s,
    ← s3OrthonormalBasis.repr.norm_map, ← lieTangent_def, repr_lieTangent_s3LatitudeCurve]
  have hsq : ‖WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s),
      (4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s)]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq ((5 / 3 : ℝ) * s)
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s),
    (4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s)])]

/-- `s3LatitudeCurve` has constant Riemannian geodesic curvature $\kappa(s) = \frac{4}{3}$ at every
$s \in \mathbb{R}$. -/
@[simp, grind =]
theorem lieCurvature_s3LatitudeCurve (s : ℝ) :
    lieCurvature 𝓘(ℝ, S3LieModel) s3LatitudeCurve s = 4 / 3 := by
  have hα2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) 2 s3LatitudeCurve :=
    contMDiff_s3LatitudeCurve.of_le (by simp)
  have hα3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) 3 s3LatitudeCurve :=
    contMDiff_s3LatitudeCurve.of_le (by simp)
  rw [lieCurvature_eq_norm_deriv_lieTangent_of_contMDiff s3_inner_mulInvariantVectorField
      s3_lieInvariant_inner hα2 s, ← s3OrthonormalBasis.repr.norm_map]
  have hθ : HasDerivAt (fun r : ℝ ↦ (5 / 3 : ℝ) * r) (5 / 3 : ℝ) s :=
    ((hasDerivAt_id' s).const_mul (5 / 3 : ℝ)).congr_deriv (mul_one _)
  have h1 : HasDerivAt (fun r : ℝ ↦ (4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * r))
      ((4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s)) s :=
    ((hθ.sin).const_mul (4 / 5 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ (4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * r))
      (-(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)) s :=
    ((hθ.cos).const_mul (4 / 5 : ℝ)).congr_deriv (by ring)
  have hlin := ((hasDerivAt_const s (3 / 5 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) |>.add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hrepr_deriv : HasDerivAt
      (fun r ↦ s3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, S3LieModel) s3LatitudeCurve r))
      (WithLp.toLp 2 ![0, (4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
        -(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)]) s := by
    refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rw [repr_lieTangent_s3LatitudeCurve]; ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  have hTdiff : DifferentiableAt ℝ (lieTangent 𝓘(ℝ, S3LieModel) s3LatitudeCurve) s :=
    (contDiffAt_lieTangent_of_contMDiff hα3 s).differentiableAt one_ne_zero
  let reprCLM := s3OrthonormalBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hmap_deriv :
      s3OrthonormalBasis.repr (deriv (lieTangent 𝓘(ℝ, S3LieModel) s3LatitudeCurve) s) =
        WithLp.toLp 2 ![0, (4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
          -(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)] :=
    (reprCLM.hasFDerivAt.comp_hasDerivAt s hTdiff.hasDerivAt).unique hrepr_deriv
  rw [hmap_deriv]
  have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), (4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
      -(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)]‖ ^ 2 = (4 / 3 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (16 / 9 : ℝ) * Real.cos_sq_add_sin_sq ((5 / 3 : ℝ) * s)
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
    -(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)])]

/-- Strict positivity of the geodesic curvature of `s3LatitudeCurve` at every $s \in \mathbb{R}$. -/
theorem lieCurvature_s3LatitudeCurve_pos (s : ℝ) :
    0 < lieCurvature 𝓘(ℝ, S3LieModel) s3LatitudeCurve s := by
  rw [lieCurvature_s3LatitudeCurve]; norm_num

/-- `s3LatitudeCurve` has Lie-group torsion $\tau_G(s) = 1$ at every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem curveLieGroupTorsion_s3LatitudeCurve (s : ℝ) :
    curveLieGroupTorsion s3OrthonormalBasis s3LatitudeCurve s = 1 :=
  curveLieGroupTorsion_s3 (contMDiff_s3LatitudeCurve.of_le (by simp))
    norm_curveVelocity_s3LatitudeCurve (lieCurvature_s3LatitudeCurve_pos s)

/-! ### 4. Spinor Frenet Equations on $S^3$ -/

private theorem deriv_repr_s3OrthonormalBasis
    {W : ℝ → TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)} {s : ℝ}
    (hW : DifferentiableAt ℝ (fun r ↦ s3OrthonormalBasis.repr (W r)) s) :
    DifferentiableAt ℝ W s ∧
      deriv (fun r ↦ s3OrthonormalBasis.repr (W r)) s = s3OrthonormalBasis.repr (deriv W s) := by
  have hWs : DifferentiableAt ℝ W s := by
    let symmCLM := s3OrthonormalBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine (symmCLM.differentiableAt.comp s hW).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (s3OrthonormalBasis.repr.symm_apply_apply (W r)).symm)
  let reprCLM := s3OrthonormalBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨hWs, (reprCLM.hasFDerivAt.comp_hasDerivAt s hWs.hasDerivAt).deriv⟩

/-- **Left-trivialized Spinor–Frenet equivalence on $S^3$**: if a spinor curve $\phi$ differentiable
at $s$ with unit Hermitian norm at $s$ represents the moving triad $(N, B, T)$ in
`s3OrthonormalBasis` coordinates on a neighborhood of $s$, then the left-trivialized Frenet system
on $T_1(S^3)$ holds at $s$ if and only if
$\phi'(s) = -\frac{i(\tau - 1)}{2}\phi(s) + \frac{\kappa}{2}\widehat{\phi(s)}$. -/
theorem lie_frenet_s3_iff_spinor_deriv
    {T N B : ℝ → TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
      (s3OrthonormalBasis.repr (N r)) (s3OrthonormalBasis.repr (B r))
      (s3OrthonormalBasis.repr (T r)))
    (hunit : spinorNormSq (ϕ s) = 1) :
    (deriv T s = κ • N s ∧
      deriv N s = (-κ) • T s + (τ - lieGroupTorsion (T s) (N s) (B s)) • B s ∧
      deriv B s = (-(τ - lieGroupTorsion (T s) (N s) (B s))) • N s) ↔
      deriv ϕ s = (-(Complex.I * (((τ - 1 : ℝ) : ℂ) / 2))) • ϕ s +
        ((κ : ℂ) / 2) • spinorMate (ϕ s) := by
  rcases differentiableAt_triad_of_spinorRepresentsTriad hϕ hrep with
    ⟨hdTr, hdNr, hdBr⟩
  rcases deriv_repr_s3OrthonormalBasis hdTr with ⟨_, hTr_eq⟩
  rcases deriv_repr_s3OrthonormalBasis hdNr with ⟨_, hNr_eq⟩
  rcases deriv_repr_s3OrthonormalBasis hdBr with ⟨_, hBr_eq⟩
  have hframe := (SpinorRepresentsTriad.isRightHandedFrame3_of_spinorNormSq_eq_one hrep.self_of_nhds
  hunit).2
  rw [lieGroupTorsion_s3_of_isRightHandedFrame3 hframe,
    ← frenet_deriv_iff_spinor_deriv hϕ hrep hunit, hTr_eq, hNr_eq, hBr_eq]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← map_smul, s3OrthonormalBasis.repr.injective.eq_iff]
  · rw [← map_smul, ← map_smul, ← map_add, s3OrthonormalBasis.repr.injective.eq_iff]
  · rw [← map_smul, s3OrthonormalBasis.repr.injective.eq_iff]

/-- **Covariant Spinor–Frenet equivalence on $S^3$**: along a differentiable curve
$\alpha \colon \mathbb{R} \to S^3$ with $T(s) = \mathrm{lieCurveVelocity}\;\alpha(s)$, if a spinor
curve $\phi$ differentiable at $s$ with unit Hermitian norm at $s$ represents $(N, B, T)$ in
`s3OrthonormalBasis` coordinates near $s$, then the Levi-Civita covariant Frenet equations hold at
$s$ if and only if
$\phi'(s) = -\frac{i(\tau - 1)}{2}\phi(s) + \frac{\kappa}{2}\widehat{\phi(s)}$. -/
theorem covariant_frenet_s3_iff_spinor_deriv
    {α : ℝ → S3Group} {T N B : ℝ → TangentSpace 𝓘(ℝ, S3LieModel) (1 : S3Group)}
    {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ} (hα : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) α s)
    (hTs : T s = lieCurveVelocity 𝓘(ℝ, S3LieModel) α s) (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
      (s3OrthonormalBasis.repr (N r)) (s3OrthonormalBasis.repr (B r))
      (s3OrthonormalBasis.repr (T r)))
    (hunit : spinorNormSq (ϕ s) = 1) :
    (CovariantDerivative.alongCurve
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, S3LieModel) S3Group) α
        (fun r ↦ mulInvariantVectorField (T r) (α r)) s = κ • mulInvariantVectorField (N s) (α s) ∧
      CovariantDerivative.alongCurve
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, S3LieModel) S3Group) α
        (fun r ↦ mulInvariantVectorField (N r) (α r)) s =
          (-κ) • mulInvariantVectorField (T s) (α s) + τ • mulInvariantVectorField (B s) (α s) ∧
      CovariantDerivative.alongCurve
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, S3LieModel) S3Group) α
        (fun r ↦ mulInvariantVectorField (B r) (α r)) s =
          (-τ) • mulInvariantVectorField (N s) (α s)) ↔
      deriv ϕ s = (-(Complex.I * (((τ - 1 : ℝ) : ℂ) / 2))) • ϕ s +
        ((κ : ℂ) / 2) • spinorMate (ϕ s) := by
  rcases differentiableAt_triad_of_spinorRepresentsTriad hϕ hrep with
    ⟨hdTr, hdNr, hdBr⟩
  have hframe := (SpinorRepresentsTriad.isRightHandedFrame3_of_spinorNormSq_eq_one hrep.self_of_nhds
  hunit).2
  have hon := ((isRightHandedFrame3_repr_iff s3OrthonormalBasis (T s) (N s) (B s)).mp hframe).1
  rw [covariant_frenet_iff_lie_frenet s3_inner_mulInvariantVectorField s3_lieInvariant_inner
    (finrank_tangentSpace_one_of_orthonormalBasis s3OrthonormalBasis) hα
    (deriv_repr_s3OrthonormalBasis hdTr).1 (deriv_repr_s3OrthonormalBasis hdNr).1
    (deriv_repr_s3OrthonormalBasis hdBr).1 hTs hon]
  exact lie_frenet_s3_iff_spinor_deriv hϕ hrep hunit

/-- **Spinor Frenet equation for a $C^3$ unit-speed curve in $S^3$**: along any $C^3$ unit-speed
curve $\alpha \colon \mathbb{R} \to S^3$ with $\kappa(s) > 0$, any spinor curve $\phi$
differentiable at $s$ with unit Hermitian norm at $s$ representing `(lieNormal, lieBinormal,
lieTangent)` in `s3OrthonormalBasis` coordinates near $s$ satisfies
$\phi'(s) = -\frac{i(\tau(s) - 1)}{2}\phi(s) + \frac{\kappa(s)}{2}\widehat{\phi(s)}$. -/
theorem spinor_frenet_s3 {α : ℝ → S3Group} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) 3 α)
    (hunit_α : ∀ r, ‖curveVelocity 𝓘(ℝ, S3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, S3LieModel) α s) (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
      (s3OrthonormalBasis.repr (lieNormal 𝓘(ℝ, S3LieModel) α r))
      (s3OrthonormalBasis.repr (lieBinormal s3OrthonormalBasis α r))
      (s3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, S3LieModel) α r)))
    (hunit_ϕ : spinorNormSq (ϕ s) = 1) :
    deriv ϕ s =
      (-(Complex.I * (((lieTorsion s3OrthonormalBasis α s - 1 : ℝ) : ℂ) / 2))) • ϕ s +
        ((lieCurvature 𝓘(ℝ, S3LieModel) α s : ℂ) / 2) • spinorMate (ϕ s) := by
  refine (covariant_frenet_s3_iff_spinor_deriv (hα.contMDiffAt.mdifferentiableAt (by norm_num))
    (lieTangent_def 𝓘(ℝ, S3LieModel) α s) hϕ hrep hunit_ϕ).mp ?_
  exact covariant_lie_frenet_equations_of_contMDiff s3_inner_mulInvariantVectorField
    s3_lieInvariant_inner s3OrthonormalBasis hα hunit_α hκ

/-- **Existence of a $C^1$ unit spinor solution to the $S^3$ spinor Frenet equation**: every $C^3$
unit-speed curve $\alpha \colon \mathbb{R} \to S^3$ with $\kappa(s) > 0$ admits a local $C^1$ unit
spinor curve $\phi$ representing `(lieNormal, lieBinormal, lieTangent)` near $s$ and satisfying
$\phi'(s) = -\frac{i(\tau(s) - 1)}{2}\phi(s) + \frac{\kappa(s)}{2}\widehat{\phi(s)}$. -/
theorem exists_contDiffAt_spinor_frenet_s3 {α : ℝ → S3Group} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, S3LieModel) 3 α)
    (hunit_α : ∀ r, ‖curveVelocity 𝓘(ℝ, S3LieModel) α r‖ = 1)
    (hκ : 0 < lieCurvature 𝓘(ℝ, S3LieModel) α s) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ 1 ϕ s ∧
      (∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
        (s3OrthonormalBasis.repr (lieNormal 𝓘(ℝ, S3LieModel) α r))
        (s3OrthonormalBasis.repr (lieBinormal s3OrthonormalBasis α r))
        (s3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, S3LieModel) α r)) ∧
        spinorNormSq (ϕ r) = 1) ∧
      deriv ϕ s = (-(Complex.I * (((lieTorsion s3OrthonormalBasis α s - 1 : ℝ) : ℂ) / 2))) • ϕ s +
        ((lieCurvature 𝓘(ℝ, S3LieModel) α s : ℂ) / 2) • spinorMate (ϕ s) := by
  have hN_cd : ContDiffAt ℝ 1
      (fun r ↦ s3OrthonormalBasis.repr (lieNormal 𝓘(ℝ, S3LieModel) α r)) s :=
    s3OrthonormalBasis.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp s
      (contDiffAt_lieNormal_of_contMDiff s3_inner_mulInvariantVectorField s3_lieInvariant_inner
        hα hκ)
  have hB_cd : ContDiffAt ℝ 1
      (fun r ↦ s3OrthonormalBasis.repr (lieBinormal s3OrthonormalBasis α r)) s :=
    s3OrthonormalBasis.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp s
      (contDiffAt_lieBinormal_of_contMDiff s3_inner_mulInvariantVectorField s3_lieInvariant_inner
        s3OrthonormalBasis hα hκ)
  have hκ_ev : ∀ᶠ r in 𝓝 s, 0 < lieCurvature 𝓘(ℝ, S3LieModel) α r :=
    (contDiffAt_lieCurvature s3_inner_mulInvariantVectorField s3_lieInvariant_inner
      hα.contMDiffOn isOpen_univ (mem_univ s) hκ).continuousAt.eventually (lt_mem_nhds hκ)
  have hframe_ev := hκ_ev.mono fun r hr ↦ isRightHandedFrame3_repr_lieFrenet_of_contMDiff
    s3_inner_mulInvariantVectorField s3_lieInvariant_inner s3OrthonormalBasis hα hunit_α hr
  rcases exists_differentiableAt_spinorRepresentsTriad le_rfl hN_cd hB_cd
    hframe_ev with ⟨ϕ, hϕ_cd, hϕ_diff, hrep⟩
  exact ⟨ϕ, hϕ_cd, hrep,
    spinor_frenet_s3 hα hunit_α hκ hϕ_diff (hrep.mono fun _ h ↦ h.1) hrep.self_of_nhds.2⟩

/-- Concrete non-vacuity witness: at every $s \in \mathbb{R}$, `s3LatitudeCurve` admits a $C^1$
unit spinor lift representing its Frenet triad in $S^3$ and satisfying the $S^3$ spinor Frenet
differential equation with geodesic curvature $\kappa(s) = \frac{4}{3}$. -/
theorem exists_contDiffAt_spinor_frenet_s3LatitudeCurve (s : ℝ) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ 1 ϕ s ∧
      (∀ᶠ r in 𝓝 s, SpinorRepresentsTriad (ϕ r)
        (s3OrthonormalBasis.repr (lieNormal 𝓘(ℝ, S3LieModel) s3LatitudeCurve r))
        (s3OrthonormalBasis.repr (lieBinormal s3OrthonormalBasis s3LatitudeCurve r))
        (s3OrthonormalBasis.repr (lieTangent 𝓘(ℝ, S3LieModel) s3LatitudeCurve r)) ∧
        spinorNormSq (ϕ r) = 1) ∧
      deriv ϕ s =
        (-(Complex.I *
            (((lieTorsion s3OrthonormalBasis s3LatitudeCurve s - 1 : ℝ) : ℂ) / 2))) • ϕ s +
          ((4 / 3 : ℂ) / 2) • spinorMate (ϕ s) := by
  rcases exists_contDiffAt_spinor_frenet_s3 (contMDiff_s3LatitudeCurve.of_le (by simp))
    norm_curveVelocity_s3LatitudeCurve (lieCurvature_s3LatitudeCurve_pos s) with
    ⟨ϕ, hcd, hrep, heq⟩
  rw [lieCurvature_s3LatitudeCurve] at heq
  exact ⟨ϕ, hcd, hrep, by simpa using heq⟩

end Papers.arxiv_1212_6560

end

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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.Lie.BiInvariantClassification

/-!
# Bi-Invariant Riemannian Metric Identities, Left-Trivialization, and Lie-Group Torsion

Let $G$ be a finite-dimensional smooth real Lie group with Lie algebra $\mathfrak{g} = T_1 G$,
equipped with a bi-invariant (more generally, $\mathrm{ad}(\mathfrak{g})$-invariant left-invariant)
Riemannian metric $\langle \cdot, \cdot \rangle$ and Levi-Civita connection $D$. We formalize the
Riemannian Lie-group preliminaries and Lie-group torsion bracket identities from Sections 2 and 3
of O. Zeki Okuyucu, Ö. Gökmen Yıldız, and Murat Tosun, *Spinor Frenet equations in three
dimensional Lie groups* (`arXiv:1212.6560v1`):

1. **Bi-invariant metric identities**: left-invariance and infinitesimal $\mathrm{ad}$-invariance
   from `TauCeti.IsBiInvariantRiemannianMetric` (without connectedness),
   $\langle X, [Y, Z] \rangle = \langle [X, Y], Z \rangle$, and $D_{X^L} Y^L = \frac{1}{2}[X, Y]^L$.
2. **Left-trivialization and Crouch--Silva Leite formula**:
`Papers.«arxiv-1212.6560».leftTrivialize`,
   `Papers.«arxiv-1212.6560».lieCurveVelocity`, $C^m$ regularity transfer from $C^{m+1}$ curves,
   frame expansions, and $D_{\alpha'} W^L(s) = (\dot{W}(s) + \frac{1}{2}[T(s), W(s)])^L$.
3. **Oriented 3D cross product and Lie-group torsion**: `Papers.«arxiv-1212.6560».lieCross` (with
   orientation invariance), Lie-group torsion $\tau_G$
   (`Papers.«arxiv-1212.6560».lieGroupTorsion`) and constancy on right-handed frames, plus
   $[T, N] = 2\tau_G B$ and $[T, B] = -2\tau_G N$.

## Main declarations

* `Papers.«arxiv-1212.6560».inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric`,
  `Papers.«arxiv-1212.6560».lieInvariant_inner_of_isBiInvariantRiemannianMetric`,
  `Papers.«arxiv-1212.6560».inner_lie_eq_inner_lie`,
  `Papers.«arxiv-1212.6560».leviCivitaConnection_mulInvariantVectorField`.
* `Papers.«arxiv-1212.6560».leftTrivialize`, `Papers.«arxiv-1212.6560».lieCurveVelocity`,
  `Papers.«arxiv-1212.6560».contDiffAt_lieCurveVelocity_of_contMDiffOn`,
  `Papers.«arxiv-1212.6560».alongCurve_leviCivita_mulInvariantVectorField`,
  `Papers.«arxiv-1212.6560».alongCurve_leviCivita_mulInvariantVectorField_const`.
* `Papers.«arxiv-1212.6560».lieCross`,
  `Papers.«arxiv-1212.6560».lieCross_eq_of_orientation_eq`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_eq_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».lie_tangent_normal_eq_two_lieGroupTorsion`,
  `Papers.«arxiv-1212.6560».lie_tangent_binormal_eq_neg_two_lieGroupTorsion`.

## Source correspondence

In `main.tex` (`arXiv:1212.6560v1`):
* `\label{2-1}`: `Papers.«arxiv-1212.6560».inner_lie_eq_inner_lie`,
  `Papers.«arxiv-1212.6560».inner_lie_eq_inner_lie_of_isBiInvariantRiemannianMetric`.
* `\label{2-2}`: `leviCivitaConnection_mulInvariantVectorField`,
  `leviCivitaConnection_mulInvariantVectorField_of_isBiInvariantRiemannianMetric`.
* `\label{2-3}`: `Papers.«arxiv-1212.6560».orthonormalBasis_expansion_along_curve`,
  `Papers.«arxiv-1212.6560».lie_sum_smul_eq_sum_mul_smul`,
  `Papers.«arxiv-1212.6560».alongCurve_leviCivita_mulInvariantVectorField`,
  `Papers.«arxiv-1212.6560».leftTrivialize_alongCurve_leviCivita_mulInvariantVectorField`,
  `Papers.«arxiv-1212.6560».alongCurve_leviCivita_mulInvariantVectorField_const`.
* `\label{2.2}`, `\label{2-4}`: `Papers.«arxiv-1212.6560».lieGroupTorsion`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_def`,
  `Papers.«arxiv-1212.6560».lieGroupTorsion_eq_of_isRightHandedFrame3`.
* `\label{pro 2.3}`: `Papers.«arxiv-1212.6560».lie_tangent_normal_eq_inner_smul`,
  `Papers.«arxiv-1212.6560».lie_tangent_normal_eq_two_lieGroupTorsion`,
  `Papers.«arxiv-1212.6560».lie_tangent_binormal_eq_inner_smul`,
  `Papers.«arxiv-1212.6560».lie_tangent_binormal_eq_neg_two_lieGroupTorsion`.
-/

public section

open Bundle Filter Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1212_6560

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Bi-Invariant Metric Bridge and Levi-Civita Identities -/

section BiInvariantBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Installing a smooth bi-invariant Riemannian metric `g` makes left-invariant vector fields have
constant inner products equal to their inner product at `1`. -/
theorem inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric [LieGroup I ∞ G]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : TauCeti.IsBiInvariantRiemannianMetric g) (x : G) (a b : TangentSpace I (1 : G)) :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b := by
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simpa only [ContMDiffRiemannianMetric.inner_riemannianBundle] using
    hg.inner_mulInvariantVectorField x a b

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- Installing a smooth bi-invariant Riemannian metric `g` makes the inner product on $T_1 G$
infinitesimally $\mathrm{ad}$-invariant, without any connectedness assumption on `G`. -/
theorem lieInvariant_inner_of_isBiInvariantRiemannianMetric
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : TauCeti.IsBiInvariantRiemannianMetric g) :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))) := by
  dsimp only
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have h := TauCeti.Lie.lieInvariant_of_adjoint_invariant (I := I) (G := G) hg.adjoint_invariant
  intro X Y Z
  simpa only [innerₗ_apply_apply, ContMDiffRiemannianMetric.inner_riemannianBundle,
    ContinuousLinearMap.toBilinForm_apply] using h X Y Z

/-- For an $\mathrm{ad}$-invariant inner product on $T_1 G$,
$\langle X, [Y, Z] \rangle = \langle [X, Y], Z \rangle$. -/
theorem inner_lie_eq_inner_lie [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (X Y Z : TangentSpace I (1 : G)) : inner ℝ X ⁅Y, Z⁆ = inner ℝ ⁅X, Y⁆ Z := by
  have h : inner ℝ ⁅Y, X⁆ Z = -inner ℝ X ⁅Y, Z⁆ := by
    simpa only [innerₗ_apply_apply] using had Y X Z
  rw [← lie_skew Y X, inner_neg_left] at h; linarith

/-- Specialization of `inner_lie_eq_inner_lie` to a smooth bi-invariant Riemannian metric. -/
theorem inner_lie_eq_inner_lie_of_isBiInvariantRiemannianMetric
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : TauCeti.IsBiInvariantRiemannianMetric g) (X Y Z : TangentSpace I (1 : G)) :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    inner ℝ X ⁅Y, Z⁆ = inner ℝ ⁅X, Y⁆ Z := by
  dsimp only
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact inner_lie_eq_inner_lie (lieInvariant_inner_of_isBiInvariantRiemannianMetric hg) X Y Z

/-- For an $\mathrm{ad}$-invariant $C^1$ left-invariant Riemannian metric on $G$, the Levi-Civita
connection on left-invariant vector fields satisfies $\nabla_{X^L} Y^L = \frac{1}{2}[X, Y]^L$. -/
theorem leviCivitaConnection_mulInvariantVectorField
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (X Y : TangentSpace I (1 : G)) (x : G) :
    (CovariantDerivative.leviCivitaConnection I G) (mulInvariantVectorField Y) x
        (mulInvariantVectorField X x) =
      mulInvariantVectorField ((2 : ℝ)⁻¹ • ⁅X, Y⁆) x :=
  (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I)
    |>.apply_mulInvariantVectorField hL had X Y x

/-- Specialization of `leviCivitaConnection_mulInvariantVectorField` to a smooth bi-invariant
Riemannian metric. -/
theorem leviCivitaConnection_mulInvariantVectorField_of_isBiInvariantRiemannianMetric
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : TauCeti.IsBiInvariantRiemannianMetric g) (X Y : TangentSpace I (1 : G)) (x : G) :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x) :=
      (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
    (CovariantDerivative.leviCivitaConnection I G) (mulInvariantVectorField Y) x
        (mulInvariantVectorField X x) =
      mulInvariantVectorField ((2 : ℝ)⁻¹ • ⁅X, Y⁆) x := by
  dsimp only
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x) :=
    (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
  exact leviCivitaConnection_mulInvariantVectorField
    (inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric hg)
    (lieInvariant_inner_of_isBiInvariantRiemannianMetric hg) X Y x

end BiInvariantBridge

/-! ### 2. Left-Trivialization and the Crouch--Silva Leite Formula Along a Curve -/

section LeftTrivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I) in
/-- Left-trivialization of $v \in T_x G$ back to $T_1 G$ via $d(L_{x^{-1}})_x$. -/
def leftTrivialize (x : G) (v : TangentSpace I x) : TangentSpace I (1 : G) :=
  mfderiv I I (x⁻¹ * ·) x v

variable (I) in
/-- Definitional unfolding of `Papers.«arxiv-1212.6560».leftTrivialize`. -/
theorem leftTrivialize_def (x : G) (v : TangentSpace I x) :
    leftTrivialize I x v = mfderiv I I (x⁻¹ * ·) x v := by rfl

@[simp, grind =] theorem leftTrivialize_one (v : TangentSpace I (1 : G)) :
    leftTrivialize I (1 : G) v = v := by
  rw [leftTrivialize_def, show ((1 : G)⁻¹ * ·) = id by funext y; simp, mfderiv_id]; rfl

@[simp] theorem leftTrivialize_zero (x : G) : leftTrivialize I x (0 : TangentSpace I x) = 0 :=
  map_zero (mfderiv I I (x⁻¹ * ·) x)

@[simp] theorem leftTrivialize_add (x : G) (v w : TangentSpace I x) :
    leftTrivialize I x (v + w) = leftTrivialize I x v + leftTrivialize I x w :=
  map_add (mfderiv I I (x⁻¹ * ·) x) v w

@[simp] theorem leftTrivialize_sub (x : G) (v w : TangentSpace I x) :
    leftTrivialize I x (v - w) = leftTrivialize I x v - leftTrivialize I x w :=
  map_sub (mfderiv I I (x⁻¹ * ·) x) v w

@[simp] theorem leftTrivialize_smul (x : G) (c : ℝ) (v : TangentSpace I x) :
    leftTrivialize I x (c • v) = c • leftTrivialize I x v :=
  map_smul (mfderiv I I (x⁻¹ * ·) x) c v

@[simp] theorem leftTrivialize_neg (x : G) (v : TangentSpace I x) :
    leftTrivialize I x (-v) = -leftTrivialize I x v :=
  map_neg (mfderiv I I (x⁻¹ * ·) x) v

@[simp, grind =] theorem leftTrivialize_mulInvariantVectorField [ContMDiffMul I 1 G]
    (x : G) (a : TangentSpace I (1 : G)) :
    leftTrivialize I x (mulInvariantVectorField a x) = a :=
  TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x

@[simp, grind =] theorem mulInvariantVectorField_leftTrivialize [ContMDiffMul I 1 G]
    (x : G) (v : TangentSpace I x) :
    mulInvariantVectorField (leftTrivialize I x v) x = v :=
  TauCeti.mulInvariantVectorField_mfderiv_inv_mul v

variable (I) in
/-- Left-trivialized velocity $T(s) = d(L_{\alpha(s)^{-1}})_{\alpha(s)} \alpha'(s) \in T_1 G$. -/
def lieCurveVelocity (α : ℝ → G) (s : ℝ) : TangentSpace I (1 : G) :=
  leftTrivialize I (α s) (curveVelocity I α s)

variable (I) in
/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieCurveVelocity`. -/
theorem lieCurveVelocity_def (α : ℝ → G) (s : ℝ) :
    lieCurveVelocity I α s = leftTrivialize I (α s) (curveVelocity I α s) := by rfl

@[simp, grind =] theorem mulInvariantVectorField_lieCurveVelocity [ContMDiffMul I 1 G]
    (α : ℝ → G) (s : ℝ) :
    mulInvariantVectorField (lieCurveVelocity I α s) (α s) = curveVelocity I α s :=
  mulInvariantVectorField_leftTrivialize (α s) (curveVelocity I α s)

section MetricLeftTrivialize

variable [ContMDiffMul I 1 G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)

include hL

/-- Under a left-invariant Riemannian metric, `leftTrivialize` preserves inner products. -/
theorem inner_leftTrivialize (x : G) (v w : TangentSpace I x) :
    inner ℝ (leftTrivialize I x v) (leftTrivialize I x w) = inner ℝ v w := by
  conv_rhs =>
    rw [← mulInvariantVectorField_leftTrivialize (I := I) x v,
      ← mulInvariantVectorField_leftTrivialize (I := I) x w]
  exact (hL x _ _).symm

/-- Under a left-invariant Riemannian metric, `leftTrivialize` preserves norms. -/
theorem norm_leftTrivialize (x : G) (v : TangentSpace I x) : ‖leftTrivialize I x v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_leftTrivialize hL]

/-- Under a left-invariant Riemannian metric, $\|a^L(x)\| = \|a\|$ at every $x \in G$. -/
theorem norm_mulInvariantVectorField (x : G) (a : TangentSpace I (1 : G)) :
    ‖mulInvariantVectorField a x‖ = ‖a‖ := by
  rw [← norm_leftTrivialize hL x (mulInvariantVectorField a x),
    leftTrivialize_mulInvariantVectorField]

/-- Under a left-invariant Riemannian metric, $\|T(s)\| = \|\alpha'(s)\|$. -/
theorem norm_lieCurveVelocity (α : ℝ → G) (s : ℝ) :
    ‖lieCurveVelocity I α s‖ = ‖curveVelocity I α s‖ :=
  norm_leftTrivialize hL (α s) (curveVelocity I α s)

end MetricLeftTrivialize

/-- If $\alpha \colon \mathbb{R} \to G$ is $C^{m+1}$ on an open neighborhood $U$ of $s$, then
`lieCurveVelocity I α` is $C^m$ at $s$. -/
theorem contDiffAt_lieCurveVelocity_of_contMDiffOn [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] {α : ℝ → G} {U : Set ℝ} {s : ℝ} {m : ℕ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I (m + 1) α U) (hU : IsOpen U) (hs : s ∈ U) :
    ContDiffAt ℝ m (lieCurveVelocity I α) s := by
  have hm_top : (m : ℕ∞ω) + 1 ≤ ∞ := by simp
  have hm_le : (m : ℕ∞ω) ≤ ∞ := le_self_add.trans hm_top
  let _ : IsManifold I ((m : ℕ∞ω) + 1) G := IsManifold.of_le (n := ∞) hm_top
  let _ : ContMDiffVectorBundle m E (TangentSpace I : G → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hliftU := hα.contMDiffOn_curveVelocityLiftWithin (m := m) le_rfl hU.uniqueMDiffOn
  have hlift : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun r ↦ TotalSpace.mk' E (α r) (curveVelocity I α r)) s := by
    refine (hliftU.contMDiffAt (hU.mem_nhds hs)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs] with r hr
    rw [curveVelocityLiftWithin_apply, curveVelocityWithin_of_mem_nhds (hU.mem_nhds hr)]
  have hαm : ContMDiffAt 𝓘(ℝ, ℝ) I m α s := (hα.contMDiffAt (hU.mem_nhds hs)).of_le le_self_add
  have hinv0 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun r ↦ (TotalSpace.mk' E (α r)⁻¹ 0 : TangentBundle I G)) s :=
    (((contMDiff_zeroSection ℝ (TangentSpace I : G → Type _)).comp
      (contMDiff_inv I ∞)).of_le hm_le).contMDiffAt.comp s hαm
  have hmul := contMDiff_tangentMap_mul_prod (I := I) (G := G) (m := m) (n := ∞) hm_top
  have htot : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) m
      (fun r ↦ TotalSpace.mk' E (1 : G) (lieCurveVelocity I α r)) s := by
    refine (hmul.contMDiffAt.comp s (hinv0.prodMk hlift)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply]; rw [tangentMap_mul_prod_apply]
    simp only [map_zero, zero_add]; rw [inv_mul_cancel]; rfl
  have h1 := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (1 : G)
  have hcoord := contDiffWithinAt_univ.mp
    ((contDiffWithinAt_sectionCoord_iff (fun _ : ℝ ↦ (1 : G)) (lieCurveVelocity I α)
      contMDiffWithinAt_const h1).mpr htot.contMDiffWithinAt)
  let e₁ : TangentSpace I (1 : G) ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) (1 : G)).continuousLinearEquivAt ℝ (1 : G) h1
  refine (e₁.symm.contDiff.contDiffAt.comp s hcoord).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sectionCoord_apply, ← Trivialization.coe_continuousLinearEquivAt_eq _ h1]
  exact (e₁.symm_apply_apply _).symm

/-- On an open set $U$, a $C^{m+1}$ curve $\alpha$ has $C^m$ left-trivialized velocity. -/
theorem contDiffOn_lieCurveVelocity_of_contMDiffOn [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] {α : ℝ → G} {U : Set ℝ} {m : ℕ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I (m + 1) α U) (hU : IsOpen U) :
    ContDiffOn ℝ m (lieCurveVelocity I α) U :=
  fun _ hs ↦ (contDiffAt_lieCurveVelocity_of_contMDiffOn hα hU hs).contDiffWithinAt

/-- Global specialization of `contDiffAt_lieCurveVelocity_of_contMDiffOn`. -/
theorem contDiffAt_lieCurveVelocity [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] {α : ℝ → G} {m : ℕ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I (m + 1) α) (s : ℝ) : ContDiffAt ℝ m (lieCurveVelocity I α) s :=
  contDiffAt_lieCurveVelocity_of_contMDiffOn hα.contMDiffOn isOpen_univ (mem_univ s)

/-- Global $C^m$ regularity of `lieCurveVelocity I α` for a $C^{m+1}$ curve $\alpha$. -/
theorem contDiff_lieCurveVelocity [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] {α : ℝ → G} {m : ℕ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I (m + 1) α) : ContDiff ℝ m (lieCurveVelocity I α) :=
  contDiff_iff_contDiffAt.mpr (contDiffAt_lieCurveVelocity hα)

/-- Expansion of $W^L(\alpha(r))$ along an orthonormal basis $\{X_i\}$ of $T_1 G$. -/
theorem orthonormalBasis_expansion_along_curve
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (X : OrthonormalBasis ι ℝ (TangentSpace I (1 : G)))
    (α : ℝ → G) (W : ℝ → TangentSpace I (1 : G)) (r : ℝ) :
    mulInvariantVectorField (W r) (α r) =
      ∑ i, inner ℝ (X i) (W r) • mulInvariantVectorField (X i) (α r) := by
  have hsum : ∑ i, inner ℝ (X i) (W r) • X i = W r := X.sum_repr' (W r)
  conv_lhs => rw [← hsum]
  exact map_sum (mfderiv I I (α r * ·) (1 : G)) (fun i ↦ inner ℝ (X i) (W r) • X i) Finset.univ
    |>.trans (Finset.sum_congr rfl fun i _ ↦ map_smul (mfderiv I I (α r * ·) (1 : G)) _ _)

/-- Bilinear coordinate expansion of $[W(r), Z(r)]$ along a finite family $\{X_i\}$ in $T_1 G$. -/
theorem lie_sum_smul_eq_sum_mul_smul [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    {ι : Type*} [Fintype ι] (X : ι → TangentSpace I (1 : G)) (w z : ι → ℝ → ℝ) (r : ℝ) :
    ⁅∑ i, w i r • X i, ∑ j, z j r • X j⁆ = ∑ i, ∑ j, (w i r * z j r) • ⁅X i, X j⁆ := by
  have had_right (c : ι → ℝ) (u : TangentSpace I (1 : G)) :
      ⁅u, ∑ j, c j • X j⁆ = ∑ j, c j • ⁅u, X j⁆ := by
    simpa only [LieAlgebra.ad_apply, map_smul] using
      map_sum (LieAlgebra.ad ℝ (TangentSpace I (1 : G)) u) (fun j ↦ c j • X j) Finset.univ
  have had_left (v : TangentSpace I (1 : G)) :
      ⁅∑ i, w i r • X i, v⁆ = ∑ i, w i r • ⁅X i, v⁆ := by
    rw [← lie_skew (∑ i, w i r • X i) v, had_right (fun i ↦ w i r) v, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_neg, lie_skew (X i) v]
  rw [had_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [had_right (fun j ↦ z j r) (X i), Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _

end LeftTrivialization

section CrouchSilvaLeite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
  (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
  (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
    (innerₗ (TangentSpace I (1 : G))))

include hL had

/-- **Crouch--Silva Leite formula** for the Levi-Civita covariant derivative along a differentiable
curve $\alpha \colon \mathbb{R} \to G$:
$D_{\alpha'} W^L(s) = (\dot{W}(s) + \frac{1}{2}[T(s), W(s)])^L_{\alpha(s)}$. -/
theorem alongCurve_leviCivita_mulInvariantVectorField
    {α : ℝ → G} {W : ℝ → TangentSpace I (1 : G)} {s : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s) (hW : DifferentiableAt ℝ W s) :
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (W r) (α r)) s =
      mulInvariantVectorField (deriv W s + (2 : ℝ)⁻¹ • ⁅lieCurveVelocity I α s, W s⁆) (α s) := by
  let _ : FiniteDimensional ℝ (TangentSpace I (1 : G)) :=
    ((trivializationAt E (TangentSpace I) (1 : G)).continuousLinearEquivAt ℝ (1 : G)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (1 : G))).toLinearEquiv
      |>.finiteDimensional
  let b := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  let cov := CovariantDerivative.leviCivitaConnection I G
  let w : Fin (Module.finrank ℝ (TangentSpace I (1 : G))) → ℝ → ℝ := fun i r ↦ inner ℝ (b i) (W r)
  have hexp : (fun r ↦ mulInvariantVectorField (W r) (α r)) =
      fun r ↦ ∑ i, w i r • mulInvariantVectorField (b i) (α r) :=
    funext (orthonormalBasis_expansion_along_curve b α W)
  have hw_deriv (i) : HasDerivAt (w i) (inner ℝ (b i) (deriv W s)) s :=
    ((hasDerivAt_const s (b i)).inner ℝ hW.hasDerivAt).congr_deriv (by simp)
  have hcoord_pullback (i) :=
    differentiableAt_sectionCoord α (fun r ↦ mulInvariantVectorField (b i) (α r))
      (((contMDiff_mulInvariantVectorField_infty (b i)).mdifferentiable (by simp) (α s)).comp s hα)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (α s))
  rw [hexp, CovariantDerivative.alongCurve_sum cov α Finset.univ _ (fun i _ ↦ by
    change DifferentiableAt ℝ
      (sectionCoord ℝ α (w i • fun r ↦ mulInvariantVectorField (b i) (α r)) (α s)) s
    rw [sectionCoord_smul]
    exact (hw_deriv i).differentiableAt.smul (hcoord_pullback i))]
  have hterm (i) : CovariantDerivative.alongCurve cov α
        (fun r ↦ w i r • mulInvariantVectorField (b i) (α r)) s =
      mulInvariantVectorField
        (inner ℝ (b i) (deriv W s) • b i +
          w i s • ((2 : ℝ)⁻¹ • ⁅lieCurveVelocity I α s, b i⁆)) (α s) := by
    rw [CovariantDerivative.alongCurve_smul cov α _ (w i) (hw_deriv i).differentiableAt
        (hcoord_pullback i), (hw_deriv i).deriv,
      CovariantDerivative.alongCurve_pullback cov α (mulInvariantVectorField (b i))
        (hasMFDerivAt_curveVelocity hα)
        ((contMDiff_mulInvariantVectorField_infty (b i)).mdifferentiable (by simp) (α s)),
      ← mulInvariantVectorField_lieCurveVelocity α s,
      leviCivitaConnection_mulInvariantVectorField hL had (lieCurveVelocity I α s) (b i) (α s),
      mulInvariantVectorField_add, mulInvariantVectorField_smul, mulInvariantVectorField_smul,
      mulInvariantVectorField_smul, mulInvariantVectorField_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
  simp_rw [hterm]
  have hlin : ∀ u : Fin (Module.finrank ℝ (TangentSpace I (1 : G))) → TangentSpace I (1 : G),
      ∑ i, mulInvariantVectorField (u i) (α s) = mulInvariantVectorField (∑ i, u i) (α s) :=
    fun u ↦ (map_sum (mfderiv I I (α s * ·) (1 : G)) u Finset.univ).symm
  rw [hlin, Finset.sum_add_distrib]; congr 2
  · exact b.sum_repr' (deriv W s)
  · have hbr : ∑ i, w i s • ((2 : ℝ)⁻¹ • ⁅lieCurveVelocity I α s, b i⁆) =
        (2 : ℝ)⁻¹ • ∑ i, w i s • ⁅lieCurveVelocity I α s, b i⁆ := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [hbr]; congr 1
    have had_sum := (map_sum (LieAlgebra.ad ℝ (TangentSpace I (1 : G)) (lieCurveVelocity I α s))
      (fun i ↦ w i s • b i) Finset.univ).symm
    simp only [LieAlgebra.ad_apply, map_smul] at had_sum
    exact had_sum.trans (congrArg (⁅lieCurveVelocity I α s, ·⁆) (b.sum_repr' (W s)))

/-- Left-trivialized form of `alongCurve_leviCivita_mulInvariantVectorField`. -/
theorem leftTrivialize_alongCurve_leviCivita_mulInvariantVectorField
    {α : ℝ → G} {W : ℝ → TangentSpace I (1 : G)} {s : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s) (hW : DifferentiableAt ℝ W s) :
    leftTrivialize I (α s)
        (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
          (fun r ↦ mulInvariantVectorField (W r) (α r)) s) =
      deriv W s + (2 : ℝ)⁻¹ • ⁅lieCurveVelocity I α s, W s⁆ := by
  rw [alongCurve_leviCivita_mulInvariantVectorField hL had hα hW,
    leftTrivialize_mulInvariantVectorField]

/-- Along any differentiable curve $\alpha$, a restricted left-invariant vector field $a^L$ has
covariant derivative $\frac{1}{2}[T(s), a]^L_{\alpha(s)}$. -/
theorem alongCurve_leviCivita_mulInvariantVectorField_const
    {α : ℝ → G} {s : ℝ} (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s) (a : TangentSpace I (1 : G)) :
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField a (α r)) s =
      mulInvariantVectorField ((2 : ℝ)⁻¹ • ⁅lieCurveVelocity I α s, a⁆) (α s) := by
  simpa only [deriv_const, zero_add] using
    alongCurve_leviCivita_mulInvariantVectorField hL had hα (differentiableAt_const a)

end CrouchSilvaLeite

/-! ### 3. Oriented 3D Lie Algebra Cross Product, Lie-Group Torsion, and Bracket Identities -/

section FinrankTangentOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsManifold I 1 G]

/-- Dimension of the tangent space $T_1 G$ equals the dimension of the model space $E$. -/
theorem finrank_tangentSpace_one_eq :
    Module.finrank ℝ (TangentSpace I (1 : G)) = Module.finrank ℝ E :=
  ((trivializationAt E (TangentSpace I) (1 : G)).continuousLinearEquivAt ℝ (1 : G)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (1 : G))).toLinearEquiv.finrank_eq

end FinrankTangentOne

section LieCross

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

/-- Any $3$-element orthonormal basis of $T_1 G$ witnesses $\dim_{\mathbb{R}} T_1 G = 3$. -/
theorem finrank_tangentSpace_one_of_orthonormalBasis
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))) :
    Module.finrank ℝ (TangentSpace I (1 : G)) = 3 := by
  have : FiniteDimensional ℝ (TangentSpace I (1 : G)) := Module.Finite.of_basis X.toBasis
  simpa using Module.finrank_eq_card_basis X.toBasis

section FixedBasis

variable (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))

/-- The oriented cross product $u \times_X v \in T_1 G$ induced by an orthonormal basis
$X \colon \mathrm{Fin}\;3 \to T_1 G$ via $X.\mathrm{repr} \colon T_1 G \simeq_{\ell_2}
\mathbb{R}^3$. -/
def lieCross (u v : TangentSpace I (1 : G)) : TangentSpace I (1 : G) :=
  X.repr.symm (InnerProductGeometry.cross3 (X.repr u) (X.repr v))

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieCross`. -/
theorem lieCross_def (u v : TangentSpace I (1 : G)) :
    lieCross X u v = X.repr.symm (InnerProductGeometry.cross3 (X.repr u) (X.repr v)) := by rfl

@[simp, grind =] theorem repr_lieCross (u v : TangentSpace I (1 : G)) :
    X.repr (lieCross X u v) = InnerProductGeometry.cross3 (X.repr u) (X.repr v) :=
  X.repr.apply_symm_apply _

/-- Anticommutativity of `Papers.«arxiv-1212.6560».lieCross`. -/
theorem lieCross_anticomm (u v : TangentSpace I (1 : G)) : lieCross X u v = -lieCross X v u := by
  rw [lieCross_def, lieCross_def, InnerProductGeometry.cross3_anticomm, map_neg]

@[simp, grind =] theorem lieCross_self (u : TangentSpace I (1 : G)) : lieCross X u u = 0 := by
  rw [lieCross_def, InnerProductGeometry.cross3_self, map_zero]

@[simp, grind =] theorem lieCross_zero_left (u : TangentSpace I (1 : G)) : lieCross X 0 u = 0 := by
  rw [lieCross_def, map_zero, InnerProductGeometry.cross3_zero_left, map_zero]

@[simp, grind =] theorem lieCross_zero_right (u : TangentSpace I (1 : G)) :
    lieCross X u 0 = 0 := by
  rw [lieCross_def, map_zero, InnerProductGeometry.cross3_zero_right, map_zero]

theorem lieCross_add_left (u v w : TangentSpace I (1 : G)) :
    lieCross X (u + v) w = lieCross X u w + lieCross X v w := by
  rw [lieCross_def, map_add, InnerProductGeometry.cross3_add_left, map_add, ← lieCross_def,
    ← lieCross_def]

theorem lieCross_add_right (u v w : TangentSpace I (1 : G)) :
    lieCross X u (v + w) = lieCross X u v + lieCross X u w := by
  rw [lieCross_def, map_add, InnerProductGeometry.cross3_add_right, map_add, ← lieCross_def,
    ← lieCross_def]

theorem lieCross_sub_left (u v w : TangentSpace I (1 : G)) :
    lieCross X (u - v) w = lieCross X u w - lieCross X v w := by
  rw [lieCross_def, map_sub, InnerProductGeometry.cross3_sub_left, map_sub, ← lieCross_def,
    ← lieCross_def]

theorem lieCross_sub_right (u v w : TangentSpace I (1 : G)) :
    lieCross X u (v - w) = lieCross X u v - lieCross X u w := by
  rw [lieCross_def, map_sub, InnerProductGeometry.cross3_sub_right, map_sub, ← lieCross_def,
    ← lieCross_def]

@[simp] theorem lieCross_smul_left (c : ℝ) (u v : TangentSpace I (1 : G)) :
    lieCross X (c • u) v = c • lieCross X u v := by
  rw [lieCross_def, map_smul, InnerProductGeometry.cross3_smul_left, map_smul, ← lieCross_def]

@[simp] theorem lieCross_smul_right (c : ℝ) (u v : TangentSpace I (1 : G)) :
    lieCross X u (c • v) = c • lieCross X u v := by
  rw [lieCross_def, map_smul, InnerProductGeometry.cross3_smul_right, map_smul, ← lieCross_def]

@[simp] theorem lieCross_neg_left (u v : TangentSpace I (1 : G)) :
    lieCross X (-u) v = -lieCross X u v := by
  rw [lieCross_def, map_neg, InnerProductGeometry.cross3_neg_left, map_neg, ← lieCross_def]

@[simp] theorem lieCross_neg_right (u v : TangentSpace I (1 : G)) :
    lieCross X u (-v) = -lieCross X u v := by
  rw [lieCross_def, map_neg, InnerProductGeometry.cross3_neg_right, map_neg, ← lieCross_def]

@[simp, grind =] theorem inner_self_lieCross (u v : TangentSpace I (1 : G)) :
    inner ℝ u (lieCross X u v) = 0 := by
  rw [← X.repr.inner_map_map, repr_lieCross, InnerProductGeometry.inner_self_cross3]

@[simp, grind =] theorem inner_lieCross_self (u v : TangentSpace I (1 : G)) :
    inner ℝ v (lieCross X u v) = 0 := by
  rw [← X.repr.inner_map_map, repr_lieCross, InnerProductGeometry.inner_cross3_self]

@[simp, grind =] theorem inner_lieCross_left_self (u v : TangentSpace I (1 : G)) :
    inner ℝ (lieCross X u v) u = 0 := by rw [real_inner_comm, inner_self_lieCross]

@[simp, grind =] theorem inner_lieCross_right_self (u v : TangentSpace I (1 : G)) :
    inner ℝ (lieCross X u v) v = 0 := by rw [real_inner_comm, inner_lieCross_self]

/-- Lagrange's norm identity for `Papers.«arxiv-1212.6560».lieCross`. -/
theorem norm_lieCross_sq (u v : TangentSpace I (1 : G)) :
    ‖lieCross X u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  rw [← X.repr.norm_map (lieCross X u v), repr_lieCross, InnerProductGeometry.norm_cross3_sq,
    X.repr.norm_map, X.repr.norm_map, X.repr.inner_map_map]

/-- Leibniz rule (`HasDerivAt` form) for `Papers.«arxiv-1212.6560».lieCross`. -/
theorem hasDerivAt_lieCross
    {f g : ℝ → TangentSpace I (1 : G)} {f' g' : TangentSpace I (1 : G)} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r ↦ lieCross X (f r) (g r))
      (lieCross X f' (g s) + lieCross X (f s) g') s := by
  have hfR := X.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf
  have hgR := X.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hg
  have hc := InnerProductGeometry.hasDerivAt_cross3 hfR hgR
  have hsymm :=
    X.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hc
  exact hsymm.congr_deriv (map_add X.repr.symm _ _)

/-- Leibniz rule (`deriv` form) for `Papers.«arxiv-1212.6560».lieCross`. -/
theorem deriv_lieCross {f g : ℝ → TangentSpace I (1 : G)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    deriv (fun r ↦ lieCross X (f r) (g r)) s =
      lieCross X (deriv f s) (g s) + lieCross X (f s) (deriv g s) :=
  (hasDerivAt_lieCross X hf.hasDerivAt hg.hasDerivAt).deriv

/-- $C^m$ regularity of `Papers.«arxiv-1212.6560».lieCross` applied to two $C^m$ curves in $T_1 G$.
-/
theorem contDiffAt_lieCross {f g : ℝ → TangentSpace I (1 : G)} {s : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ m f s) (hg : ContDiffAt ℝ m g s) :
    ContDiffAt ℝ m (fun r ↦ lieCross X (f r) (g r)) s := by
  let e3 := EuclideanSpace.equiv (Fin 3) ℝ
  have hf3 : ContDiffAt ℝ m (fun r ↦ e3 (X.repr (f r))) s :=
    e3.contDiff.contDiffAt.comp s (X.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp s hf)
  have hg3 : ContDiffAt ℝ m (fun r ↦ e3 (X.repr (g r))) s :=
    e3.contDiff.contDiffAt.comp s (X.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp s hg)
  have hfi (i : Fin 3) : ContDiffAt ℝ m (fun r ↦ (X.repr (f r)).ofLp i) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp s hf3
  have hgi (i : Fin 3) : ContDiffAt ℝ m (fun r ↦ (X.repr (g r)).ofLp i) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp s hg3
  have hcross_coord : ContDiffAt ℝ m
      (fun r ↦ e3 (InnerProductGeometry.cross3 (X.repr (f r)) (X.repr (g r)))) s := by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · change ContDiffAt ℝ m (fun r ↦ (InnerProductGeometry.cross3 (X.repr (f r))
        (X.repr (g r))).ofLp 0) s
      simp only [InnerProductGeometry.cross3_apply_zero]
      exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
    · change ContDiffAt ℝ m (fun r ↦ (InnerProductGeometry.cross3 (X.repr (f r))
        (X.repr (g r))).ofLp 1) s
      simp only [InnerProductGeometry.cross3_apply_one]
      exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
    · change ContDiffAt ℝ m (fun r ↦ (InnerProductGeometry.cross3 (X.repr (f r))
        (X.repr (g r))).ofLp 2) s
      simp only [InnerProductGeometry.cross3_apply_two]
      exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))
  exact X.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp s
    (e3.symm.contDiff.contDiffAt.comp s hcross_coord)

/-- The scalar triple product $\langle u \times_X v, w \rangle$ equals the determinant of
$(u, v, w)$ in the orthonormal basis $X$. -/
theorem inner_lieCross_eq_det (u v w : TangentSpace I (1 : G)) :
    inner ℝ (lieCross X u v) w = X.toBasis.det ![u, v, w] := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨by simp⟩
  rw [← X.repr.inner_map_map, repr_lieCross,
    ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
    InnerProductGeometry.tripleProduct3_eq_volumeForm,
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation).volumeForm_robust
      (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
    Module.Basis.det_apply, Module.Basis.det_apply]
  congr 1; ext i j
  rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
  fin_cases j <;> simp

/-- Equivalence between `InnerProductGeometry.IsRightHandedFrame3` in $X$-coordinates and
orthonormality together with $B = T \times_X N$ in $T_1 G$. -/
theorem isRightHandedFrame3_repr_iff (T N B : TangentSpace I (1 : G)) :
    InnerProductGeometry.IsRightHandedFrame3 (X.repr T) (X.repr N) (X.repr B) ↔
      Orthonormal ℝ ![T, N, B] ∧ B = lieCross X T N := by
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  constructor
  · intro hf
    have hf' := (InnerProductGeometry.isRightHandedFrame3_iff _ _ _).mpr hf
    refine ⟨?_, X.repr.injective (by rw [repr_lieCross, hf'.cross3_t_n])⟩
    have hon := X.repr.symm.toLinearIsometry.orthonormal_comp_iff.mpr hf'.orthonormal
    have hvec : (X.repr.symm.toLinearIsometry ∘ ![X.repr T, X.repr N, X.repr B]) = ![T, N, B] := by
      funext i; fin_cases i <;> simp
    rwa [hvec] at hon
  · rintro ⟨hon, rfl⟩
    refine ⟨?_, ?_, ?_, repr_lieCross X T N⟩
    · rw [X.repr.norm_map]; exact hon.1 0
    · rw [X.repr.norm_map]; exact hon.1 1
    · rw [X.repr.inner_map_map]; exact hon.2 (show (0 : Fin 3) ≠ 1 by decide)

end FixedBasis

/-- **Orientation invariance of `lieCross`**: two orthonormal bases of $T_1 G$ inducing the same
orientation define identical cross products. -/
theorem lieCross_eq_of_orientation_eq
    {X X' : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    (horient : X'.toBasis.orientation = X.toBasis.orientation) (u v : TangentSpace I (1 : G)) :
    lieCross X' u v = lieCross X u v := by
  have hdet : X'.toBasis.det = X.toBasis.det := X'.same_orientation_iff_det_eq_det.mpr horient
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_lieCross_eq_det, inner_lieCross_eq_det, hdet]

/-- The **Lie-group torsion** $\tau_G(T, N, B) = \frac{1}{2} \langle [T, N], B \rangle$ associated
to an ordered triple $(T, N, B)$ in the tangent Lie algebra $T_1 G$. -/
def lieGroupTorsion (T N B : TangentSpace I (1 : G)) : ℝ := (2 : ℝ)⁻¹ * inner ℝ ⁅T, N⁆ B

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieGroupTorsion`. -/
theorem lieGroupTorsion_def (T N B : TangentSpace I (1 : G)) :
    lieGroupTorsion T N B = (2 : ℝ)⁻¹ * inner ℝ ⁅T, N⁆ B := by rfl

/-- On an abelian tangent Lie algebra, `lieGroupTorsion` vanishes identically. -/
@[simp]
theorem lieGroupTorsion_eq_zero_of_isLieAbelian
    [IsLieAbelian (TangentSpace I (1 : G))] (T N B : TangentSpace I (1 : G)) :
    lieGroupTorsion T N B = 0 := by
  rw [lieGroupTorsion_def, LieModule.IsTrivial.trivial T N, inner_zero_left, mul_zero]

end LieCross

section LieGroupTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

private abbrev lieCartanEval (v : Fin 3 → TangentSpace I (1 : G)) : ℝ := inner ℝ ⁅v 0, v 1⁆ (v 2)

private def lieCartanThreeForm
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G)))) :
    TangentSpace I (1 : G) [⋀^Fin 3]→ₗ[ℝ] ℝ where
  toFun := lieCartanEval
  map_update_add' v i x y := by
    have hu {j k : Fin 3} (hjk : j.val ≠ k.val) (z : TangentSpace I (1 : G)) :
        Function.update v k z j = v j := Function.update_of_ne (Fin.ne_of_val_ne hjk) z v
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · change lieCartanEval (Function.update v 0 (x + y)) =
        lieCartanEval (Function.update v 0 x) + lieCartanEval (Function.update v 0 y)
      dsimp only [lieCartanEval]; rw [Function.update_self, Function.update_self,
        Function.update_self, hu (by decide), hu (by decide), hu (by decide), hu (by decide),
        hu (by decide), hu (by decide), add_lie, inner_add_left]
    · change lieCartanEval (Function.update v 1 (x + y)) =
        lieCartanEval (Function.update v 1 x) + lieCartanEval (Function.update v 1 y)
      dsimp only [lieCartanEval]; rw [Function.update_self, Function.update_self,
        Function.update_self, hu (by decide), hu (by decide), hu (by decide), hu (by decide),
        hu (by decide), hu (by decide), ← lie_skew (v 0) (x + y), add_lie, neg_add,
        lie_skew (v 0) x, lie_skew (v 0) y, inner_add_left]
    · change lieCartanEval (Function.update v 2 (x + y)) =
        lieCartanEval (Function.update v 2 x) + lieCartanEval (Function.update v 2 y)
      dsimp only [lieCartanEval]; rw [Function.update_self, Function.update_self,
        Function.update_self, hu (by decide), hu (by decide), hu (by decide), hu (by decide),
        hu (by decide), hu (by decide), inner_add_right]
    · omega
  map_update_smul' v i c x := by
    have hu {j k : Fin 3} (hjk : j.val ≠ k.val) (z : TangentSpace I (1 : G)) :
        Function.update v k z j = v j := Function.update_of_ne (Fin.ne_of_val_ne hjk) z v
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · change lieCartanEval (Function.update v 0 (c • x)) = c • lieCartanEval (Function.update v 0 x)
      dsimp only [lieCartanEval]; rw [Function.update_self, Function.update_self, hu (by decide),
        hu (by decide), hu (by decide), hu (by decide), smul_lie, real_inner_smul_left, smul_eq_mul]
    · change lieCartanEval (Function.update v 1 (c • x)) = c • lieCartanEval (Function.update v 1 x)
      dsimp only [lieCartanEval]; rw [Function.update_self, Function.update_self, hu (by decide),
        hu (by decide), hu (by decide), hu (by decide), ← lie_skew (v 0) (c • x), smul_lie,
        ← smul_neg, lie_skew (v 0) x, real_inner_smul_left, smul_eq_mul]
    · change lieCartanEval (Function.update v 2 (c • x)) = c • lieCartanEval (Function.update v 2 x)
      dsimp only [lieCartanEval]; rw [Function.update_self, Function.update_self, hu (by decide),
        hu (by decide), hu (by decide), hu (by decide), real_inner_smul_right, smul_eq_mul]
    · omega
  map_eq_zero_of_eq' v i j hij hne := by
    dsimp only [lieCartanEval]
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
    · exact absurd rfl hne
    · change v 0 = v 1 at hij; rw [hij, lie_self, inner_zero_left]
    · change v 0 = v 2 at hij
      rw [← lie_skew (v 0) (v 1), inner_neg_left, ← inner_lie_eq_inner_lie had, hij, lie_self,
        inner_zero_right, neg_zero]
    · omega
    · change v 1 = v 0 at hij; rw [hij, lie_self, inner_zero_left]
    · exact absurd rfl hne
    · change v 1 = v 2 at hij; rw [← inner_lie_eq_inner_lie had, hij, lie_self, inner_zero_right]
    · omega
    · change v 2 = v 0 at hij
      rw [← lie_skew (v 0) (v 1), inner_neg_left, ← inner_lie_eq_inner_lie had, ← hij, lie_self,
        inner_zero_right, neg_zero]
    · change v 2 = v 1 at hij; rw [← inner_lie_eq_inner_lie had, ← hij, lie_self, inner_zero_right]
    · exact absurd rfl hne
    all_goals omega

section AdInvariantTorsion

variable (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
  (innerₗ (TangentSpace I (1 : G))))

include had

/-- For an $\mathrm{ad}$-invariant inner product on $T_1 G$, `lieGroupTorsion T N B` scales by the
scalar triple product of $(T, N, B)$ in any orthonormal basis $X$. -/
theorem lieGroupTorsion_eq_tripleProduct3_mul
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))) (T N B : TangentSpace I (1 : G)) :
    lieGroupTorsion T N B =
      InnerProductGeometry.tripleProduct3 (X.repr T) (X.repr N) (X.repr B) *
        lieGroupTorsion (X 0) (X 1) (X 2) := by
  have hval : (lieCartanThreeForm had) ![T, N, B] =
      (lieCartanThreeForm had) X.toBasis * X.toBasis.det ![T, N, B] := by
    simpa only [smul_apply, smul_eq_mul] using
      DFunLike.congr_fun ((lieCartanThreeForm had).eq_smul_basis_det X.toBasis) ![T, N, B]
  have hdet : X.toBasis.det ![T, N, B] =
      InnerProductGeometry.tripleProduct3 (X.repr T) (X.repr N) (X.repr B) := by
    rw [← inner_lieCross_eq_det, ← X.repr.inner_map_map, repr_lieCross,
      InnerProductGeometry.tripleProduct3_eq_inner_cross3_left]
  change inner ℝ ⁅T, N⁆ B = inner ℝ ⁅X 0, X 1⁆ (X 2) * X.toBasis.det ![T, N, B] at hval
  rw [lieGroupTorsion_def, lieGroupTorsion_def, hval, hdet]; ring

/-- **Constancy of `lieGroupTorsion` on right-handed orthonormal frames**: every right-handed
orthonormal frame $(T, N, B)$ with respect to $X$ has the same Lie-group torsion. -/
theorem lieGroupTorsion_eq_of_isRightHandedFrame3
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))) {T N B : TangentSpace I (1 : G)}
    (hf : InnerProductGeometry.IsRightHandedFrame3 (X.repr T) (X.repr N) (X.repr B)) :
    lieGroupTorsion T N B = lieGroupTorsion (X 0) (X 1) (X 2) := by
  rw [lieGroupTorsion_eq_tripleProduct3_mul had X T N B, hf.tripleProduct3_eq_one, one_mul]

/-- Orthonormal-frame formulation of `lieGroupTorsion_eq_of_isRightHandedFrame3`. -/
theorem lieGroupTorsion_eq_of_orthonormal_eq_lieCross
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))) {T N B : TangentSpace I (1 : G)}
    (hon : Orthonormal ℝ ![T, N, B]) (hB : B = lieCross X T N) :
    lieGroupTorsion T N B = lieGroupTorsion (X 0) (X 1) (X 2) :=
  lieGroupTorsion_eq_of_isRightHandedFrame3 had X
    ((isRightHandedFrame3_repr_iff X T N B).mpr ⟨hon, hB⟩)

/-- For an $\mathrm{ad}$-invariant inner product on a $3$-dimensional $T_1 G$ and any orthonormal
triple $(T, N, B)$, $[T, N] = \langle [T, N], B \rangle B$. -/
theorem lie_tangent_normal_eq_inner_smul (hdim : Module.finrank ℝ (TangentSpace I (1 : G)) = 3)
    {T N B : TangentSpace I (1 : G)} (hon : Orthonormal ℝ ![T, N, B]) :
    ⁅T, N⁆ = inner ℝ ⁅T, N⁆ B • B := by
  let _ : FiniteDimensional ℝ (TangentSpace I (1 : G)) := Module.finite_of_finrank_pos (by omega)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace I (1 : G)) := by
    rw [Fintype.card_fin, hdim]
  let e : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)) :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have he0 : e 0 = T := by simp [e]
  have he1 : e 1 = N := by simp [e]
  have he2 : e 2 = B := by simp [e]
  have hexp := (e.sum_repr' ⁅T, N⁆).symm
  rw [Fin.sum_univ_three, he0, he1, he2] at hexp
  have hT : inner ℝ T ⁅T, N⁆ = 0 := by
    rw [inner_lie_eq_inner_lie had, lie_self, inner_zero_left]
  have hN : inner ℝ N ⁅T, N⁆ = 0 := by
    rw [← lie_skew T N, inner_neg_right, inner_lie_eq_inner_lie had, lie_self, inner_zero_left,
      neg_zero]
  rw [hT, zero_smul, zero_add, hN, zero_smul, zero_add, real_inner_comm ⁅T, N⁆ B] at hexp
  exact hexp

/-- For an $\mathrm{ad}$-invariant inner product on a $3$-dimensional $T_1 G$ and any orthonormal
triple $(T, N, B)$, $[T, N] = 2 \tau_G(T, N, B) B$. -/
theorem lie_tangent_normal_eq_two_lieGroupTorsion
    (hdim : Module.finrank ℝ (TangentSpace I (1 : G)) = 3)
    {T N B : TangentSpace I (1 : G)} (hon : Orthonormal ℝ ![T, N, B]) :
    ⁅T, N⁆ = (2 * lieGroupTorsion T N B) • B := by
  rw [lie_tangent_normal_eq_inner_smul had hdim hon, lieGroupTorsion_def]; congr 1; ring

/-- For an $\mathrm{ad}$-invariant inner product on a $3$-dimensional $T_1 G$ and any orthonormal
triple $(T, N, B)$, $[T, B] = \langle [T, B], N \rangle N$. -/
theorem lie_tangent_binormal_eq_inner_smul (hdim : Module.finrank ℝ (TangentSpace I (1 : G)) = 3)
    {T N B : TangentSpace I (1 : G)} (hon : Orthonormal ℝ ![T, N, B]) :
    ⁅T, B⁆ = inner ℝ ⁅T, B⁆ N • N := by
  have hon' : Orthonormal ℝ ![T, B, N] := by
    rw [orthonormal_iff_ite] at hon ⊢; intro i j
    fin_cases i <;> fin_cases j <;> first
      | simpa using hon 0 0 | simpa using hon 0 2 | simpa using hon 0 1
      | simpa using hon 2 0 | simpa using hon 2 2 | simpa using hon 2 1
      | simpa using hon 1 0 | simpa using hon 1 2 | simpa using hon 1 1
  exact lie_tangent_normal_eq_inner_smul had hdim hon'

/-- For an $\mathrm{ad}$-invariant inner product on a $3$-dimensional $T_1 G$ and any orthonormal
triple $(T, N, B)$, $[T, B] = -2 \tau_G(T, N, B) N$. -/
theorem lie_tangent_binormal_eq_neg_two_lieGroupTorsion
    (hdim : Module.finrank ℝ (TangentSpace I (1 : G)) = 3)
    {T N B : TangentSpace I (1 : G)} (hon : Orthonormal ℝ ![T, N, B]) :
    ⁅T, B⁆ = (-(2 * lieGroupTorsion T N B)) • N := by
  rw [lie_tangent_binormal_eq_inner_smul had hdim hon, lieGroupTorsion_def]
  have hskew : inner ℝ ⁅T, N⁆ B = -inner ℝ N ⁅T, B⁆ := by
    simpa only [innerₗ_apply_apply] using had T N B
  rw [real_inner_comm ⁅T, B⁆ N] at hskew; congr 1; linarith

end AdInvariantTorsion

end LieGroupTorsion
end Papers.arxiv_1212_6560

end

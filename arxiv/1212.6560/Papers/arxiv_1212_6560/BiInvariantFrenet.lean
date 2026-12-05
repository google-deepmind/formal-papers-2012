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

public import Papers.arxiv_1212_6560.BiInvariantMetric

/-!
# Left-Trivialized and Covariant Frenet Equations on Three-Dimensional Lie Groups

Building on `Papers.«arxiv-1212.6560».BiInvariantMetric`, this module develops the Riemannian
Frenet apparatus $(T, N, B, \kappa, \tau, \tau_G)$ along curves in a three-dimensional smooth
real Lie group $G$ with a bi-invariant Riemannian metric, following Sections 2 and 3 of O. Zeki
Okuyucu, Ö. Gökmen Yıldız, and Murat Tosun, *Spinor Frenet equations in three dimensional Lie
groups* (`arXiv:1212.6560v1`):

1. **Left-trivialized Frenet apparatus**: `Papers.«arxiv-1212.6560».lieTangent`,
   `Papers.«arxiv-1212.6560».lieCurvature`, `Papers.«arxiv-1212.6560».lieNormal`,
   `Papers.«arxiv-1212.6560».lieBinormal`, `Papers.«arxiv-1212.6560».lieTorsion`, and
   `Papers.«arxiv-1212.6560».curveLieGroupTorsion`, together with orientation invariance and $C^1$
   regularity along $C^3$ curves with $\kappa > 0$.
2. **Covariant and left-trivialized Frenet equations**: bidirectional equivalence
   `Papers.«arxiv-1212.6560».covariant_frenet_iff_lie_frenet`, unconditional derivation of
   `Papers.«arxiv-1212.6560».lie_frenet_equations`, matrix form
   `Papers.«arxiv-1212.6560».lie_frenet_matrix_form`, ambient covariant form
   `Papers.«arxiv-1212.6560».covariant_lie_frenet_equations`, and Çiftçi's jet identity
   `Papers.«arxiv-1212.6560».curveLieGroupTorsion_eq_ciftci`.

## Main declarations

* `Papers.«arxiv-1212.6560».lieTangent`, `Papers.«arxiv-1212.6560».lieCurvature`,
  `Papers.«arxiv-1212.6560».lieNormal`, `Papers.«arxiv-1212.6560».lieBinormal`,
  `Papers.«arxiv-1212.6560».lieTorsion`, `Papers.«arxiv-1212.6560».curveLieGroupTorsion`.
* `Papers.«arxiv-1212.6560».lieCurvature_eq_norm_deriv_lieTangent`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_lie_frenet`,
  `Papers.«arxiv-1212.6560».lie_frenet_equations`,
  `Papers.«arxiv-1212.6560».lie_frenet_matrix_form`,
  `Papers.«arxiv-1212.6560».covariant_lie_frenet_equations`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_eq_ciftci`.

## Source correspondence

In `main.tex` (`arXiv:1212.6560v1`):
* `\label{2.2}`, `\label{2-4}`: `Papers.«arxiv-1212.6560».lieCurvature_eq_norm_deriv_lieTangent`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_eq_ciftci`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_eq_ciftci_of_contMDiff`.
* `\label{3-1}`: `Papers.«arxiv-1212.6560».covariant_frenet_iff_lie_frenet`,
  `Papers.«arxiv-1212.6560».lie_frenet_equations`,
  `Papers.«arxiv-1212.6560».lie_frenet_equations_of_contMDiff`,
  `Papers.«arxiv-1212.6560».lie_frenet_matrix_form`,
  `Papers.«arxiv-1212.6560».lie_frenet_matrix_form_of_contMDiff`,
  `Papers.«arxiv-1212.6560».covariant_lie_frenet_equations`,
  `Papers.«arxiv-1212.6560».covariant_lie_frenet_equations_of_contMDiff`.
-/

public section

open Bundle Filter Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1212_6560

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 4. Riemannian Frenet Apparatus and Left-Trivialized Frenet Equations on 3D Lie Groups -/

section FrenetDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I) in
/-- Left-trivialized tangent vector $T(s) \in T_1 G$ of $\alpha \colon \mathbb{R} \to G$. -/
def lieTangent (α : ℝ → G) (s : ℝ) : TangentSpace I (1 : G) := lieCurveVelocity I α s

variable (I) in
/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieTangent`. -/
theorem lieTangent_def (α : ℝ → G) (s : ℝ) : lieTangent I α s = lieCurveVelocity I α s := by rfl

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

variable (I) in
/-- Riemannian geodesic curvature $\kappa(s) = \|D_{\alpha'} \alpha'(s)\|$ of $\alpha$. -/
def lieCurvature (α : ℝ → G) (s : ℝ) : ℝ :=
  ‖CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
    (curveVelocity I α) s‖

variable (I) in
/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieCurvature`. -/
theorem lieCurvature_def (α : ℝ → G) (s : ℝ) :
    lieCurvature I α s =
      ‖CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (curveVelocity I α) s‖ := by rfl

/-- Nonnegativity of `Papers.«arxiv-1212.6560».lieCurvature`. -/
theorem lieCurvature_nonneg (α : ℝ → G) (s : ℝ) : 0 ≤ lieCurvature I α s := by
  rw [lieCurvature_def]; exact norm_nonneg _

variable (I) in
/-- Left-trivialized principal normal vector
$N(s) = \kappa(s)^{-1} d(L_{\alpha(s)^{-1}})_{\alpha(s)}(D_{\alpha'} \alpha'(s)) \in T_1 G$. -/
def lieNormal (α : ℝ → G) (s : ℝ) : TangentSpace I (1 : G) :=
  (lieCurvature I α s)⁻¹ • leftTrivialize I (α s)
    (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
      (curveVelocity I α) s)

variable (I) in
/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieNormal`. -/
theorem lieNormal_def (α : ℝ → G) (s : ℝ) :
    lieNormal I α s =
      (lieCurvature I α s)⁻¹ • leftTrivialize I (α s)
        (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
          (curveVelocity I α) s) := by rfl

section BasisDefs

variable (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))

/-- Left-trivialized binormal vector $B(s) = T(s) \times_X N(s) \in T_1 G$. -/
def lieBinormal (α : ℝ → G) (s : ℝ) : TangentSpace I (1 : G) :=
  lieCross X (lieTangent I α s) (lieNormal I α s)

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieBinormal`. -/
theorem lieBinormal_def (α : ℝ → G) (s : ℝ) :
    lieBinormal X α s = lieCross X (lieTangent I α s) (lieNormal I α s) := by rfl

/-- Riemannian torsion $\tau(s) = -\langle D_{\alpha'} B^L(s), N^L(\alpha(s)) \rangle$. -/
def lieTorsion (α : ℝ → G) (s : ℝ) : ℝ :=
  -inner ℝ (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
    (fun r ↦ mulInvariantVectorField (lieBinormal X α r) (α r)) s)
    (mulInvariantVectorField (lieNormal I α s) (α s))

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».lieTorsion`. -/
theorem lieTorsion_def (α : ℝ → G) (s : ℝ) :
    lieTorsion X α s =
      -inner ℝ (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (lieBinormal X α r) (α r)) s)
        (mulInvariantVectorField (lieNormal I α s) (α s)) := by rfl

/-- Lie-group torsion $\tau_G(s) = \frac{1}{2} \langle [T(s), N(s)], B(s) \rangle$ along
$\alpha$. -/
def curveLieGroupTorsion (α : ℝ → G) (s : ℝ) : ℝ :=
  lieGroupTorsion (lieTangent I α s) (lieNormal I α s) (lieBinormal X α s)

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».curveLieGroupTorsion`. -/
theorem curveLieGroupTorsion_def (α : ℝ → G) (s : ℝ) :
    curveLieGroupTorsion X α s =
      lieGroupTorsion (lieTangent I α s) (lieNormal I α s) (lieBinormal X α s) := by rfl

end BasisDefs

/-- Orientation invariance of `Papers.«arxiv-1212.6560».lieBinormal`. -/
theorem lieBinormal_eq_of_orientation_eq
    {X X' : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    (horient : X'.toBasis.orientation = X.toBasis.orientation) (α : ℝ → G) (s : ℝ) :
    lieBinormal X' α s = lieBinormal X α s := by
  rw [lieBinormal_def, lieBinormal_def, lieCross_eq_of_orientation_eq horient]

/-- Orientation invariance of `Papers.«arxiv-1212.6560».lieTorsion`. -/
theorem lieTorsion_eq_of_orientation_eq {X X' : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    (horient : X'.toBasis.orientation = X.toBasis.orientation) (α : ℝ → G) (s : ℝ) :
    lieTorsion X' α s = lieTorsion X α s := by
  rw [lieTorsion_def, lieTorsion_def, funext fun r ↦ lieBinormal_eq_of_orientation_eq horient α r]

/-- Orientation invariance of `Papers.«arxiv-1212.6560».curveLieGroupTorsion`. -/
theorem curveLieGroupTorsion_eq_of_orientation_eq
    {X X' : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    (horient : X'.toBasis.orientation = X.toBasis.orientation) (α : ℝ → G) (s : ℝ) :
    curveLieGroupTorsion X' α s = curveLieGroupTorsion X α s := by
  rw [curveLieGroupTorsion_def, curveLieGroupTorsion_def, lieBinormal_eq_of_orientation_eq horient]

end FrenetDefs

section TangentRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

/-- For a $C^3$ curve $\alpha$ on an open set $U \ni s$, `lieTangent I α` is $C^2$ at $s$. -/
theorem contDiffAt_two_lieTangent {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U) :
    ContDiffAt ℝ 2 (lieTangent I α) s :=
  contDiffAt_lieCurveVelocity_of_contMDiffOn (m := 2)
    (by simpa only [show ((2 : ℕ) : ℕ∞ω) + 1 = 3 by norm_num] using hα) hU hs

/-- For a $C^3$ curve $\alpha$ on an open set $U \ni s$, `lieTangent I α` is $C^1$ at $s$. -/
theorem contDiffAt_lieTangent {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U) :
    ContDiffAt ℝ 1 (lieTangent I α) s :=
  (contDiffAt_two_lieTangent hα hU hs).of_le (by norm_num)

/-- Global specialization of `contDiffAt_lieTangent` for a $C^3$ curve. -/
theorem contDiffAt_lieTangent_of_contMDiff {α : ℝ → G}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (s : ℝ) : ContDiffAt ℝ 1 (lieTangent I α) s :=
  contDiffAt_lieTangent hα.contMDiffOn isOpen_univ (mem_univ s)

/-- For a $C^3$ curve $\alpha$ on an open neighborhood $U$ of $s$, $\dot{T}$ is $C^1$ at $s$. -/
theorem contDiffAt_deriv_lieTangent {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U) :
    ContDiffAt ℝ 1 (deriv (lieTangent I α)) s := by
  have hT2 : ContDiffOn ℝ 2 (lieTangent I α) U :=
    contDiffOn_lieCurveVelocity_of_contMDiffOn (m := 2)
      (by simpa only [show ((2 : ℕ) : ℕ∞ω) + 1 = 3 by norm_num] using hα) hU
  exact (hT2.deriv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hs)

end TangentRegularity

section FrenetTheorems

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

/-- For a $C^2$ curve $\alpha$ on an open neighborhood $U$ of $s$,
$D_{\alpha'} \alpha'(s) = \dot{T}(s)^L_{\alpha(s)}$. -/
theorem alongCurve_leviCivita_curveVelocity_eq_deriv_lieTangent {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U) (hU : IsOpen U) (hs : s ∈ U) :
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (curveVelocity I α) s =
      mulInvariantVectorField (deriv (lieTangent I α) s) (α s) := by
  have hTdiff : DifferentiableAt ℝ (lieTangent I α) s :=
    (contDiffAt_lieCurveVelocity_of_contMDiffOn (m := 1)
      (by simpa only [show ((1 : ℕ) : ℕ∞ω) + 1 = 2 by norm_num] using hα) hU hs).differentiableAt
      one_ne_zero
  have hαd : MDifferentiableAt 𝓘(ℝ, ℝ) I α s :=
    (hα.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt (by norm_num)
  have hvel : (fun r ↦ mulInvariantVectorField (lieTangent I α r) (α r)) = curveVelocity I α :=
    funext fun r ↦ mulInvariantVectorField_lieCurveVelocity α r
  rw [← hvel, alongCurve_leviCivita_mulInvariantVectorField hL had hαd hTdiff]
  have hbr : ⁅lieCurveVelocity I α s, lieTangent I α s⁆ = 0 := by rw [lieTangent_def, lie_self]
  rw [hbr, smul_zero, add_zero]

/-- For a $C^2$ curve $\alpha$ on an open neighborhood $U$ of $s$, $\kappa(s) = \|\dot{T}(s)\|$. -/
theorem lieCurvature_eq_norm_deriv_lieTangent {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U) (hU : IsOpen U) (hs : s ∈ U) :
    lieCurvature I α s = ‖deriv (lieTangent I α) s‖ := by
  rw [lieCurvature_def, alongCurve_leviCivita_curveVelocity_eq_deriv_lieTangent hL had hα hU hs,
    norm_mulInvariantVectorField hL]

/-- Global specialization of `lieCurvature_eq_norm_deriv_lieTangent` for a $C^2$ curve. -/
theorem lieCurvature_eq_norm_deriv_lieTangent_of_contMDiff {α : ℝ → G}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 2 α) (s : ℝ) : lieCurvature I α s = ‖deriv (lieTangent I α) s‖ :=
  lieCurvature_eq_norm_deriv_lieTangent hL had hα.contMDiffOn isOpen_univ (mem_univ s)

/-- For a $C^2$ curve $\alpha$ on an open neighborhood $U$ of $s$,
$N(s) = \kappa(s)^{-1} \dot{T}(s)$. -/
theorem lieNormal_eq_inv_smul_deriv_lieTangent {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U) (hU : IsOpen U) (hs : s ∈ U) :
    lieNormal I α s = (lieCurvature I α s)⁻¹ • deriv (lieTangent I α) s := by
  rw [lieNormal_def, alongCurve_leviCivita_curveVelocity_eq_deriv_lieTangent hL had hα hU hs,
    leftTrivialize_mulInvariantVectorField]

/-- Global specialization of `lieNormal_eq_inv_smul_deriv_lieTangent` for a $C^2$ curve. -/
theorem lieNormal_eq_inv_smul_deriv_lieTangent_of_contMDiff {α : ℝ → G}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 2 α) (s : ℝ) :
    lieNormal I α s = (lieCurvature I α s)⁻¹ • deriv (lieTangent I α) s :=
  lieNormal_eq_inv_smul_deriv_lieTangent hL had hα.contMDiffOn isOpen_univ (mem_univ s)

/-- **Bidirectional equivalence between the ambient covariant Frenet system and the
left-trivialized Lie-algebra Frenet system** with effective torsion $\tau - \tau_G$. -/
theorem covariant_frenet_iff_lie_frenet (hdim : Module.finrank ℝ (TangentSpace I (1 : G)) = 3)
    {α : ℝ → G} {T N B : ℝ → TangentSpace I (1 : G)} {s κ τ : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s)
    (hT : DifferentiableAt ℝ T s) (hN : DifferentiableAt ℝ N s) (hB : DifferentiableAt ℝ B s)
    (hTs : T s = lieCurveVelocity I α s) (hon : Orthonormal ℝ ![T s, N s, B s]) :
    (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (T r) (α r)) s =
          κ • mulInvariantVectorField (N s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (N r) (α r)) s =
          (-κ) • mulInvariantVectorField (T s) (α s) +
            τ • mulInvariantVectorField (B s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (B r) (α r)) s =
          (-τ) • mulInvariantVectorField (N s) (α s)) ↔
    (deriv T s = κ • N s ∧
      deriv N s = (-κ) • T s + (τ - lieGroupTorsion (T s) (N s) (B s)) • B s ∧
      deriv B s = (-(τ - lieGroupTorsion (T s) (N s) (B s))) • N s) := by
  have hinj : Function.Injective (fun v : TangentSpace I (1 : G) ↦
      mulInvariantVectorField v (α s)) := fun u v huv ↦ by
    simpa only [leftTrivialize_mulInvariantVectorField] using congrArg (leftTrivialize I (α s)) huv
  have hmul_smul (c : ℝ) (v : TangentSpace I (1 : G)) :
      c • mulInvariantVectorField v (α s) = mulInvariantVectorField (c • v) (α s) :=
    (map_smul (mfderiv I I (α s * ·) (1 : G)) c v).symm
  have hmul_add (u v : TangentSpace I (1 : G)) :
      mulInvariantVectorField u (α s) + mulInvariantVectorField v (α s) =
        mulInvariantVectorField (u + v) (α s) :=
    (map_add (mfderiv I I (α s * ·) (1 : G)) u v).symm
  rw [alongCurve_leviCivita_mulInvariantVectorField hL had hα hT,
    alongCurve_leviCivita_mulInvariantVectorField hL had hα hN,
    alongCurve_leviCivita_mulInvariantVectorField hL had hα hB,
    ← hTs, lie_self, smul_zero, add_zero,
    lie_tangent_normal_eq_two_lieGroupTorsion had hdim hon,
    lie_tangent_binormal_eq_neg_two_lieGroupTorsion had hdim hon,
    hmul_smul, hmul_smul, hmul_smul, hmul_add, hmul_smul,
    hinj.eq_iff, hinj.eq_iff, hinj.eq_iff, smul_smul, smul_smul]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor <;> intro h
    · rw [eq_sub_iff_add_eq.mpr h]; module
    · rw [h]; module
  · constructor <;> intro h
    · rw [eq_sub_iff_add_eq.mpr h]; module
    · rw [h]; module

/-- For a $C^3$ curve $\alpha$ on an open neighborhood $U$ of $s$ with $\kappa(s) > 0$,
`lieCurvature I α` is $C^1$ at $s$. -/
theorem contDiffAt_lieCurvature {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hκ : 0 < lieCurvature I α s) : ContDiffAt ℝ 1 (lieCurvature I α) s := by
  have hα2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U := hα.of_le (by norm_num)
  have hdT := contDiffAt_deriv_lieTangent hα hU hs
  have hdT_ne : deriv (lieTangent I α) s ≠ 0 := by
    rw [lieCurvature_eq_norm_deriv_lieTangent hL had hα2 hU hs] at hκ; exact norm_pos_iff.mp hκ
  refine (hdT.norm ℝ hdT_ne).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hs] with r hr
  exact lieCurvature_eq_norm_deriv_lieTangent hL had hα2 hU hr

/-- For a $C^3$ curve $\alpha$ on an open neighborhood $U$ of $s$ with $\kappa(s) > 0$,
`lieNormal I α` is $C^1$ at $s$. -/
theorem contDiffAt_lieNormal {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hκ : 0 < lieCurvature I α s) : ContDiffAt ℝ 1 (lieNormal I α) s := by
  have hα2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U := hα.of_le (by norm_num)
  refine (((contDiffAt_lieCurvature hL had hα hU hs hκ).inv hκ.ne').smul
    (contDiffAt_deriv_lieTangent hα hU hs)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hs] with r hr
  exact lieNormal_eq_inv_smul_deriv_lieTangent hL had hα2 hU hr

/-- Global specialization of `contDiffAt_lieNormal` for a $C^3$ curve. -/
theorem contDiffAt_lieNormal_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hκ : 0 < lieCurvature I α s) :
    ContDiffAt ℝ 1 (lieNormal I α) s :=
  contDiffAt_lieNormal hL had hα.contMDiffOn isOpen_univ (mem_univ s) hκ

section OrientedBasisFrenet

variable (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))

/-- For a $C^3$ curve $\alpha$ on an open neighborhood $U$ of $s$ with $\kappa(s) > 0$,
`lieBinormal X α` is $C^1$ at $s$. -/
theorem contDiffAt_lieBinormal {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hκ : 0 < lieCurvature I α s) : ContDiffAt ℝ 1 (lieBinormal X α) s :=
  contDiffAt_lieCross X (m := 1) (contDiffAt_lieTangent hα hU hs)
    (contDiffAt_lieNormal hL had hα hU hs hκ)

/-- Global specialization of `contDiffAt_lieBinormal` for a $C^3$ curve. -/
theorem contDiffAt_lieBinormal_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hκ : 0 < lieCurvature I α s) :
    ContDiffAt ℝ 1 (lieBinormal X α) s :=
  contDiffAt_lieBinormal hL had X hα.contMDiffOn isOpen_univ (mem_univ s) hκ

/-- For a $C^2$ unit-speed curve $\alpha$ on an open neighborhood $U$ of $s$ with $\kappa(s) > 0$,
$(T(s), N(s), B(s))$ forms a right-handed orthonormal frame in $X$-coordinates. -/
theorem isRightHandedFrame3_repr_lieFrenet {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s) :
    InnerProductGeometry.IsRightHandedFrame3
      (X.repr (lieTangent I α s)) (X.repr (lieNormal I α s)) (X.repr (lieBinormal X α s)) := by
  have hTdiff : DifferentiableAt ℝ (lieTangent I α) s :=
    (contDiffAt_lieCurveVelocity_of_contMDiffOn (m := 1)
      (by simpa only [show ((1 : ℕ) : ℕ∞ω) + 1 = 2 by norm_num] using hα) hU hs).differentiableAt
      one_ne_zero
  have hTnorm : ∀ r ∈ U, ‖lieTangent I α r‖ = 1 := fun r hr ↦
    (norm_lieCurveVelocity hL α r).trans (hunit r hr)
  have hconst : (fun r ↦ inner ℝ (lieTangent I α r) (lieTangent I α r)) =ᶠ[𝓝 s]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hs] with r hr; rw [real_inner_self_eq_norm_sq, hTnorm r hr, one_pow]
  have hd_inner := (hTdiff.hasDerivAt.inner ℝ hTdiff.hasDerivAt).unique
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hconst)
  have horth_dT : inner ℝ (lieTangent I α s) (deriv (lieTangent I α) s) = 0 := by
    linarith [real_inner_comm (deriv (lieTangent I α) s) (lieTangent I α s)]
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [X.repr.norm_map, hTnorm s hs]
  · rw [X.repr.norm_map, lieNormal_eq_inv_smul_deriv_lieTangent hL had hα hU hs, norm_smul,
      ← lieCurvature_eq_norm_deriv_lieTangent hL had hα hU hs, Real.norm_eq_abs,
      abs_inv, abs_of_pos hκ, inv_mul_cancel₀ hκ.ne']
  · rw [X.repr.inner_map_map, lieNormal_eq_inv_smul_deriv_lieTangent hL had hα hU hs,
      real_inner_smul_right, horth_dT, mul_zero]
  · rw [lieBinormal_def, repr_lieCross]

/-- Global specialization of `isRightHandedFrame3_repr_lieFrenet` for a $C^3$ unit-speed curve. -/
theorem isRightHandedFrame3_repr_lieFrenet_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) :
    InnerProductGeometry.IsRightHandedFrame3
      (X.repr (lieTangent I α s)) (X.repr (lieNormal I α s)) (X.repr (lieBinormal X α s)) :=
  isRightHandedFrame3_repr_lieFrenet hL had X (hα.of_le (by norm_num)).contMDiffOn isOpen_univ
    (mem_univ s) (fun r _ ↦ hunit r) hκ

/-- Orthonormality of $(T(s), N(s), B(s))$ in $T_1 G$ for a $C^2$ unit-speed curve on $U$ with
$\kappa(s) > 0$. -/
theorem orthonormal_lieFrenet {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s) :
    Orthonormal ℝ ![lieTangent I α s, lieNormal I α s, lieBinormal X α s] :=
  ((isRightHandedFrame3_repr_iff X _ _ _).mp
    (isRightHandedFrame3_repr_lieFrenet hL had X hα hU hs hunit hκ)).1

/-- Global specialization of `orthonormal_lieFrenet` for a $C^3$ unit-speed curve. -/
theorem orthonormal_lieFrenet_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) :
    Orthonormal ℝ ![lieTangent I α s, lieNormal I α s, lieBinormal X α s] :=
  orthonormal_lieFrenet hL had X (hα.of_le (by norm_num)).contMDiffOn isOpen_univ (mem_univ s)
    (fun r _ ↦ hunit r) hκ

/-- Constancy of `curveLieGroupTorsion` along any $C^2$ unit-speed curve at points with
$\kappa(s) > 0$: $\tau_G(s) = \tau_G(X_0, X_1, X_2)$. -/
theorem curveLieGroupTorsion_eq_basis {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s) :
    curveLieGroupTorsion X α s = lieGroupTorsion (X 0) (X 1) (X 2) := by
  rw [curveLieGroupTorsion_def]
  exact lieGroupTorsion_eq_of_isRightHandedFrame3 had X
    (isRightHandedFrame3_repr_lieFrenet hL had X hα hU hs hunit hκ)

/-- Global specialization of `curveLieGroupTorsion_eq_basis` for a $C^3$ unit-speed curve. -/
theorem curveLieGroupTorsion_eq_basis_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) :
    curveLieGroupTorsion X α s = lieGroupTorsion (X 0) (X 1) (X 2) :=
  curveLieGroupTorsion_eq_basis hL had X (hα.of_le (by norm_num)).contMDiffOn isOpen_univ
    (mem_univ s) (fun r _ ↦ hunit r) hκ

/-- **Left-trivialized Frenet equations** for a $C^3$ unit-speed curve $\alpha$ on an open
neighborhood $U$ of $s$ with $\kappa(s) > 0$. -/
theorem lie_frenet_equations {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s) :
    deriv (lieTangent I α) s = lieCurvature I α s • lieNormal I α s ∧
    deriv (lieNormal I α) s =
      (-lieCurvature I α s) • lieTangent I α s +
        (lieTorsion X α s - curveLieGroupTorsion X α s) • lieBinormal X α s ∧
    deriv (lieBinormal X α) s =
      (-(lieTorsion X α s - curveLieGroupTorsion X α s)) • lieNormal I α s := by
  have hα2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U := hα.of_le (by norm_num)
  have hf_s := isRightHandedFrame3_repr_lieFrenet hL had X hα2 hU hs hunit hκ
  have hon_s := orthonormal_lieFrenet hL had X hα2 hU hs hunit hκ
  have hdim := finrank_tangentSpace_one_of_orthonormalBasis X
  have hT_diff := (contDiffAt_lieTangent hα hU hs).differentiableAt one_ne_zero
  have hB_diff := (contDiffAt_lieBinormal hL had X hα hU hs hκ).differentiableAt one_ne_zero
  have hdT : deriv (lieTangent I α) s = lieCurvature I α s • lieNormal I α s := by
    rw [lieNormal_eq_inv_smul_deriv_lieTangent hL had hα2 hU hs, smul_smul,
      mul_inv_cancel₀ hκ.ne', one_smul]
  have hκ_ev : ∀ᶠ r in 𝓝 s, r ∈ U ∧ 0 < lieCurvature I α r :=
    Filter.Eventually.and (hU.mem_nhds hs)
      ((contDiffAt_lieCurvature hL had hα hU hs hκ).continuousAt.eventually (lt_mem_nhds hκ))
  have hf_ev : ∀ᶠ r in 𝓝 s, InnerProductGeometry.IsRightHandedFrame3
      (X.repr (lieTangent I α r)) (X.repr (lieNormal I α r)) (X.repr (lieBinormal X α r)) :=
    hκ_ev.mono fun r ⟨hrU, hrκ⟩ ↦
      isRightHandedFrame3_repr_lieFrenet hL had X hα2 hU hrU hunit hrκ
  have hdB_B : inner ℝ (deriv (lieBinormal X α) s) (lieBinormal X α s) = 0 := by
    have hBB : (fun r ↦ inner ℝ (lieBinormal X α r) (lieBinormal X α r)) =ᶠ[𝓝 s]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hf_ev] with r hfr; rw [← X.repr.inner_map_map, hfr.inner_b_b]
    have hd := (hB_diff.hasDerivAt.inner ℝ hB_diff.hasDerivAt).unique
      ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hBB)
    linarith [real_inner_comm (deriv (lieBinormal X α) s) (lieBinormal X α s)]
  have hdB_T : inner ℝ (deriv (lieBinormal X α) s) (lieTangent I α s) = 0 := by
    have hBT : (fun r ↦ inner ℝ (lieBinormal X α r) (lieTangent I α r)) =ᶠ[𝓝 s]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hf_ev] with r hfr; rw [← X.repr.inner_map_map, hfr.inner_b_t]
    have hd := (hB_diff.hasDerivAt.inner ℝ hT_diff.hasDerivAt).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hBT)
    have hBN : inner ℝ (lieBinormal X α s) (deriv (lieTangent I α) s) = 0 := by
      rw [hdT, real_inner_smul_right, ← X.repr.inner_map_map, hf_s.inner_b_n, mul_zero]
    linarith
  have hαd : MDifferentiableAt 𝓘(ℝ, ℝ) I α s :=
    (hα.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt (by norm_num)
  have hτ_rel : lieTorsion X α s - curveLieGroupTorsion X α s =
      -inner ℝ (X.repr (deriv (lieBinormal X α) s)) (X.repr (lieNormal I α s)) := by
    rw [lieTorsion_def, alongCurve_leviCivita_mulInvariantVectorField hL had hαd hB_diff,
      ← lieTangent_def, lie_tangent_binormal_eq_neg_two_lieGroupTorsion had hdim hon_s,
      smul_smul, show (2 : ℝ)⁻¹ * -(2 * lieGroupTorsion (lieTangent I α s) (lieNormal I α s)
        (lieBinormal X α s)) = -curveLieGroupTorsion X α s by rw [curveLieGroupTorsion_def]; ring,
      hL, inner_add_left, neg_smul, inner_neg_left, real_inner_smul_left,
      ← X.repr.inner_map_map (lieNormal I α s) (lieNormal I α s), hf_s.inner_n_n,
      X.repr.inner_map_map]
    ring
  have hdB_repr := InnerProductGeometry.IsRightHandedFrame3.db_eq_neg_tau_smul_n hf_s
    (by rw [X.repr.inner_map_map]; exact hdB_T) (by rw [X.repr.inner_map_map]; exact hdB_B) hτ_rel
  have hdB : deriv (lieBinormal X α) s =
      (-(lieTorsion X α s - curveLieGroupTorsion X α s)) • lieNormal I α s :=
    X.repr.injective (by rw [map_smul]; exact hdB_repr)
  have hN_cross : lieNormal I α =ᶠ[𝓝 s]
      fun r ↦ lieCross X (lieBinormal X α r) (lieTangent I α r) := by
    filter_upwards [hf_ev] with r hfr; apply X.repr.injective; rw [repr_lieCross, hfr.cross3_b_t]
  have hdN_cross : deriv (lieNormal I α) s =
      lieCross X (deriv (lieBinormal X α) s) (lieTangent I α s) +
        lieCross X (lieBinormal X α s) (deriv (lieTangent I α) s) :=
    (hN_cross.deriv_eq).trans (deriv_lieCross X hB_diff hT_diff)
  have hdN_repr := InnerProductGeometry.IsRightHandedFrame3.dn_eq_neg_kappa_smul_t_add_tau_smul_b
    (dt := X.repr (deriv (lieTangent I α) s)) (dn := X.repr (deriv (lieNormal I α) s))
    hf_s (by rw [hdT, map_smul]) hdB_repr (by rw [hdN_cross, map_add, repr_lieCross, repr_lieCross])
  have hdN : deriv (lieNormal I α) s =
      (-lieCurvature I α s) • lieTangent I α s +
        (lieTorsion X α s - curveLieGroupTorsion X α s) • lieBinormal X α s :=
    X.repr.injective (by rw [map_add, map_smul, map_smul]; exact hdN_repr)
  exact ⟨hdT, hdN, hdB⟩

/-- Global specialization of `lie_frenet_equations` for a $C^3$ unit-speed curve. -/
theorem lie_frenet_equations_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) :
    deriv (lieTangent I α) s = lieCurvature I α s • lieNormal I α s ∧
    deriv (lieNormal I α) s =
      (-lieCurvature I α s) • lieTangent I α s +
        (lieTorsion X α s - curveLieGroupTorsion X α s) • lieBinormal X α s ∧
    deriv (lieBinormal X α) s =
      (-(lieTorsion X α s - curveLieGroupTorsion X α s)) • lieNormal I α s :=
  lie_frenet_equations hL had X hα.contMDiffOn isOpen_univ (mem_univ s) (fun r _ ↦ hunit r) hκ

/-- **Matrix form of the left-trivialized Frenet equations** via
`InnerProductGeometry.frenetMatrix3` with parameters $\kappa(s)$ and $\tau(s) - \tau_G(s)$. -/
theorem lie_frenet_matrix_form {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s) (i : Fin 3) :
    ![deriv (lieTangent I α) s, deriv (lieNormal I α) s, deriv (lieBinormal X α) s] i =
      ∑ j : Fin 3,
        InnerProductGeometry.frenetMatrix3 (lieCurvature I α s)
          (lieTorsion X α s - curveLieGroupTorsion X α s) i j •
          ![lieTangent I α s, lieNormal I α s, lieBinormal X α s] j := by
  rcases lie_frenet_equations hL had X hα hU hs hunit hκ with ⟨hT, hN, hB⟩
  fin_cases i
  · simpa [InnerProductGeometry.frenetMatrix3_action_zero] using hT
  · simpa [InnerProductGeometry.frenetMatrix3_action_one] using hN
  · simpa [InnerProductGeometry.frenetMatrix3_action_two] using hB

/-- Global specialization of `lie_frenet_matrix_form` for a $C^3$ unit-speed curve. -/
theorem lie_frenet_matrix_form_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) (i : Fin 3) :
    ![deriv (lieTangent I α) s, deriv (lieNormal I α) s, deriv (lieBinormal X α) s] i =
      ∑ j : Fin 3,
        InnerProductGeometry.frenetMatrix3 (lieCurvature I α s)
          (lieTorsion X α s - curveLieGroupTorsion X α s) i j •
          ![lieTangent I α s, lieNormal I α s, lieBinormal X α s] j :=
  lie_frenet_matrix_form hL had X hα.contMDiffOn isOpen_univ (mem_univ s) (fun r _ ↦ hunit r) hκ i

/-- **Ambient Riemannian covariant Frenet equations** along a $C^3$ unit-speed curve $\alpha$ on an
open neighborhood $U$ of $s$ with $\kappa(s) > 0$. -/
theorem covariant_lie_frenet_equations {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s) :
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (lieTangent I α r) (α r)) s =
      lieCurvature I α s • mulInvariantVectorField (lieNormal I α s) (α s) ∧
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (lieNormal I α r) (α r)) s =
      (-lieCurvature I α s) • mulInvariantVectorField (lieTangent I α s) (α s) +
        lieTorsion X α s • mulInvariantVectorField (lieBinormal X α s) (α s) ∧
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (lieBinormal X α r) (α r)) s =
      (-lieTorsion X α s) • mulInvariantVectorField (lieNormal I α s) (α s) := by
  have hα2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U := hα.of_le (by norm_num)
  refine (covariant_frenet_iff_lie_frenet hL had (finrank_tangentSpace_one_of_orthonormalBasis X)
    ((hα.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt (by norm_num))
    ((contDiffAt_lieTangent hα hU hs).differentiableAt one_ne_zero)
    ((contDiffAt_lieNormal hL had hα hU hs hκ).differentiableAt one_ne_zero)
    ((contDiffAt_lieBinormal hL had X hα hU hs hκ).differentiableAt one_ne_zero)
    (lieTangent_def I α s) (orthonormal_lieFrenet hL had X hα2 hU hs hunit hκ)).mpr ?_
  simpa only [← curveLieGroupTorsion_def] using
    lie_frenet_equations hL had X hα hU hs hunit hκ

/-- Global specialization of `covariant_lie_frenet_equations` for a $C^3$ unit-speed curve. -/
theorem covariant_lie_frenet_equations_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) :
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (lieTangent I α r) (α r)) s =
      lieCurvature I α s • mulInvariantVectorField (lieNormal I α s) (α s) ∧
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (lieNormal I α r) (α r)) s =
      (-lieCurvature I α s) • mulInvariantVectorField (lieTangent I α s) (α s) +
        lieTorsion X α s • mulInvariantVectorField (lieBinormal X α s) (α s) ∧
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (lieBinormal X α r) (α r)) s =
      (-lieTorsion X α s) • mulInvariantVectorField (lieNormal I α s) (α s) :=
  covariant_lie_frenet_equations hL had X hα.contMDiffOn isOpen_univ (mem_univ s)
    (fun r _ ↦ hunit r) hκ

/-- **Çiftçi's identity** expressing $\tau_G(s)$ in terms of $T(s)$, $\dot{T}(s)$, and
$\ddot{T}(s)$ along a $C^3$ unit-speed curve with $\kappa(s) > 0$ and $\tau(s) \neq 0$. -/
theorem curveLieGroupTorsion_eq_ciftci {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) (hτ : lieTorsion X α s ≠ 0) :
    curveLieGroupTorsion X α s =
      (1 / (2 * lieCurvature I α s ^ 2 * lieTorsion X α s)) *
        inner ℝ (deriv (deriv (lieTangent I α)) s)
          ⁅lieTangent I α s, deriv (lieTangent I α) s⁆ +
      (1 / (4 * lieCurvature I α s ^ 2 * lieTorsion X α s)) *
        ‖⁅lieTangent I α s, deriv (lieTangent I α) s⁆‖ ^ 2 := by
  have hα2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U := hα.of_le (by norm_num)
  have hf := isRightHandedFrame3_repr_lieFrenet hL had X hα2 hU hs hunit hκ
  have hon := orthonormal_lieFrenet hL had X hα2 hU hs hunit hκ
  have hdim := finrank_tangentSpace_one_of_orthonormalBasis X
  rcases lie_frenet_equations hL had X hα hU hs hunit hκ with ⟨hdT, hdN, -⟩
  have hκ_ev : ∀ᶠ r in 𝓝 s, r ∈ U ∧ 0 < lieCurvature I α r :=
    Filter.Eventually.and (hU.mem_nhds hs)
      ((contDiffAt_lieCurvature hL had hα hU hs hκ).continuousAt.eventually (lt_mem_nhds hκ))
  have hdT_ev : deriv (lieTangent I α) =ᶠ[𝓝 s]
      fun r ↦ lieCurvature I α r • lieNormal I α r := by
    filter_upwards [hκ_ev] with r ⟨hrU, hrκ⟩
    rw [lieNormal_eq_inv_smul_deriv_lieTangent hL had hα2 hU hrU, smul_smul,
      mul_inv_cancel₀ hrκ.ne', one_smul]
  have hκ_diff := (contDiffAt_lieCurvature hL had hα hU hs hκ).differentiableAt one_ne_zero
  have hN_diff := (contDiffAt_lieNormal hL had hα hU hs hκ).differentiableAt one_ne_zero
  have hddT : deriv (deriv (lieTangent I α)) s =
      deriv (lieCurvature I α) s • lieNormal I α s +
        lieCurvature I α s •
          ((-lieCurvature I α s) • lieTangent I α s +
            (lieTorsion X α s - curveLieGroupTorsion X α s) • lieBinormal X α s) := by
    rw [hdT_ev.deriv_eq]
    have hsmul := (hκ_diff.hasDerivAt.smul hN_diff.hasDerivAt).deriv
    change deriv (fun r ↦ lieCurvature I α r • lieNormal I α r) s = _ at hsmul
    rw [hsmul, hdN, add_comm]
  have hbr : ⁅lieTangent I α s, deriv (lieTangent I α) s⁆ =
      (2 * lieCurvature I α s * curveLieGroupTorsion X α s) • lieBinormal X α s := by
    rw [hdT, ← lie_skew (lieTangent I α s), smul_lie, ← smul_neg,
      lie_skew (lieTangent I α s) (lieNormal I α s),
      lie_tangent_normal_eq_two_lieGroupTorsion had hdim hon, ← curveLieGroupTorsion_def, smul_smul]
    congr 1; ring
  have hTB : inner ℝ (lieTangent I α s) (lieBinormal X α s) = 0 := by
    rw [← X.repr.inner_map_map, hf.inner_t_b]
  have hNB : inner ℝ (lieNormal I α s) (lieBinormal X α s) = 0 := by
    rw [← X.repr.inner_map_map, hf.inner_n_b]
  have hBB : inner ℝ (lieBinormal X α s) (lieBinormal X α s) = 1 := by
    rw [← X.repr.inner_map_map, hf.inner_b_b]
  have hnormB : ‖lieBinormal X α s‖ = 1 := by rw [← X.repr.norm_map, hf.norm_b]
  have hinner : inner ℝ (deriv (deriv (lieTangent I α)) s)
        ⁅lieTangent I α s, deriv (lieTangent I α) s⁆ =
      2 * lieCurvature I α s ^ 2 *
        (lieTorsion X α s - curveLieGroupTorsion X α s) * curveLieGroupTorsion X α s := by
    rw [hddT, hbr, inner_add_left, real_inner_smul_left, real_inner_smul_right, hNB, mul_zero,
      mul_zero, zero_add, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, hTB, mul_zero, mul_zero, zero_add, real_inner_smul_left,
      real_inner_smul_right, hBB, mul_one]
    ring
  have hnorm_sq : ‖⁅lieTangent I α s, deriv (lieTangent I α) s⁆‖ ^ 2 =
      4 * lieCurvature I α s ^ 2 * curveLieGroupTorsion X α s ^ 2 := by
    rw [hbr, norm_smul, hnormB, mul_one, Real.norm_eq_abs, sq_abs]; ring
  rw [hinner, hnorm_sq]
  have hκ_ne : lieCurvature I α s ≠ 0 := hκ.ne'
  field_simp; ring

/-- Global specialization of `curveLieGroupTorsion_eq_ciftci` for a $C^3$ unit-speed curve. -/
theorem curveLieGroupTorsion_eq_ciftci_of_contMDiff {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) (hτ : lieTorsion X α s ≠ 0) :
    curveLieGroupTorsion X α s =
      (1 / (2 * lieCurvature I α s ^ 2 * lieTorsion X α s)) *
        inner ℝ (deriv (deriv (lieTangent I α)) s)
          ⁅lieTangent I α s, deriv (lieTangent I α) s⁆ +
      (1 / (4 * lieCurvature I α s ^ 2 * lieTorsion X α s)) *
        ‖⁅lieTangent I α s, deriv (lieTangent I α) s⁆‖ ^ 2 :=
  curveLieGroupTorsion_eq_ciftci hL had X hα.contMDiffOn isOpen_univ (mem_univ s)
    (fun r _ ↦ hunit r) hκ hτ

end OrientedBasisFrenet

end FrenetTheorems

end Papers.arxiv_1212_6560

end

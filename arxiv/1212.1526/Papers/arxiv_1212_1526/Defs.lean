module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Xu, "Integral-type operators from Hardy
space to Bloch space on the upper half-plane", arXiv:1212.1526, https://arxiv.org/abs/1212.1526.
Original paper copyright (c) 2012 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Complex.HalfPlaneSpace.Bloch
public import PaperLib.Analysis.Complex.HalfPlaneSpace.Hardy
public import PaperLib.Analysis.Complex.HalfPlaneSpace.Volterra

/-!
# Definitions and Operator Identities for `arXiv:1212.1526`

Formalizes the paper's metric boundedness and metric compactness predicates on translation-invariant
normed/metric spaces, establishes their equivalence with `ContinuousLinearMap` and Mathlib's
`IsCompactOperator` (and hence with `Complex.IsBoundedHardyToBloch` and
`Complex.IsCompactHardyToBloch` between `Complex.HalfPlaneHardyTwoSpace` and
`Complex.HalfPlaneBlochSpace`), and records the integration-by-parts identity
$J_g f + I_g f = M_g f - f(z_0) g(z_0)$ on the upper half-plane $\Pi_+$.

## Main declarations

* `Papers.arxiv_1212_1526.IsMetricallyBounded`: metric boundedness predicate
  $\exists K > 0,\ \forall f,\ d_Y(T f, 0) \le K d_X(f, 0)$.
* `Papers.arxiv_1212_1526.IsMetricallyCompact`: metric compactness predicate taking every open
  ball in $X$ to a relatively compact subset of $Y$.
* `Papers.arxiv_1212_1526.isMetricallyBounded_clm`,
  `Papers.arxiv_1212_1526.continuous_of_isMetricallyBounded`: equivalence of metric boundedness
  with bounded linear operators between normed spaces.
* `Papers.arxiv_1212_1526.isMetricallyCompact_iff_isCompactOperator`: equivalence of metric
  compactness with Mathlib's `IsCompactOperator` for linear maps between normed spaces.
* `Papers.arxiv_1212_1526.isBoundedHardyToBloch_iff_exists_metricallyBounded`,
  `Papers.arxiv_1212_1526.isCompactHardyToBloch_iff_exists_metricallyCompact`: equivalences on
  $H^2(\Pi_+) \to B_\infty(\Pi_+)$.
* `Papers.arxiv_1212_1526.operator_ibp_identity`: $J_g f + I_g f = M_g f - f(z_0) g(z_0)$ on
  $\Pi_+$.

## Source correspondence

* `main.tex` lines 36--83: spaces $H^2(\Pi_+)$
  (`Complex.HalfPlaneHardyTwoSpace`), $B_\infty(\Pi_+)$ (`Complex.HalfPlaneBlochSpace`),
  $H^\infty(\Pi_+)$ (`Complex.IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet`),
  operators $J_g$ (`Complex.uhpVolterraJ`), $I_g$ (`Complex.uhpVolterraI`), $M_g$
  (`Complex.uhpMult`), integration-by-parts identity (line 69), and metric boundedness and
  compactness definitions (lines 73--83).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Complex
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1212_1526

section MetricOperators

/-- Metric boundedness of a map $T : X \to Y$ between seminormed additive groups:
$\exists K > 0,\ \forall f \in X,\ d_Y(T f, 0) \le K \, d_X(f, 0)$. -/
def IsMetricallyBounded {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (T : X → Y) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ f : X, dist (T f) 0 ≤ K * dist f 0

/-- Definitional unfolding of `IsMetricallyBounded`. -/
theorem isMetricallyBounded_def {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (T : X → Y) :
    IsMetricallyBounded T = (∃ K : ℝ, 0 < K ∧ ∀ f : X, dist (T f) 0 ≤ K * dist f 0) :=
  rfl

@[simp, grind =]
theorem isMetricallyBounded_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {T : X → Y} :
    IsMetricallyBounded T ↔ ∃ K : ℝ, 0 < K ∧ ∀ f : X, dist (T f) 0 ≤ K * dist f 0 :=
  Iff.rfl

/-- Every continuous linear map between normed spaces is metrically bounded. -/
theorem isMetricallyBounded_clm {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] (L : X →L[ℂ] Y) :
    IsMetricallyBounded (L : X → Y) :=
  ⟨‖L‖ + 1, by positivity, fun f ↦ by
    simpa only [dist_zero_right] using
      (L.le_opNorm f).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))⟩

/-- Any metrically bounded $\mathbb{C}$-linear map between normed spaces is continuous. -/
theorem continuous_of_isMetricallyBounded {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] {L : X →ₗ[ℂ] Y}
    (hL : IsMetricallyBounded (L : X → Y)) : Continuous L := by
  obtain ⟨K, _, hK⟩ := hL
  exact (L.mkContinuous K fun f ↦ by simpa only [dist_zero_right] using hK f).continuous

/-- Equivalence between metric boundedness and continuity for $\mathbb{C}$-linear maps between
normed spaces. -/
theorem isMetricallyBounded_linearMap_iff_continuous {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] (L : X →ₗ[ℂ] Y) :
    IsMetricallyBounded (L : X → Y) ↔ Continuous L :=
  ⟨continuous_of_isMetricallyBounded, fun hc ↦ isMetricallyBounded_clm ⟨L, hc⟩⟩

/-- Metric compactness of a map $T : X \to Y$: every metric ball in $X$ has relatively compact
image in $Y$. -/
def IsMetricallyCompact {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → IsCompact (closure (T '' Metric.ball x r))

/-- Definitional unfolding of `IsMetricallyCompact`. -/
theorem isMetricallyCompact_def {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) : IsMetricallyCompact T =
      (∀ x : X, ∀ r : ℝ, 0 < r → IsCompact (closure (T '' Metric.ball x r))) :=
  rfl

@[simp, grind =]
theorem isMetricallyCompact_iff {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {T : X → Y} :
    IsMetricallyCompact T ↔ ∀ x : X, ∀ r : ℝ, 0 < r → IsCompact (closure (T '' Metric.ball x r)) :=
  Iff.rfl

/-- Equivalence between `IsMetricallyCompact` and Mathlib's `IsCompactOperator` for a
$\mathbb{C}$-linear map between normed spaces. -/
theorem isMetricallyCompact_iff_isCompactOperator {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L : X →ₗ[ℂ] Y) :
    IsMetricallyCompact (L : X → Y) ↔ IsCompactOperator L := by
  constructor
  · intro h
    exact (isCompactOperator_iff_isCompact_closure_image_ball L zero_lt_one).mpr
      (h 0 1 zero_lt_one)
  · intro hcomp x r _
    exact hcomp.isCompact_closure_image_of_bounded Metric.isBounded_ball

end MetricOperators

section HalfPlaneOperatorBridge

/-- Equivalence between `Complex.IsBoundedHardyToBloch` and representation by a metrically bounded
linear operator `HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace`. -/
theorem isBoundedHardyToBloch_iff_exists_metricallyBounded
    {T : HalfPlaneHardyTwoSpace → ℂ → ℂ}
    (hadd : ∀ f₁ f₂ : HalfPlaneHardyTwoSpace,
      Set.EqOn (T (f₁ + f₂)) (fun z ↦ T f₁ z + T f₂ z) UpperHalfPlane.upperHalfPlaneSet)
    (hsmul : ∀ (c : ℂ) (f : HalfPlaneHardyTwoSpace),
      Set.EqOn (T (c • f)) (fun z ↦ c * T f z) UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundedHardyToBloch T ↔
      ∃ L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace,
        (∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) ∧
          IsMetricallyBounded (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace) := by
  rw [isBoundedHardyToBloch_iff_exists_clm hadd hsmul]
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨(L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace), hL, isMetricallyBounded_clm L⟩
  · rintro ⟨L, hL, hbdd⟩
    exact ⟨⟨L, continuous_of_isMetricallyBounded hbdd⟩, hL⟩

/-- Equivalence between `Complex.IsCompactHardyToBloch` and representation by a metrically compact
linear operator `HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace`. -/
theorem isCompactHardyToBloch_iff_exists_metricallyCompact
    {T : HalfPlaneHardyTwoSpace → ℂ → ℂ} :
    IsCompactHardyToBloch T ↔
      ∃ L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace,
        (∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) ∧
          IsMetricallyCompact (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace) := by
  rw [isCompactHardyToBloch_iff]
  constructor
  · rintro ⟨L, hL, hcomp⟩
    refine ⟨(L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace), hL, ?_⟩
    exact (isMetricallyCompact_iff_isCompactOperator
      (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace)).mpr hcomp
  · rintro ⟨L, hL, hcomp⟩
    have hco : IsCompactOperator L :=
      (isMetricallyCompact_iff_isCompactOperator L).mp hcomp
    exact ⟨⟨L, hco.continuous⟩, hL, hco⟩

/-- **Algebraic integration-by-parts identity** (`main.tex` line 69): for any basepoint
$z_0 \in \Pi_+$ and any $f, g \in H(\Pi_+)$,
$$J_g f(z) + I_g f(z) = M_g f(z) - f(z_0) g(z_0)$$
for all $z \in \Pi_+$. -/
theorem operator_ibp_identity {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g f : ℂ → ℂ} (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    Set.EqOn (fun z ↦ uhpVolterraJ z₀ g f z + uhpVolterraI z₀ g f z)
      (fun z ↦ uhpMult g f z - f z₀ * g z₀) UpperHalfPlane.upperHalfPlaneSet :=
  uhpVolterraJ_add_uhpVolterraI hz₀ hg hf

end HalfPlaneOperatorBridge

end Papers.arxiv_1212_1526

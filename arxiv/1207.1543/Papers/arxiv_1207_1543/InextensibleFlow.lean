module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Önder Gökmen Yıldız, Murat Tosun, Sıddıka
   Özkaldı Karakuş, "A note on inextensible flows of curves in E^n", arXiv:1207.1543 (v1),
   https://arxiv.org/abs/1207.1543. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1207_1543.FrenetFrame

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inextensible Flows of Curves in Euclidean $n$-Space

This module formalizes Definitions 3.1–3.2, Lemma 3.3, and Theorem 3.4 from Section 3 of Yıldız,
Tosun, and Karakuş (`arXiv:1207.1543v1`):

1. **Speed, arclength derivative, and curve flows**: `partialU`, `partialT`, `curveSpeed`,
   `arcLengthDeriv` ($\partial / \partial s = v^{-1} \partial / \partial u$),
   `IsReparamFrenetFrameOn`, and `IsCurveFlowDecomposition`, together with higher-regularity
   propagation (`contDiffAt_partialU`, `contDiffAt_partialT`) and automatic flow-coefficient
   differentiability (`differentiableAt_coeff_of_flow`).
2. **Arclength variation and inextensibility**: `arcLengthVariation`
   ($S(u, t) = \int_0^u v \, du$), `PreservesArcLengthVariation` ($\partial S / \partial t = 0$),
   `IsInextensibleFlow` ($\partial v / \partial t = 0$), and their equivalence via the Leibniz
   integral rule derived directly from $C^2$ regularity (`partialT_arcLengthVariation_eq_integral`,
   `isInextensibleFlow_iff_preservesArcLengthVariation`).
3. **Speed evolution identity and inextensibility characterization**:
   - `partialT_curveSpeed_eq`: $\partial v / \partial t = \partial f_0 / \partial u - f_1 v k_0$
     (in $1$-based notation $\partial v / \partial t = \partial f_1 / \partial u - f_2 v k_1$).
   - `isInextensibleFlow_iff_partialU_eq`: inextensibility holds if and only if
     $\partial f_0 / \partial u = f_1 v k_0$.
   - `isInextensibleFlow_iff_arcLengthDeriv_eq` (Theorem 3.4): inextensibility holds if and only if
     $\partial f_0 / \partial s = f_1 k_0$ ($\partial f_1 / \partial s = f_2 k_1$).

## Main declarations

- `Papers.arxiv_1207_1543.partialU`, `Papers.arxiv_1207_1543.partialT`,
  `Papers.arxiv_1207_1543.curveSpeed`, `Papers.arxiv_1207_1543.arcLengthDeriv`: spatial and
  temporal derivatives, curve speed, and arclength derivative operator.
- `Papers.arxiv_1207_1543.contDiffAt_partialU`, `Papers.arxiv_1207_1543.contDiffAt_partialT`,
  `Papers.arxiv_1207_1543.partialT_partialU_eq_partialU_partialT`: regularity and symmetry of
  mixed partial derivatives for $C^k$ maps.
- `Papers.arxiv_1207_1543.arcLengthVariation`,
  `Papers.arxiv_1207_1543.PreservesArcLengthVariation`,
  `Papers.arxiv_1207_1543.IsInextensibleFlow`: arclength variation and inextensible flows.
- `Papers.arxiv_1207_1543.partialT_curveSpeed_eq`: speed time-evolution identity.
- `Papers.arxiv_1207_1543.isInextensibleFlow_iff_arcLengthDeriv_eq`,
  `Papers.arxiv_1207_1543.preservesArcLengthVariation_iff_arcLengthDeriv_eq`: Theorem 3.4
  characterizing inextensible flows via $\partial f_1 / \partial s = f_2 k_1$.

## Source correspondence

- `arXiv:1207.1543v1` (`main.tex`), Section 3 (`Inextinsible Flows of Curve in E^n`):
  - Equation (3.1): `arcLengthDeriv`, `arcLengthDeriv_def`.
  - Definition 3.1 & Equation (3.2): `IsCurveFlowDecomposition`, `arcLengthVariation`,
    `PreservesArcLengthVariation`, `partialT_arcLengthVariation_eq_integral`.
  - Definition 3.2: `IsInextensibleFlow`, `isInextensibleFlow_iff_preservesArcLengthVariation`.
  - Equation (3.3) (Lemma 3.3): `partialT_curveSpeed_eq`, `isInextensibleFlow_iff_partialU_eq`.
  - Theorem 3.4, Equation (3.4): `isInextensibleFlow_iff_arcLengthDeriv_eq`,
    `preservesArcLengthVariation_iff_arcLengthDeriv_eq`.

## Formalization notes

In `main.tex`, Lemma 3.3 states that a smooth flow is inextensible if and only if
$\partial v / \partial t = \partial f_1 / \partial u - f_2 v k_1$. In fact, this identity holds
unconditionally for every smooth regular flow (`partialT_curveSpeed_eq`), and inextensibility
($\partial v / \partial t = 0$) is equivalent to $\partial f_1 / \partial u = f_2 v k_1$
(`isInextensibleFlow_iff_partialU_eq`). See `README.md` (`## Formalization Notes`) and
`ErrataAndWitnesses.lean`.
-/

@[expose] public section

open scoped BigOperators Interval RealInnerProductSpace

namespace Papers.arxiv_1207_1543

section PartialDerivativesAndSpeed

/-- Spatial partial derivative $\frac{\partial g}{\partial u}(u, t)$ of a two-parameter map
$g : \mathbb{R} \to \mathbb{R} \to X$. -/
noncomputable def partialU {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → ℝ → X) (u t : ℝ) : X :=
  deriv (fun u' ↦ g u' t) u

/-- Definitional unfolding of `partialU`. -/
lemma partialU_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → ℝ → X) (u t : ℝ) :
    partialU g u t = deriv (fun u' ↦ g u' t) u :=
  rfl

/-- Temporal partial derivative $\frac{\partial g}{\partial t}(u, t)$ of a two-parameter map
$g : \mathbb{R} \to \mathbb{R} \to X$. -/
noncomputable def partialT {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → ℝ → X) (u t : ℝ) : X :=
  deriv (fun t' ↦ g u t') t

/-- Definitional unfolding of `partialT`. -/
lemma partialT_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → ℝ → X) (u t : ℝ) :
    partialT g u t = deriv (fun t' ↦ g u t') t :=
  rfl

/-- Speed $v(u, t) = \left\|\frac{\partial \alpha}{\partial u}(u, t)\right\|$ of a curve family
$\alpha : \mathbb{R} \to \mathbb{R} \to E^n$. -/
noncomputable def curveSpeed {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (u t : ℝ) : ℝ :=
  ‖partialU α u t‖

/-- Definitional unfolding of `curveSpeed`. -/
lemma curveSpeed_def {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (u t : ℝ) :
    curveSpeed α u t = ‖partialU α u t‖ :=
  rfl

/-- The speed `curveSpeed α u t` is nonnegative everywhere. -/
theorem curveSpeed_nonneg {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (u t : ℝ) :
    0 ≤ curveSpeed α u t :=
  norm_nonneg _

/-- Arclength derivative operator $\frac{\partial g}{\partial s} = \frac{1}{v} \frac{\partial g}
{\partial u}$ for a two-parameter scalar function $g$. -/
noncomputable def arcLengthDeriv {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (g : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ :=
  (curveSpeed α u t)⁻¹ * partialU g u t

/-- Definitional unfolding of `arcLengthDeriv`. -/
lemma arcLengthDeriv_def {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (g : ℝ → ℝ → ℝ) (u t : ℝ) :
    arcLengthDeriv α g u t = (curveSpeed α u t)⁻¹ * partialU g u t :=
  rfl

/-- When the speed $v(u, t) = 1$, the arclength derivative coincides with $\partial_u g$. -/
@[simp]
lemma arcLengthDeriv_of_curveSpeed_eq_one {n : ℕ} {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {u t : ℝ} (hv : curveSpeed α u t = 1) (g : ℝ → ℝ → ℝ) :
    arcLengthDeriv α g u t = partialU g u t := by
  rw [arcLengthDeriv_def, hv, inv_one, one_mul]

/-- For a unit-speed curve family on $I$, the second arclength derivative at an interior point
$s \in \mathrm{interior}(I)$ coincides with $\partial_u^2 g(s, t)$. -/
lemma arcLengthDeriv_arcLengthDeriv_of_speed_one {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {s t : ℝ} (hs : s ∈ interior I)
    (hv : ∀ s' ∈ I, curveSpeed α s' t = 1) (g : ℝ → ℝ → ℝ) :
    arcLengthDeriv α (arcLengthDeriv α g) s t = partialU (partialU g) s t := by
  have hev : (fun s' ↦ arcLengthDeriv α g s' t) =ᶠ[nhds s] fun s' ↦ partialU g s' t := by
    filter_upwards [isOpen_interior.mem_nhds hs] with s' hs'
    exact arcLengthDeriv_of_curveSpeed_eq_one (hv s' (interior_subset hs')) g
  rw [arcLengthDeriv_of_curveSpeed_eq_one (hv s (interior_subset hs)), partialU_def, hev.deriv_eq,
    ← partialU_def]

private lemma hasDerivAt_pair_left (u t : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ (u', t)) ((1 : ℝ), (0 : ℝ)) u :=
  HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u t)

private lemma hasDerivAt_pair_right (u t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ (u, t')) ((0 : ℝ), (1 : ℝ)) t :=
  HasDerivAt.prodMk (hasDerivAt_const t u) (hasDerivAt_id t)

private lemma partialU_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : DifferentiableAt ℝ (Function.uncurry g) (u, t)) :
    partialU g u t = fderiv ℝ (Function.uncurry g) (u, t) ((1 : ℝ), (0 : ℝ)) := by
  have hd : HasDerivAt (fun u' ↦ Function.uncurry g (u', t))
      (fderiv ℝ (Function.uncurry g) (u, t) ((1 : ℝ), (0 : ℝ))) u := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pair_left u t)
  exact hd.deriv

private lemma partialT_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : DifferentiableAt ℝ (Function.uncurry g) (u, t)) :
    partialT g u t = fderiv ℝ (Function.uncurry g) (u, t) ((0 : ℝ), (1 : ℝ)) := by
  have hd : HasDerivAt (fun t' ↦ Function.uncurry g (u, t'))
      (fderiv ℝ (Function.uncurry g) (u, t) ((0 : ℝ), (1 : ℝ))) t := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_right u t)
  exact hd.deriv

/-- If $g : \mathbb{R} \to \mathbb{R} \to E$ is $C^{m+1}$ at $(u, t)$, then $\partial_u g$ is
$C^m$ at $(u, t)$. -/
theorem contDiffAt_partialU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry g) (u, t)) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (partialU g)) (u, t) := by
  have hG_ev : ∀ᶠ p : ℝ × ℝ in nhds (u, t),
      ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry g) p :=
    hg.eventually (by simp)
  have heq : Function.uncurry (partialU g) =ᶠ[nhds (u, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [hG_ev] with p hp
    exact partialU_eq_fderiv (hp.differentiableAt (by simp))
  have hfderiv : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p ((1 : ℝ), (0 : ℝ))) (u, t) :=
    (hg.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const
  exact hfderiv.congr_of_eventuallyEq heq

/-- If $g : \mathbb{R} \to \mathbb{R} \to E$ is $C^{m+1}$ at $(u, t)$, then $\partial_t g$ is
$C^m$ at $(u, t)$. -/
theorem contDiffAt_partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry g) (u, t)) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (partialT g)) (u, t) := by
  have hG_ev : ∀ᶠ p : ℝ × ℝ in nhds (u, t),
      ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry g) p :=
    hg.eventually (by simp)
  have heq : Function.uncurry (partialT g) =ᶠ[nhds (u, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [hG_ev] with p hp
    exact partialT_eq_fderiv (hp.differentiableAt (by simp))
  have hfderiv : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p ((0 : ℝ), (1 : ℝ))) (u, t) :=
    (hg.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const
  exact hfderiv.congr_of_eventuallyEq heq

/-- For any $C^2$ map $g : \mathbb{R} \to \mathbb{R} \to E$, $t' \mapsto \partial_u g(u, t')$ is
differentiable at $t$ with derivative $\partial_t (\partial_u g)(u, t)$. -/
theorem hasDerivAt_partialU_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : ContDiffAt ℝ 2 (Function.uncurry g) (u, t)) :
    HasDerivAt (fun t' ↦ partialU g u t') (partialT (partialU g) u t) t := by
  have hcd : ContDiffAt ℝ 1 (Function.uncurry (partialU g)) (u, t) :=
    contDiffAt_partialU (m := 1) hg
  have hd : HasDerivAt (fun t' ↦ partialU g u t')
      (fderiv ℝ (Function.uncurry (partialU g)) (u, t) ((0 : ℝ), (1 : ℝ))) t := by
    simpa [Function.comp_def] using
      (hcd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_right u t)
  simpa only [partialT_def, hd.deriv] using hd

/-- For any $C^2$ map $g : \mathbb{R} \to \mathbb{R} \to E$, $u' \mapsto \partial_t g(u', t)$ is
differentiable at $u$ with derivative $\partial_u (\partial_t g)(u, t)$. -/
theorem hasDerivAt_partialT_u {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : ContDiffAt ℝ 2 (Function.uncurry g) (u, t)) :
    HasDerivAt (fun u' ↦ partialT g u' t) (partialU (partialT g) u t) u := by
  have hcd : ContDiffAt ℝ 1 (Function.uncurry (partialT g)) (u, t) :=
    contDiffAt_partialT (m := 1) hg
  have hd : HasDerivAt (fun u' ↦ partialT g u' t)
      (fderiv ℝ (Function.uncurry (partialT g)) (u, t) ((1 : ℝ), (0 : ℝ))) u := by
    simpa [Function.comp_def] using
      (hcd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pair_left u t)
  simpa only [partialU_def, hd.deriv] using hd

/-- Mixed partial derivatives commute for any $C^2$ two-parameter map
$g : \mathbb{R} \to \mathbb{R} \to E$:
$\partial_t (\partial_u g)(u, t) = \partial_u (\partial_t g)(u, t)$. -/
theorem partialT_partialU_eq_partialU_partialT {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ → E} {u t : ℝ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (u, t)) :
    partialT (partialU g) u t = partialU (partialT g) u t := by
  let G : ℝ × ℝ → E := Function.uncurry g
  have hG_ev : ∀ᶠ p : ℝ × ℝ in nhds (u, t), ContDiffAt ℝ 2 G p := hg.eventually (by simp)
  have hU_ev : (fun t' ↦ partialU g u t') =ᶠ[nhds t]
      fun t' ↦ fderiv ℝ G (u, t') ((1 : ℝ), (0 : ℝ)) := by
    have ht_ev : ∀ᶠ t' in nhds t, ContDiffAt ℝ 2 G (u, t') :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := t)).eventually hG_ev
    filter_upwards [ht_ev] with t' ht'
    exact partialU_eq_fderiv (ht'.differentiableAt two_ne_zero)
  have hT_ev : (fun u' ↦ partialT g u' t) =ᶠ[nhds u]
      fun u' ↦ fderiv ℝ G (u', t) ((0 : ℝ), (1 : ℝ)) := by
    have hu_ev : ∀ᶠ u' in nhds u, ContDiffAt ℝ 2 G (u', t) :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := u)).eventually hG_ev
    filter_upwards [hu_ev] with u' hu'
    exact partialT_eq_fderiv (hu'.differentiableAt two_ne_zero)
  have hdf : DifferentiableAt ℝ (fderiv ℝ G) (u, t) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_left : HasDerivAt (fun t' ↦ fderiv ℝ G (u, t') ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ G) (u, t) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) t := by
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_right u t)
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hcomp
  have hd_right : HasDerivAt (fun u' ↦ fderiv ℝ G (u', t) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ G) (u, t) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) u := by
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pair_left u t)
    exact (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt u hcomp
  rw [partialT_def, hU_ev.deriv_eq, hd_left.deriv, partialU_def, hT_ev.deriv_eq, hd_right.deriv]
  exact (hg.isSymmSndFDerivAt (by simp)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))

end PartialDerivativesAndSpeed

section FlowDefinitions

/-- A reparametrized moving Frenet frame $\{V_0, \dots, V_{n-1}\}$ with curvatures
$k_0, \dots, k_{n-2}$ along a one-parameter family of curves $\alpha(u, t)$ on $U \times T$:
1. $\{V_0(u, t), \dots, V_{n-1}(u, t)\}$ is an orthonormal frame in $E^n$;
2. $\partial_u \alpha(u, t) = v(u, t) V_0(u, t)$ when $n > 0$;
3. $\partial_u V_i(u, t) = v(u, t) \sum_{j=0}^{n-1} F_{i, j}(u, t) V_j(u, t)$;
4. $k_m(u, t) = 0$ for $m \ge n - 1$. -/
def IsReparamFrenetFrameOn {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℝ → ℝ → ℝ) (U T : Set ℝ) : Prop :=
  (∀ u ∈ U, ∀ t ∈ T, Orthonormal ℝ (fun i : Fin n ↦ V i u t)) ∧
  (∀ (h0 : 0 < n), ∀ u ∈ U, ∀ t ∈ T, partialU α u t = curveSpeed α u t • V ⟨0, h0⟩ u t) ∧
  (∀ (i : Fin n), ∀ u ∈ U, ∀ t ∈ T,
    HasDerivAt (fun u' ↦ V i u' t)
      (curveSpeed α u t • ∑ j : Fin n, frenetMatrix n (fun m ↦ k m u t) i j • V j u t) u) ∧
  (∀ (m : ℕ), ∀ u ∈ U, ∀ t ∈ T, n - 1 ≤ m → k m u t = 0)

/-- Definitional unfolding of `IsReparamFrenetFrameOn`. -/
lemma isReparamFrenetFrameOn_def {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℝ → ℝ → ℝ) (U T : Set ℝ) :
    IsReparamFrenetFrameOn α V k U T ↔
      (∀ u ∈ U, ∀ t ∈ T, Orthonormal ℝ (fun i : Fin n ↦ V i u t)) ∧
      (∀ (h0 : 0 < n), ∀ u ∈ U, ∀ t ∈ T, partialU α u t = curveSpeed α u t • V ⟨0, h0⟩ u t) ∧
      (∀ (i : Fin n), ∀ u ∈ U, ∀ t ∈ T,
        HasDerivAt (fun u' ↦ V i u' t)
          (curveSpeed α u t • ∑ j : Fin n, frenetMatrix n (fun m ↦ k m u t) i j • V j u t) u) ∧
      (∀ (m : ℕ), ∀ u ∈ U, ∀ t ∈ T, n - 1 ≤ m → k m u t = 0) :=
  Iff.rfl

/-- For unit-speed curves ($v(u, t) = 1$), `IsReparamFrenetFrameOn` is equivalent to
`IsMovingFrenetFrameOn` at every time $t \in T$. -/
theorem isReparamFrenetFrameOn_iff_isMovingFrenetFrameOn_of_speed_one {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hv : ∀ u ∈ U, ∀ t ∈ T, curveSpeed α u t = 1) :
    IsReparamFrenetFrameOn α V k U T ↔
      ∀ t ∈ T, IsMovingFrenetFrameOn (fun s ↦ α s t) (fun i s ↦ V i s t) (fun m s ↦ k m s t) U := by
  constructor
  · rintro ⟨horth, htan, hder, hbd⟩ t ht
    refine ⟨fun s hs ↦ horth s hs t ht, fun h0 s hs ↦ ?_, fun i s hs ↦ ?_,
      fun m s hs hm ↦ hbd m s hs t ht hm⟩
    · have h := htan h0 s hs t ht
      rw [hv s hs t ht, one_smul] at h
      exact h.symm
    · have h := hder i s hs t ht
      rw [hv s hs t ht, one_smul] at h
      exact h
  · intro hF
    refine ⟨fun u hu t ht ↦ (hF t ht).1 u hu, fun h0 u hu t ht ↦ ?_, fun i u hu t ht ↦ ?_,
      fun m u hu t ht hm ↦ (hF t ht).2.2.2 m u hu hm⟩
    · rw [hv u hu t ht, one_smul]
      exact ((hF t ht).2.1 h0 u hu).symm
    · rw [hv u hu t ht, one_smul]
      exact (hF t ht).2.2.1 i u hu

/-- Decomposition of a curve flow $\frac{\partial \alpha}{\partial t} = \sum_{i=0}^{n-1} f_i V_i$
in the moving Frenet frame $\{V_0, \dots, V_{n-1}\}$. -/
def IsCurveFlowDecomposition {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (f : Fin n → ℝ → ℝ → ℝ)
    (U T : Set ℝ) : Prop :=
  ∀ u ∈ U, ∀ t ∈ T, partialT α u t = ∑ i : Fin n, f i u t • V i u t

/-- Definitional unfolding of `IsCurveFlowDecomposition`. -/
lemma isCurveFlowDecomposition_def {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (f : Fin n → ℝ → ℝ → ℝ)
    (U T : Set ℝ) :
    IsCurveFlowDecomposition α V f U T ↔
      ∀ u ∈ U, ∀ t ∈ T, partialT α u t = ∑ i : Fin n, f i u t • V i u t :=
  Iff.rfl

/-- Arclength variation $S(u, t) = \int_0^u v(u', t) \, du'$. -/
noncomputable def arcLengthVariation {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (u t : ℝ) : ℝ :=
  ∫ u' in (0 : ℝ)..u, curveSpeed α u' t

/-- Definitional unfolding of `arcLengthVariation`. -/
lemma arcLengthVariation_def {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (u t : ℝ) :
    arcLengthVariation α u t = ∫ u' in (0 : ℝ)..u, curveSpeed α u' t :=
  rfl

/-- Preservation of arclength variation: $\frac{\partial}{\partial t} S(u, t) = 0$ for all
$u \in [0, l]$ and $t \in T$. -/
def PreservesArcLengthVariation {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (l : ℝ) (T : Set ℝ) : Prop :=
  ∀ u ∈ Set.Icc 0 l, ∀ t ∈ T, partialT (arcLengthVariation α) u t = 0

/-- Definitional unfolding of `PreservesArcLengthVariation`. -/
lemma preservesArcLengthVariation_def {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (l : ℝ) (T : Set ℝ) :
    PreservesArcLengthVariation α l T ↔
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ T, partialT (arcLengthVariation α) u t = 0 :=
  Iff.rfl

/-- A curve evolution $\alpha(u, t)$ and its flow $\frac{\partial \alpha}{\partial t}$ are
**inextensible** on $U \times T$ if $\frac{\partial}{\partial t} \left\|\frac{\partial \alpha}
{\partial u}(u, t)\right\| = 0$ for all $(u, t) \in U \times T$. -/
def IsInextensibleFlow {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (U T : Set ℝ) : Prop :=
  ∀ u ∈ U, ∀ t ∈ T, partialT (curveSpeed α) u t = 0

/-- Definitional unfolding of `IsInextensibleFlow`. -/
lemma isInextensibleFlow_def {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (U T : Set ℝ) :
    IsInextensibleFlow α U T ↔ ∀ u ∈ U, ∀ t ∈ T, partialT (curveSpeed α) u t = 0 :=
  Iff.rfl

private lemma hasDerivAt_curveSpeed_of_pos {n : ℕ} {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {u t : ℝ} (hα : ContDiffAt ℝ 2 (Function.uncurry α) (u, t))
    (hv : 0 < curveSpeed α u t) :
    HasDerivAt (fun t' ↦ curveSpeed α u t')
      (⟪partialU α u t, partialT (partialU α) u t⟫ / curveSpeed α u t) t := by
  have hd_u : HasDerivAt (fun t' ↦ partialU α u t') (partialT (partialU α) u t) t :=
    hasDerivAt_partialU_t hα
  have hsq : HasDerivAt (fun t' ↦ ⟪partialU α u t', partialU α u t'⟫)
      (2 * ⟪partialU α u t, partialT (partialU α) u t⟫) t := by
    convert hd_u.inner ℝ hd_u using 1
    rw [real_inner_comm (partialT (partialU α) u t) (partialU α u t)]
    ring
  have hpos_inner : 0 < ⟪partialU α u t, partialU α u t⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos hv
  have hsqrt := (Real.hasDerivAt_sqrt hpos_inner.ne').comp t hsq
  have hcongr : ((fun x ↦ Real.sqrt x) ∘ fun t' ↦ ⟪partialU α u t', partialU α u t'⟫) =
      fun t' ↦ curveSpeed α u t' := by
    ext t'
    simp [Function.comp_apply, curveSpeed_def, Real.sqrt_sq (norm_nonneg _)]
  rw [hcongr] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), ← curveSpeed_def]
  field_simp [hv.ne']

private noncomputable def speedDerivExpr {n : ℕ} (α : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (p : ℝ × ℝ) : ℝ :=
  ⟪fderiv ℝ (Function.uncurry α) p ((1 : ℝ), (0 : ℝ)),
    fderiv ℝ (fderiv ℝ (Function.uncurry α)) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))⟫ /
    ‖fderiv ℝ (Function.uncurry α) p ((1 : ℝ), (0 : ℝ))‖

private lemma partialT_curveSpeed_eq_speedDerivExpr {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ}
    (hp : ContDiffAt ℝ 2 (Function.uncurry α) p)
    (hpv : 0 < ‖fderiv ℝ (Function.uncurry α) p ((1 : ℝ), (0 : ℝ))‖) :
    HasDerivAt (fun t' ↦ curveSpeed α p.1 t') (speedDerivExpr α p) p.2 ∧
      partialT (curveSpeed α) p.1 p.2 = speedDerivExpr α p := by
  have hU : partialU α p.1 p.2 = fderiv ℝ (Function.uncurry α) p ((1 : ℝ), (0 : ℝ)) :=
    partialU_eq_fderiv (hp.differentiableAt two_ne_zero)
  have hv_pos : 0 < curveSpeed α p.1 p.2 := by
    rw [curveSpeed_def, hU]
    exact hpv
  have hd_raw := hasDerivAt_curveSpeed_of_pos hp hv_pos
  have hT_U : partialT (partialU α) p.1 p.2 =
      fderiv ℝ (fderiv ℝ (Function.uncurry α)) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    let G := Function.uncurry α
    have hG_ev : ∀ᶠ q : ℝ × ℝ in nhds p, ContDiffAt ℝ 2 G q := hp.eventually (by simp)
    have hU_ev : (fun t' ↦ partialU α p.1 t') =ᶠ[nhds p.2]
        fun t' ↦ fderiv ℝ G (p.1, t') ((1 : ℝ), (0 : ℝ)) := by
      have ht_ev : ∀ᶠ t' in nhds p.2, ContDiffAt ℝ 2 G (p.1, t') :=
        ((continuous_const.prodMk continuous_id).continuousAt (x := p.2)).eventually hG_ev
      filter_upwards [ht_ev] with t' ht'
      exact partialU_eq_fderiv (ht'.differentiableAt two_ne_zero)
    have hdf : DifferentiableAt ℝ (fderiv ℝ G) p :=
      (hp.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hd1 : HasDerivAt (fun t' ↦ fderiv ℝ G (p.1, t') ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (fderiv ℝ G) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) p.2 := by
      have hcomp := hdf.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_pair_right p.1 p.2)
      exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ((1 : ℝ), (0 : ℝ)))
        |>.hasFDerivAt.comp_hasDerivAt p.2 hcomp
    rw [partialT_def, hU_ev.deriv_eq, hd1.deriv]
  have hd_eq : HasDerivAt (fun t' ↦ curveSpeed α p.1 t') (speedDerivExpr α p) p.2 := by
    refine hd_raw.congr_deriv ?_
    rw [speedDerivExpr, curveSpeed_def, hU, hT_U]
  exact ⟨hd_eq, hd_eq.deriv⟩

private lemma continuousAt_speedDerivExpr {n : ℕ} {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {p : ℝ × ℝ} (hp : ContDiffAt ℝ 2 (Function.uncurry α) p)
    (hpv : 0 < ‖fderiv ℝ (Function.uncurry α) p ((1 : ℝ), (0 : ℝ))‖) :
    ContinuousAt (speedDerivExpr α) p := by
  have hU_cont : ContinuousAt (fun q ↦ fderiv ℝ (Function.uncurry α) q ((1 : ℝ), (0 : ℝ))) p :=
    (hp.continuousAt_fderiv two_ne_zero).clm_apply continuousAt_const
  have hT_cont : ContinuousAt
      (fun q ↦ fderiv ℝ (fderiv ℝ (Function.uncurry α)) q ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)))
      p :=
    (((hp.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  exact (hU_cont.inner hT_cont).div hU_cont.norm hpv.ne'

private lemma continuousOn_curveSpeed_u {n : ℕ} {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {S : Set ℝ} {t : ℝ} (hα : ∀ u' ∈ S, ContDiffAt ℝ 2 (Function.uncurry α) (u', t)) :
    ContinuousOn (fun u' ↦ curveSpeed α u' t) S := by
  intro u' hu'
  have hp := hα u' hu'
  have hprod : ContinuousAt (fun r : ℝ ↦ (r, t)) u' :=
    continuousAt_id.prodMk continuousAt_const
  have hU : ContinuousAt
      (fun r ↦ ‖fderiv ℝ (Function.uncurry α) (r, t) ((1 : ℝ), (0 : ℝ))‖) u' :=
    (((hp.continuousAt_fderiv two_ne_zero).comp (f := fun r ↦ (r, t)) hprod).clm_apply
      continuousAt_const).norm
  refine hU.continuousWithinAt.congr (fun r hr ↦ ?_) ?_
  · rw [curveSpeed_def, partialU_eq_fderiv ((hα r hr).differentiableAt two_ne_zero)]
  · rw [curveSpeed_def, partialU_eq_fderiv (hp.differentiableAt two_ne_zero)]

/-- Continuity of $u' \mapsto \partial_t v(u', t_0)$ on any set where $\alpha$ is $C^2$ and regular
($v > 0$). -/
theorem continuousOn_partialT_curveSpeed {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} {t₀ : ℝ}
    (hα : ∀ u' ∈ S, ContDiffAt ℝ 2 (Function.uncurry α) (u', t₀))
    (hv : ∀ u' ∈ S, 0 < curveSpeed α u' t₀) :
    ContinuousOn (fun u' ↦ partialT (curveSpeed α) u' t₀) S := by
  intro u' hu'
  have hp : ContDiffAt ℝ 2 (Function.uncurry α) (u', t₀) := hα u' hu'
  have hpv : 0 < ‖fderiv ℝ (Function.uncurry α) (u', t₀) ((1 : ℝ), (0 : ℝ))‖ := by
    rw [← partialU_eq_fderiv (hp.differentiableAt two_ne_zero), ← curveSpeed_def]
    exact hv u' hu'
  have hprod : ContinuousAt (fun r : ℝ ↦ (r, t₀)) u' :=
    continuousAt_id.prodMk continuousAt_const
  have hcont_expr : ContinuousAt (fun r ↦ speedDerivExpr α (r, t₀)) u' :=
    (continuousAt_speedDerivExpr hp hpv).comp (f := fun r ↦ (r, t₀)) hprod
  refine (hcont_expr.continuousWithinAt).congr (fun r hr ↦ ?_) ?_
  · have hrp : ContDiffAt ℝ 2 (Function.uncurry α) (r, t₀) := hα r hr
    have hrv : 0 < ‖fderiv ℝ (Function.uncurry α) (r, t₀) ((1 : ℝ), (0 : ℝ))‖ := by
      rw [← partialU_eq_fderiv (hrp.differentiableAt two_ne_zero), ← curveSpeed_def]
      exact hv r hr
    exact (partialT_curveSpeed_eq_speedDerivExpr hrp hrv).2
  · exact (partialT_curveSpeed_eq_speedDerivExpr hp hpv).2

/-- Differentiation under the integral sign for arclength variation on any $C^2$ regular curve
family: $\frac{\partial}{\partial t} S(u, t_0) = \int_0^u \frac{\partial v}{\partial t}(u', t_0)
\, du'$. -/
theorem partialT_arcLengthVariation_eq_integral {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {u t₀ : ℝ}
    (hα : ∀ u' ∈ Set.uIcc 0 u, ContDiffAt ℝ 2 (Function.uncurry α) (u', t₀))
    (hv : ∀ u' ∈ Set.uIcc 0 u, 0 < curveSpeed α u' t₀) :
    partialT (arcLengthVariation α) u t₀ =
      ∫ u' in (0 : ℝ)..u, partialT (curveSpeed α) u' t₀ := by
  let G := Function.uncurry α
  let W : Set (ℝ × ℝ) :=
    {p | ContDiffAt ℝ 2 G p ∧ 0 < ‖fderiv ℝ G p ((1 : ℝ), (0 : ℝ))‖}
  have hsub : Set.uIcc 0 u ×ˢ ({t₀} : Set ℝ) ⊆ interior W := by
    rintro ⟨u', t'⟩ ⟨hu', ht'⟩
    simp only [Set.mem_singleton_iff] at ht'
    rw [ht']
    have hcd : ContDiffAt ℝ 2 G (u', t₀) := hα u' hu'
    have hpv : 0 < ‖fderiv ℝ G (u', t₀) ((1 : ℝ), (0 : ℝ))‖ := by
      rw [← partialU_eq_fderiv (hcd.differentiableAt two_ne_zero), ← curveSpeed_def]
      exact hv u' hu'
    have hW_mem : W ∈ nhds (u', t₀) := by
      have h1 : ∀ᶠ p in nhds (u', t₀), ContDiffAt ℝ 2 G p := hcd.eventually (by simp)
      have hcont_norm : ContinuousAt (fun p ↦ ‖fderiv ℝ G p ((1 : ℝ), (0 : ℝ))‖) (u', t₀) :=
        ((hcd.continuousAt_fderiv two_ne_zero).clm_apply continuousAt_const).norm
      have h2 : ∀ᶠ p in nhds (u', t₀), 0 < ‖fderiv ℝ G p ((1 : ℝ), (0 : ℝ))‖ :=
        hcont_norm.eventually (isOpen_Ioi.mem_nhds hpv)
      exact h1.and h2
    exact mem_interior_iff_mem_nhds.mpr hW_mem
  obtain ⟨U₀, V₀, _, hV₀, hU₀_sub, hV₀_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton isOpen_interior hsub
  have ht₀_V₀ : t₀ ∈ V₀ := hV₀_sub (Set.mem_singleton t₀)
  obtain ⟨δ, hδ, hball_V₀⟩ := Metric.isOpen_iff.mp hV₀ t₀ ht₀_V₀
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb_V₀ : Metric.closedBall t₀ ε ⊆ V₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball_V₀
  let K : Set (ℝ × ℝ) := Set.uIcc 0 u ×ˢ Metric.closedBall t₀ ε
  have hK_W : ∀ p ∈ K, p ∈ W := fun p hp ↦
    interior_subset (hprod_sub ⟨hU₀_sub hp.1, hcb_V₀ hp.2⟩)
  have hcont_K : ContinuousOn (fun p ↦ ‖speedDerivExpr α p‖) K := by
    intro p hp
    have hWp := hK_W p hp
    exact ((continuousAt_speedDerivExpr hWp.1 hWp.2).norm).continuousWithinAt
  have hK_comp : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall t₀ ε)
  obtain ⟨M, hM⟩ := bddAbove_def.mp (hK_comp.bddAbove_image hcont_K)
  have hmeas : ∀ᶠ t in nhds t₀,
      MeasureTheory.AEStronglyMeasurable (fun u' ↦ curveSpeed α u' t)
        (MeasureTheory.volume.restrict (Set.uIoc 0 u)) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    have hcont_u : ContinuousOn (fun u' ↦ curveSpeed α u' t) (Set.uIcc 0 u) :=
      continuousOn_curveSpeed_u fun u' hu' ↦
        (hK_W (u', t) ⟨hu', Metric.ball_subset_closedBall ht⟩).1
    exact (hcont_u.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hint : IntervalIntegrable (fun u' ↦ curveSpeed α u' t₀) MeasureTheory.volume 0 u := by
    have hcont_u : ContinuousOn (fun u' ↦ curveSpeed α u' t₀) (Set.uIcc 0 u) :=
      continuousOn_curveSpeed_u hα
    exact hcont_u.intervalIntegrable
  have hmeas' : MeasureTheory.AEStronglyMeasurable (fun u' ↦ partialT (curveSpeed α) u' t₀)
      (MeasureTheory.volume.restrict (Set.uIoc 0 u)) := by
    have hcont_u : ContinuousOn (fun u' ↦ partialT (curveSpeed α) u' t₀) (Set.uIcc 0 u) :=
      continuousOn_partialT_curveSpeed hα hv
    exact (hcont_u.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᵐ u' ∂MeasureTheory.volume, u' ∈ Set.uIoc 0 u →
      ∀ t ∈ Metric.ball t₀ ε, ‖partialT (curveSpeed α) u' t‖ ≤ M := by
    refine MeasureTheory.ae_of_all _ fun u' hu' t ht ↦ ?_
    have hmemK : (u', t) ∈ K := ⟨Set.uIoc_subset_uIcc hu', Metric.ball_subset_closedBall ht⟩
    have hWp := hK_W (u', t) hmemK
    rw [(partialT_curveSpeed_eq_speedDerivExpr hWp.1 hWp.2).2]
    exact hM _ ⟨(u', t), hmemK, rfl⟩
  have hbound_int : IntervalIntegrable (fun _ : ℝ ↦ M) MeasureTheory.volume 0 u :=
    continuousOn_const.intervalIntegrable
  have hdiff : ∀ᵐ u' ∂MeasureTheory.volume, u' ∈ Set.uIoc 0 u →
      ∀ t ∈ Metric.ball t₀ ε,
        HasDerivAt (fun t' ↦ curveSpeed α u' t') (partialT (curveSpeed α) u' t) t := by
    refine MeasureTheory.ae_of_all _ fun u' hu' t ht ↦ ?_
    have hmemK : (u', t) ∈ K := ⟨Set.uIoc_subset_uIcc hu', Metric.ball_subset_closedBall ht⟩
    have hWp := hK_W (u', t) hmemK
    have hpair := partialT_curveSpeed_eq_speedDerivExpr hWp.1 hWp.2
    rw [hpair.2]
    exact hpair.1
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := u) (x₀ := t₀)
    (Metric.ball_mem_nhds t₀ hε) hmeas hint hmeas' hbound hbound_int hdiff
  exact hd.2.deriv

/-- Equivalence between inextensibility $\partial_t v = 0$ and vanishing of arclength variation
$\partial_t S(u, t) = 0$ on $[0, l] \times T$ ($0 < l$) for any $C^2$ regular curve family. -/
theorem isInextensibleFlow_iff_preservesArcLengthVariation {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {l : ℝ} {T : Set ℝ} (hl : 0 < l)
    (hα : ∀ u ∈ Set.Icc 0 l, ∀ t ∈ T, ContDiffAt ℝ 2 (Function.uncurry α) (u, t))
    (hv : ∀ u ∈ Set.Icc 0 l, ∀ t ∈ T, 0 < curveSpeed α u t) :
    IsInextensibleFlow α (Set.Icc 0 l) T ↔ PreservesArcLengthVariation α l T := by
  have hS : ∀ u ∈ Set.Icc 0 l, ∀ t ∈ T,
      partialT (arcLengthVariation α) u t = ∫ u' in (0 : ℝ)..u, partialT (curveSpeed α) u' t := by
    intro u hu t ht
    refine partialT_arcLengthVariation_eq_integral (fun u' hu' ↦ ?_) (fun u' hu' ↦ ?_)
    · rw [Set.uIcc_of_le hu.1] at hu'
      exact hα u' ⟨hu'.1, hu'.2.trans hu.2⟩ t ht
    · rw [Set.uIcc_of_le hu.1] at hu'
      exact hv u' ⟨hu'.1, hu'.2.trans hu.2⟩ t ht
  have hcont : ∀ t ∈ T, ContinuousOn (fun u' ↦ partialT (curveSpeed α) u' t) (Set.Icc 0 l) :=
    fun t ht ↦ continuousOn_partialT_curveSpeed (fun u' hu' ↦ hα u' hu' t ht)
      (fun u' hu' ↦ hv u' hu' t ht)
  constructor
  · intro hinext u hu t ht
    rw [hS u hu t ht]
    have heq : Set.EqOn (fun u' ↦ partialT (curveSpeed α) u' t) (fun _ ↦ 0) (Set.uIcc 0 u) := by
      intro u' hu'
      rw [Set.uIcc_of_le hu.1] at hu'
      exact hinext u' ⟨hu'.1, hu'.2.trans hu.2⟩ t ht
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  · intro hpres u hu t ht
    have hzero : ∀ u' ∈ Set.Icc 0 l, (∫ r in (0 : ℝ)..u', partialT (curveSpeed α) r t) = 0 := by
      intro u' hu'
      rw [← hS u' hu' t ht]
      exact hpres u' hu' t ht
    have hzero_Ioo : ∀ u' ∈ Set.Ioo 0 l, partialT (curveSpeed α) u' t = 0 := by
      intro u' hu'
      have hcont_Ioo : ContinuousOn (fun r ↦ partialT (curveSpeed α) r t) (Set.Ioo 0 l) :=
        (hcont t ht).mono Set.Ioo_subset_Icc_self
      have hint_u' : IntervalIntegrable (fun r ↦ partialT (curveSpeed α) r t)
          MeasureTheory.volume 0 u' :=
        ((hcont t ht).mono (Set.Icc_subset_Icc_right hu'.2.le)).intervalIntegrable_of_Icc hu'.1.le
      have hFTC : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, partialT (curveSpeed α) r t)
          (partialT (curveSpeed α) u' t) u' :=
        intervalIntegral.integral_hasDerivAt_right hint_u'
          (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo u' hu')
          (hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hu'))
      have hcongr : (fun x ↦ ∫ r in (0 : ℝ)..x, partialT (curveSpeed α) r t) =ᶠ[nhds u']
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu'] with x hx
        exact hzero x ⟨hx.1.le, hx.2.le⟩
      exact (hFTC.congr_of_eventuallyEq hcongr.symm).unique (hasDerivAt_const u' (0 : ℝ))
    have hcl : u ∈ closure (Set.Ioo 0 l) := by
      rw [closure_Ioo hl.ne]
      exact hu
    rw [mem_closure_iff_nhdsWithin_neBot] at hcl
    have htend := ((hcont t ht).continuousWithinAt hu).mono Set.Ioo_subset_Icc_self
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hzero_Ioo x hx).symm))

end FlowDefinitions

section SpeedEvolutionAndTheorem34

/-- Along a $C^2$ curve flow $\partial_t \alpha = \sum_{i=0}^{n-1} f_i V_i$ with a
reparametrized moving Frenet frame on $U \times T$, each scalar speed $f_i(\cdot, t)$ is
differentiable at every interior point $u \in \mathrm{interior}(U)$. -/
theorem differentiableAt_coeff_of_flow {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {U T : Set ℝ} {u t : ℝ}
    (hu : u ∈ interior U) (ht : t ∈ T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (u, t))
    (hF : IsReparamFrenetFrameOn α V k U T)
    (hflow : IsCurveFlowDecomposition α V f U T) :
    ∀ i : Fin n, DifferentiableAt ℝ (fun u' ↦ f i u' t) u := by
  intro i
  have hT_diff : DifferentiableAt ℝ (fun u' ↦ partialT α u' t) u :=
    (hasDerivAt_partialT_u hα).differentiableAt
  have hV_diff : DifferentiableAt ℝ (fun u' ↦ V i u' t) u :=
    (hF.2.2.1 i u (interior_subset hu) t ht).differentiableAt
  have hinner_diff : DifferentiableAt ℝ (fun u' ↦ ⟪partialT α u' t, V i u' t⟫) u :=
    hT_diff.inner ℝ hV_diff
  have heq : (fun u' ↦ f i u' t) =ᶠ[nhds u] fun u' ↦ ⟪partialT α u' t, V i u' t⟫ := by
    filter_upwards [isOpen_interior.mem_nhds hu] with u' hu'
    have huU' : u' ∈ U := interior_subset hu'
    have horth := hF.1 u' huU' t ht
    rw [hflow u' huU' t ht, sum_inner, Finset.sum_eq_single i]
    · have hself : ⟪V i u' t, V i u' t⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow]
      rw [real_inner_smul_left, hself, mul_one]
    · intro j _ hj
      rw [real_inner_smul_left, horth.2 hj, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hinner_diff.congr_of_eventuallyEq heq

/-- **Speed time-evolution identity**: for any $C^2$ regular curve flow
$\frac{\partial \alpha}{\partial t} = \sum_{i=0}^{n-1} f_i V_i$ ($n \ge 2$) with speed
$v(u, t) > 0$,
$$\frac{\partial v}{\partial t}(u, t) = \frac{\partial f_0}{\partial u}(u, t)
  - f_1(u, t) v(u, t) k_0(u, t)$$
(in $1$-based notation $\frac{\partial v}{\partial t} = \frac{\partial f_1}{\partial u}
- f_2 v k_1$). -/
theorem partialT_curveSpeed_eq {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {U T : Set ℝ} {u t : ℝ}
    (hu : u ∈ interior U) (ht : t ∈ T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (u, t))
    (hv : 0 < curveSpeed α u t)
    (hF : IsReparamFrenetFrameOn α V k U T)
    (hflow : IsCurveFlowDecomposition α V f U T) :
    partialT (curveSpeed α) u t =
      partialU (f ⟨0, by omega⟩) u t -
        f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t := by
  have huU : u ∈ U := interior_subset hu
  have hf : ∀ i : Fin n, DifferentiableAt ℝ (fun u' ↦ f i u' t) u :=
    differentiableAt_coeff_of_flow hu ht hα hF hflow
  have hdv : partialT (curveSpeed α) u t =
      ⟪partialU α u t, partialT (partialU α) u t⟫ / curveSpeed α u t :=
    (hasDerivAt_curveSpeed_of_pos hα hv).deriv
  have hcomm : partialT (partialU α) u t = partialU (partialT α) u t :=
    partialT_partialU_eq_partialU_partialT hα
  have hflow_ev : (fun u' ↦ partialT α u' t) =ᶠ[nhds u]
      fun u' ↦ ∑ i : Fin n, f i u' t • V i u' t := by
    filter_upwards [isOpen_interior.mem_nhds hu] with u' hu'
    exact hflow u' (interior_subset hu') t ht
  have hsum_deriv : HasDerivAt (fun u' ↦ ∑ i : Fin n, f i u' t • V i u' t)
      (∑ i : Fin n, (partialU (f i) u t • V i u t +
        f i u t • (curveSpeed α u t •
          ∑ j : Fin n, frenetMatrix n (fun m ↦ k m u t) i j • V j u t))) u := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hf i).hasDerivAt.smul (hF.2.2.1 i u huU t ht)).congr_deriv (add_comm _ _)
  have hU_flow : partialU (partialT α) u t =
      ∑ i : Fin n, (partialU (f i) u t • V i u t +
        f i u t • (curveSpeed α u t •
          ∑ j : Fin n, frenetMatrix n (fun m ↦ k m u t) i j • V j u t)) := by
    rw [partialU_def, hflow_ev.deriv_eq, hsum_deriv.deriv]
  have horth : Orthonormal ℝ (fun i : Fin n ↦ V i u t) := hF.1 u huU t ht
  have hV0_self : ⟪V ⟨0, by omega⟩ u t, V ⟨0, by omega⟩ u t⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, horth.1 ⟨0, by omega⟩, one_pow]
  have hV0_ne : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → ⟪V ⟨0, by omega⟩ u t, V i u t⟫ = 0 :=
    fun i hi ↦ horth.2 hi.symm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv01 := congrArg Fin.val h
    simp only [i0, i1] at hv01
    omega
  have hterm0 : ⟪V i0 u t, partialU (f i0) u t • V i0 u t +
      f i0 u t • (curveSpeed α u t •
        ∑ j : Fin n, frenetMatrix n (fun m ↦ k m u t) i0 j • V j u t)⟫ =
      partialU (f i0) u t := by
    rw [inner_add_right, real_inner_smul_right, hV0_self, mul_one, real_inner_smul_right,
      real_inner_smul_right, inner_sum]
    have hrow : ∑ j : Fin n,
        ⟪V i0 u t, frenetMatrix n (fun m ↦ k m u t) i0 j • V j u t⟫ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right]
      by_cases hj : j = i0
      · subst hj
        have h00 : frenetMatrix n (fun m ↦ k m u t) i0 i0 = 0 :=
          frenetMatrix_apply_of_ne n _ _ _ (by simp [i0]) (by simp [i0])
        rw [h00, zero_mul]
      · rw [hV0_ne j hj, mul_zero]
    rw [hrow, mul_zero, mul_zero, add_zero]
  have hterm1 : ⟪V i0 u t, partialU (f i1) u t • V i1 u t +
      f i1 u t • (curveSpeed α u t •
        ∑ j : Fin n, frenetMatrix n (fun m ↦ k m u t) i1 j • V j u t)⟫ =
      -(f i1 u t * curveSpeed α u t * k 0 u t) := by
    rw [inner_add_right, real_inner_smul_right, hV0_ne i1 h01.symm, mul_zero, zero_add,
      real_inner_smul_right, real_inner_smul_right, inner_sum]
    have hrow : ∑ j : Fin n,
        ⟪V i0 u t, frenetMatrix n (fun m ↦ k m u t) i1 j • V j u t⟫ = -k 0 u t := by
      rw [Finset.sum_eq_single i0]
      · rw [real_inner_smul_right, hV0_self, mul_one]
        exact frenetMatrix_apply_succ_left n (fun m ↦ k m u t) i1 i0 (by simp [i0, i1])
      · intro j _ hj
        rw [real_inner_smul_right, hV0_ne j hj, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hrow]
    ring
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
      ⟪V i0 u t, partialU (f i) u t • V i u t +
        f i u t • (curveSpeed α u t •
          ∑ j : Fin n, frenetMatrix n (fun m ↦ k m u t) i j • V j u t)⟫ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [inner_add_right, real_inner_smul_right, hV0_ne i hi.2.1, mul_zero, zero_add,
      real_inner_smul_right, real_inner_smul_right, inner_sum]
    have hrow : ∑ j : Fin n,
        ⟪V i0 u t, frenetMatrix n (fun m ↦ k m u t) i j • V j u t⟫ = 0 := by
      rw [Finset.sum_eq_single i0]
      · rw [real_inner_smul_right, hV0_self, mul_one]
        have hiv : i.val ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
        have hi0v : i.val ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
        exact frenetMatrix_apply_of_ne n (fun m ↦ k m u t) i i0
          (by simp [i0, hi0v]) (by simp [i0, hiv])
      · intro j _ hj
        rw [real_inner_smul_right, hV0_ne j hj, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hrow, mul_zero, mul_zero]
  have hinner_sum : ⟪V i0 u t, partialU (partialT α) u t⟫ =
      partialU (f i0) u t - f i1 u t * curveSpeed α u t * k 0 u t := by
    rw [hU_flow, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
      hterm0, hterm1, hrest, add_zero, sub_eq_add_neg]
  rw [hdv, hcomm, hF.2.1 (by omega) u huU t ht, real_inner_smul_left]
  change (curveSpeed α u t * ⟪V i0 u t, partialU (partialT α) u t⟫) / curveSpeed α u t =
    partialU (f i0) u t - f i1 u t * curveSpeed α u t * k 0 u t
  rw [hinner_sum]
  field_simp [hv.ne']

/-- A $C^2$ regular curve flow $\frac{\partial \alpha}{\partial t} = \sum_{i=0}^{n-1} f_i V_i$
($n \ge 2$) on an open set $U$ is inextensible on $U \times T$ if and only if
$\frac{\partial f_0}{\partial u} = f_1 v k_0$ ($\frac{\partial f_1}{\partial u} = f_2 v k_1$). -/
theorem isInextensibleFlow_iff_partialU_eq {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U)
    (hα : ∀ u ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (Function.uncurry α) (u, t))
    (hv : ∀ u ∈ U, ∀ t ∈ T, 0 < curveSpeed α u t)
    (hF : IsReparamFrenetFrameOn α V k U T)
    (hflow : IsCurveFlowDecomposition α V f U T) :
    IsInextensibleFlow α U T ↔
      ∀ u ∈ U, ∀ t ∈ T,
        partialU (f ⟨0, by omega⟩) u t = f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t := by
  refine forall₂_congr fun u hu ↦ forall₂_congr fun t ht ↦ ?_
  have hu_int : u ∈ interior U := mem_interior_iff_mem_nhds.mpr (hU.mem_nhds hu)
  rw [partialT_curveSpeed_eq hn hu_int ht (hα u hu t ht) (hv u hu t ht) hF hflow, sub_eq_zero]

/-- **Inextensible flow characterization via arclength derivative**:
a $C^2$ regular flow $\frac{\partial \alpha}{\partial t} = \sum_{i=0}^{n-1} f_i V_i$ ($n \ge 2$)
of $\alpha$ in $E^n$ on an open set $U$ is inextensible on $U \times T$ if and only if
$$\frac{\partial f_0}{\partial s} = f_1 k_0$$
(in $1$-based notation $\frac{\partial f_1}{\partial s} = f_2 k_1$). -/
theorem isInextensibleFlow_iff_arcLengthDeriv_eq {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U)
    (hα : ∀ u ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (Function.uncurry α) (u, t))
    (hv : ∀ u ∈ U, ∀ t ∈ T, 0 < curveSpeed α u t)
    (hF : IsReparamFrenetFrameOn α V k U T)
    (hflow : IsCurveFlowDecomposition α V f U T) :
    IsInextensibleFlow α U T ↔
      ∀ u ∈ U, ∀ t ∈ T,
        arcLengthDeriv α (f ⟨0, by omega⟩) u t = f ⟨1, by omega⟩ u t * k 0 u t := by
  rw [isInextensibleFlow_iff_partialU_eq hn hU hα hv hF hflow]
  refine forall₂_congr fun u hu ↦ forall₂_congr fun t ht ↦ ?_
  have hv0 : curveSpeed α u t ≠ 0 := (hv u hu t ht).ne'
  rw [arcLengthDeriv_def]
  constructor
  · intro h
    rw [h]
    field_simp [hv0]
  · intro h
    calc
      partialU (f ⟨0, by omega⟩) u t =
          curveSpeed α u t * ((curveSpeed α u t)⁻¹ * partialU (f ⟨0, by omega⟩) u t) := by
        field_simp [hv0]
      _ = curveSpeed α u t * (f ⟨1, by omega⟩ u t * k 0 u t) := by rw [h]
      _ = f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t := by ring

/-- Integral arclength-variation characterization of inextensible flows: for a $C^2$ regular
curve flow $\frac{\partial \alpha}{\partial t} = \sum_{i=0}^{n-1} f_i V_i$ ($n \ge 2$) on an
open set $U_0 \supseteq [0, l]$ ($0 < l$), vanishing of the arclength variation
$\partial_t S(u, t) = 0$ on $[0, l] \times T$ is equivalent to
$\frac{\partial f_0}{\partial s} = f_1 k_0$ on $[0, l] \times T$. -/
theorem preservesArcLengthVariation_iff_arcLengthDeriv_eq {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {l : ℝ} {U₀ T : Set ℝ} (hl : 0 < l)
    (hU₀ : IsOpen U₀) (hIcc : Set.Icc 0 l ⊆ U₀)
    (hα : ∀ u ∈ U₀, ∀ t ∈ T, ContDiffAt ℝ 2 (Function.uncurry α) (u, t))
    (hv : ∀ u ∈ U₀, ∀ t ∈ T, 0 < curveSpeed α u t)
    (hF : IsReparamFrenetFrameOn α V k U₀ T)
    (hflow : IsCurveFlowDecomposition α V f U₀ T) :
    PreservesArcLengthVariation α l T ↔
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ T,
        arcLengthDeriv α (f ⟨0, by omega⟩) u t = f ⟨1, by omega⟩ u t * k 0 u t := by
  rw [← isInextensibleFlow_iff_preservesArcLengthVariation hl
    (fun u hu t ht ↦ hα u (hIcc hu) t ht) (fun u hu t ht ↦ hv u (hIcc hu) t ht)]
  constructor
  · intro hinext u hu t ht
    have hdv_eq : partialT (curveSpeed α) u t =
        partialU (f ⟨0, by omega⟩) u t -
          f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t :=
      partialT_curveSpeed_eq hn (mem_interior_iff_mem_nhds.mpr (hU₀.mem_nhds (hIcc hu))) ht
        (hα u (hIcc hu) t ht) (hv u (hIcc hu) t ht) hF hflow
    have hdv0 := hinext u hu t ht
    rw [hdv0] at hdv_eq
    have hpu : partialU (f ⟨0, by omega⟩) u t =
        f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t := by linarith
    have hv0 : curveSpeed α u t ≠ 0 := (hv u (hIcc hu) t ht).ne'
    rw [arcLengthDeriv_def, hpu]
    field_simp [hv0]
  · intro harc u hu t ht
    have hdv_eq : partialT (curveSpeed α) u t =
        partialU (f ⟨0, by omega⟩) u t -
          f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t :=
      partialT_curveSpeed_eq hn (mem_interior_iff_mem_nhds.mpr (hU₀.mem_nhds (hIcc hu))) ht
        (hα u (hIcc hu) t ht) (hv u (hIcc hu) t ht) hF hflow
    have hv0 : curveSpeed α u t ≠ 0 := (hv u (hIcc hu) t ht).ne'
    have harc_u := harc u hu t ht
    rw [arcLengthDeriv_def] at harc_u
    have hpu : partialU (f ⟨0, by omega⟩) u t =
        f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t := by
      calc
        partialU (f ⟨0, by omega⟩) u t =
            curveSpeed α u t * ((curveSpeed α u t)⁻¹ * partialU (f ⟨0, by omega⟩) u t) := by
          field_simp [hv0]
        _ = curveSpeed α u t * (f ⟨1, by omega⟩ u t * k 0 u t) := by rw [harc_u]
        _ = f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t := by ring
    linarith

end SpeedEvolutionAndTheorem34

end Papers.arxiv_1207_1543

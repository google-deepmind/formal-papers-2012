module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Bounds
public import PaperLib.Analysis.IntegralEquation.Volterra.CazenaveScialom
public import PaperLib.Analysis.IntegralEquation.Volterra.Defs
public import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import PaperLib.Analysis.IntegralEquation.Volterra.SingularGronwall
public import PaperLib.Analysis.IntegralEquation.Volterra.WeightedTail
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.UniformSpace.Compact

/-!
# Linear Integral-Algebraic Equations of Index 1 and Volterra Reduction

This module formalizes under standard Lean axioms the analytical theory of linear
Integral-Algebraic Equations (IAEs) of differential index $1$ from B. Shiri, *Galerkin method for
linear Integral-Algebraic Equations of index $1$*, `arXiv:1212.3802v1`:

1. **Volterra triangle $\mathbb{D}$ and Leibniz differentiation**: convexity, closedness,
   compactness, and unique differentiability of
   $\mathbb{D} = \{(t, s) \in \mathbb{R}^2 : 0 \le s \le t \le T\}$, continuity and evaluation of
   $\partial_t k(t, s)$, and the interval Leibniz rule on $[0, T]$.
2. **General $r$-dimensional linear IAEs and Gear's differential index**: continuous solutions of
   $A(t) y(t) + \int_0^t k(t, s) y(s)\,ds = f(t)$, second-kind reduction when $A(t)$ is
   nonsingular, singular constant-rank IAEs, inductive row-scaling/differentiation index reduction
   (`IAEReducibleInSteps`, `HasIAEIndex`), index-$0$ characterization, index-$1$ verification for
   semi-explicit $2 \times 2$ systems, and an index-$2$ benchmark separating index $2$ from
   indices $0$ and $1$.
3. **Semi-explicit index-$1$ systems, indirect/substituted Volterra reductions, and solvability**:
   coupled semi-explicit solutions, the direct operator $\mathcal{K}$, the differentiated indirect
   system, the substituted Fredholm--Volterra system $(I - K)x = F$, their mutual equivalences
   under $f_2(0) = 0$ and $|k^{22}(t, t)| \ge k_0 > 0$, and global unique continuous solvability
   via `PaperLib.Analysis.IntegralEquation.Volterra`.

## Main declarations

* Volterra triangle & Leibniz rule: `iaeTriangle`, `convex_iaeTriangle`, `isClosed_iaeTriangle`,
  `isCompact_iaeTriangle`, `uniqueDiffOn_iaeTriangle`, `partialT`, `continuousOn_partialT`,
  `partialT_eq_of_hasFDerivAt`, `partialT_eq_deriv`, `hasDerivWithinAt_volterra_triangle`,
  `derivWithin_volterra_triangle`.
* Linear IAEs & differential index: `IsLinearIAESolution`,
  `isLinearIAESolution_iff_secondKind_of_isUnit`, `IsSingularConstantRankIAE`,
  `IAEReducibleInSteps`, `HasIAEIndex`, `hasIAEIndex_zero_iff`, `semiExplicitMatrixA`,
  `semiExplicitMatrixK`, `isSingularConstantRankIAE_semiExplicitMatrixA`,
  `hasIAEIndex_one_semiExplicit`, `indexTwoMatrixK`, `not_hasIAEIndex_zero_indexTwoMatrixK`,
  `not_hasIAEIndex_one_indexTwoMatrixK`, `hasIAEIndex_two_indexTwoMatrixK`.
* Semi-explicit index-$1$ Volterra reduction & solvability: `IsSemiExplicitIAESolution`,
  `iaeDirectOp`, `isSemiExplicitIAESolution_iff_iaeDirectOp`, `IsIndirectVolterraSolution`,
  `infRHS1`, `infRHS2`, `infKernel11`, `infKernel12`, `infKernel21`, `infKernel22`,
  `IsSubstitutedVolterraSolution`,
  `isIndirectVolterraSolution_iff_isSubstitutedVolterraSolution`,
  `isSemiExplicitIAESolution_iff_isIndirectVolterraSolution`,
  `isSemiExplicitIAESolution_iff_isSubstitutedVolterraSolution`,
  `exists_unique_semiExplicitIAESolution`.

## Source correspondence

* `galer.tex`, §1, `\label{s11}` (lines 63--72):
  `iaeTriangle`, `IsLinearIAESolution`, `isLinearIAESolution_iff_secondKind_of_isUnit`,
  `IsSingularConstantRankIAE`.
* `galer.tex`, §1, Definition 1.1 and index-$1$ example
  (lines 75--89): `IAEReducibleInSteps`, `HasIAEIndex`, `HasIAEIndex.unique`,
  `hasIAEIndex_zero_iff`, `semiExplicitMatrixA`, `semiExplicitMatrixK`,
  `isSingularConstantRankIAE_semiExplicitMatrixA`, `hasIAEIndex_one_semiExplicit`,
  `indexTwoMatrixK`, `not_hasIAEIndex_zero_indexTwoMatrixK`,
  `not_hasIAEIndex_one_indexTwoMatrixK`, `hasIAEIndex_two_indexTwoMatrixK`.
* `galer.tex`, §1--§2, `\label{e6}`
  (lines 80--86, 107--115): `IsSemiExplicitIAESolution`, `iaeDirectOp`,
  `isSemiExplicitIAESolution_iff_iaeDirectOp`, `isSemiExplicitIAESolution_iff_isLinearIAESolution`,
  `IsSemiExplicitIAESolution.f₂_zero_eq_zero`.
* `galer.tex`, §2, Leibniz differentiation and `\label{e1c}`
  (lines 116--134): `partialT`, `continuousOn_partialT`, `partialT_eq_of_hasFDerivAt`,
  `partialT_eq_deriv`, `hasDerivWithinAt_volterra_triangle`, `derivWithin_volterra_triangle`,
  `IsIndirectVolterraSolution`, `isSemiExplicitIAESolution_iff_isIndirectVolterraSolution`,
  `exists_unique_semiExplicitIAESolution`.
* `galer.tex`, §3, `\label{INF}` (lines 242--275):
  `infRHS1`, `infRHS2`, `infKernel11`, `infKernel12`, `infKernel21`, `infKernel22`,
  `IsSubstitutedVolterraSolution`, `isIndirectVolterraSolution_iff_isSubstitutedVolterraSolution`,
  `isSemiExplicitIAESolution_iff_isSubstitutedVolterraSolution`.

## Formalization Notes

None in the scope of §1--§2 formalized in this module.
-/

public section

open Filter Set intervalIntegral
open scoped Topology Matrix

namespace Papers.arxiv_1212_3802

/-! ### 1. Volterra Triangle $\mathbb{D}$, Partial $t$-Derivative, and Interval Leibniz Rule -/

/-- The closed Volterra triangle $\mathbb{D} = \{(t, s) \in \mathbb{R}^2 : 0 \le s \le t \le T\}$
carrying causal Volterra kernels on $[0, T]$. -/
def iaeTriangle (T : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}

theorem iaeTriangle_def (T : ℝ) :
    iaeTriangle T = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := by rfl

@[simp, grind =]
theorem mem_iaeTriangle {T : ℝ} {p : ℝ × ℝ} :
    p ∈ iaeTriangle T ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T := by rfl

private lemma diag_mem_iaeTriangle {T t : ℝ} (ht : t ∈ Icc 0 T) : (t, t) ∈ iaeTriangle T :=
  ⟨ht.1, le_rfl, ht.2⟩

private lemma clamp_mem_iaeTriangle {T t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    (t, min s t) ∈ iaeTriangle T :=
  ⟨le_min hs.1 ht.1, min_le_right s t, ht.2⟩

private lemma slice_mem_iaeTriangle {T t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) :
    (t, s) ∈ iaeTriangle T :=
  ⟨hs.1, hs.2, ht.2⟩

/-- The Volterra triangle $\mathbb{D}$ is convex in $\mathbb{R}^2$. -/
theorem convex_iaeTriangle (T : ℝ) : Convex ℝ (iaeTriangle T) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_iaeTriangle, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc a * p.1 + b * q.1 ≤ a * T + b * T := by nlinarith
    _ = (a + b) * T := by ring
    _ = T := by rw [hab, one_mul]

/-- The Volterra triangle $\mathbb{D}$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_iaeTriangle (T : ℝ) : IsClosed (iaeTriangle T) :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

/-- The Volterra triangle $\mathbb{D}$ is compact in $\mathbb{R}^2$. -/
theorem isCompact_iaeTriangle (T : ℝ) : IsCompact (iaeTriangle T) :=
  ((isCompact_Icc (a := 0) (b := T)).prod (isCompact_Icc (a := 0) (b := T))).of_isClosed_subset
    (isClosed_iaeTriangle T) fun _ hp ↦ ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

/-- For $T > 0$, the Volterra triangle $\mathbb{D}$ has the unique differentiability property
because it is convex with nonempty interior containing $(2T/3, T/3)$. -/
theorem uniqueDiffOn_iaeTriangle {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (iaeTriangle T) := by
  refine uniqueDiffOn_convex (convex_iaeTriangle T) ⟨(2 * T / 3, T / 3), ?_⟩
  let U : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < T}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  have hU_sub : U ⊆ iaeTriangle T := fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  exact interior_maximal hU_sub hU_open ⟨by linarith, by linarith, by linarith⟩

/-- Partial derivative $\partial_t k(t, s)$ on the Volterra triangle $\mathbb{D}$, defined as the
directional Fréchet derivative within `iaeTriangle T` in the first coordinate direction $(1, 0)$. -/
noncomputable def partialT (T : ℝ) (k : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry k) (iaeTriangle T) (t, s) (1, 0)

theorem partialT_def (T : ℝ) (k : ℝ → ℝ → ℝ) :
    partialT T k = fun t s ↦
      fderivWithin ℝ (Function.uncurry k) (iaeTriangle T) (t, s) (1, 0) := by rfl

@[grind =]
theorem partialT_apply (T : ℝ) (k : ℝ → ℝ → ℝ) (t s : ℝ) :
    partialT T k t s = fderivWithin ℝ (Function.uncurry k) (iaeTriangle T) (t, s) (1, 0) := by rfl

/-- If $k \in C^1(\mathbb{D})$ and $T > 0$, then $\partial_t k$ is jointly continuous on
$\mathbb{D}$. -/
theorem continuousOn_partialT {T : ℝ} (hT : 0 < T) {k : ℝ → ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 (Function.uncurry k) (iaeTriangle T)) :
    ContinuousOn (Function.uncurry (partialT T k)) (iaeTriangle T) :=
  (hk.continuousOn_fderivWithin (uniqueDiffOn_iaeTriangle hT) le_rfl).clm_apply continuousOn_const

/-- Evaluation of `partialT` from an ambient Fréchet derivative `HasFDerivAt` at `(t, s) ∈ D`. -/
theorem partialT_eq_of_hasFDerivAt {T : ℝ} (hT : 0 < T) {k : ℝ → ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {t s : ℝ} (hts : (t, s) ∈ iaeTriangle T)
    (hL : HasFDerivAt (Function.uncurry k) L (t, s)) :
    partialT T k t s = L (1, 0) := by
  rw [partialT_apply, hL.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_iaeTriangle hT (t, s) hts)]

/-- When `Function.uncurry k` is $C^1$ on $\mathbb{R}^2$, `partialT T k t s` agrees on
`iaeTriangle T` with the ordinary univariate derivative `deriv (fun τ ↦ k τ s) t`. -/
theorem partialT_eq_deriv {T : ℝ} (hT : 0 < T) {k : ℝ → ℝ → ℝ}
    (hk : ContDiff ℝ 1 (Function.uncurry k)) {t s : ℝ} (hts : (t, s) ∈ iaeTriangle T) :
    partialT T k t s = deriv (fun τ ↦ k τ s) t := by
  have hd : DifferentiableAt ℝ (Function.uncurry k) (t, s) :=
    (hk.differentiable one_ne_zero).differentiableAt
  rw [partialT_eq_of_hasFDerivAt hT hts hd.hasFDerivAt]
  exact (hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))).deriv.symm

private lemma continuousOn_slice_mul {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun s ↦ q t s * u s) (Icc 0 t) :=
  (hq.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ slice_mem_iaeTriangle ht hs).mul
    (hu.mono (Icc_subset_Icc_right ht.2))

private lemma intervalIntegrable_slice_mul {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) {t a b : ℝ} (ht : t ∈ Icc 0 T)
    (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) :
    IntervalIntegrable (fun s ↦ q t s * u s) MeasureTheory.volume a b := by
  refine ((continuousOn_slice_mul hq hu ht).mono ?_).intervalIntegrable
  rw [uIcc_eq_union]
  exact union_subset (Icc_subset_Icc ha.1 hb.2) (Icc_subset_Icc hb.1 ha.2)

private lemma abs_integral_le_of_le {a b C : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ioc a b, ‖g s‖ ≤ C) : |∫ s in a..b, g s| ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ hg s (uIoc_of_le hab ▸ hs)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

/-- **Interval Leibniz rule on the Volterra triangle.** If $T > 0$, $k \in C^1(\mathbb{D})$, and
$u \in C([0, T])$, then $\tau \mapsto \int_0^\tau k(\tau, s) u(s)\,ds$ has derivative within
$[0, T]$ at every $t \in [0, T]$ equal to
$k(t, t) u(t) + \int_0^t \partial_t k(t, s) u(s)\,ds$. -/
theorem hasDerivWithinAt_volterra_triangle {T : ℝ} (hT : 0 < T)
    {k : ℝ → ℝ → ℝ} (hk : ContDiffOn ℝ 1 (Function.uncurry k) (iaeTriangle T))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, k τ s * u s)
      (k t t * u t + ∫ s in (0 : ℝ)..t, partialT T k t s * u s) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  have hk_cont := hk.continuousOn
  have hk_diff := hk.differentiableOn one_ne_zero
  have hfderiv_cont := hk.continuousOn_fderivWithin (uniqueDiffOn_iaeTriangle hT) le_rfl
  have hpart_cont := continuousOn_partialT hT hk
  obtain ⟨Mu0, hMu0⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  set Mu : ℝ := max Mu0 1
  have hMu : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ Mu := fun s hs ↦ (hMu0 s hs).trans (le_max_left _ _)
  obtain ⟨Mp0, hMp0⟩ := (isCompact_iaeTriangle T).exists_bound_of_continuousOn hpart_cont
  set Mp : ℝ := max Mp0 1
  have hMp_pos : 0 < Mp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMp : ∀ p ∈ iaeTriangle T, ‖partialT T k p.1 p.2‖ ≤ Mp :=
    fun p hp ↦ (hMp0 p hp).trans (le_max_left _ _)
  have hunif_fderiv := (isCompact_iaeTriangle T).uniformContinuousOn_of_continuous hfderiv_cont
  have hku_cont : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2 * u p.2) (iaeTriangle T) :=
    hk_cont.mul (hu.comp continuousOn_snd fun _ hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩)
  intro ε hε
  have hMu_pos : 0 < Mu := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε₁ : ℝ := ε / (4 * (T * Mu + 1))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif_fderiv ε₁ (div_pos hε (by positivity))
  set ε₂ : ℝ := ε / 8
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp
    (hku_cont (t, t) (diag_mem_iaeTriangle ht)) ε₂ (by positivity)
  set δ₃ : ℝ := ε / (4 * (Mp * Mu + 1))
  have hδ₃_pos : 0 < δ₃ := div_pos hε (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases htt' : t' = t
  · subst htt'; simp [hε]
  have hne : |t' - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htt')
  have habs_pos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr htt')
  have hlt₁ : |t' - t| < δ₁ := (Real.dist_eq t' t ▸ hdist).trans_le (min_le_left _ _)
  have hlt₂ : |t' - t| < δ₂ :=
    (Real.dist_eq t' t ▸ hdist).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₃ : |t' - t| < δ₃ :=
    (Real.dist_eq t' t ▸ hdist).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set m : ℝ := min t t'
  have hm0 : 0 ≤ m := le_min ht.1 ht'.1
  have hmt : m ≤ t := min_le_left t t'
  have hmt' : m ≤ t' := min_le_right t t'
  have hsplit_t' := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_slice_mul hk_cont hu ht' ⟨le_rfl, ht'.1⟩ ⟨hm0, hmt'⟩)
    (intervalIntegrable_slice_mul hk_cont hu ht' ⟨hm0, hmt'⟩ ⟨ht'.1, le_rfl⟩)).symm
  have hsplit_t := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_slice_mul hk_cont hu ht ⟨le_rfl, ht.1⟩ ⟨hm0, hmt⟩)
    (intervalIntegrable_slice_mul hk_cont hu ht ⟨hm0, hmt⟩ ⟨ht.1, le_rfl⟩)).symm
  have hsplit_p := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_slice_mul hpart_cont hu ht ⟨le_rfl, ht.1⟩ ⟨hm0, hmt⟩)
    (intervalIntegrable_slice_mul hpart_cont hu ht ⟨hm0, hmt⟩ ⟨ht.1, le_rfl⟩)).symm
  set R₁ : ℝ := ∫ s in (0 : ℝ)..m, (k t' s - k t s - (t' - t) * partialT T k t s) * u s
  set R₂ : ℝ := ∫ s in m..t', (k t' s * u s - k t t * u t)
  set R₃ : ℝ := ∫ s in m..t, (k t s * u s - k t t * u t)
  set R₄ : ℝ := (t' - t) * ∫ s in m..t, partialT T k t s * u s
  have hR₁_eq : (∫ s in (0 : ℝ)..m, k t' s * u s) - (∫ s in (0 : ℝ)..m, k t s * u s) -
      (t' - t) * (∫ s in (0 : ℝ)..m, partialT T k t s * u s) = R₁ := by
    have hi1 := intervalIntegrable_slice_mul hk_cont hu ht' ⟨le_rfl, ht'.1⟩ ⟨hm0, hmt'⟩
    have hi2 := intervalIntegrable_slice_mul hk_cont hu ht ⟨le_rfl, ht.1⟩ ⟨hm0, hmt⟩
    have hi3 := (intervalIntegrable_slice_mul hpart_cont hu ht ⟨le_rfl, ht.1⟩ ⟨hm0, hmt⟩).const_mul
      (t' - t)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hR₂_eq : (∫ s in m..t', k t' s * u s) - (t' - m) * (k t t * u t) = R₂ := by
    have hc : (t' - m) * (k t t * u t) = ∫ _ in m..t', k t t * u t := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hc, ← intervalIntegral.integral_sub
      (intervalIntegrable_slice_mul hk_cont hu ht' ⟨hm0, hmt'⟩ ⟨ht'.1, le_rfl⟩)
      intervalIntegrable_const]
  have hR₃_eq : (∫ s in m..t, k t s * u s) - (t - m) * (k t t * u t) = R₃ := by
    have hc : (t - m) * (k t t * u t) = ∫ _ in m..t, k t t * u t := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hc, ← intervalIntegral.integral_sub
      (intervalIntegrable_slice_mul hk_cont hu ht ⟨hm0, hmt⟩ ⟨ht.1, le_rfl⟩)
      intervalIntegrable_const]
  have hdecomp : (∫ s in (0 : ℝ)..t', k t' s * u s) - (∫ s in (0 : ℝ)..t, k t s * u s) -
      (t' - t) • (k t t * u t + ∫ s in (0 : ℝ)..t, partialT T k t s * u s) =
      R₁ + R₂ - R₃ - R₄ := by
    rw [smul_eq_mul, hsplit_t', hsplit_t, hsplit_p]; linarith [hR₁_eq, hR₂_eq, hR₃_eq]
  have hR₁_bound : |R₁| ≤ (T * Mu * ε₁) * |t' - t| := by
    have hpt : ∀ s ∈ Ioc 0 m,
        ‖(k t' s - k t s - (t' - t) * partialT T k t s) * u s‖ ≤ (ε₁ * |t' - t|) * Mu := by
      intro s hs
      have hts_D : (t, s) ∈ iaeTriangle T := ⟨hs.1.le, hs.2.trans hmt, ht.2⟩
      have ht's_D : (t', s) ∈ iaeTriangle T := ⟨hs.1.le, hs.2.trans hmt', ht'.2⟩
      have hseg_sub := (convex_iaeTriangle T).segment_subset hts_D ht's_D
      set f' := fderivWithin ℝ (Function.uncurry k) (iaeTriangle T)
      have hseg_bound : ∀ z ∈ segment ℝ (t, s) (t', s), ‖f' z - f' (t, s)‖ ≤ ε₁ := by
        intro z hz
        have hz_D := hseg_sub hz
        rw [segment_eq_image] at hz
        obtain ⟨θ, hθ, rfl⟩ := hz
        have hz_eq : (1 - θ) • (t, s) + θ • (t', s) - (t, s) = (θ * (t' - t), 0) := by
          ext <;> simp <;> ring
        have hdist_z : dist ((1 - θ) • (t, s) + θ • (t', s)) (t, s) < δ₁ := by
          rw [dist_eq_norm, hz_eq, Prod.norm_mk, Real.norm_eq_abs, norm_zero,
            max_eq_left (abs_nonneg _), abs_mul, abs_of_nonneg hθ.1]
          exact (mul_le_of_le_one_left habs_pos.le hθ.2).trans_lt hlt₁
        have hbd := (hδ₁ _ hz_D _ hts_D hdist_z).le
        rwa [dist_eq_norm] at hbd
      have hmvt := (convex_segment (t, s) (t', s)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ (hk_diff z (hseg_sub hz)).hasFDerivWithinAt.mono hseg_sub) hseg_bound
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      have hdiff_pt : (t', s) - (t, s) = (t' - t) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      have hnorm_pt : ‖(t', s) - (t, s)‖ = |t' - t| := by
        rw [hdiff_pt, norm_smul, Real.norm_eq_abs, Prod.norm_mk]; simp
      have hlin_pt : f' (t, s) ((t', s) - (t, s)) = (t' - t) * partialT T k t s := by
        rw [hdiff_pt, map_smul, smul_eq_mul, partialT_apply]
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hlin_pt, hnorm_pt] at hmvt
      rw [norm_mul]
      exact mul_le_mul hmvt (hMu s ⟨hs.1.le, hs.2.trans (hmt.trans ht.2)⟩)
        (norm_nonneg _) (by positivity)
    have hmT : m ≤ T := hmt.trans ht.2
    calc |R₁| ≤ (ε₁ * |t' - t|) * Mu * (m - 0) := abs_integral_le_of_le hm0 hpt
      _ ≤ (ε₁ * |t' - t|) * Mu * (T - 0) := by gcongr
      _ = (T * Mu * ε₁) * |t' - t| := by ring
  have hlen_t' : t' - m ≤ |t' - t| := by
    dsimp only [m]
    rcases le_total t t' with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h, sub_self]; exact abs_nonneg _
  have hlen_t : t - m ≤ |t' - t| := by
    dsimp only [m]
    rcases le_total t t' with h | h
    · rw [min_eq_left h, sub_self]; exact abs_nonneg _
    · rw [min_eq_right h, ← abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  have hR₂_bound : |R₂| ≤ ε₂ * |t' - t| := by
    refine (abs_integral_le_of_le hmt' fun s hs ↦ ?_).trans (by gcongr)
    have hm_lt : m < t' := hs.1.trans_le hs.2
    have hts_le : t ≤ t' := by by_contra! hc; exact hm_lt.ne (min_eq_right hc.le)
    have hm_eq : m = t := min_eq_left hts_le
    have hdist_s : dist (t', s) (t, t) < δ₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt hlt₂ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (hm_eq ▸ hs.1.le))]
      exact (sub_le_sub_right hs.2 t).trans_lt (abs_of_nonneg (sub_nonneg.mpr hts_le) ▸ hlt₂)
    have hbd := (hδ₂ ⟨hm0.trans hs.1.le, hs.2, ht'.2⟩ hdist_s).le
    rwa [dist_eq_norm] at hbd
  have hR₃_bound : |R₃| ≤ ε₂ * |t' - t| := by
    refine (abs_integral_le_of_le hmt fun s hs ↦ ?_).trans (by gcongr)
    have hm_lt : m < t := hs.1.trans_le hs.2
    have ht't_le : t' ≤ t := by by_contra! hc; exact hm_lt.ne (min_eq_left hc.le)
    have hm_eq : m = t' := min_eq_right ht't_le
    have hdist_s : dist (t, s) (t, t) < δ₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      have ht's : t' ≤ s := hm_eq ▸ hs.1.le
      have h1 : |s - t| ≤ |t' - t| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr ht't_le)]; linarith
      exact h1.trans_lt hlt₂
    have hbd := (hδ₂ ⟨hm0.trans hs.1.le, hs.2, ht.2⟩ hdist_s).le
    rwa [dist_eq_norm] at hbd
  have hR₄_bound : |R₄| ≤ (Mp * Mu * |t' - t|) * |t' - t| := by
    have hint_le := abs_integral_le_of_le hmt (g := fun s ↦ partialT T k t s * u s)
      (C := Mp * Mu) fun s hs ↦ by
        rw [norm_mul]
        exact mul_le_mul (hMp (t, s) ⟨hm0.trans hs.1.le, hs.2, ht.2⟩)
          (hMu s ⟨hm0.trans hs.1.le, hs.2.trans ht.2⟩) (norm_nonneg _) hMp_pos.le
    calc |R₄| = |t' - t| * |∫ s in m..t, partialT T k t s * u s| := abs_mul _ _
      _ ≤ |t' - t| * ((Mp * Mu) * (t - m)) := by gcongr
      _ ≤ |t' - t| * ((Mp * Mu) * |t' - t|) := by gcongr
      _ = (Mp * Mu * |t' - t|) * |t' - t| := by ring
  rw [hdecomp]
  simp only [Real.norm_eq_abs]
  have htri : |R₁ + R₂ - R₃ - R₄| ≤ |R₁| + |R₂| + |R₃| + |R₄| :=
    (abs_sub _ _).trans (by linarith [abs_sub (R₁ + R₂) R₃, abs_add_le R₁ R₂])
  have hsum_le : |t' - t|⁻¹ * |R₁ + R₂ - R₃ - R₄| ≤
      T * Mu * ε₁ + ε₂ + ε₂ + Mp * Mu * |t' - t| := by
    calc |t' - t|⁻¹ * |R₁ + R₂ - R₃ - R₄|
        ≤ |t' - t|⁻¹ * ((T * Mu * ε₁ + ε₂ + ε₂ + Mp * Mu * |t' - t|) * |t' - t|) := by
          gcongr; linarith [hR₁_bound, hR₂_bound, hR₃_bound, hR₄_bound]
      _ = T * Mu * ε₁ + ε₂ + ε₂ + Mp * Mu * |t' - t| := by
          rw [mul_comm _ |t' - t|, inv_mul_cancel_left₀ hne]
  have hterm1 : T * Mu * ε₁ < ε / 4 := by
    have h1 : T * Mu < T * Mu + 1 := lt_add_one _
    have h2 : 0 < T * Mu + 1 := by positivity
    calc T * Mu * (ε / (4 * (T * Mu + 1))) < (T * Mu + 1) * (ε / (4 * (T * Mu + 1))) := by gcongr
      _ = ε / 4 := by field_simp
  have hterm4 : Mp * Mu * |t' - t| < ε / 4 := by
    have h2 : 0 < Mp * Mu + 1 := by positivity
    calc Mp * Mu * |t' - t| ≤ Mp * Mu * δ₃ := by gcongr
      _ < (Mp * Mu + 1) * δ₃ := by gcongr; exact lt_add_one _
      _ = ε / 4 := by dsimp [δ₃]; field_simp
  rw [abs_of_nonneg (by positivity : 0 ≤ |t' - t|⁻¹ * |R₁ + R₂ - R₃ - R₄|)]
  calc |t' - t|⁻¹ * |R₁ + R₂ - R₃ - R₄|
      ≤ T * Mu * ε₁ + ε₂ + ε₂ + Mp * Mu * |t' - t| := hsum_le
    _ < ε / 4 + ε / 8 + ε / 8 + ε / 4 := by dsimp [ε₂]; linarith
    _ < ε := by linarith

/-- Pointwise evaluation of `derivWithin` on `[0, T]` for a Volterra triangle integral. -/
theorem derivWithin_volterra_triangle {T : ℝ} (hT : 0 < T)
    {k : ℝ → ℝ → ℝ} (hk : ContDiffOn ℝ 1 (Function.uncurry k) (iaeTriangle T))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun τ ↦ ∫ s in (0 : ℝ)..τ, k τ s * u s) (Icc 0 T) t =
      k t t * u t + ∫ s in (0 : ℝ)..t, partialT T k t s * u s :=
  (hasDerivWithinAt_volterra_triangle hT hk hu ht).derivWithin (uniqueDiffOn_Icc hT t ht)

/-! ### 2. General $r$-Dimensional Linear IAEs and Gear's Differential Index -/

/-- Continuous solution of $A(t) y(t) + \int_0^t k(t, s) y(s)\,ds = f(t)$ on $[0, T]$. -/
def IsLinearIAESolution (T : ℝ) {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ) (f y : ℝ → Fin r → ℝ) : Prop :=
  ContinuousOn y (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ i : Fin r, (A t *ᵥ y t) i + (∫ s in (0 : ℝ)..t, (k t s *ᵥ y s) i) = f t i

theorem isLinearIAESolution_def (T : ℝ) {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ) (f y : ℝ → Fin r → ℝ) :
    IsLinearIAESolution T A k f y = (ContinuousOn y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ i : Fin r,
        (A t *ᵥ y t) i + (∫ s in (0 : ℝ)..t, (k t s *ᵥ y s) i) = f t i) := by rfl

@[simp, grind =]
theorem isLinearIAESolution_iff {T : ℝ} {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ} {f y : ℝ → Fin r → ℝ} :
    IsLinearIAESolution T A k f y ↔ ContinuousOn y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ i : Fin r,
        (A t *ᵥ y t) i + (∫ s in (0 : ℝ)..t, (k t s *ᵥ y s) i) = f t i := by rfl

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj_int := hf j (Finset.mem_insert_self j s)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add hs_int, by rw [intervalIntegral.integral_add hj_int hs_int, hs_eq]⟩

private lemma intervalIntegrable_matrix_mulVec {T : ℝ} {r : ℕ}
    {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hk : ∀ i j, ContinuousOn (Function.uncurry fun t s ↦ k t s i j) (iaeTriangle T))
    {y : ℝ → Fin r → ℝ} (hy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin r) :
    IntervalIntegrable (fun s ↦ (k t s *ᵥ y s) j) MeasureTheory.volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ (k t s *ᵥ y s) j) (Icc 0 t) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum Finset.univ fun l _ ↦
      continuousOn_slice_mul (hk j l) ((continuous_apply l).comp_continuousOn hy) ht
  exact (hcont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable

/-- When $A(t)$ is nonsingular for every $t \in [0, T]$ and $k$ is continuous on $\mathbb{D}$,
left-multiplying by $A(t)^{-1}$ reduces the linear IAE to an equivalent Volterra system of the
second kind. -/
theorem isLinearIAESolution_iff_secondKind_of_isUnit {T : ℝ} {r : ℕ}
    {A : ℝ → Matrix (Fin r) (Fin r) ℝ} {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ}
    {f y : ℝ → Fin r → ℝ}
    (hA : ∀ t ∈ Icc 0 T, IsUnit (A t))
    (hk : ∀ i j, ContinuousOn (Function.uncurry fun t s ↦ k t s i j) (iaeTriangle T)) :
    IsLinearIAESolution T A k f y ↔
      ContinuousOn y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ∀ i : Fin r,
          y t i + (∫ s in (0 : ℝ)..t, (((A t)⁻¹ * k t s) *ᵥ y s) i) = ((A t)⁻¹ *ᵥ f t) i := by
  refine and_congr_right fun hy ↦ forall₂_congr fun t ht ↦ ?_
  have hdet : IsUnit (A t).det := (Matrix.isUnit_iff_isUnit_det (A t)).mp (hA t ht)
  set v : Fin r → ℝ := fun j ↦ ∫ s in (0 : ℝ)..t, (k t s *ᵥ y s) j
  have hint_pull : ∀ i : Fin r,
      ((A t)⁻¹ *ᵥ v) i = ∫ s in (0 : ℝ)..t, (((A t)⁻¹ * k t s) *ᵥ y s) i := by
    intro i
    change (∑ j : Fin r, (A t)⁻¹ i j * ∫ s in (0 : ℝ)..t, (k t s *ᵥ y s) j) =
      ∫ s in (0 : ℝ)..t, (((A t)⁻¹ * k t s) *ᵥ y s) i
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← (intervalIntegral_finset_sum_aux Finset.univ fun j _ ↦
      (intervalIntegrable_matrix_mulVec hk hy ht j).const_mul ((A t)⁻¹ i j)).2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact congr_fun (Matrix.mulVec_mulVec (y s) (A t)⁻¹ (k t s)) i
  constructor
  · intro h i
    have hvec : A t *ᵥ y t + v = f t := funext h
    have hmul := congr_arg ((A t)⁻¹ *ᵥ ·) hvec
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec] at hmul
    simpa only [Pi.add_apply, hint_pull i] using congr_fun hmul i
  · intro h i
    have hvec : y t + (A t)⁻¹ *ᵥ v = (A t)⁻¹ *ᵥ f t :=
      funext fun l ↦ by simpa only [Pi.add_apply, hint_pull l] using h l
    have hmul := congr_arg (A t *ᵥ ·) hvec
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec] at hmul
    exact congr_fun hmul i

/-- Constant-rank singular leading matrix condition $\mathrm{rk} < r$ and
$\mathrm{rank}(A(t)) = \mathrm{rk}$ on $[0, T]$. -/
def IsSingularConstantRankIAE (T : ℝ) {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (rk : ℕ) :
    Prop :=
  rk < r ∧ ∀ t ∈ Icc 0 T, (A t).rank = rk

theorem isSingularConstantRankIAE_def (T : ℝ) {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (rk : ℕ) :
    IsSingularConstantRankIAE T A rk = (rk < r ∧ ∀ t ∈ Icc 0 T, (A t).rank = rk) := by rfl

@[simp, grind =]
theorem isSingularConstantRankIAE_iff {T : ℝ} {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {rk : ℕ} : IsSingularConstantRankIAE T A rk ↔ rk < r ∧ ∀ t ∈ Icc 0 T, (A t).rank = rk := by
  rfl

/-- Recursive predicate formalizing Gear's differential reduction of a linear IAE on $[0, T]$ to a
nonsingular second-kind Volterra system in `m` row-scaling and Leibniz-differentiation steps. -/
def IAEReducibleInSteps (T : ℝ) {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ) : ℕ → Prop
  | 0 =>
    ContinuousOn A (Icc 0 T) ∧
      (∀ i j, ContinuousOn (Function.uncurry fun t s ↦ k t s i j) (iaeTriangle T)) ∧
      ∀ t ∈ Icc 0 T, IsUnit (A t)
  | m + 1 =>
    ∃ (E : ℝ → Matrix (Fin r) (Fin r) ℝ) (S : Finset (Fin r)),
      ContinuousOn E (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, IsUnit (E t)) ∧
      S.Nonempty ∧
      (∀ t ∈ Icc 0 T, ∀ i ∈ S, ∀ j, (E t * A t) i j = 0) ∧
      (∀ i ∈ S, ∀ j,
        ContDiffOn ℝ 1 (Function.uncurry fun t s ↦ (E t * k t s) i j) (iaeTriangle T)) ∧
      IAEReducibleInSteps T
        (fun t ↦ Matrix.of fun i j ↦ if i ∈ S then (E t * k t t) i j else (E t * A t) i j)
        (fun t s ↦ Matrix.of fun i j ↦
          if i ∈ S then partialT T (fun τ σ ↦ (E τ * k τ σ) i j) t s else (E t * k t s) i j)
        m

@[simp, grind =]
theorem iaeReducibleInSteps_zero {T : ℝ} {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ} :
    IAEReducibleInSteps T A k 0 ↔
      ContinuousOn A (Icc 0 T) ∧
        (∀ i j, ContinuousOn (Function.uncurry fun t s ↦ k t s i j) (iaeTriangle T)) ∧
        ∀ t ∈ Icc 0 T, IsUnit (A t) := by rfl

theorem iaeReducibleInSteps_succ {T : ℝ} {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ} {m : ℕ} :
    IAEReducibleInSteps T A k (m + 1) ↔
      ∃ (E : ℝ → Matrix (Fin r) (Fin r) ℝ) (S : Finset (Fin r)),
        ContinuousOn E (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, IsUnit (E t)) ∧ S.Nonempty ∧
        (∀ t ∈ Icc 0 T, ∀ i ∈ S, ∀ j, (E t * A t) i j = 0) ∧
        (∀ i ∈ S, ∀ j,
          ContDiffOn ℝ 1 (Function.uncurry fun t s ↦ (E t * k t s) i j) (iaeTriangle T)) ∧
        IAEReducibleInSteps T
          (fun t ↦ Matrix.of fun i j ↦ if i ∈ S then (E t * k t t) i j else (E t * A t) i j)
          (fun t s ↦ Matrix.of fun i j ↦
            if i ∈ S then partialT T (fun τ σ ↦ (E τ * k τ σ) i j) t s else (E t * k t s) i j)
          m := by rfl

/-- Gear's differential index of a linear IAE on $[0, T]$: the minimum number `m` of
differentiation steps needed to obtain a nonsingular second-kind Volterra system. -/
def HasIAEIndex (T : ℝ) {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ) (m : ℕ) : Prop :=
  IsLeast {n : ℕ | IAEReducibleInSteps T A k n} m

theorem hasIAEIndex_def (T : ℝ) {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ) (m : ℕ) :
    HasIAEIndex T A k m = IsLeast {n : ℕ | IAEReducibleInSteps T A k n} m := by rfl

@[simp, grind =]
theorem hasIAEIndex_iff {T : ℝ} {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ} {m : ℕ} :
    HasIAEIndex T A k m ↔
      IAEReducibleInSteps T A k m ∧ ∀ n, IAEReducibleInSteps T A k n → m ≤ n := by rfl

/-- Uniqueness of Gear's differential index whenever it exists. -/
theorem HasIAEIndex.unique {T : ℝ} {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasIAEIndex T A k m₁) (h₂ : HasIAEIndex T A k m₂) : m₁ = m₂ :=
  IsLeast.unique h₁ h₂

/-- A linear IAE with continuous coefficients $A$ and $k$ has differential index $0$ on $[0, T]$ if
and only if $A(t)$ is nonsingular for every $t \in [0, T]$. -/
theorem hasIAEIndex_zero_iff {T : ℝ} {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {k : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hA : ContinuousOn A (Icc 0 T))
    (hk : ∀ i j, ContinuousOn (Function.uncurry fun t s ↦ k t s i j) (iaeTriangle T)) :
    HasIAEIndex T A k 0 ↔ ∀ t ∈ Icc 0 T, IsUnit (A t) := by
  simp [HasIAEIndex, IsLeast, lowerBounds, hA, hk]

/-- Leading singular $2 \times 2$ matrix $A(t) = \mathrm{diag}(1, 0)$ of a semi-explicit IAE. -/
def semiExplicitMatrixA : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 0]]

theorem semiExplicitMatrixA_def :
    semiExplicitMatrixA = fun _ : ℝ ↦ Matrix.of ![![1, 0], ![0, 0]] := by rfl

@[simp, grind =]
theorem semiExplicitMatrixA_apply (t : ℝ) :
    semiExplicitMatrixA t = Matrix.of ![![1, 0], ![0, 0]] := by rfl

/-- Kernel matrix $-K(t, s)$ embedding the semi-explicit system into $A z + \int (-K) z = f$. -/
def semiExplicitMatrixK (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -Matrix.of ![![k₁₁ t s, k₁₂ t s], ![k₂₁ t s, k₂₂ t s]]

theorem semiExplicitMatrixK_def (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) :
    semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂ =
      fun t s ↦ -Matrix.of ![![k₁₁ t s, k₁₂ t s], ![k₂₁ t s, k₂₂ t s]] := by rfl

@[simp, grind =]
theorem semiExplicitMatrixK_apply (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂ t s =
      -Matrix.of ![![k₁₁ t s, k₁₂ t s], ![k₂₁ t s, k₂₂ t s]] := by rfl

/-- `semiExplicitMatrixA` has constant singular rank $1 < 2$ on $[0, T]$. -/
theorem isSingularConstantRankIAE_semiExplicitMatrixA (T : ℝ) :
    IsSingularConstantRankIAE T semiExplicitMatrixA 1 := by
  refine ⟨by decide, fun t _ ↦ ?_⟩
  classical
  have hdiag : semiExplicitMatrixA t = Matrix.diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [semiExplicitMatrixA]
  have hset : (Finset.univ.filter fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ≠ 0) = {0} := by
    ext i; fin_cases i <;> simp
  rw [hdiag, Matrix.rank_diagonal, Fintype.card_subtype, hset, Finset.card_singleton]

private lemma not_isUnit_semiExplicitMatrixA (t : ℝ) : ¬ IsUnit (semiExplicitMatrixA t) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (semiExplicitMatrixA t).det = 0 := by simp [semiExplicitMatrixA, Matrix.det_fin_two]
  exact hdet ▸ not_isUnit_zero

private lemma contDiffOn_uncurry_neg {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) (iaeTriangle T)) :
    ContDiffOn ℝ 1 (Function.uncurry fun t s ↦ -q t s) (iaeTriangle T) := hq.neg

private lemma continuousOn_uncurry_neg {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) :
    ContinuousOn (Function.uncurry fun t s ↦ -q t s) (iaeTriangle T) := hq.neg

/-- **Semi-explicit linear IAE has differential index $1$.** When $T > 0$, $k^{11}, k^{12}$ are
continuous on $\mathbb{D}$, $k^{21}, k^{22} \in C^1(\mathbb{D})$, and $|k^{22}(t, t)| \ge k_0 > 0$
on $[0, T]$, the semi-explicit $2 \times 2$ IAE has differential index $1$. -/
theorem hasIAEIndex_one_semiExplicit {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_pos : ∃ k₀ > 0, ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    HasIAEIndex T semiExplicitMatrixA (semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂) 1 := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := hk₂₂_pos
  have hnot0 : ¬ IAEReducibleInSteps T semiExplicitMatrixA
      (semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂) 0 :=
    fun h0 ↦ not_isUnit_semiExplicitMatrixA 0 (h0.2.2 0 ⟨le_rfl, hT.le⟩)
  have hred1 : IAEReducibleInSteps T semiExplicitMatrixA
      (semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂) 1 := by
    rw [iaeReducibleInSteps_succ]
    refine ⟨fun _ ↦ 1, {(1 : Fin 2)}, continuousOn_const, fun _ _ ↦ isUnit_one,
      Finset.singleton_nonempty _, ?_, ?_, ?_⟩
    · intro t _ i hi j; rw [Finset.mem_singleton] at hi; subst hi
      fin_cases j <;> simp [semiExplicitMatrixA]
    · intro i hi j; rw [Finset.mem_singleton] at hi; subst hi
      simp only [Matrix.one_mul, semiExplicitMatrixK_apply, Matrix.neg_apply, Matrix.of_apply]
      fin_cases j
      · exact contDiffOn_uncurry_neg hk₂₁
      · exact contDiffOn_uncurry_neg hk₂₂
    · rw [iaeReducibleInSteps_zero]
      have hc21 : ContinuousOn (fun t ↦ -k₂₁ t t) (Icc 0 T) :=
        (hk₂₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
          fun _ h ↦ diag_mem_iaeTriangle h).neg
      have hc22 : ContinuousOn (fun t ↦ -k₂₂ t t) (Icc 0 T) :=
        (hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
          fun _ h ↦ diag_mem_iaeTriangle h).neg
      refine ⟨continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_, fun i j ↦ ?_,
        fun t ht ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · simpa [semiExplicitMatrixA] using
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) _)
        · simpa [semiExplicitMatrixA] using
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
        · simpa [semiExplicitMatrixK] using hc21
        · simpa [semiExplicitMatrixK] using hc22
      · fin_cases i <;> fin_cases j
        · simpa [semiExplicitMatrixK] using continuousOn_uncurry_neg hk₁₁
        · simpa [semiExplicitMatrixK] using continuousOn_uncurry_neg hk₁₂
        · simpa [semiExplicitMatrixK] using continuousOn_partialT hT (contDiffOn_uncurry_neg hk₂₁)
        · simpa [semiExplicitMatrixK] using continuousOn_partialT hT (contDiffOn_uncurry_neg hk₂₂)
      · rw [Matrix.isUnit_iff_isUnit_det]
        have hdet : (Matrix.of fun i j : Fin 2 ↦
            if i ∈ ({(1 : Fin 2)} : Finset (Fin 2)) then
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) * semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂ t t) i j
            else ((1 : Matrix (Fin 2) (Fin 2) ℝ) * semiExplicitMatrixA t) i j).det =
              -k₂₂ t t := by simp [Matrix.det_fin_two, semiExplicitMatrixA, semiExplicitMatrixK]
        rw [hdet, isUnit_iff_ne_zero, neg_ne_zero]
        exact abs_pos.mp (lt_of_lt_of_le hk₀_pos (hk₀ t ht))
  refine ⟨hred1, fun n hn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact (hnot0 hn).elim
  · exact hpos

/-- Canonical index-$2$ kernel matrix ($k^{11} = 0$, $k^{12} = 1$, $k^{21} = 1$, $k^{22} = 0$)
violating the index-$1$ diagonal condition $k^{22}(t, t) \ne 0$. -/
def indexTwoMatrixK : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  semiExplicitMatrixK (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)

theorem indexTwoMatrixK_def :
    indexTwoMatrixK =
      semiExplicitMatrixK (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by rfl

/-- For $T > 0$, `(semiExplicitMatrixA, indexTwoMatrixK)` does not have differential index $0$. -/
theorem not_hasIAEIndex_zero_indexTwoMatrixK {T : ℝ} (hT : 0 < T) :
    ¬ HasIAEIndex T semiExplicitMatrixA indexTwoMatrixK 0 :=
  fun h0 ↦ not_isUnit_semiExplicitMatrixA 0 (h0.1.2.2 0 ⟨le_rfl, hT.le⟩)

private lemma not_iaeReducibleInSteps_one_indexTwoMatrixK {T : ℝ} (hT : 0 < T) :
    ¬ IAEReducibleInSteps T semiExplicitMatrixA indexTwoMatrixK 1 := by
  rw [iaeReducibleInSteps_succ]
  rintro ⟨E, S, -, -, -, hzero, -, hred0⟩
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hunit := hred0.2.2 0 ht0
  have hcol1 : ∀ i : Fin 2,
      (if i ∈ S then (E 0 * indexTwoMatrixK 0 0) i 1 else (E 0 * semiExplicitMatrixA 0) i 1) =
        0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      have hEi0 : E 0 i 0 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, semiExplicitMatrixA] using hzero 0 ht0 i hi 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, indexTwoMatrixK, semiExplicitMatrixK, hEi0]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
      simp [Matrix.mul_apply, Fin.sum_univ_two, semiExplicitMatrixA]
  have hdet0 : (Matrix.of fun i j : Fin 2 ↦
      if i ∈ S then (E 0 * indexTwoMatrixK 0 0) i j else (E 0 * semiExplicitMatrixA 0) i j).det =
        0 := by
    rw [Matrix.det_fin_two]; dsimp only [Matrix.of_apply]; rw [hcol1 0, hcol1 1]; ring
  rw [Matrix.isUnit_iff_isUnit_det] at hunit
  exact not_isUnit_zero (hdet0 ▸ hunit)

/-- For $T > 0$, `(semiExplicitMatrixA, indexTwoMatrixK)` does not have differential index $1$. -/
theorem not_hasIAEIndex_one_indexTwoMatrixK {T : ℝ} (hT : 0 < T) :
    ¬ HasIAEIndex T semiExplicitMatrixA indexTwoMatrixK 1 :=
  fun h1 ↦ not_iaeReducibleInSteps_one_indexTwoMatrixK hT h1.1

/-- For $T > 0$, `(semiExplicitMatrixA, indexTwoMatrixK)` has exact differential index $2$. -/
theorem hasIAEIndex_two_indexTwoMatrixK {T : ℝ} (hT : 0 < T) :
    HasIAEIndex T semiExplicitMatrixA indexTwoMatrixK 2 := by
  have hnot0 : ¬ IAEReducibleInSteps T semiExplicitMatrixA indexTwoMatrixK 0 :=
    fun h0 ↦ not_isUnit_semiExplicitMatrixA 0 (h0.2.2 0 ⟨le_rfl, hT.le⟩)
  have hnot1 := not_iaeReducibleInSteps_one_indexTwoMatrixK hT
  have hpart_const : ∀ c t s, partialT T (fun _ _ ↦ c) t s = 0 := by
    intro c t s
    by_cases hts : (t, s) ∈ iaeTriangle T
    · have hdc : HasFDerivAt (Function.uncurry fun _ _ : ℝ ↦ c) (0 : ℝ × ℝ →L[ℝ] ℝ) (t, s) :=
        hasFDerivAt_const c (t, s)
      rw [partialT_eq_of_hasFDerivAt hT hts hdc]; simp
    · rw [partialT_apply, fderivWithin_zero_of_notMem_closure
        (fun hc ↦ hts ((isClosed_iaeTriangle T).closure_eq ▸ hc))]; simp
  have hc_const : ∀ c : ℝ,
      ContDiffOn ℝ 1 (Function.uncurry fun _ _ : ℝ ↦ c) (iaeTriangle T) := fun _ ↦ contDiffOn_const
  have hred2 : IAEReducibleInSteps T semiExplicitMatrixA indexTwoMatrixK 2 := by
    rw [iaeReducibleInSteps_succ]
    refine ⟨fun _ ↦ 1, {(1 : Fin 2)}, continuousOn_const, fun _ _ ↦ isUnit_one,
      Finset.singleton_nonempty _, ?_, ?_, ?_⟩
    · intro t _ i hi j; rw [Finset.mem_singleton] at hi; subst hi
      fin_cases j <;> simp [semiExplicitMatrixA]
    · intro i hi j; rw [Finset.mem_singleton] at hi; subst hi
      fin_cases j
      · simpa [indexTwoMatrixK, semiExplicitMatrixK] using hc_const (-1)
      · simpa [indexTwoMatrixK, semiExplicitMatrixK] using hc_const 0
    · have hA1 : (fun t : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
          if i ∈ ({(1 : Fin 2)} : Finset (Fin 2)) then
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) * indexTwoMatrixK t t) i j
          else ((1 : Matrix (Fin 2) (Fin 2) ℝ) * semiExplicitMatrixA t) i j) =
          fun _ ↦ Matrix.of ![![1, 0], ![-1, 0]] := by
        ext t i j; fin_cases i <;> fin_cases j <;>
          simp [semiExplicitMatrixA, indexTwoMatrixK, semiExplicitMatrixK]
      have hk1 : (fun t s : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
          if i ∈ ({(1 : Fin 2)} : Finset (Fin 2)) then
            partialT T (fun τ σ ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) * indexTwoMatrixK τ σ) i j) t s
          else ((1 : Matrix (Fin 2) (Fin 2) ℝ) * indexTwoMatrixK t s) i j) =
          fun _ _ ↦ Matrix.of ![![0, -1], ![0, 0]] := by
        ext t s i j; fin_cases i <;> fin_cases j <;>
          simp [indexTwoMatrixK, semiExplicitMatrixK, hpart_const]
      rw [hA1, hk1, iaeReducibleInSteps_succ]
      let E₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
      have hE₂_unit : IsUnit E₂ := by
        rw [Matrix.isUnit_iff_isUnit_det]; simp [E₂, Matrix.det_fin_two]
      refine ⟨fun _ ↦ E₂, {(1 : Fin 2)}, continuousOn_const, fun _ _ ↦ hE₂_unit,
        Finset.singleton_nonempty _, ?_, ?_, ?_⟩
      · intro t _ i hi j; rw [Finset.mem_singleton] at hi; subst hi
        fin_cases j <;> simp [E₂, Matrix.mul_apply, Fin.sum_univ_two]
      · intro i hi j; rw [Finset.mem_singleton] at hi; subst hi
        fin_cases j
        · simpa [E₂, Matrix.mul_apply, Fin.sum_univ_two] using hc_const 0
        · simpa [E₂, Matrix.mul_apply, Fin.sum_univ_two] using hc_const (-1)
      · have hA2 : (fun _ : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
            if i ∈ ({(1 : Fin 2)} : Finset (Fin 2)) then
              (E₂ * Matrix.of ![![(0 : ℝ), -1], ![0, 0]]) i j
            else (E₂ * Matrix.of ![![(1 : ℝ), 0], ![-1, 0]]) i j) =
            fun _ ↦ Matrix.of ![![1, 0], ![0, -1]] := by
          ext t i j; fin_cases i <;> fin_cases j <;>
            simp [E₂, Matrix.mul_apply, Fin.sum_univ_two]
        have hk2 : (fun t s : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
            if i ∈ ({(1 : Fin 2)} : Finset (Fin 2)) then
              partialT T (fun _ _ ↦ (E₂ * Matrix.of ![![(0 : ℝ), -1], ![0, 0]]) i j) t s
            else (E₂ * Matrix.of ![![(0 : ℝ), -1], ![0, 0]]) i j) =
            fun _ _ ↦ Matrix.of ![![0, -1], ![0, 0]] := by
          ext t s i j; fin_cases i <;> fin_cases j <;>
            simp [E₂, Matrix.mul_apply, Fin.sum_univ_two, hpart_const]
        rw [hA2, hk2, iaeReducibleInSteps_zero]
        refine ⟨continuousOn_const, fun i j ↦ ?_, fun _ _ ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> exact continuousOn_const
        · rw [Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two]
  refine ⟨hred2, fun n hn ↦ ?_⟩
  match n with
  | 0 => exact (hnot0 hn).elim
  | 1 => exact (hnot1 hn).elim
  | _ + 2 => omega

/-! ### 3. Semi-Explicit System, Direct Operator, Indirect & Substituted Volterra Reductions -/

/-- Continuous solution pair $(x, y)$ on $[0, T]$ of the semi-explicit coupled linear IAE. -/
def IsSemiExplicitIAESolution (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ x y : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, x t = f₁ t + ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) ∧
    (∀ t ∈ Icc 0 T, 0 = f₂ t + ∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s))

theorem isSemiExplicitIAESolution_def (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ x y : ℝ → ℝ) :
    IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y =
      (ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x t = f₁ t + ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) ∧
        (∀ t ∈ Icc 0 T, 0 = f₂ t + ∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s))) := by rfl

@[simp, grind =]
theorem isSemiExplicitIAESolution_iff {T : ℝ} {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ x y : ℝ → ℝ} :
    IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x t = f₁ t + ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) ∧
        (∀ t ∈ Icc 0 T, 0 = f₂ t + ∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s)) := by rfl

/-- Compatibility condition at $t = 0$: any solution of the semi-explicit IAE on $[0, T]$
($T \ge 0$) requires $f_2(0) = 0$. -/
theorem IsSemiExplicitIAESolution.f₂_zero_eq_zero {T : ℝ} (hT : 0 ≤ T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ}
    (hsol : IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y) :
    f₂ 0 = 0 := by
  simpa using (hsol.2.2.2 0 ⟨le_rfl, hT⟩).symm

/-- Equivalence between `IsSemiExplicitIAESolution` and `IsLinearIAESolution` for
`(semiExplicitMatrixA, semiExplicitMatrixK)`. -/
theorem isSemiExplicitIAESolution_iff_isLinearIAESolution {T : ℝ}
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ} :
    IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      IsLinearIAESolution T semiExplicitMatrixA (semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂)
        (fun t ↦ ![f₁ t, f₂ t]) (fun t ↦ ![x t, y t]) := by
  have hcont : ContinuousOn (fun t ↦ ![x t, y t]) (Icc 0 T) ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) := by
    rw [continuousOn_pi]
    exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
      fun ⟨hx, hy⟩ i ↦ by fin_cases i <;> simpa⟩
  have hint0 : ∀ t, (∫ s in (0 : ℝ)..t,
      (semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂ t s *ᵥ ![x s, y s]) 0) =
      -∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) := fun t ↦ by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [semiExplicitMatrixK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hint1 : ∀ t, (∫ s in (0 : ℝ)..t,
      (semiExplicitMatrixK k₁₁ k₁₂ k₂₁ k₂₂ t s *ᵥ ![x s, y s]) 1) =
      -∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s) := fun t ↦ by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [semiExplicitMatrixK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA0 : ∀ t, (semiExplicitMatrixA t *ᵥ ![x t, y t]) 0 = x t := fun t ↦ by
    simp [semiExplicitMatrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA1 : ∀ t, (semiExplicitMatrixA t *ᵥ ![x t, y t]) 1 = 0 := fun t ↦ by
    simp [semiExplicitMatrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [IsSemiExplicitIAESolution, IsLinearIAESolution, hcont]
  refine ⟨fun ⟨hx, hy, h1, h2⟩ ↦ ⟨⟨hx, hy⟩, fun t ht i ↦ ?_⟩,
    fun ⟨⟨hx, hy⟩, h⟩ ↦ ⟨hx, hy, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · fin_cases i
    · have ha := h1 t ht; rw [Fin.zero_eta, hA0, hint0]; dsimp; linarith
    · have hb := h2 t ht; rw [Fin.mk_one, hA1, hint1]; dsimp; linarith
  · have h0 := h t ht 0; rw [hA0, hint0] at h0; dsimp at h0; linarith
  · have h1 := h t ht 1; rw [hA1, hint1] at h1; dsimp at h1; linarith

/-- The direct integral-algebraic operator $\mathcal{K}$ acting on $(x, y)$ at $t \in [0, T]$. -/
noncomputable def iaeDirectOp (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (x t - ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s),
   -∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s))

theorem iaeDirectOp_def (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) :
    iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂ x y = fun t ↦
      (x t - ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s),
       -∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s)) := by rfl

@[grind =]
theorem iaeDirectOp_apply (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂ x y t =
      (x t - ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s),
       -∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s)) := by rfl

@[simp, grind =]
theorem iaeDirectOp_fst (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂ x y t).1 =
      x t - ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) := by rfl

@[simp, grind =]
theorem iaeDirectOp_snd (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂ x y t).2 =
      -∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s) := by rfl

/-- Solving the semi-explicit IAE on $[0, T]$ is equivalent to continuity of $(x, y)$ and
$\mathcal{K}(x, y)(t) = (f_1(t), f_2(t))$ for all $t \in [0, T]$. -/
theorem isSemiExplicitIAESolution_iff_iaeDirectOp {T : ℝ}
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ} :
    IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂ x y t = (f₁ t, f₂ t) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨h1, h2⟩ t ht ↦ Prod.ext
    (by have := h1 t ht; simp [iaeDirectOp]; linarith)
    (by have := h2 t ht; simp [iaeDirectOp]; linarith), fun h ↦
    ⟨fun t ht ↦ by have := congr_arg Prod.fst (h t ht); simp [iaeDirectOp] at this; linarith,
     fun t ht ↦ by have := congr_arg Prod.snd (h t ht); simp [iaeDirectOp] at this; linarith⟩⟩

/-- Continuous solution pair $(x, y)$ of the indirect (differentiated) system on $[0, T]$. -/
def IsIndirectVolterraSolution (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ x y : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, x t = f₁ t + ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) ∧
    (∀ t ∈ Icc 0 T,
      y t = -derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * x t -
        ∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * y s))

theorem isIndirectVolterraSolution_def (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ x y : ℝ → ℝ) :
    IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y =
      (ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x t = f₁ t + ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) ∧
        (∀ t ∈ Icc 0 T,
          y t = -derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * x t -
            ∫ s in (0 : ℝ)..t,
              ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
               (1 / k₂₂ t t) * partialT T k₂₂ t s * y s))) := by rfl

@[simp, grind =]
theorem isIndirectVolterraSolution_iff {T : ℝ} {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ x y : ℝ → ℝ} :
    IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x t = f₁ t + ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) ∧
        (∀ t ∈ Icc 0 T,
          y t = -derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * x t -
            ∫ s in (0 : ℝ)..t,
              ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
               (1 / k₂₂ t t) * partialT T k₂₂ t s * y s)) := by rfl

/-- First component $F_1(t) = f_1(t)$ of the right-hand side of $(I - K)x = F$. -/
noncomputable def infRHS1 (f₁ : ℝ → ℝ) (t : ℝ) : ℝ := f₁ t

theorem infRHS1_def (f₁ : ℝ → ℝ) : infRHS1 f₁ = f₁ := by rfl

@[simp, grind =]
theorem infRHS1_apply (f₁ : ℝ → ℝ) (t : ℝ) : infRHS1 f₁ t = f₁ t := by rfl

/-- Second component $F_2(t)$ of the right-hand side of $(I - K)x = F$. -/
noncomputable def infRHS2 (T : ℝ) (k₂₁ k₂₂ : ℝ → ℝ → ℝ) (f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * f₁ t

theorem infRHS2_def (T : ℝ) (k₂₁ k₂₂ : ℝ → ℝ → ℝ) (f₁ f₂ : ℝ → ℝ) :
    infRHS2 T k₂₁ k₂₂ f₁ f₂ = fun t ↦
      -derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * f₁ t := by rfl

@[simp, grind =]
theorem infRHS2_apply (T : ℝ) (k₂₁ k₂₂ : ℝ → ℝ → ℝ) (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    infRHS2 T k₂₁ k₂₂ f₁ f₂ t =
      -derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * f₁ t := by rfl

/-- Causal extension $K^{11}(t, s) = \mathbf{1}_{\{s \le t\}} k^{11}(t, s)$. -/
noncomputable def infKernel11 (k₁₁ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := if s ≤ t then k₁₁ t s else 0

theorem infKernel11_def (k₁₁ : ℝ → ℝ → ℝ) :
    infKernel11 k₁₁ = fun t s ↦ if s ≤ t then k₁₁ t s else 0 := by rfl

@[simp, grind =]
theorem infKernel11_apply (k₁₁ : ℝ → ℝ → ℝ) (t s : ℝ) :
    infKernel11 k₁₁ t s = if s ≤ t then k₁₁ t s else 0 := by rfl

/-- Causal extension $K^{12}(t, s) = \mathbf{1}_{\{s \le t\}} k^{12}(t, s)$. -/
noncomputable def infKernel12 (k₁₂ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := if s ≤ t then k₁₂ t s else 0

theorem infKernel12_def (k₁₂ : ℝ → ℝ → ℝ) :
    infKernel12 k₁₂ = fun t s ↦ if s ≤ t then k₁₂ t s else 0 := by rfl

@[simp, grind =]
theorem infKernel12_apply (k₁₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    infKernel12 k₁₂ t s = if s ≤ t then k₁₂ t s else 0 := by rfl

/-- Substituted causal kernel $K^{21}(t, s)$. -/
noncomputable def infKernel21 (T : ℝ) (k₁₁ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s else 0

theorem infKernel21_def (T : ℝ) (k₁₁ k₂₁ k₂₂ : ℝ → ℝ → ℝ) :
    infKernel21 T k₁₁ k₂₁ k₂₂ = fun t s ↦
      if s ≤ t then -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s else 0 := by
  rfl

@[simp, grind =]
theorem infKernel21_apply (T : ℝ) (k₁₁ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    infKernel21 T k₁₁ k₂₁ k₂₂ t s =
      if s ≤ t then -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s else 0 := by
  rfl

/-- Substituted causal kernel $K^{22}(t, s)$. -/
noncomputable def infKernel22 (T : ℝ) (k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s else 0

theorem infKernel22_def (T : ℝ) (k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) :
    infKernel22 T k₁₂ k₂₁ k₂₂ = fun t s ↦
      if s ≤ t then -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s else 0 := by
  rfl

@[simp, grind =]
theorem infKernel22_apply (T : ℝ) (k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    infKernel22 T k₁₂ k₂₁ k₂₂ t s =
      if s ≤ t then -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s else 0 := by
  rfl

/-- Continuous solution pair $(x, y)$ on $[0, T]$ of $(I - K)(x, y) = (F_1, F_2)$. -/
def IsSubstitutedVolterraSolution (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ x y : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T,
      x t - (∫ s in (0 : ℝ)..T,
        (infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s)) = infRHS1 f₁ t) ∧
    (∀ t ∈ Icc 0 T,
      y t - (∫ s in (0 : ℝ)..T,
        (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
          infRHS2 T k₂₁ k₂₂ f₁ f₂ t)

theorem isSubstitutedVolterraSolution_def (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ x y : ℝ → ℝ) :
    IsSubstitutedVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y =
      (ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T,
          x t - (∫ s in (0 : ℝ)..T,
            (infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s)) = infRHS1 f₁ t) ∧
        (∀ t ∈ Icc 0 T,
          y t - (∫ s in (0 : ℝ)..T,
            (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
              infRHS2 T k₂₁ k₂₂ f₁ f₂ t)) := by rfl

@[simp, grind =]
theorem isSubstitutedVolterraSolution_iff {T : ℝ} {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ x y : ℝ → ℝ} :
    IsSubstitutedVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T,
          x t - (∫ s in (0 : ℝ)..T,
            (infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s)) = infRHS1 f₁ t) ∧
        (∀ t ∈ Icc 0 T,
          y t - (∫ s in (0 : ℝ)..T,
            (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
              infRHS2 T k₂₁ k₂₂ f₁ f₂ t) := by rfl

private lemma integral_zero_to_T_causal {T t : ℝ} (ht : t ∈ Icc 0 T)
    {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 t))
    (hle : ∀ s ∈ Ioc 0 t, h s = g s) (hgt : ∀ s ∈ Ioc t T, h s = 0) :
    (∫ s in (0 : ℝ)..T, h s) = ∫ s in (0 : ℝ)..t, g s := by
  have hi_left : IntervalIntegrable h MeasureTheory.volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (((hg.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs ↦ (hle s hs).symm) measurableSet_Ioc)
  have hi_right : IntervalIntegrable h MeasureTheory.volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
      ((MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
        (s := Ioc t T)).congr_fun (fun s hs ↦ (hgt s hs).symm) measurableSet_Ioc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
  have h1 : (∫ s in (0 : ℝ)..t, h s) = ∫ s in (0 : ℝ)..t, g s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hle
  have h2 : (∫ s in t..T, h s) = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    exact (MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hgt).trans
      (MeasureTheory.integral_zero ℝ ℝ)
  rw [h1, h2, add_zero]

private lemma integral_infKernel_row1 {T : ℝ} {k₁₁ k₁₂ : ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..T, (infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s)) =
      ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) :=
  integral_zero_to_T_causal ht
    ((continuousOn_slice_mul hk₁₁ hx ht).add (continuousOn_slice_mul hk₁₂ hy ht))
    (fun _ hs ↦ by simp [infKernel11, infKernel12, hs.2])
    (fun _ hs ↦ by simp [infKernel11, infKernel12, not_le.mpr hs.1])

private lemma integral_infKernel_row2_trunc {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..T,
      (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
      ∫ s in (0 : ℝ)..t,
        ((-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) * x s +
         (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) * y s) := by
  have ha := ((continuousOn_slice_mul hk₁₁ hx ht).const_mul (-(k₂₁ t t / k₂₂ t t))).sub
    ((continuousOn_slice_mul (continuousOn_partialT hT hk₂₁) hx ht).const_mul (1 / k₂₂ t t))
  have hb := ((continuousOn_slice_mul hk₁₂ hy ht).const_mul (-(k₂₁ t t / k₂₂ t t))).sub
    ((continuousOn_slice_mul (continuousOn_partialT hT hk₂₂) hy ht).const_mul (1 / k₂₂ t t))
  exact integral_zero_to_T_causal ht ((ha.add hb).congr fun _ _ ↦ by dsimp; ring)
    (fun _ hs ↦ by simp [infKernel21, infKernel22, hs.2])
    (fun _ hs ↦ by simp [infKernel21, infKernel22, not_le.mpr hs.1])

/-- **Equivalence of the indirect system and the substituted Fredholm--Volterra system.** -/
theorem isIndirectVolterraSolution_iff_isSubstitutedVolterraSolution {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      IsSubstitutedVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y := by
  have hp₂₁ := continuousOn_partialT hT hk₂₁
  have hp₂₂ := continuousOn_partialT hT hk₂₂
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  have hrow2 : ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..T,
        (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
        -(k₂₁ t t / k₂₂ t t) * (∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) -
          ∫ s in (0 : ℝ)..t,
            ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
             (1 / k₂₂ t t) * partialT T k₂₂ t s * y s) := by
    intro t ht
    rw [integral_infKernel_row2_trunc hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hx hy ht]
    have hc1 := ((continuousOn_slice_mul hk₁₁ hx ht).add
      (continuousOn_slice_mul hk₁₂ hy ht)).const_mul (-(k₂₁ t t / k₂₂ t t))
    have hc2 := ((continuousOn_slice_mul hp₂₁ hx ht).const_mul (1 / k₂₂ t t)).add
      ((continuousOn_slice_mul hp₂₂ hy ht).const_mul (1 / k₂₂ t t))
    have hi1 : IntervalIntegrable
        (fun s ↦ -(k₂₁ t t / k₂₂ t t) * (k₁₁ t s * x s + k₁₂ t s * y s))
        MeasureTheory.volume 0 t :=
      (hc1.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun s ↦ (1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
          (1 / k₂₂ t t) * partialT T k₂₂ t s * y s)
        MeasureTheory.volume 0 t :=
      ((hc2.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
        (μ := MeasureTheory.volume)).congr fun _ _ ↦ by dsimp only [Pi.add_apply]; ring
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [integral_infKernel_row1 hk₁₁ hk₁₂ hx hy ht, infRHS1_apply]; linarith [h1 t ht]
    · have hdiv_ok : k₂₂ t t * (1 / k₂₂ t t) = 1 := mul_one_div_cancel (hk₂₂_ne t ht)
      have hmul : (k₂₁ t t / k₂₂ t t) * x t = (k₂₁ t t / k₂₂ t t) * f₁ t +
          (k₂₁ t t / k₂₂ t t) * ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) := by
        rw [h1 t ht, mul_add]
      rw [hrow2 t ht, infRHS2_apply]; linarith [hmul, h2 t ht, hdiv_ok]
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht1 := h1 t ht
      rw [integral_infKernel_row1 hk₁₁ hk₁₂ hx hy ht, infRHS1_apply] at ht1; linarith
    · have hdiv_ok : k₂₂ t t * (1 / k₂₂ t t) = 1 := mul_one_div_cancel (hk₂₂_ne t ht)
      have hx_eq : x t = f₁ t + ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) := by
        have ht1 := h1 t ht
        rw [integral_infKernel_row1 hk₁₁ hk₁₂ hx hy ht, infRHS1_apply] at ht1; linarith
      have hy_eq := h2 t ht; rw [hrow2 t ht, infRHS2_apply] at hy_eq
      have hmul : (k₂₁ t t / k₂₂ t t) * x t = (k₂₁ t t / k₂₂ t t) * f₁ t +
          (k₂₁ t t / k₂₂ t t) * ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) := by
        rw [hx_eq, mul_add]
      linarith [hmul, hy_eq, hdiv_ok]

/-- **Equivalence of the semi-explicit IAE and the indirect Volterra system.** -/
theorem isSemiExplicitIAESolution_iff_isIndirectVolterraSolution {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ}
    (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y := by
  have hp₂₁ := continuousOn_partialT hT hk₂₁
  have hp₂₂ := continuousOn_partialT hT hk₂₂
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ and_congr_right fun _ ↦ ?_
  set G : ℝ → ℝ := fun τ ↦
    (f₂ τ + ∫ s in (0 : ℝ)..τ, k₂₁ τ s * x s) + ∫ s in (0 : ℝ)..τ, k₂₂ τ s * y s
  set G' : ℝ → ℝ := fun τ ↦
    derivWithin f₂ (Icc 0 T) τ +
      (k₂₁ τ τ * x τ + ∫ s in (0 : ℝ)..τ, partialT T k₂₁ τ s * x s) +
      (k₂₂ τ τ * y τ + ∫ s in (0 : ℝ)..τ, partialT T k₂₂ τ s * y s)
  have hG_eq : ∀ t ∈ Icc 0 T,
      f₂ t + (∫ s in (0 : ℝ)..t, (k₂₁ t s * x s + k₂₂ t s * y s)) = G t := fun t ht ↦ by
    rw [intervalIntegral.integral_add
      (intervalIntegrable_slice_mul hk₂₁.continuousOn hx ht ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩)
      (intervalIntegrable_slice_mul hk₂₂.continuousOn hy ht ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩),
      ← add_assoc]
  have hG_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (G' t) (Icc 0 T) t := fun t ht ↦
    (((hf₂.differentiableOn one_ne_zero t ht).hasDerivWithinAt).add
      (hasDerivWithinAt_volterra_triangle hT hk₂₁ hx ht)).add
      (hasDerivWithinAt_volterra_triangle hT hk₂₂ hy ht)
  have hG'_iff : ∀ t ∈ Icc 0 T,
      G' t = 0 ↔
        y t = -derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * x t -
          ∫ s in (0 : ℝ)..t,
            ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
             (1 / k₂₂ t t) * partialT T k₂₂ t s * y s) := by
    intro t ht
    have hne := hk₂₂_ne t ht
    have hi1 := (intervalIntegrable_slice_mul hp₂₁ hx ht ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).const_mul
      (1 / k₂₂ t t)
    have hi2 := (intervalIntegrable_slice_mul hp₂₂ hy ht ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).const_mul
      (1 / k₂₂ t t)
    have hint_div : (∫ s in (0 : ℝ)..t,
        ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
         (1 / k₂₂ t t) * partialT T k₂₂ t s * y s)) =
        (1 / k₂₂ t t) * (∫ s in (0 : ℝ)..t, partialT T k₂₁ t s * x s) +
          (1 / k₂₂ t t) * (∫ s in (0 : ℝ)..t, partialT T k₂₂ t s * y s) := by
      have hcongr : (∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * y s)) =
          ∫ s in (0 : ℝ)..t,
            ((1 / k₂₂ t t) * (partialT T k₂₁ t s * x s) +
             (1 / k₂₂ t t) * (partialT T k₂₂ t s * y s)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hint_div]; dsimp only [G']
    refine ⟨fun h0 ↦ by field_simp; linarith, fun hy_eq ↦ ?_⟩
    have hmul := congr_arg (k₂₂ t t * ·) hy_eq
    have hsimp : k₂₂ t t * (-derivWithin f₂ (Icc 0 T) t / k₂₂ t t - (k₂₁ t t / k₂₂ t t) * x t -
        ((1 / k₂₂ t t) * (∫ s in (0 : ℝ)..t, partialT T k₂₁ t s * x s) +
         (1 / k₂₂ t t) * (∫ s in (0 : ℝ)..t, partialT T k₂₂ t s * y s))) =
        -derivWithin f₂ (Icc 0 T) t - k₂₁ t t * x t -
          (∫ s in (0 : ℝ)..t, partialT T k₂₁ t s * x s) -
          (∫ s in (0 : ℝ)..t, partialT T k₂₂ t s * y s) := by field_simp; ring
    rw [hsimp] at hmul; linarith
  constructor
  · intro hzero t ht
    rw [← hG'_iff t ht]
    have hG_zero_on : ∀ τ ∈ Icc 0 T, G τ = 0 := fun τ hτ ↦ by
      rw [← hG_eq τ hτ]; exact (hzero τ hτ).symm
    exact (uniqueDiffOn_Icc hT t ht).eq_deriv (Icc 0 T) (hG_deriv t ht)
      ((hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr hG_zero_on (hG_zero_on t ht))
  · intro hind t ht
    rw [hG_eq t ht]
    have hfderiv0 : ∀ τ ∈ Icc 0 T, fderivWithin ℝ G (Icc 0 T) τ = 0 := by
      intro τ hτ
      have hd0 : HasDerivWithinAt G 0 (Icc 0 T) τ :=
        (hG'_iff τ hτ).mpr (hind τ hτ) ▸ hG_deriv τ hτ
      simpa using hd0.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT τ hτ)
    have hconst := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (fun τ hτ ↦ (hG_deriv τ hτ).differentiableWithinAt) hfderiv0 ⟨le_rfl, hT.le⟩ ht
    have hG0 : G 0 = 0 := by simp [G, hf₂0]
    rw [← hconst, hG0]

/-- Equivalence between the semi-explicit index-$1$ IAE and $(I - K)(x, y) = (F_1, F_2)$. -/
theorem isSemiExplicitIAESolution_iff_isSubstitutedVolterraSolution {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ}
    (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ↔
      IsSubstitutedVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y :=
  (isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT hf₂ hf₂0 hk₂₁ hk₂₂ hk₂₂_ne).trans
    (isIndirectVolterraSolution_iff_isSubstitutedVolterraSolution hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)

/-! ### 4. Global Unique Continuous Solvability via Banach-Space Volterra Theory -/

private noncomputable def mat2ProdCLM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  a • (ContinuousLinearMap.inl ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ ℝ ℝ) +
    b • (ContinuousLinearMap.inl ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ ℝ) +
    c • (ContinuousLinearMap.inr ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ ℝ ℝ) +
    d • (ContinuousLinearMap.inr ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma mat2ProdCLM_fst (a b c d : ℝ) (p : ℝ × ℝ) :
    (mat2ProdCLM a b c d p).1 = a * p.1 + b * p.2 := by simp [mat2ProdCLM]

private lemma mat2ProdCLM_snd (a b c d : ℝ) (p : ℝ × ℝ) :
    (mat2ProdCLM a b c d p).2 = c * p.1 + d * p.2 := by simp [mat2ProdCLM]

private lemma continuousOn_mat2ProdCLM {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b c d : X → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hc : ContinuousOn c s) (hd : ContinuousOn d s) :
    ContinuousOn (fun x ↦ mat2ProdCLM (a x) (b x) (c x) (d x)) s :=
  (((ha.smul continuousOn_const).add (hb.smul continuousOn_const)).add
    (hc.smul continuousOn_const)).add (hd.smul continuousOn_const)

private lemma continuousOn_clamp_triangle {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ q p.1 (min p.2 p.1)) (Icc 0 T ×ˢ Icc 0 T) :=
  hq.comp (continuous_fst.prodMk (continuous_snd.min continuous_fst)).continuousOn
    fun _ hp ↦ clamp_mem_iaeTriangle (mem_prod.mp hp).1 (mem_prod.mp hp).2

private noncomputable def clampedInfKernelCLM (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (t s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  mat2ProdCLM (k₁₁ t (min s t)) (k₁₂ t (min s t))
    (-(k₂₁ t t / k₂₂ t t) * k₁₁ t (min s t) - (1 / k₂₂ t t) * partialT T k₂₁ t (min s t))
    (-(k₂₁ t t / k₂₂ t t) * k₁₂ t (min s t) - (1 / k₂₂ t t) * partialT T k₂₂ t (min s t))

private lemma clampedInfKernelCLM_fst_of_le (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    {t s : ℝ} (hst : s ≤ t) (p : ℝ × ℝ) :
    (clampedInfKernelCLM T k₁₁ k₁₂ k₂₁ k₂₂ t s p).1 = k₁₁ t s * p.1 + k₁₂ t s * p.2 := by
  rw [clampedInfKernelCLM, mat2ProdCLM_fst, min_eq_left hst]

private lemma clampedInfKernelCLM_snd_of_le (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    {t s : ℝ} (hst : s ≤ t) (p : ℝ × ℝ) :
    (clampedInfKernelCLM T k₁₁ k₁₂ k₂₁ k₂₂ t s p).2 =
      (-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) * p.1 +
      (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) * p.2 := by
  rw [clampedInfKernelCLM, mat2ProdCLM_snd, min_eq_left hst]

private lemma continuousOn_clampedInfKernelCLM {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    ContinuousOn (Function.uncurry (clampedInfKernelCLM T k₁₁ k₁₂ k₂₁ k₂₂))
      (Icc 0 T ×ˢ Icc 0 T) := by
  have hc11 := continuousOn_clamp_triangle hk₁₁
  have hc12 := continuousOn_clamp_triangle hk₁₂
  have hc_p21 := continuousOn_clamp_triangle (continuousOn_partialT hT hk₂₁)
  have hc_p22 := continuousOn_clamp_triangle (continuousOn_partialT hT hk₂₂)
  have hd21 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₁ p.1 p.1) (Icc 0 T ×ˢ Icc 0 T) :=
    hk₂₁.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ diag_mem_iaeTriangle (mem_prod.mp hp).1
  have hd22 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₂ p.1 p.1) (Icc 0 T ×ˢ Icc 0 T) :=
    hk₂₂.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ diag_mem_iaeTriangle (mem_prod.mp hp).1
  have hne22 : ∀ p ∈ Icc 0 T ×ˢ Icc 0 T, k₂₂ p.1 p.1 ≠ 0 :=
    fun _ hp ↦ hk₂₂_ne _ (mem_prod.mp hp).1
  have hrat : ContinuousOn (fun p : ℝ × ℝ ↦ -(k₂₁ p.1 p.1 / k₂₂ p.1 p.1))
      (Icc 0 T ×ˢ Icc 0 T) := (hd21.div hd22 hne22).neg
  have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / k₂₂ p.1 p.1) (Icc 0 T ×ˢ Icc 0 T) :=
    continuousOn_const.div hd22 hne22
  exact continuousOn_mat2ProdCLM hc11 hc12
    ((hrat.mul hc11).sub (hinv.mul hc_p21)) ((hrat.mul hc12).sub (hinv.mul hc_p22))

private lemma exists_unique_of_clamped_op {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (K : ℝ → ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hK_cont : ContinuousOn K.uncurry (Icc 0 T ×ˢ Icc 0 T))
    (hK_fst : ∀ t s, s ≤ t → ∀ p : ℝ × ℝ, (K t s p).1 = k₁₁ t s * p.1 + k₁₂ t s * p.2)
    (hK_snd : ∀ t s, s ≤ t → ∀ p : ℝ × ℝ, (K t s p).2 =
      (-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) * p.1 +
      (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) * p.2)
    (F : ℝ → ℝ × ℝ) (hF_cont : ContinuousOn F (Icc 0 T))
    (hF_eq : ∀ t, F t = (infRHS1 f₁ t, infRHS2 T k₂₁ k₂₂ f₁ f₂ t)) :
    ∃ x y : ℝ → ℝ,
      IsSubstitutedVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
        ∀ x' y' : ℝ → ℝ,
          IsSubstitutedVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
            EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T) := by
  have hbridge : ∀ x' y' : ℝ → ℝ,
      IsSubstitutedVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' ↔
        MeasureTheory.IsVolterraSecondKindSolutionOn K 0 T F (fun t ↦ (x' t, y' t)) := by
    intro x' y'
    have hcoord : ContinuousOn x' (Icc 0 T) → ContinuousOn y' (Icc 0 T) → ∀ t ∈ Icc 0 T,
        (MeasureTheory.volterraOp K 0 (fun s ↦ (x' s, y' s)) t).1 =
          (∫ s in (0 : ℝ)..T, (infKernel11 k₁₁ t s * x' s + infKernel12 k₁₂ t s * y' s)) ∧
        (MeasureTheory.volterraOp K 0 (fun s ↦ (x' s, y' s)) t).2 =
          ∫ s in (0 : ℝ)..T,
            (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x' s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y' s) := by
      intro hx' hy' t ht
      have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
      have hKt : ContinuousOn (K t) (Icc 0 T) :=
        hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩
      have hint := ((hKt.clm_apply (hx'.prodMk hy')).mono hsub).intervalIntegrable
        (μ := MeasureTheory.volume)
      refine ⟨?_, ?_⟩
      · rw [MeasureTheory.volterraOp_apply]
        have hf1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint).symm
        rw [ContinuousLinearMap.coe_fst'] at hf1
        rw [hf1, integral_infKernel_row1 hk₁₁ hk₁₂ hx' hy' ht]
        exact intervalIntegral.integral_congr fun s hs ↦
          hK_fst t s (uIcc_of_le ht.1 ▸ hs).2 (x' s, y' s)
      · rw [MeasureTheory.volterraOp_apply]
        have hf2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint).symm
        rw [ContinuousLinearMap.coe_snd'] at hf2
        rw [hf2, integral_infKernel_row2_trunc hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hx' hy' ht]
        exact intervalIntegral.integral_congr fun s hs ↦
          hK_snd t s (uIcc_of_le ht.1 ▸ hs).2 (x' s, y' s)
    rw [IsSubstitutedVolterraSolution, MeasureTheory.isVolterraSecondKindSolutionOn_iff]
    refine ⟨fun ⟨hx', hy', h1, h2⟩ ↦ ⟨hx'.prodMk hy', fun t ht ↦ ?_⟩, fun ⟨hxy', hv⟩ ↦ ?_⟩
    · obtain ⟨hfst, hsnd⟩ := hcoord hx' hy' t ht
      rw [hF_eq t]
      exact Prod.ext (by simpa [Prod.fst_sub, hfst] using h1 t ht)
        (by simpa [Prod.snd_sub, hsnd] using h2 t ht)
    · have hx' := continuous_fst.comp_continuousOn hxy'
      have hy' := continuous_snd.comp_continuousOn hxy'
      refine ⟨hx', hy', fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · obtain ⟨hfst, -⟩ := hcoord hx' hy' t ht
        have hv1 := congr_arg Prod.fst (hv t ht)
        rw [hF_eq t] at hv1
        simpa [Prod.fst_sub, hfst] using hv1
      · obtain ⟨-, hsnd⟩ := hcoord hx' hy' t ht
        have hv2 := congr_arg Prod.snd (hv t ht)
        rw [hF_eq t] at hv2
        simpa [Prod.snd_sub, hsnd] using hv2
  let u := MeasureTheory.volterraNeumannSolution K 0 F
  have hu_sol := MeasureTheory.isVolterraSecondKindSolutionOn_volterraNeumannSolution
    hT.le hK_cont hF_cont
  refine ⟨fun t ↦ (u t).1, fun t ↦ (u t).2,
    (hbridge (fun t ↦ (u t).1) (fun t ↦ (u t).2)).mpr hu_sol, fun x' y' hsol' ↦ ?_⟩
  have hv' := (hbridge x' y').mp hsol'
  exact ⟨fun t ht ↦ congr_arg Prod.fst (hv'.eq_volterraNeumannSolution hT.le hK_cont hF_cont ht),
    fun t ht ↦ congr_arg Prod.snd (hv'.eq_volterraNeumannSolution hT.le hK_cont hF_cont ht)⟩

/-- **Global existence and uniqueness for index-$1$ semi-explicit linear IAEs.**
Assume $T > 0$, $f_1 \in C([0, T])$, $f_2 \in C^1([0, T])$ with $f_2(0) = 0$,
$k^{11}, k^{12} \in C(\mathbb{D})$, $k^{21}, k^{22} \in C^1(\mathbb{D})$, and
$|k^{22}(t, t)| \ge k_0 > 0$ for all $t \in [0, T]$. Then there exists a continuous solution pair
$(x, y)$ of the semi-explicit IAE on $[0, T]$, and any continuous solution pair $(x', y')$ agrees
with $(x, y)$ everywhere on $[0, T]$. -/
theorem exists_unique_semiExplicitIAESolution {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T))
    (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_pos : ∃ k₀ > 0, ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ x y : ℝ → ℝ,
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
        ∀ x' y' : ℝ → ℝ,
          IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
            EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T) := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := hk₂₂_pos
  have hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0 :=
    fun t ht ↦ abs_pos.mp (lt_of_lt_of_le hk₀_pos (hk₀ t ht))
  have hF_cont : ContinuousOn (fun t ↦ (infRHS1 f₁ t, infRHS2 T k₂₁ k₂₂ f₁ f₂ t)) (Icc 0 T) := by
    have hdf₂ := hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have hd21 := hk₂₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
      fun _ ht ↦ diag_mem_iaeTriangle ht
    have hd22 := hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
      fun _ ht ↦ diag_mem_iaeTriangle ht
    exact hf₁.prodMk ((hdf₂.neg.div hd22 hk₂₂_ne).sub ((hd21.div hd22 hk₂₂_ne).mul hf₁))
  obtain ⟨x, y, hsub, huniq⟩ := exists_unique_of_clamped_op hT hk₁₁ hk₁₂ hk₂₁ hk₂₂
    (clampedInfKernelCLM T k₁₁ k₁₂ k₂₁ k₂₂)
    (continuousOn_clampedInfKernelCLM hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
    (fun _ _ hst p ↦ clampedInfKernelCLM_fst_of_le T k₁₁ k₁₂ k₂₁ k₂₂ hst p)
    (fun _ _ hst p ↦ clampedInfKernelCLM_snd_of_le T k₁₁ k₁₂ k₂₁ k₂₂ hst p)
    (fun t ↦ (infRHS1 f₁ t, infRHS2 T k₂₁ k₂₂ f₁ f₂ t)) hF_cont (fun _ ↦ rfl)
  have hiff := fun x' y' ↦ isSemiExplicitIAESolution_iff_isSubstitutedVolterraSolution
    hT hf₂ hf₂0 hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne (f₁ := f₁) (x := x') (y := y')
  exact ⟨x, y, (hiff x y).mpr hsub, fun x' y' hsol' ↦ huniq x' y' ((hiff x' y').mp hsol')⟩

end Papers.arxiv_1212_3802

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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.CompositionSubdiff
import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# First-Order Subdifferential Stationarity for the Exact Penalty Surrogate

Formalization under standard Lean axioms of Proposition 3.1 (first-order subdifferential
stationarity and uniqueness under strict convexity) in Section 3 of Hua Zhou and Kenneth Lange,
*Path Following in the Exact Penalty Method of Convex Programming* (`arXiv:1201.3593`).

## Main declarations

* `Papers.arxiv_1201_3593.IsPathStationaryFDeriv`, `Papers.arxiv_1201_3593.IsPathStationary`
* `Papers.arxiv_1201_3593.eq_affine_of_convexOn_of_concaveOn_of_hasFDerivAt`,
  `Papers.arxiv_1201_3593.affine_regularity_of_differentiableAt`
* `Papers.arxiv_1201_3593.isMinOn_penalized_iff_exists_isPathStationaryFDeriv`,
  `Papers.arxiv_1201_3593.isMinOn_penalized_iff_exists_isPathStationary`,
  `Papers.arxiv_1201_3593.eq_of_isMinOn_of_strictConvexOn`

## Source correspondence

Corresponds to `path-convprog.tex`, Section 3
(Proposition 3.1, Eqs. (4)–(5)).

-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Pointwise

namespace Papers.arxiv_1201_3593

/-! ### 1. First-Order Subdifferential Stationarity -/

section StationarityDefs

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Fréchet-derivative stationarity condition for the exact penalty surrogate at `(ρ, x)` with
coefficient families `s : ιEq → ℝ` and `t : ιIneq → ℝ`. -/
def IsPathStationaryFDeriv [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ) : Prop :=
  (∀ i, g i x < 0 → s i = -1) ∧
  (∀ i, g i x = 0 → s i ∈ Set.Icc (-1) 1) ∧
  (∀ i, 0 < g i x → s i = 1) ∧
  (∀ j, h j x < 0 → t j = 0) ∧
  (∀ j, h j x = 0 → t j ∈ Set.Icc 0 1) ∧
  (∀ j, 0 < h j x → t j = 1) ∧
  fderiv ℝ f x + ρ • (∑ i, s i • fderiv ℝ (g i) x) +
    ρ • (∑ j, t j • fderiv ℝ (h j) x) = 0

/-- Definitional unfolding of `IsPathStationaryFDeriv`. -/
theorem isPathStationaryFDeriv_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ) :
    IsPathStationaryFDeriv f g h ρ x s t =
      ((∀ i, g i x < 0 → s i = -1) ∧ (∀ i, g i x = 0 → s i ∈ Set.Icc (-1) 1) ∧
        (∀ i, 0 < g i x → s i = 1) ∧ (∀ j, h j x < 0 → t j = 0) ∧
        (∀ j, h j x = 0 → t j ∈ Set.Icc 0 1) ∧ (∀ j, 0 < h j x → t j = 1) ∧
        fderiv ℝ f x + ρ • (∑ i, s i • fderiv ℝ (g i) x) +
          ρ • (∑ j, t j • fderiv ℝ (h j) x) = 0) :=
  rfl

/-- Characterization of `IsPathStationaryFDeriv`. -/
@[simp, grind =]
theorem isPathStationaryFDeriv_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ) :
    IsPathStationaryFDeriv f g h ρ x s t ↔
      (∀ i, g i x < 0 → s i = -1) ∧ (∀ i, g i x = 0 → s i ∈ Set.Icc (-1) 1) ∧
      (∀ i, 0 < g i x → s i = 1) ∧ (∀ j, h j x < 0 → t j = 0) ∧
      (∀ j, h j x = 0 → t j ∈ Set.Icc 0 1) ∧ (∀ j, 0 < h j x → t j = 1) ∧
      fderiv ℝ f x + ρ • (∑ i, s i • fderiv ℝ (g i) x) +
        ρ • (∑ j, t j • fderiv ℝ (h j) x) = 0 :=
  Iff.rfl

/-- Gradient stationarity condition for the exact penalty surrogate at `(ρ, x)` on a complete
real inner product space. -/
def IsPathStationary [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ) : Prop :=
  (∀ i, g i x < 0 → s i = -1) ∧
  (∀ i, g i x = 0 → s i ∈ Set.Icc (-1) 1) ∧
  (∀ i, 0 < g i x → s i = 1) ∧
  (∀ j, h j x < 0 → t j = 0) ∧
  (∀ j, h j x = 0 → t j ∈ Set.Icc 0 1) ∧
  (∀ j, 0 < h j x → t j = 1) ∧
  gradient f x + ρ • (∑ i, s i • gradient (g i) x) +
    ρ • (∑ j, t j • gradient (h j) x) = 0

/-- Definitional unfolding of `IsPathStationary`. -/
theorem isPathStationary_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ) :
    IsPathStationary f g h ρ x s t =
      ((∀ i, g i x < 0 → s i = -1) ∧ (∀ i, g i x = 0 → s i ∈ Set.Icc (-1) 1) ∧
        (∀ i, 0 < g i x → s i = 1) ∧ (∀ j, h j x < 0 → t j = 0) ∧
        (∀ j, h j x = 0 → t j ∈ Set.Icc 0 1) ∧ (∀ j, 0 < h j x → t j = 1) ∧
        gradient f x + ρ • (∑ i, s i • gradient (g i) x) +
          ρ • (∑ j, t j • gradient (h j) x) = 0) :=
  rfl

/-- Characterization of `IsPathStationary`. -/
@[simp, grind =]
theorem isPathStationary_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ) :
    IsPathStationary f g h ρ x s t ↔
      (∀ i, g i x < 0 → s i = -1) ∧ (∀ i, g i x = 0 → s i ∈ Set.Icc (-1) 1) ∧
      (∀ i, 0 < g i x → s i = 1) ∧ (∀ j, h j x < 0 → t j = 0) ∧
      (∀ j, h j x = 0 → t j ∈ Set.Icc 0 1) ∧ (∀ j, 0 < h j x → t j = 1) ∧
      gradient f x + ρ • (∑ i, s i • gradient (g i) x) +
        ρ • (∑ j, t j • gradient (h j) x) = 0 :=
  Iff.rfl

/-- Equivalence between gradient stationarity `IsPathStationary` and Fréchet-derivative
stationarity `IsPathStationaryFDeriv`. -/
theorem isPathStationary_iff_isPathStationaryFDeriv
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ) :
    IsPathStationary f g h ρ x s t ↔ IsPathStationaryFDeriv f g h ρ x s t := by
  have heq : gradient f x + ρ • (∑ i, s i • gradient (g i) x) +
      ρ • (∑ j, t j • gradient (h j) x) = 0 ↔
      fderiv ℝ f x + ρ • (∑ i, s i • fderiv ℝ (g i) x) +
        ρ • (∑ j, t j • fderiv ℝ (h j) x) = 0 := by
    let e := InnerProductSpace.toDual ℝ E
    rw [← e.map_eq_zero_iff]
    simp only [map_add, map_smul, map_sum, toDual_gradient, e]
  simp only [isPathStationary_iff, isPathStationaryFDeriv_iff, heq]

end StationarityDefs

section AffineAndSubdifferentialHelpers

/-- Any function `g : E → ℝ` that is simultaneously convex and concave on `Set.univ` and
Fréchet differentiable at `x₀` is globally continuous affine: `g y = g x₀ + fderiv ℝ g x₀ (y - x₀)`.
-/
theorem eq_affine_of_convexOn_of_concaveOn_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {L : StrongDual ℝ E} {x₀ : E}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_conc : ConcaveOn ℝ Set.univ g)
    (hg_deriv : HasFDerivAt g L x₀) (y : E) :
    g y = g x₀ + L (y - x₀) := by
  have h1 := hg_conv.add_apply_sub_le_of_hasFDerivAt (mem_univ x₀) hg_deriv (mem_univ y)
  have h2 := hg_conc.neg.add_apply_sub_le_of_hasFDerivAt (mem_univ x₀) hg_deriv.neg (mem_univ y)
  simp only [Pi.neg_apply, neg_apply] at h2
  linarith

/-- An affine function differentiable at one point is globally `C^ω`, has constant Fréchet
derivative, and is globally convex in absolute value. -/
theorem affine_regularity_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x₀ : E}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_conc : ConcaveOn ℝ Set.univ g)
    (hg_diff : DifferentiableAt ℝ g x₀) :
    ContDiff ℝ (ω : ℕ∞ω) g ∧ (∀ y, fderiv ℝ g y = fderiv ℝ g x₀) ∧
      ConvexOn ℝ Set.univ (fun y ↦ |g y|) := by
  have hform : g = fun y ↦ fderiv ℝ g x₀ y + (g x₀ - fderiv ℝ g x₀ x₀) := funext fun y ↦ by
    have h := eq_affine_of_convexOn_of_concaveOn_of_hasFDerivAt hg_conv hg_conc
      hg_diff.hasFDerivAt y
    rw [map_sub] at h; linarith
  have hcont : ContDiff ℝ (ω : ℕ∞ω) g := by
    rw [hform]
    exact (fderiv ℝ g x₀).contDiff.add contDiff_const
  have hfderiv : ∀ y, fderiv ℝ g y = fderiv ℝ g x₀ := fun y ↦ by
    have h : HasFDerivAt (fun z ↦ fderiv ℝ g x₀ z + (g x₀ - fderiv ℝ g x₀ x₀))
        (fderiv ℝ g x₀) y :=
      (fderiv ℝ g x₀).hasFDerivAt.add_const _
    rw [← hform] at h
    exact h.fderiv
  have habs : ConvexOn ℝ Set.univ (fun y ↦ |g y|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have haff : g (a • x + b • y) = a * g x + b * g y :=
      (Convex.convexOn_and_concaveOn_iff convex_univ).1 ⟨hg_conv, hg_conc⟩
        x (mem_univ x) y (mem_univ y) a b ha hb hab
    change |g (a • x + b • y)| ≤ a * |g x| + b * |g y|
    rw [haff]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact ⟨hcont, hfderiv, habs⟩

/-- On a complete real inner product space, an affine function differentiable at `x₀` has constant
gradient everywhere. -/
theorem gradient_eq_of_affine
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → ℝ} {x₀ : E}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_conc : ConcaveOn ℝ Set.univ g)
    (hg_diff : DifferentiableAt ℝ g x₀) (y : E) :
    gradient g y = gradient g x₀ := by
  have hf := (affine_regularity_of_differentiableAt hg_conv hg_conc hg_diff).2.1 y
  exact (InnerProductSpace.toDual ℝ E).injective (by simp [hf])

private lemma subdifferential_coe_eq_singleton_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : StrongDual ℝ E} {x : E}
    (hconv : ConvexOn ℝ Set.univ φ) (hderiv : HasFDerivAt φ φ' x) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (φ z : EReal)) x = {φ'} := by
  ext ℓ
  rw [TauCeti.mem_subdifferential_coe_iff, mem_singleton_iff]
  constructor
  · intro hℓ; ext v
    have hline : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (φ' v) 0 := by
      have hg : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact (by simpa only [zero_smul, add_zero] using hderiv :
        HasFDerivAt φ φ' (x + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) hg
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hline
    have htend_pos : Tendsto (fun t : ℝ ↦ (φ (x + t • v) - φ x) / t) (𝓝[>] 0) (𝓝 (φ' v)) := by
      refine (hs.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _; simp [smul_eq_mul, div_eq_inv_mul]
    have htend_neg : Tendsto (fun t : ℝ ↦ (φ x - φ (x - t • v)) / t) (𝓝[>] 0) (𝓝 (φ' v)) := by
      have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.2
          ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
           by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using neg_ne_zero.2 ht.ne'⟩
      refine (hs.comp hneg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : -t ≠ 0 := neg_ne_zero.2 (Set.mem_Ioi.1 ht).ne'
      simp only [Function.comp_apply, zero_add, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg,
        smul_eq_mul, inv_neg]; field_simp [hne]; ring
    refine le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds htend_pos (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun t (ht : 0 < t) ↦ (le_div_iff₀ ht).2 ?_)))
      (le_of_tendsto_of_tendsto htend_neg tendsto_const_nhds (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun t (ht : 0 < t) ↦ (div_le_iff₀ ht).2 ?_)))
    · have h := hℓ (x + t • v)
      rw [add_sub_cancel_left, LinearMap.flip_apply, topDualPairing_apply, map_smul,
        smul_eq_mul] at h; linarith
    · have h := hℓ (x - t • v)
      rw [show x - t • v - x = (-t) • v by module, LinearMap.flip_apply, topDualPairing_apply,
        map_smul, smul_eq_mul] at h; linarith
  · rintro rfl z
    simpa [LinearMap.flip_apply, topDualPairing_apply] using
      hconv.add_apply_sub_le_of_hasFDerivAt (mem_univ x) hderiv (mem_univ z)

end AffineAndSubdifferentialHelpers

section StationarityTheorem

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma convexOn_penalized_tail {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hg_diff : ∀ i, ∃ x₀, DifferentiableAt ℝ (g i) x₀) :
    ConvexOn ℝ Set.univ (fun y ↦ ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) := by
  have habs_conv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ |g i y|) := fun i ↦
    let ⟨_, hdi⟩ := hg_diff i
    (affine_regularity_of_differentiableAt (hg_conv i) (hg_conc i) hdi).2.2
  have hmax_conv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ max (0 : ℝ) (h j y)) := fun j ↦
    (convexOn_const 0 convex_univ).sup (hh_conv j)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ∑ i, |g i (a • x + b • y)| ≤ a * ∑ i, |g i x| + b * ∑ i, |g i y| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (habs_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 : ∑ j, max 0 (h j (a • x + b • y)) ≤
      a * ∑ j, max 0 (h j x) + b * ∑ j, max 0 (h j y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ (hmax_conv j).2 (mem_univ x) (mem_univ y) ha hb hab
  have := mul_le_mul_of_nonneg_left h1 hρ; have := mul_le_mul_of_nonneg_left h2 hρ
  simp only [smul_eq_mul]; linarith

private def penPhi (ρ : ℝ) (v : (ιEq × Bool) ⊕ ιIneq → ℝ) : ℝ :=
  ρ * ∑ i : ιEq, max (v (Sum.inl (i, false))) (v (Sum.inl (i, true))) +
    ρ * ∑ j : ιIneq, max 0 (v (Sum.inr j))

private lemma convexOn_penPhi {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (penPhi (ιEq := ιEq) (ιIneq := ιIneq) ρ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [penPhi, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hs1 : ∑ i : ιEq, max (a * u (Sum.inl (i, false)) + b * v (Sum.inl (i, false)))
        (a * u (Sum.inl (i, true)) + b * v (Sum.inl (i, true))) ≤
      a * ∑ i : ιEq, max (u (Sum.inl (i, false))) (u (Sum.inl (i, true))) +
        b * ∑ i : ιEq, max (v (Sum.inl (i, false))) (v (Sum.inl (i, true))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hs2 : ∑ j : ιIneq, max (0 : ℝ) (a * u (Sum.inr j) + b * v (Sum.inr j)) ≤
      a * ∑ j : ιIneq, max 0 (u (Sum.inr j)) + b * ∑ j : ιIneq, max 0 (v (Sum.inr j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ max_le
      (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  nlinarith

private lemma monotone_penPhi {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Monotone (penPhi (ιEq := ιEq) (ιIneq := ιIneq) ρ) := by
  intro u v huv
  simp only [penPhi]
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      max_le_max (huv _) (huv _)) hρ)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ max_le_max_left 0 (huv _)) hρ)

private lemma mem_subdifferential_penPhi_iff
    {ρ : ℝ} (hρ : 0 < ρ) (u α : (ιEq × Bool) ⊕ ιIneq → ℝ) :
    α ∈ TauCeti.subdifferential (TauCeti.piDotPairing ((ιEq × Bool) ⊕ ιIneq))
      (fun v ↦ (penPhi ρ v : EReal)) u ↔
      (∀ i : ιEq, 0 ≤ α (Sum.inl (i, false)) ∧ 0 ≤ α (Sum.inl (i, true)) ∧
        α (Sum.inl (i, false)) + α (Sum.inl (i, true)) = ρ ∧
        (u (Sum.inl (i, false)) < u (Sum.inl (i, true)) → α (Sum.inl (i, false)) = 0) ∧
        (u (Sum.inl (i, true)) < u (Sum.inl (i, false)) → α (Sum.inl (i, true)) = 0)) ∧
      (∀ j : ιIneq, 0 ≤ α (Sum.inr j) ∧ α (Sum.inr j) ≤ ρ ∧
        (u (Sum.inr j) < 0 → α (Sum.inr j) = 0) ∧
        (0 < u (Sum.inr j) → α (Sum.inr j) = ρ)) := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hsub
    have hnonneg : ∀ k, 0 ≤ α k := fun k ↦ by
      let δ : (ιEq × Bool) ⊕ ιIneq → ℝ := fun m ↦ if m = k then 1 else 0
      have hv := hsub (u - δ)
      have hle : u - δ ≤ u := fun m ↦ by dsimp [δ]; split_ifs <;> linarith
      have hmono := monotone_penPhi hρ.le hle
      rw [TauCeti.piDotPairing_apply, sub_sub_cancel_left] at hv
      have hdot : ∑ m, (-δ) m * α m = -α k := by simp [δ]
      rw [hdot] at hv; linarith
    have hzero_of_flat : ∀ k {δ : ℝ}, 0 < δ →
        penPhi ρ (fun m ↦ u m + if m = k then δ else 0) = penPhi ρ u → α k = 0 := by
      intro k δ hδ hflat
      have hv := hsub (fun m ↦ u m + if m = k then δ else 0)
      have hdot : TauCeti.piDotPairing ((ιEq × Bool) ⊕ ιIneq)
          ((fun m ↦ u m + if m = k then δ else 0) - u) α = δ * α k := by
        rw [TauCeti.piDotPairing_apply]
        simp [mul_comm]
      rw [hflat, hdot] at hv
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ) (hnonneg k)
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · let e12 : (ιEq × Bool) ⊕ ιIneq → ℝ := fun k ↦
        if k = Sum.inl (i, false) ∨ k = Sum.inl (i, true) then 1 else 0
      have hdot_e12 : ∑ k, e12 k * α k = α (Sum.inl (i, false)) + α (Sum.inl (i, true)) := by
        have hs : ∀ k, e12 k * α k = (if k = Sum.inl (i, false) then α k else 0) +
            (if k = Sum.inl (i, true) then α k else 0) := fun k ↦ by
          rcases k with ⟨i', b⟩ | j
          · by_cases hi : i' = i
            · subst hi; cases b <;> simp [e12]
            · simp [e12, hi]
          · simp [e12]
        simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hp := hsub (u + e12)
      have hm := hsub (u - e12)
      have hpp : ∑ k, (u + e12 - u) k * α k =
          α (Sum.inl (i, false)) + α (Sum.inl (i, true)) := by
        simpa [add_sub_cancel_left] using hdot_e12
      have hmm : ∑ k, (u - e12 - u) k * α k =
          -(α (Sum.inl (i, false)) + α (Sum.inl (i, true))) := by
        simp only [sub_sub_cancel_left, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hdot_e12]
      rw [TauCeti.piDotPairing_apply, hpp] at hp
      rw [TauCeti.piDotPairing_apply, hmm] at hm
      have hsum_eq : α (Sum.inl (i, false)) + α (Sum.inl (i, true)) = ρ := by
        have hsum_p : penPhi ρ (u + e12) = penPhi ρ u + ρ := by
          simp only [penPhi, Pi.add_apply]
          have hsi : ∀ i', max (u (Sum.inl (i', false)) + e12 (Sum.inl (i', false)))
              (u (Sum.inl (i', true)) + e12 (Sum.inl (i', true))) =
              max (u (Sum.inl (i', false))) (u (Sum.inl (i', true))) +
                if i' = i then 1 else 0 := fun i' ↦ by
            by_cases hi : i' = i
            · subst hi; simp [e12, max_add_add_right]
            · simp [e12, hi]
          have hsj : ∀ j', max (0 : ℝ) (u (Sum.inr j') + e12 (Sum.inr j')) =
              max 0 (u (Sum.inr j')) := fun j' ↦ by simp [e12]
          simp_rw [hsi, hsj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          ring
        have hsum_m : penPhi ρ (u - e12) = penPhi ρ u - ρ := by
          simp only [penPhi, Pi.sub_apply]
          have hsi : ∀ i', max (u (Sum.inl (i', false)) - e12 (Sum.inl (i', false)))
              (u (Sum.inl (i', true)) - e12 (Sum.inl (i', true))) =
              max (u (Sum.inl (i', false))) (u (Sum.inl (i', true))) -
                if i' = i then 1 else 0 := fun i' ↦ by
            by_cases hi : i' = i
            · subst hi; simp [e12, sub_eq_add_neg, max_add_add_right]
            · simp [e12, hi]
          have hsj : ∀ j', max (0 : ℝ) (u (Sum.inr j') - e12 (Sum.inr j')) =
              max 0 (u (Sum.inr j')) := fun j' ↦ by simp [e12]
          simp_rw [hsi, hsj, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          ring
        linarith
      refine ⟨hnonneg _, hnonneg _, hsum_eq, fun hlt ↦ hzero_of_flat _ (sub_pos.mpr hlt) ?_,
        fun hlt ↦ hzero_of_flat _ (sub_pos.mpr hlt) ?_⟩
      · simp only [penPhi]; congr 1
        · congr 1; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          by_cases hi : i' = i
          · subst hi; simp [max_eq_right hlt.le]
          · simp [hi]
        · congr 1; refine Finset.sum_congr rfl fun j' _ ↦ by simp
      · simp only [penPhi]; congr 1
        · congr 1; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          by_cases hi : i' = i
          · subst hi; simp [max_eq_left hlt.le]
          · simp [hi]
        · congr 1; refine Finset.sum_congr rfl fun j' _ ↦ by simp
    · let ej : (ιEq × Bool) ⊕ ιIneq → ℝ := fun k ↦ if k = Sum.inr j then 1 else 0
      have hp := hsub (u + ej)
      have hval_p : penPhi ρ (u + ej) ≤ penPhi ρ u + ρ := by
        simp only [penPhi, Pi.add_apply]
        have hsi : ∀ i', max (u (Sum.inl (i', false)) + ej (Sum.inl (i', false)))
            (u (Sum.inl (i', true)) + ej (Sum.inl (i', true))) =
            max (u (Sum.inl (i', false))) (u (Sum.inl (i', true))) := fun i' ↦ by simp [ej]
        have hsj : ∑ j' : ιIneq, max (0 : ℝ) (u (Sum.inr j') + ej (Sum.inr j')) ≤
            (∑ j' : ιIneq, max 0 (u (Sum.inr j'))) + 1 := by
          have h1 : (1 : ℝ) = ∑ j' : ιIneq, if j' = j then 1 else 0 := by simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j' _ ↦ ?_
          by_cases hj : j' = j
          · subst hj; simp only [ej, ↓reduceIte, max_le_iff]
            exact ⟨by positivity, by linarith [le_max_right (0 : ℝ) (u (Sum.inr j'))]⟩
          · simp [ej, hj]
        simp_rw [hsi]; nlinarith
      rw [TauCeti.piDotPairing_apply, show ∑ k, (u + ej - u) k * α k = α (Sum.inr j) by
        simp [add_sub_cancel_left, ej]] at hp
      refine ⟨hnonneg _, by linarith, fun hlt ↦ hzero_of_flat _ (neg_pos.mpr hlt) ?_, fun hgt ↦ ?_⟩
      · simp only [penPhi]; congr 1
        · congr 1; refine Finset.sum_congr rfl fun i' _ ↦ by simp
        · congr 1; refine Finset.sum_congr rfl fun j' _ ↦ ?_
          by_cases hj : j' = j
          · subst hj; simp [max_eq_left hlt.le]
          · simp [hj]
      · set δ := u (Sum.inr j)
        have hv := hsub (u - δ • ej)
        have hval : penPhi ρ (u - δ • ej) = penPhi ρ u - ρ * δ := by
          simp only [penPhi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hs1 : ∀ i', max (u (Sum.inl (i', false)) - δ * ej (Sum.inl (i', false)))
              (u (Sum.inl (i', true)) - δ * ej (Sum.inl (i', true))) =
              max (u (Sum.inl (i', false))) (u (Sum.inl (i', true))) := fun i' ↦ by simp [ej]
          have hs2 : ∑ j', max (0 : ℝ) (u (Sum.inr j') - δ * ej (Sum.inr j')) =
              (∑ j', max 0 (u (Sum.inr j'))) - δ := by
            have hsingle : ∀ j', max (0 : ℝ) (u (Sum.inr j') - δ * ej (Sum.inr j')) =
                max 0 (u (Sum.inr j')) - if j' = j then δ else 0 := fun j' ↦ by
              by_cases hj : j' = j
              · subst hj; simp [ej, δ, max_eq_right hgt.le]
              · simp [ej, hj]
            simp_rw [hsingle, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ite_true]
          simp_rw [hs1, hs2]; ring
        have hdot : TauCeti.piDotPairing ((ιEq × Bool) ⊕ ιIneq) (u - δ • ej - u) α =
            -(δ * α (Sum.inr j)) := by
          rw [TauCeti.piDotPairing_apply, sub_sub_cancel_left]
          simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
          congr 1; simp [ej, mul_comm]
        rw [hval, hdot] at hv
        exact le_antisymm (by linarith) (le_of_mul_le_mul_left (by linarith) hgt)
  · rintro ⟨hEq, hIn⟩ v
    rw [TauCeti.piDotPairing_apply]
    simp only [penPhi, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Pi.sub_apply]
    have hsum_eq : ∑ i : ιEq, ((v (Sum.inl (i, true)) - u (Sum.inl (i, true))) *
        α (Sum.inl (i, true)) + (v (Sum.inl (i, false)) - u (Sum.inl (i, false))) *
        α (Sum.inl (i, false))) ≤
        ρ * ∑ i : ιEq, (max (v (Sum.inl (i, false))) (v (Sum.inl (i, true))) -
          max (u (Sum.inl (i, false))) (u (Sum.inl (i, true)))) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨ha1, ha2, hsum, hlt1, hlt2⟩ := hEq i
      have hmax : α (Sum.inl (i, false)) * u (Sum.inl (i, false)) +
          α (Sum.inl (i, true)) * u (Sum.inl (i, true)) =
          ρ * max (u (Sum.inl (i, false))) (u (Sum.inl (i, true))) := by
        rcases lt_trichotomy (u (Sum.inl (i, false))) (u (Sum.inl (i, true))) with h | h | h
        · rw [hlt1 h, max_eq_right h.le]; rw [hlt1 h, zero_add] at hsum; rw [hsum]; ring
        · rw [h, max_self, ← add_mul, hsum]
        · rw [hlt2 h, max_eq_left h.le]; rw [hlt2 h, add_zero] at hsum; rw [hsum]; ring
      have hv_ub : α (Sum.inl (i, false)) * v (Sum.inl (i, false)) +
          α (Sum.inl (i, true)) * v (Sum.inl (i, true)) ≤
          ρ * max (v (Sum.inl (i, false))) (v (Sum.inl (i, true))) :=
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ha2)).trans_eq (by rw [← add_mul, hsum])
      linarith
    have hsum_in : ∑ j : ιIneq, (v (Sum.inr j) - u (Sum.inr j)) * α (Sum.inr j) ≤
        ρ * ∑ j : ιIneq, (max 0 (v (Sum.inr j)) - max 0 (u (Sum.inr j))) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨hb0, hbρ, hlt, hgt⟩ := hIn j
      have hu : α (Sum.inr j) * u (Sum.inr j) = ρ * max 0 (u (Sum.inr j)) := by
        rcases lt_trichotomy (u (Sum.inr j)) 0 with h | h | h
        · rw [hlt h, max_eq_left h.le]; ring
        · rw [h, max_self]; ring
        · rw [hgt h, max_eq_right h.le]
      have hv : α (Sum.inr j) * v (Sum.inr j) ≤ ρ * max 0 (v (Sum.inr j)) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb0).trans
          (mul_le_mul_of_nonneg_right hbρ (le_max_left _ _))
      linarith
    simp only [Finset.sum_sub_distrib] at hsum_eq hsum_in; linarith

private lemma continuousAt_sum {α X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] (s : Finset α) (φ : α → X → F) {x : X}
    (hφ : ∀ a ∈ s, ContinuousAt (φ a) x) : ContinuousAt (fun y ↦ ∑ a ∈ s, φ a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using ContinuousAt.fun_add
      (hφ a (Finset.mem_insert_self a s)) (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

/-- **First-order stationarity (Fréchet-derivative form)**: for `0 ≤ ρ`, a point `x` minimizes the
exact penalty surrogate `E_ρ` globally if and only if there exist subdifferential multipliers `s`
and `t` satisfying `IsPathStationaryFDeriv f g h ρ x s t`. -/
theorem isMinOn_penalized_iff_exists_isPathStationaryFDeriv
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hf_diff : DifferentiableAt ℝ f x) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh_diff : ∀ j, DifferentiableAt ℝ (h j) x) :
    IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ x ↔
      ∃ (s : ιEq → ℝ) (t : ιIneq → ℝ), IsPathStationaryFDeriv f g h ρ x s t := by
  classical
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · have hpen : (fun y ↦ f y + (0 : ℝ) * ∑ i, |g i y| + 0 * ∑ j, max 0 (h j y)) = f :=
      funext fun y ↦ by simp
    rw [hpen]
    constructor
    · intro hmin
      have hfd : fderiv ℝ f x = 0 := (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
      refine ⟨fun i ↦ if g i x < 0 then -1 else if g i x = 0 then 0 else 1,
        fun j ↦ if h j x < 0 then 0 else if h j x = 0 then 0 else 1,
        fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi], fun i hi ↦ by
          simp [ne_of_gt hi, not_lt.2 hi.le],
        fun j hj ↦ by simp [hj], fun j hj ↦ by simp [hj], fun j hj ↦ by
          simp [ne_of_gt hj, not_lt.2 hj.le],
        by simp [hfd]⟩
    · rintro ⟨s, t, _, _, _, _, _, _, hstat⟩
      simp only [zero_smul, add_zero] at hstat
      exact hf_conv.isMinOn_univ_of_hasFDerivAt_zero (hstat ▸ hf_diff.hasFDerivAt)
  let tail : E → ℝ := fun y ↦ ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)
  have htail_conv : ConvexOn ℝ Set.univ tail :=
    convexOn_penalized_tail hρ hg_conv hg_conc hh_conv (fun i ↦ ⟨x, hg_diff i⟩)
  have hpen_eq : (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) = fun y ↦ f y + tail y :=
    funext fun y ↦ by simp [tail, add_assoc]
  rw [hpen_eq]
  have hmin_iff : IsMinOn (fun y ↦ f y + tail y) Set.univ x ↔
      (0 : StrongDual ℝ E) ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun y ↦ ((f y + tail y : ℝ) : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff, isMinOn_iff]; simp [LinearMap.flip_apply]
  have htail_cont : ContinuousAt tail x :=
    (continuousAt_const.mul (continuousAt_sum (Finset.univ : Finset ιEq)
      (fun i y ↦ |g i y|) fun i _ ↦
        continuous_abs.continuousAt.comp (hg_diff i).continuousAt)).add
      (continuousAt_const.mul (continuousAt_sum (Finset.univ : Finset ιIneq)
        (fun j y ↦ max (0 : ℝ) (h j y)) fun j _ ↦
          Filter.Tendsto.max continuousAt_const (hh_diff j).continuousAt))
  have hf_epi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    have hcv : f (a • p.1 + b • q.1) ≤ a * f p.1 + b * f q.1 := by
      simpa [smul_eq_mul] using hf_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    exact hcv.trans (by nlinarith)
  have hsum_sub : TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun y ↦ ((f y + tail y : ℝ) : EReal)) x =
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (f y : EReal)) x +
        TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (tail y : EReal)) x := by
    simpa only [EReal.coe_add] using TauCeti.subdifferential_add_coe_of_continuousAt
      (f := fun y ↦ (f y : EReal)) (u := tail) hf_epi
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) htail_conv htail_cont x
  have hf_sub : TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (f y : EReal)) x =
      {fderiv ℝ f x} :=
    subdifferential_coe_eq_singleton_of_hasFDerivAt hf_conv hf_diff.hasFDerivAt
  let u : (ιEq × Bool) ⊕ ιIneq → E → ℝ := fun k y ↦ match k with
    | Sum.inl (i, false) => g i y | Sum.inl (i, true) => -g i y | Sum.inr j => h j y
  have hu_conv : ∀ k, ConvexOn ℝ Set.univ (u k) := fun k ↦ match k with
    | Sum.inl (i, false) => hg_conv i | Sum.inl (i, true) => (hg_conc i).neg
    | Sum.inr j => hh_conv j
  have hu_cont : ∀ k, ContinuousAt (u k) x := fun k ↦ match k with
    | Sum.inl (i, false) => (hg_diff i).continuousAt
    | Sum.inl (i, true) => (hg_diff i).continuousAt.neg | Sum.inr j => (hh_diff j).continuousAt
  have htail_eq : tail = fun y ↦ penPhi ρ (fun k ↦ u k y) := funext fun y ↦ by
    have habs : ∀ r : ℝ, |r| = max r (-r) := fun r ↦
      le_antisymm (abs_le.2 ⟨neg_le.1 (le_max_right _ _), le_max_left _ _⟩)
        (max_le (le_abs_self _) (neg_le_abs _))
    simp only [tail, penPhi, u, habs]
  have hnonneg : ∀ α ∈ TauCeti.subdifferential
      (TauCeti.piDotPairing ((ιEq × Bool) ⊕ ιIneq))
      (fun v ↦ (penPhi ρ v : EReal)) (fun k ↦ u k x), 0 ≤ α := fun α hα ↦ by
    rw [mem_subdifferential_penPhi_iff hρ_pos] at hα
    intro k; change (0 : ℝ) ≤ α k
    cases k with
    | inl p => rcases p with ⟨i, b⟩; cases b <;> [exact (hα.1 i).1; exact (hα.1 i).2.1]
    | inr j => exact (hα.2 j).1
  have htail_sub := TauCeti.subdifferential_comp_eq (x₀ := x) hu_conv hu_cont
    (convexOn_penPhi hρ_pos.le) hnonneg
  have hu_sub (k : (ιEq × Bool) ⊕ ιIneq) :
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (u k y : EReal)) x =
        {fderiv ℝ (u k) x} := by
    refine subdifferential_coe_eq_singleton_of_hasFDerivAt (hu_conv k) ?_
    cases k with
    | inl p =>
      rcases p with ⟨i, b⟩
      cases b
      · exact (hg_diff i).hasFDerivAt
      · change HasFDerivAt (-g i) (fderiv ℝ (-g i) x) x
        rw [(hg_diff i).hasFDerivAt.neg.fderiv]; exact (hg_diff i).hasFDerivAt.neg
    | inr j => exact (hh_diff j).hasFDerivAt
  rw [hmin_iff, hsum_sub, hf_sub, htail_eq, htail_sub]
  simp only [Set.singleton_add, Set.mem_image, Set.mem_ofPred_eq]
  have hsum_comb : ∀ (α : (ιEq × Bool) ⊕ ιIneq → ℝ) (s : ιEq → ℝ) (t : ιIneq → ℝ),
      (∀ i, α (Sum.inl (i, false)) - α (Sum.inl (i, true)) = ρ * s i) →
      (∀ j, α (Sum.inr j) = ρ * t j) →
      ∑ k, α k • fderiv ℝ (u k) x =
        ρ • (∑ i, s i • fderiv ℝ (g i) x) + ρ • (∑ j, t j • fderiv ℝ (h j) x) := by
    intro α s t hs_eq ht_eq
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hfg : ∀ i : ιEq, α (Sum.inl (i, true)) • fderiv ℝ (u (Sum.inl (i, true))) x +
        α (Sum.inl (i, false)) • fderiv ℝ (u (Sum.inl (i, false))) x =
        ρ • (s i • fderiv ℝ (g i) x) := fun i ↦ by
      have hneg : fderiv ℝ (u (Sum.inl (i, true))) x = -fderiv ℝ (g i) x :=
        (hg_diff i).hasFDerivAt.neg.fderiv
      change α (Sum.inl (i, true)) • fderiv ℝ (u (Sum.inl (i, true))) x +
          α (Sum.inl (i, false)) • fderiv ℝ (g i) x = _
      rw [hneg, smul_neg, add_comm, ← sub_eq_add_neg, ← sub_smul, smul_smul, hs_eq i]
    have hfh : ∀ j : ιIneq, α (Sum.inr j) • fderiv ℝ (u (Sum.inr j)) x =
        ρ • (t j • fderiv ℝ (h j) x) := fun j ↦ by
      change α (Sum.inr j) • fderiv ℝ (h j) x = _; rw [smul_smul, ht_eq j]
    simp_rw [hfg, hfh, ← Finset.smul_sum]
  constructor
  · rintro ⟨ξ, ⟨α, xStar, hα, hxStar, rfl⟩, hξ0⟩
    rw [mem_subdifferential_penPhi_iff hρ_pos] at hα
    have hxStar_eq : ∀ k, xStar k = fderiv ℝ (u k) x := fun k ↦ by
      have h := hxStar k; rw [hu_sub k, mem_singleton_iff] at h; exact h
    let s : ιEq → ℝ := fun i ↦ (α (Sum.inl (i, false)) - α (Sum.inl (i, true))) / ρ
    let t : ιIneq → ℝ := fun j ↦ α (Sum.inr j) / ρ
    refine ⟨s, t, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · obtain ⟨_, _, hsum, hlt1, _⟩ := hα.1 i
      have h1 : α (Sum.inl (i, false)) = 0 := hlt1 (by simp [u]; linarith)
      rw [h1, zero_add] at hsum; simp [s, h1, hsum, neg_div, div_self hρ_pos.ne']
    · obtain ⟨ha1, ha2, hsum, _, _⟩ := hα.1 i
      exact ⟨by rw [le_div_iff₀ hρ_pos]; linarith, by rw [div_le_iff₀ hρ_pos]; linarith⟩
    · obtain ⟨_, _, hsum, _, hlt2⟩ := hα.1 i
      have h2 : α (Sum.inl (i, true)) = 0 := hlt2 (by simp [u]; linarith)
      rw [h2, add_zero] at hsum; simp [s, h2, hsum, div_self hρ_pos.ne']
    · obtain ⟨_, _, hlt, _⟩ := hα.2 j; simp [t, hlt (by simpa [u] using hj)]
    · obtain ⟨hb0, hbρ, _, _⟩ := hα.2 j
      exact ⟨div_nonneg hb0 hρ_pos.le, (div_le_one hρ_pos).2 hbρ⟩
    · obtain ⟨_, _, _, hgt⟩ := hα.2 j; simp [t, hgt (by simpa [u] using hj), div_self hρ_pos.ne']
    · simp_rw [hxStar_eq] at hξ0
      rw [hsum_comb α s t (fun i ↦ by simp [s, mul_div_cancel₀ _ hρ_pos.ne'])
        (fun j ↦ by simp [t, mul_div_cancel₀ _ hρ_pos.ne'])] at hξ0
      simpa only [← add_assoc] using hξ0
  · rintro ⟨s, t, hs1, hs2, hs3, ht1, ht2, ht3, hstat⟩
    let α : (ιEq × Bool) ⊕ ιIneq → ℝ := fun k ↦ match k with
      | Sum.inl (i, false) => ρ * (1 + s i) / 2
      | Sum.inl (i, true) => ρ * (1 - s i) / 2
      | Sum.inr j => ρ * t j
    have hα_mem : α ∈ TauCeti.subdifferential (TauCeti.piDotPairing ((ιEq × Bool) ⊕ ιIneq))
        (fun v ↦ (penPhi ρ v : EReal)) (fun k ↦ u k x) := by
      rw [mem_subdifferential_penPhi_iff hρ_pos]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hb : s i ∈ Set.Icc (-1 : ℝ) 1 := by
          rcases lt_trichotomy (g i x) 0 with hlt | heq | hgt
          · rw [hs1 i hlt]; norm_num
          · exact hs2 i heq
          · rw [hs3 i hgt]; norm_num
        refine ⟨by dsimp [α]; nlinarith [hb.1], by dsimp [α]; nlinarith [hb.2],
          by simp [α]; ring, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
        · simp [α, hs1 i (by simp [u] at hlt; linarith)]
        · simp [α, hs3 i (by simp [u] at hlt; linarith)]
      · have hb : t j ∈ Set.Icc (0 : ℝ) 1 := by
          rcases lt_trichotomy (h j x) 0 with hlt | heq | hgt
          · rw [ht1 j hlt]; norm_num
          · exact ht2 j heq
          · rw [ht3 j hgt]; norm_num
        refine ⟨mul_nonneg hρ_pos.le hb.1, by dsimp [α]; nlinarith [hb.2],
          fun hlt ↦ by simp [α, ht1 j (by simpa [u] using hlt)],
          fun hgt ↦ by simp [α, ht3 j (by simpa [u] using hgt)]⟩
    refine ⟨∑ k, α k • fderiv ℝ (u k) x, ⟨α, fun k ↦ fderiv ℝ (u k) x, hα_mem,
        fun k ↦ by rw [hu_sub k, mem_singleton_iff], rfl⟩, ?_⟩
    rw [hsum_comb α s t (fun i ↦ by simp [α]; ring) (fun j ↦ rfl)]
    simpa only [← add_assoc] using hstat

/-- At most one point achieves the global minimum of `E_ρ` when `E_ρ` is strictly convex. -/
theorem eq_of_isMinOn_of_strictConvexOn
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {ρ : ℝ} {x₁ x₂ : E}
    (hstrict : StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hx₁ : IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ x₁)
    (hx₂ : IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ x₂) :
    x₁ = x₂ :=
  hstrict.eq_of_isMinOn hx₁ hx₂ (mem_univ x₁) (mem_univ x₂)

end StationarityTheorem

section StationarityGradientTheorem

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **First-order stationarity (gradient form)**: on a complete real inner product space, for
`0 ≤ ρ`, `x` minimizes the exact penalty surrogate `E_ρ` globally if and only if there exist `s`
and `t` satisfying `IsPathStationary f g h ρ x s t`. -/
theorem isMinOn_penalized_iff_exists_isPathStationary
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hf_diff : DifferentiableAt ℝ f x) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh_diff : ∀ j, DifferentiableAt ℝ (h j) x) :
    IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ x ↔
      ∃ (s : ιEq → ℝ) (t : ιIneq → ℝ), IsPathStationary f g h ρ x s t := by
  simp_rw [isPathStationary_iff_isPathStationaryFDeriv]
  exact isMinOn_penalized_iff_exists_isPathStationaryFDeriv hρ hf_conv hg_conv hg_conc hh_conv
    hf_diff hg_diff hh_diff

end StationarityGradientTheorem

end Papers.arxiv_1201_3593

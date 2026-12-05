module

public import Papers.arxiv_1212_3807.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted

/-!
# Reduction Theorem for Heterogeneous Consumer-Resource Dynamics

This module formalizes the reduction of the infinite-dimensional heterogeneous consumer-resource
differential system to a two-dimensional non-autonomous differential system driven by the
moment-generating function (MGF) and exponentially tilted distribution of the initial clone
measure, together with its converse reconstruction theorem, cumulant-generating function (CGF)
moment identities, and specialization to parametrically homogeneous (Dirac) populations.

## Main declarations

- `hasDerivWithinAt_intervalIntegral_of_continuousOn`, `exists_auxiliaryVariable`: existence and
  differentiability of the cumulative quota variable `q(t) = ∫_0^t N(s) / (k z(s)) ds` on any
  convex time domain `I` containing `0`.
- `heterogeneous_solution_exp_formula`: exact integrating-factor representation
  `x(t, ω) = x(0, ω) * exp(-r * q(t) + t * (r * c(ω) + f(c(ω))))`.
- `reducedPopulation`, `reducedExpectation`: macro-observables expressed via
  `ProbabilityTheory.mgf` and `tiltedDistribution`.
- `mgf_effectiveRate_eq_integral`, `totalPopulation_eq_mgf`,
  `cloneProbMeasure_eq_tiltedDistribution`, `cloneExpectation_eq_tilted_integral`,
  `reduced_2D_ODE_of_heterogeneous`: forward Reduction Theorem deriving the tilted measure
  identity and reduced two-dimensional ODE system for `(z, q)`.
- `reduction_converse`: converse theorem reconstructing a full solution of the heterogeneous
  consumer-resource system from any solution `(z, q)` of the reduced two-dimensional system.
- `noPunishment_mgf_eq`, `noPunishment_cgf_eq`,
  `noPunishment_reducedExpectation_eq_inv_mul_deriv_cgf`, `cgf_deriv_eq_tilted_effectiveRate`,
  `cgf_secondDeriv_eq_tilted_variance`, `homogeneous_dirac_reduction`: MGF/CGF identities in the
  absence of punishment, CGF derivative formulas for tilted growth rate mean and variance, and
  reduction of a Dirac initial distribution to a two-dimensional homogeneous system.

## Source correspondence

Corresponds to the section *Modeling parametrically heterogeneous populations using the Reduction
theorem* of `toc_forArXiv_a.tex` (`arXiv:1212.3807v1`,
Equations (7)-(12)), with the corrected `-r * q(t)` integrating-factor exponent documented in
`README.md#formalization-notes`.

## Axiom usage

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1212_3807

/-! ## Auxiliary cumulative quota variable -/

/-- Fundamental theorem of calculus within a convex set `I` containing `0`: the primitive
`t ↦ ∫ s in (0 : ℝ)..t, u s` of a function `u` continuous on `I` has derivative `u t` within
`I` at every `t ∈ I`. -/
theorem hasDerivWithinAt_intervalIntegral_of_continuousOn {I : Set ℝ} (hI : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {u : ℝ → ℝ} (hu : ContinuousOn u I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, u r) (u t) I t := by
  have hint : IntervalIntegrable u volume 0 t :=
    (hu.mono (hI.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  have hright : ∀ {y : ℝ}, y ∈ I → t < y →
      HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, u r) (u t) (Set.Ici t) t := by
    intro y hy hty
    have hu_icc : ContinuousOn u (Set.Icc t y) := hu.mono (hI.ordConnected.out ht hy)
    have h_mem_gt : Set.Icc t y ∈ 𝓝[>] t :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hty) Set.Ioo_subset_Icc_self
    have hmeas : StronglyMeasurableAtFilter u (𝓝[>] t) :=
      (hu_icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
        (nhdsWithin_le_iff.mpr h_mem_gt)
    have hcont : ContinuousWithinAt u (Set.Ioi t) t :=
      ((hu_icc.continuousWithinAt (Set.left_mem_Icc.mpr hty.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hty)).mono Set.Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
  have hleft : ∀ {y : ℝ}, y ∈ I → y < t →
      HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, u r) (u t) (Set.Iic t) t := by
    intro y hy hyt
    have hu_icc : ContinuousOn u (Set.Icc y t) := hu.mono (hI.ordConnected.out hy ht)
    have hmeas : StronglyMeasurableAtFilter u (𝓝[≤] t) :=
      (hu_icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
        (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLE hyt))
    have hcont : ContinuousWithinAt u (Set.Iic t) t :=
      (hu_icc.continuousWithinAt (Set.right_mem_Icc.mpr hyt.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hyt)
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
  by_cases hgt : ∃ y ∈ I, t < y
  · obtain ⟨y₂, hy₂, hty₂⟩ := hgt
    by_cases hlt : ∃ y ∈ I, y < t
    · obtain ⟨y₁, hy₁, hy₁t⟩ := hlt
      have hunion :
          HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, u r) (u t) (Set.Iic t ∪ Set.Ici t) t :=
        (hleft hy₁ hy₁t).union (hright hy₂ hty₂)
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.mono (Set.subset_univ I)
    · have hI_sub : I ⊆ Set.Ici t := fun z hz ↦ not_lt.mp fun hzt ↦ hlt ⟨z, hz, hzt⟩
      exact (hright hy₂ hty₂).mono hI_sub
  · by_cases hlt : ∃ y ∈ I, y < t
    · obtain ⟨y₁, hy₁, hy₁t⟩ := hlt
      have hI_sub : I ⊆ Set.Iic t := fun z hz ↦ not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩
      exact (hleft hy₁ hy₁t).mono hI_sub
    · have hI_sub : I ⊆ {t} := fun z hz ↦
        le_antisymm (not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩)
          (not_lt.mp fun hzt ↦ hlt ⟨z, hz, hzt⟩)
      refine HasDerivWithinAt.mono ?_ hI_sub
      rw [hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
      simpa using tendsto_pure_nhds
        (fun s ↦ ‖s - t‖⁻¹ * ‖(∫ r in (0 : ℝ)..s, u r) - (∫ r in (0 : ℝ)..t, u r) - (s - t) • u t‖)
        t

section MeasureModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Existence of the cumulative quota auxiliary variable `q(t) = ∫_0^t N(s) / (k z(s)) ds`
satisfying `q(0) = 0` and `q'(t) = N(t) / (k z(t))` within a convex time domain `I` containing
`0`, whenever `s ↦ N(s) / (k z(s))` is continuous on `I`. -/
theorem exists_auxiliaryVariable {k : ℝ} {μ : Measure Ω} {x : ℝ → Ω → ℝ} {z : ℝ → ℝ}
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hcont : ContinuousOn (fun s ↦ totalPopulation μ x s / (k * z s)) I) :
    ∃ q : ℝ → ℝ, q 0 = 0 ∧
      ∀ t ∈ I, HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t := by
  refine ⟨fun t ↦ ∫ s in (0 : ℝ)..t, totalPopulation μ x s / (k * z s),
    intervalIntegral.integral_same, fun t ht ↦ ?_⟩
  exact hasDerivWithinAt_intervalIntegral_of_continuousOn hI h0 hcont ht

/-! ## Integrating-factor exponential formula -/

/-- Integrating-factor representation for a heterogeneous consumer-resource solution:
given an auxiliary function `q` on a convex time domain `I` containing `0` with `q 0 = 0` and
`HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t`, every clone density evolves via
`x t ω = x 0 ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))`. -/
theorem heterogeneous_solution_exp_formula {r k e γ δ : ℝ} {f : ℝ → ℝ} {μ : Measure Ω}
    {c : Ω → ℝ} {x : ℝ → Ω → ℝ} {z : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hsol : IsHeterogeneousSolution r k e γ δ f μ c x z I)
    {q : ℝ → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t)
    {t : ℝ} (ht : t ∈ I) (ω : Ω) :
    x t ω = x 0 ω * Real.exp (-r * q t + t * effectiveRate r f (c ω)) := by
  let φ := effectiveRate r f (c ω)
  let g : ℝ → ℝ := fun s ↦ x s ω * Real.exp (r * q s - s * φ)
  have hg : ∀ s ∈ I, HasDerivWithinAt g 0 I s := by
    intro s hs
    obtain ⟨_, _, _, _, _, hx_deriv, _⟩ := isHeterogeneousSolution_iff.mp hsol s hs
    have hexp_arg :
        HasDerivWithinAt (fun u ↦ r * q u - u * φ)
          (r * (totalPopulation μ x s / (k * z s)) - 1 * φ) I s :=
      ((hq s hs).const_mul r).sub ((hasDerivWithinAt_id s I).mul_const φ)
    have hexp :
        HasDerivWithinAt (fun u ↦ Real.exp (r * q u - u * φ))
          (Real.exp (r * q s - s * φ) * (r * (totalPopulation μ x s / (k * z s)) - 1 * φ)) I s := by
      change HasDerivWithinAt (Real.exp ∘ fun u ↦ r * q u - u * φ) _ I s
      exact (Real.hasDerivAt_exp (r * q s - s * φ)).comp_hasDerivWithinAt s hexp_arg
    convert (hx_deriv ω).mul hexp using 1
    dsimp only [φ]
    rw [effectiveRate_apply]
    ring
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le hg (fun _ _ ↦ by simp) h0 ht
  have hgt_eq : g t = g 0 := by
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    exact hnorm
  have hg0 : g 0 = x 0 ω := by
    simp [g, hq0]
  rw [hg0] at hgt_eq
  calc
    x t ω = x t ω * (Real.exp (r * q t - t * φ) * Real.exp (-r * q t + t * φ)) := by
      rw [← Real.exp_add]
      have hzero : r * q t - t * φ + (-r * q t + t * φ) = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one]
    _ = g t * Real.exp (-r * q t + t * φ) := by
      dsimp only [g]
      ring
    _ = x 0 ω * Real.exp (-r * q t + t * effectiveRate r f (c ω)) := by
      rw [hgt_eq]

/-! ## Reduced observables and forward Reduction Theorem -/

/-- Total population `N_red(t) = N₀ * exp(-r * q(t)) * M_{r c + f(c)}(t)` reconstructed from
the initial population `N₀`, initial clone probability measure `P₀`, and auxiliary variable
`q(t)`. -/
noncomputable def reducedPopulation (N₀ r : ℝ) (f : ℝ → ℝ) (P₀ : Measure Ω) (c : Ω → ℝ)
    (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  N₀ * Real.exp (-r * q t) *
    ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) P₀ t

theorem reducedPopulation_def (N₀ r : ℝ) (f : ℝ → ℝ) (P₀ : Measure Ω) (c : Ω → ℝ)
    (q : ℝ → ℝ) :
    reducedPopulation N₀ r f P₀ c q = fun t ↦
      N₀ * Real.exp (-r * q t) *
        ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) P₀ t := by
  rfl

@[simp]
theorem reducedPopulation_apply (N₀ r : ℝ) (f : ℝ → ℝ) (P₀ : Measure Ω) (c : Ω → ℝ)
    (q : ℝ → ℝ) (t : ℝ) :
    reducedPopulation N₀ r f P₀ c q t =
      N₀ * Real.exp (-r * q t) *
        ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) P₀ t := by
  rfl

/-- Mean consumption parameter `E^t[c] = ∫ c ω dP_t(ω)` evaluated against the exponentially
tilted clone probability measure `P_t = tiltedDistribution P₀ r f c t`. -/
noncomputable def reducedExpectation (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ)
    (t : ℝ) : ℝ :=
  ∫ ω, c ω ∂(tiltedDistribution P₀ r f c t)

theorem reducedExpectation_def (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) :
    reducedExpectation P₀ r f c = fun t ↦
      ∫ ω, c ω ∂(tiltedDistribution P₀ r f c t) := by
  rfl

@[simp]
theorem reducedExpectation_apply (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) (t : ℝ) :
    reducedExpectation P₀ r f c t =
      ∫ ω, c ω ∂(tiltedDistribution P₀ r f c t) := by
  rfl

/-- At `t = 0` with `q 0 = 0` and a probability measure `P₀`, `reducedPopulation` equals `N₀`. -/
theorem reducedPopulation_zero (N₀ r : ℝ) (f : ℝ → ℝ) (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (c : Ω → ℝ) {q : ℝ → ℝ} (hq0 : q 0 = 0) :
    reducedPopulation N₀ r f P₀ c q 0 = N₀ := by
  simp [hq0]

/-- At `t = 0` for a probability measure `P₀`, `reducedExpectation` equals `∫ ω, c ω ∂P₀`. -/
theorem reducedExpectation_zero (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (r : ℝ) (f : ℝ → ℝ)
    (c : Ω → ℝ) :
    reducedExpectation P₀ r f c 0 = ∫ ω, c ω ∂P₀ := by
  rw [reducedExpectation_apply, tiltedDistribution_zero]

/-- Expectation of `g` under `cloneProbMeasure μ x t` written as `N(t)⁻¹ * ∫ g ω * x t ω dμ`. -/
theorem integral_cloneProbMeasure_eq_inv_mul {μ : Measure Ω} {x : ℝ → Ω → ℝ} {t : ℝ}
    (hx_nonneg : ∀ ω, 0 ≤ x t ω) (hx_int : Integrable (x t) μ)
    (hN_pos : 0 < totalPopulation μ x t) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(cloneProbMeasure μ x t) =
      (totalPopulation μ x t)⁻¹ * ∫ ω, g ω * x t ω ∂μ := by
  rw [integral_cloneProbMeasure hx_nonneg hx_int hN_pos g, div_eq_inv_mul]

/-- A real function `g` is integrable with respect to `cloneProbMeasure μ x t` if and only if
`ω ↦ x t ω * g ω` is integrable with respect to `μ`. -/
theorem integrable_cloneProbMeasure_iff {μ : Measure Ω} {x : ℝ → Ω → ℝ} {t : ℝ}
    (hx_nonneg : ∀ ω, 0 ≤ x t ω) (hx_int : Integrable (x t) μ)
    (hN_pos : 0 < totalPopulation μ x t) (g : Ω → ℝ) :
    Integrable g (cloneProbMeasure μ x t) ↔ Integrable (fun ω ↦ x t ω * g ω) μ := by
  have hc0 : ENNReal.ofReal (totalPopulation μ x t)⁻¹ ≠ 0 := by
    simp [hN_pos]
  rw [cloneProbMeasure_def, integrable_smul_measure hc0 ENNReal.ofReal_ne_top,
    integrable_withDensity_iff_integrable_smul₀' hx_int.1.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr! 2 with ω
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hx_nonneg ω)]

/-- Set Lebesgue integral against `cloneProbMeasure μ x t`. -/
private theorem setLIntegral_cloneProbMeasure {μ : Measure Ω} {x : ℝ → Ω → ℝ} {t : ℝ}
    (hx_int : Integrable (x t) μ) (g : Ω → ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet s) :
    ∫⁻ ω in s, g ω ∂(cloneProbMeasure μ x t) =
      ENNReal.ofReal (totalPopulation μ x t)⁻¹ *
        ∫⁻ ω in s, ENNReal.ofReal (x t ω) * g ω ∂μ := by
  rw [cloneProbMeasure_def, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ
      hx_int.1.aemeasurable.ennreal_ofReal.restrict g hs
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- The moment-generating function of the net growth rate `r * c + f(c)` under the initial
clone probability measure `P₀ = cloneProbMeasure μ x 0` equals the normalized exponential
moment `N(0)⁻¹ * ∫ x(0, ω) * exp(t * (r * c(ω) + f(c(ω)))) dμ(ω)`. -/
theorem mgf_effectiveRate_eq_integral {r : ℝ} {f : ℝ → ℝ} {μ : Measure Ω} {c : Ω → ℝ}
    {x : ℝ → Ω → ℝ} (hx0_nonneg : ∀ ω, 0 ≤ x 0 ω) (hx0_int : Integrable (x 0) μ)
    (hN0_pos : 0 < totalPopulation μ x 0) (t : ℝ) :
    ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) (cloneProbMeasure μ x 0) t =
      (totalPopulation μ x 0)⁻¹ *
        ∫ ω, x 0 ω * Real.exp (t * effectiveRate r f (c ω)) ∂μ := by
  rw [ProbabilityTheory.mgf, integral_cloneProbMeasure_eq_inv_mul hx0_nonneg hx0_int hN0_pos]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  ring

/-- Total population size `N(t)` expressed in terms of the initial population `N(0)`, the
cumulative quota `q(t)`, and the MGF of `r * c + f(c)` under `cloneProbMeasure μ x 0`. -/
theorem totalPopulation_eq_mgf {r k e γ δ : ℝ} {f : ℝ → ℝ} {μ : Measure Ω} {c : Ω → ℝ}
    {x : ℝ → Ω → ℝ} {z : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hsol : IsHeterogeneousSolution r k e γ δ f μ c x z I)
    {q : ℝ → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t)
    {t : ℝ} (ht : t ∈ I) :
    totalPopulation μ x t =
      totalPopulation μ x 0 * Real.exp (-r * q t) *
        ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) (cloneProbMeasure μ x 0) t := by
  obtain ⟨hx0_nonneg, _, hN0_pos, hx0_int, _, _, _⟩ := isHeterogeneousSolution_iff.mp hsol 0 h0
  rw [mgf_effectiveRate_eq_integral hx0_nonneg hx0_int hN0_pos t, totalPopulation_def]
  have h_eq :
      (fun ω ↦ x t ω) =
        fun ω ↦ Real.exp (-r * q t) * (x 0 ω * Real.exp (t * effectiveRate r f (c ω))) := by
    ext ω
    rw [heterogeneous_solution_exp_formula hI h0 hsol hq0 hq ht ω, Real.exp_add]
    ring
  rw [h_eq, integral_const_mul]
  have hN0_ne : totalPopulation μ x 0 ≠ 0 := hN0_pos.ne'
  field_simp

/-- If `x t ω = x 0 ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))`, the scalar factor
`Real.exp (-r * q t)` cancels upon normalization, so `cloneProbMeasure μ x t` coincides with
`tiltedDistribution (cloneProbMeasure μ x 0) r f c t`. -/
theorem cloneProbMeasure_eq_tiltedDistribution_of_exp_formula {r : ℝ} {f : ℝ → ℝ}
    {μ : Measure Ω} {c : Ω → ℝ} {x : ℝ → Ω → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hx0_nonneg : ∀ ω, 0 ≤ x 0 ω) (hx0_int : Integrable (x 0) μ)
    (hN0_pos : 0 < totalPopulation μ x 0) (hxt_int : Integrable (x t) μ)
    (hNt_pos : 0 < totalPopulation μ x t)
    (hxt_exp : ∀ ω, x t ω = x 0 ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))) :
    cloneProbMeasure μ x t = tiltedDistribution (cloneProbMeasure μ x 0) r f c t := by
  let P₀ := cloneProbMeasure μ x 0
  let φ : Ω → ℝ := fun ω ↦ effectiveRate r f (c ω)
  let M : ℝ := ProbabilityTheory.mgf φ P₀ t
  have hNt_eq : totalPopulation μ x t = totalPopulation μ x 0 * Real.exp (-r * q t) * M := by
    have h_eq : (fun ω ↦ x t ω) =
        fun ω ↦ Real.exp (-r * q t) * (x 0 ω * Real.exp (t * φ ω)) := by
      ext ω
      rw [hxt_exp ω, Real.exp_add]
      dsimp only [φ]
      ring
    rw [totalPopulation_def, h_eq, integral_const_mul]
    dsimp only [M, P₀, φ]
    rw [mgf_effectiveRate_eq_integral hx0_nonneg hx0_int hN0_pos t]
    have hN0_ne : totalPopulation μ x 0 ≠ 0 := hN0_pos.ne'
    field_simp
  have hM_pos : 0 < M := by
    by_contra hM_le
    push Not at hM_le
    have hle : totalPopulation μ x 0 * Real.exp (-r * q t) * M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN0_pos.le (Real.exp_nonneg _)) hM_le
    linarith [hNt_eq ▸ hNt_pos]
  ext s hs
  rw [tiltedDistribution_apply, tilted_apply' P₀ (fun ω ↦ t * φ ω) hs]
  have h_lhs : cloneProbMeasure μ x t s =
      ∫⁻ ω in s, ENNReal.ofReal ((totalPopulation μ x t)⁻¹ * x t ω) ∂μ := by
    have h1 : cloneProbMeasure μ x t s = ∫⁻ ω in s, 1 ∂(cloneProbMeasure μ x t) := by simp
    rw [h1, setLIntegral_cloneProbMeasure hxt_int (fun _ ↦ 1) hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hs fun ω _ ↦ ?_
    rw [mul_one, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNt_pos.le)]
  have h_rhs :
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (t * φ ω) / ∫ y, Real.exp (t * φ y) ∂P₀) ∂P₀ =
        ∫⁻ ω in s,
          ENNReal.ofReal ((totalPopulation μ x 0)⁻¹ * (x 0 ω * (Real.exp (t * φ ω) / M))) ∂μ := by
    rw [setLIntegral_cloneProbMeasure hx0_int _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hs fun ω _ ↦ ?_
    dsimp only [Pi.mul_apply, M, ProbabilityTheory.mgf]
    rw [← ENNReal.ofReal_mul (hx0_nonneg ω),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hN0_pos.le)]
  rw [h_lhs, h_rhs]
  refine setLIntegral_congr_fun hs fun ω _ ↦ ?_
  congr 1
  rw [hNt_eq, hxt_exp ω, Real.exp_add]
  dsimp only [φ]
  have hN0_ne : totalPopulation μ x 0 ≠ 0 := hN0_pos.ne'
  have hexp_ne : Real.exp (-r * q t) ≠ 0 := (Real.exp_pos _).ne'
  have hM_ne : M ≠ 0 := hM_pos.ne'
  field_simp

/-- Normalized clone probability distribution `P_t = cloneProbMeasure μ x t` coincides with the
exponentially tilted initial distribution `tiltedDistribution (cloneProbMeasure μ x 0) r f c t`
along any solution of the heterogeneous consumer-resource system. -/
theorem cloneProbMeasure_eq_tiltedDistribution {r k e γ δ : ℝ} {f : ℝ → ℝ} {μ : Measure Ω}
    {c : Ω → ℝ} {x : ℝ → Ω → ℝ} {z : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hsol : IsHeterogeneousSolution r k e γ δ f μ c x z I)
    {q : ℝ → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t)
    {t : ℝ} (ht : t ∈ I) :
    cloneProbMeasure μ x t = tiltedDistribution (cloneProbMeasure μ x 0) r f c t := by
  obtain ⟨hx0_nonneg, _, hN0_pos, hx0_int, _, _, _⟩ := isHeterogeneousSolution_iff.mp hsol 0 h0
  obtain ⟨_, _, hNt_pos, hxt_int, _, _, _⟩ := isHeterogeneousSolution_iff.mp hsol t ht
  exact cloneProbMeasure_eq_tiltedDistribution_of_exp_formula hx0_nonneg hx0_int hN0_pos
    hxt_int hNt_pos (heterogeneous_solution_exp_formula hI h0 hsol hq0 hq ht)

/-- Mean consumption parameter `E^t[c]` at time `t ∈ I` equals the expectation of `c` under
the exponentially tilted initial distribution
`tiltedDistribution (cloneProbMeasure μ x 0) r f c t`. -/
theorem cloneExpectation_eq_tilted_integral {r k e γ δ : ℝ} {f : ℝ → ℝ} {μ : Measure Ω}
    {c : Ω → ℝ} {x : ℝ → Ω → ℝ} {z : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hsol : IsHeterogeneousSolution r k e γ δ f μ c x z I)
    {q : ℝ → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t)
    {t : ℝ} (ht : t ∈ I) :
    cloneExpectation μ c x t =
      ∫ ω, c ω ∂(tiltedDistribution (cloneProbMeasure μ x 0) r f c t) := by
  obtain ⟨hxt_nonneg, _, hNt_pos, hxt_int, _, _, _⟩ := isHeterogeneousSolution_iff.mp hsol t ht
  rw [cloneExpectation_eq_integral_cloneProbMeasure hxt_nonneg hxt_int hNt_pos,
    cloneProbMeasure_eq_tiltedDistribution hI h0 hsol hq0 hq ht]

/-- Forward Reduction Theorem: along any heterogeneous solution `(x, z)` on a convex set `I`
containing `0` with auxiliary quota `q`, the pair `(z, q)` satisfies the closed non-autonomous
two-dimensional differential system driven by `reducedPopulation` and `reducedExpectation`. -/
theorem reduced_2D_ODE_of_heterogeneous {r k e γ δ : ℝ} {f : ℝ → ℝ} {μ : Measure Ω}
    {c : Ω → ℝ} {x : ℝ → Ω → ℝ} {z : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hsol : IsHeterogeneousSolution r k e γ δ f μ c x z I)
    {q : ℝ → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt q
        (reducedPopulation (totalPopulation μ x 0) r f (cloneProbMeasure μ x 0) c q t /
          (k * z t)) I t ∧
      HasDerivWithinAt z
        (γ - δ * z t +
          e * reducedPopulation (totalPopulation μ x 0) r f (cloneProbMeasure μ x 0) c q t *
            (1 - reducedExpectation (cloneProbMeasure μ x 0) r f c t) /
            (reducedPopulation (totalPopulation μ x 0) r f (cloneProbMeasure μ x 0) c q t +
              z t)) I t := by
  obtain ⟨_, _, hNt_pos, hxt_int, hcxt_int, _, hz_deriv⟩ :=
    isHeterogeneousSolution_iff.mp hsol t ht
  have hN_eq : totalPopulation μ x t =
      reducedPopulation (totalPopulation μ x 0) r f (cloneProbMeasure μ x 0) c q t := by
    rw [reducedPopulation_apply]
    exact totalPopulation_eq_mgf hI h0 hsol hq0 hq ht
  have hE_eq : cloneExpectation μ c x t =
      reducedExpectation (cloneProbMeasure μ x 0) r f c t := by
    rw [reducedExpectation_apply]
    exact cloneExpectation_eq_tilted_integral hI h0 hsol hq0 hq ht
  refine ⟨?_, ?_⟩
  · simpa only [hN_eq] using hq t ht
  · rw [resourceFlux_eq_totalPopulation_mul_one_sub hxt_int hcxt_int hNt_pos.ne', hN_eq, hE_eq]
      at hz_deriv
    convert hz_deriv using 2
    ring

/-! ## Converse reconstruction theorem -/

/-- Converse Reduction Theorem: given a nonnegative integrable initial density `x₀` with positive
total mass `N₀ = ∫ x₀ dμ` and initial clone probability measure `P₀`, any solution `(z, q)` (with
`q 0 = 0` and `z > 0`) on a time set `I` of the reduced two-dimensional system reconstructs an
exact solution `x t ω = x₀ ω * exp(-r * q t + t * (r * c ω + f (c ω)))` of the full
heterogeneous consumer-resource differential system, matching `reducedPopulation`,
`reducedExpectation`, and `tiltedDistribution`. -/
theorem reduction_converse {r k e γ δ : ℝ} {f : ℝ → ℝ} {μ : Measure Ω} {c : Ω → ℝ}
    {x₀ : Ω → ℝ} (hx₀_nonneg : ∀ ω, 0 ≤ x₀ ω) (hx₀_int : Integrable x₀ μ)
    (hN₀_pos : 0 < ∫ ω, x₀ ω ∂μ) {q z : ℝ → ℝ} {I : Set ℝ}
    (hq0 : q 0 = 0) (hz_pos : ∀ t ∈ I, 0 < z t)
    (hint_exp : ∀ t ∈ I,
      Integrable (fun ω ↦ Real.exp (t * effectiveRate r f (c ω)))
        (cloneProbMeasure μ (fun _ ↦ x₀) 0))
    (hint_mul_exp : ∀ t ∈ I,
      Integrable (fun ω ↦ c ω * Real.exp (t * effectiveRate r f (c ω)))
        (cloneProbMeasure μ (fun _ ↦ x₀) 0))
    (hq_deriv : ∀ t ∈ I,
      HasDerivWithinAt q
        (reducedPopulation (∫ ω, x₀ ω ∂μ) r f (cloneProbMeasure μ (fun _ ↦ x₀) 0) c q t /
          (k * z t)) I t)
    (hz_deriv : ∀ t ∈ I,
      HasDerivWithinAt z
        (γ - δ * z t +
          e * reducedPopulation (∫ ω, x₀ ω ∂μ) r f (cloneProbMeasure μ (fun _ ↦ x₀) 0) c q t *
            (1 - reducedExpectation (cloneProbMeasure μ (fun _ ↦ x₀) 0) r f c t) /
            (reducedPopulation (∫ ω, x₀ ω ∂μ) r f (cloneProbMeasure μ (fun _ ↦ x₀) 0) c q t +
              z t)) I t) :
    IsHeterogeneousSolution r k e γ δ f μ c
        (fun t ω ↦ x₀ ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))) z I ∧
      (∀ t ∈ I,
        totalPopulation μ
            (fun t ω ↦ x₀ ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))) t =
          reducedPopulation (∫ ω, x₀ ω ∂μ) r f (cloneProbMeasure μ (fun _ ↦ x₀) 0) c q t) ∧
      (∀ t ∈ I,
        cloneExpectation μ c
            (fun t ω ↦ x₀ ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))) t =
          reducedExpectation (cloneProbMeasure μ (fun _ ↦ x₀) 0) r f c t) ∧
      (∀ t ∈ I,
        cloneProbMeasure μ
            (fun t ω ↦ x₀ ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))) t =
          tiltedDistribution (cloneProbMeasure μ (fun _ ↦ x₀) 0) r f c t) := by
  let x : ℝ → Ω → ℝ := fun t ω ↦ x₀ ω * Real.exp (-r * q t + t * effectiveRate r f (c ω))
  let N₀ := ∫ ω, x₀ ω ∂μ
  let P₀ := cloneProbMeasure μ (fun _ ↦ x₀) 0
  have hx_zero : x 0 = x₀ := by
    ext ω
    simp [x, hq0]
  have hN_zero : totalPopulation μ x 0 = N₀ := by
    rw [totalPopulation_def, hx_zero]
  have hN_init : totalPopulation μ (fun _ ↦ x₀) 0 = N₀ := by
    rw [totalPopulation_def]
  have hP_zero : cloneProbMeasure μ x 0 = P₀ := by
    dsimp only [P₀]
    rw [cloneProbMeasure_def, cloneProbMeasure_def, hN_zero, hN_init, hx_zero]
  have hP_prob : IsProbabilityMeasure P₀ := by
    refine isProbabilityMeasure_cloneProbMeasure (Filter.Eventually.of_forall hx₀_nonneg) hx₀_int ?_
    rwa [hN_init]
  have hx_int : ∀ t ∈ I, Integrable (x t) μ := by
    intro t ht
    have h1 : Integrable (fun ω ↦ x₀ ω * Real.exp (t * effectiveRate r f (c ω))) μ :=
      (integrable_cloneProbMeasure_iff hx₀_nonneg hx₀_int (hN_init.symm ▸ hN₀_pos)
        (fun ω ↦ Real.exp (t * effectiveRate r f (c ω)))).mp (hint_exp t ht)
    have h2 : x t =
        fun ω ↦ Real.exp (-r * q t) * (x₀ ω * Real.exp (t * effectiveRate r f (c ω))) := by
      ext ω
      dsimp only [x]
      rw [Real.exp_add]
      ring
    rw [h2]
    exact h1.const_mul (Real.exp (-r * q t))
  have hcx_int : ∀ t ∈ I, Integrable (fun ω ↦ c ω * x t ω) μ := by
    intro t ht
    have h1 : Integrable (fun ω ↦ x₀ ω * (c ω * Real.exp (t * effectiveRate r f (c ω)))) μ :=
      (integrable_cloneProbMeasure_iff hx₀_nonneg hx₀_int (hN_init.symm ▸ hN₀_pos)
        (fun ω ↦ c ω * Real.exp (t * effectiveRate r f (c ω)))).mp (hint_mul_exp t ht)
    have h2 : (fun ω ↦ c ω * x t ω) =
        fun ω ↦
          Real.exp (-r * q t) * (x₀ ω * (c ω * Real.exp (t * effectiveRate r f (c ω)))) := by
      ext ω
      dsimp only [x]
      rw [Real.exp_add]
      ring
    rw [h2]
    exact h1.const_mul (Real.exp (-r * q t))
  have hN_eq : ∀ t ∈ I, totalPopulation μ x t = reducedPopulation N₀ r f P₀ c q t := by
    intro t ht
    rw [totalPopulation_def, reducedPopulation_apply]
    have h_eq : x t =
        fun ω ↦ Real.exp (-r * q t) * (x₀ ω * Real.exp (t * effectiveRate r f (c ω))) := by
      ext ω
      dsimp only [x]
      rw [Real.exp_add]
      ring
    have hmgf : ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) P₀ t =
        N₀⁻¹ * ∫ ω, x₀ ω * Real.exp (t * effectiveRate r f (c ω)) ∂μ := by
      simpa only [P₀, hN_init] using
        mgf_effectiveRate_eq_integral (x := fun _ ↦ x₀) hx₀_nonneg hx₀_int
          (hN_init.symm ▸ hN₀_pos) t
    rw [h_eq, integral_const_mul, hmgf]
    have hN₀_ne : N₀ ≠ 0 := hN₀_pos.ne'
    field_simp
  have hN_pos : ∀ t ∈ I, 0 < totalPopulation μ x t := by
    intro t ht
    rw [hN_eq t ht, reducedPopulation_apply]
    have hmgf_pos : 0 < ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) P₀ t :=
      ProbabilityTheory.mgf_pos (hint_exp t ht)
    exact mul_pos (mul_pos hN₀_pos (Real.exp_pos _)) hmgf_pos
  have hP_eq : ∀ t ∈ I, cloneProbMeasure μ x t = tiltedDistribution P₀ r f c t := by
    intro t ht
    rw [← hP_zero]
    refine cloneProbMeasure_eq_tiltedDistribution_of_exp_formula (q := q)
      (hx_zero ▸ hx₀_nonneg) (hx_zero ▸ hx₀_int) (hN_zero ▸ hN₀_pos)
      (hx_int t ht) (hN_pos t ht) fun ω ↦ ?_
    dsimp only [x]
    simp [hq0]
  have hE_eq : ∀ t ∈ I, cloneExpectation μ c x t = reducedExpectation P₀ r f c t := by
    intro t ht
    rw [cloneExpectation_eq_integral_cloneProbMeasure (x := x) (t := t)
      (fun ω ↦ mul_nonneg (hx₀_nonneg ω) (Real.exp_nonneg _)) (hx_int t ht) (hN_pos t ht),
      hP_eq t ht, reducedExpectation_apply]
  refine ⟨?_, hN_eq, hE_eq, hP_eq⟩
  rw [isHeterogeneousSolution_iff]
  intro t ht
  refine ⟨fun ω ↦ mul_nonneg (hx₀_nonneg ω) (Real.exp_nonneg _), hz_pos t ht, hN_pos t ht,
    hx_int t ht, hcx_int t ht, fun ω ↦ ?_, ?_⟩
  · have hq_t : HasDerivWithinAt q (totalPopulation μ x t / (k * z t)) I t := by
      simpa only [hN_eq t ht] using hq_deriv t ht
    let φ := effectiveRate r f (c ω)
    have harg :
        HasDerivWithinAt (fun s ↦ -r * q s + s * φ)
          (-r * (totalPopulation μ x t / (k * z t)) + 1 * φ) I t :=
      ((hq_t.const_mul (-r)).add ((hasDerivWithinAt_id t I).mul_const φ))
    have hexp :
        HasDerivWithinAt (fun s ↦ Real.exp (-r * q s + s * φ))
          (Real.exp (-r * q t + t * φ) *
            (-r * (totalPopulation μ x t / (k * z t)) + 1 * φ)) I t := by
      change HasDerivWithinAt (Real.exp ∘ fun s ↦ -r * q s + s * φ) _ I t
      exact (Real.hasDerivAt_exp (-r * q t + t * φ)).comp_hasDerivWithinAt t harg
    convert hexp.const_mul (x₀ ω) using 1
    dsimp only [x, φ]
    rw [effectiveRate_apply]
    ring
  · have hz_t := hz_deriv t ht
    rw [← hN_eq t ht, ← hE_eq t ht] at hz_t
    rw [resourceFlux_eq_totalPopulation_mul_one_sub (hx_int t ht) (hcx_int t ht)
      (hN_pos t ht).ne']
    convert hz_t using 2
    dsimp only [x]
    ring

/-! ## MGF/CGF moment identities and homogeneous Dirac specialization -/

/-- In the absence of punishment or reward (`f = 0`), the MGF of the effective growth rate
`effectiveRate r 0 ∘ c` at `t` reduces to the MGF of the consumption trait `c` evaluated at
`r * t`. -/
theorem noPunishment_mgf_eq (r : ℝ) (P₀ : Measure Ω) (c : Ω → ℝ) (t : ℝ) :
    ProbabilityTheory.mgf (effectiveRate r 0 ∘ c) P₀ t =
      ProbabilityTheory.mgf c P₀ (r * t) := by
  have h_comp : (effectiveRate r 0 ∘ c) = fun ω ↦ r * c ω := by
    ext ω
    simp [effectiveRate_apply]
  rw [h_comp, ProbabilityTheory.mgf_const_mul]

/-- In the absence of punishment or reward (`f = 0`), the cumulant-generating function of
`effectiveRate r 0 ∘ c` at `t` equals `ProbabilityTheory.cgf c P₀ (r * t)`. -/
theorem noPunishment_cgf_eq (r : ℝ) (P₀ : Measure Ω) (c : Ω → ℝ) (t : ℝ) :
    ProbabilityTheory.cgf (effectiveRate r 0 ∘ c) P₀ t =
      ProbabilityTheory.cgf c P₀ (r * t) := by
  rw [ProbabilityTheory.cgf, noPunishment_mgf_eq, ProbabilityTheory.cgf]

/-- The expectation of the net clone growth rate `r * c + f(c)` under the exponentially tilted
distribution `tiltedDistribution P₀ r f c t` equals the first derivative of the CGF of
`r * c + f(c)` at `t`. -/
theorem cgf_deriv_eq_tilted_effectiveRate {r : ℝ} {f : ℝ → ℝ} {P₀ : Measure Ω} {c : Ω → ℝ}
    {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet
      (fun ω ↦ effectiveRate r f (c ω)) P₀)) :
    ∫ ω, effectiveRate r f (c ω) ∂(tiltedDistribution P₀ r f c t) =
      deriv (ProbabilityTheory.cgf (fun ω ↦ effectiveRate r f (c ω)) P₀) t := by
  rw [tiltedDistribution_apply]
  exact ProbabilityTheory.integral_tilted_mul_self ht

/-- In the absence of punishment (`f = 0`) with `r ≠ 0`, the reduced mean consumption rate
`E^t[c]` is recovered directly from the derivative of the cumulant-generating function of
`effectiveRate r 0 ∘ c`: `E^t[c] = r⁻¹ * deriv (cgf (effectiveRate r 0 ∘ c) P₀) t`. -/
theorem noPunishment_reducedExpectation_eq_inv_mul_deriv_cgf {r : ℝ} (hr : r ≠ 0)
    {P₀ : Measure Ω} {c : Ω → ℝ} {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (effectiveRate r 0 ∘ c) P₀)) :
    reducedExpectation P₀ r 0 c t =
      r⁻¹ * deriv (ProbabilityTheory.cgf (effectiveRate r 0 ∘ c) P₀) t := by
  have hcgf := cgf_deriv_eq_tilted_effectiveRate (r := r) (f := 0) (P₀ := P₀) (c := c) ht
  have hmul : ∫ ω, effectiveRate r 0 (c ω) ∂(tiltedDistribution P₀ r 0 c t) =
      r * reducedExpectation P₀ r 0 c t := by
    rw [reducedExpectation_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [effectiveRate_apply]
  rw [hmul] at hcgf
  rw [← inv_mul_cancel_left₀ hr (reducedExpectation P₀ r 0 c t), hcgf]
  rfl

/-- The variance of the net clone growth rate `r * c + f(c)` under the exponentially tilted
distribution `tiltedDistribution P₀ r f c t` equals the second derivative of the CGF of
`r * c + f(c)` at `t`. -/
theorem cgf_secondDeriv_eq_tilted_variance {r : ℝ} {f : ℝ → ℝ} {P₀ : Measure Ω} {c : Ω → ℝ}
    {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet
      (fun ω ↦ effectiveRate r f (c ω)) P₀)) :
    ProbabilityTheory.variance (fun ω ↦ effectiveRate r f (c ω))
      (tiltedDistribution P₀ r f c t) =
      iteratedDeriv 2 (ProbabilityTheory.cgf (fun ω ↦ effectiveRate r f (c ω)) P₀) t := by
  rw [tiltedDistribution_apply]
  exact ProbabilityTheory.variance_tilted_mul ht

/-- Exponential tilting preserves a Dirac probability measure `Measure.dirac ω₀`. -/
theorem tiltedDistribution_dirac [MeasurableSingletonClass Ω] (ω₀ : Ω) (r : ℝ) (f : ℝ → ℝ)
    (c : Ω → ℝ) (t : ℝ) :
    tiltedDistribution (Measure.dirac ω₀) r f c t = Measure.dirac ω₀ := by
  classical
  ext s hs
  rw [tiltedDistribution_apply, tilted_apply' (Measure.dirac ω₀) _ hs, integral_dirac,
    setLIntegral_dirac, Measure.dirac_apply' _ hs]
  split_ifs with hω₀
  · simp [hω₀]
  · simp [hω₀]

/-- For a Dirac initial clone distribution `Measure.dirac ω₀`, the reduced mean consumption
parameter is constant in time and equal to `c ω₀`. -/
theorem reducedExpectation_dirac [MeasurableSingletonClass Ω] (ω₀ : Ω) (r : ℝ) (f : ℝ → ℝ)
    (c : Ω → ℝ) (t : ℝ) :
    reducedExpectation (Measure.dirac ω₀) r f c t = c ω₀ := by
  rw [reducedExpectation_apply, tiltedDistribution_dirac, integral_dirac]

/-- For a Dirac initial clone distribution `Measure.dirac ω₀`, the reduced total population
simplifies to `N₀ * Real.exp (-r * q t + t * effectiveRate r f (c ω₀))`. -/
theorem reducedPopulation_dirac [MeasurableSingletonClass Ω] (N₀ r : ℝ) (f : ℝ → ℝ) (ω₀ : Ω)
    (c : Ω → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    reducedPopulation N₀ r f (Measure.dirac ω₀) c q t =
      N₀ * Real.exp (-r * q t + t * effectiveRate r f (c ω₀)) := by
  rw [reducedPopulation_apply, ProbabilityTheory.mgf_dirac', mul_assoc, ← Real.exp_add]

/-- Specialization to a parametrically homogeneous population (`P₀ = Measure.dirac ω₀`):
the tilted expectation is identically `c ω₀`, `N_red t = N₀ * exp(-r * q t + t * (r * c ω₀ +
f (c ω₀)))`, and `(N_red, z)` satisfies the homogeneous consumer-resource differential system. -/
theorem homogeneous_dirac_reduction [MeasurableSingletonClass Ω] {N₀ r k e γ δ : ℝ}
    {f : ℝ → ℝ} {ω₀ : Ω} {c : Ω → ℝ} {q z : ℝ → ℝ} {I : Set ℝ}
    (hq : ∀ t ∈ I,
      HasDerivWithinAt q (reducedPopulation N₀ r f (Measure.dirac ω₀) c q t / (k * z t)) I t)
    (hz : ∀ t ∈ I,
      HasDerivWithinAt z
        (γ - δ * z t +
          e * reducedPopulation N₀ r f (Measure.dirac ω₀) c q t *
            (1 - reducedExpectation (Measure.dirac ω₀) r f c t) /
            (reducedPopulation N₀ r f (Measure.dirac ω₀) c q t + z t)) I t)
    {t : ℝ} (ht : t ∈ I) :
    reducedExpectation (Measure.dirac ω₀) r f c t = c ω₀ ∧
      reducedPopulation N₀ r f (Measure.dirac ω₀) c q t =
        N₀ * Real.exp (-r * q t + t * effectiveRate r f (c ω₀)) ∧
      HasDerivWithinAt (reducedPopulation N₀ r f (Measure.dirac ω₀) c q)
        (reducedPopulation N₀ r f (Measure.dirac ω₀) c q t *
          (effectiveRate r f (c ω₀) -
            r * reducedPopulation N₀ r f (Measure.dirac ω₀) c q t / (k * z t))) I t ∧
      HasDerivWithinAt z
        (γ - δ * z t +
          e * reducedPopulation N₀ r f (Measure.dirac ω₀) c q t * (1 - c ω₀) /
            (reducedPopulation N₀ r f (Measure.dirac ω₀) c q t + z t)) I t := by
  let N_red := reducedPopulation N₀ r f (Measure.dirac ω₀) c q
  have hE : reducedExpectation (Measure.dirac ω₀) r f c t = c ω₀ :=
    reducedExpectation_dirac ω₀ r f c t
  have hN_fun : N_red = fun s ↦ N₀ * Real.exp (-r * q s + s * effectiveRate r f (c ω₀)) := by
    ext s
    exact reducedPopulation_dirac N₀ r f ω₀ c q s
  refine ⟨hE, congrFun hN_fun t, ?_, ?_⟩
  · change HasDerivWithinAt N_red
      (N_red t * (effectiveRate r f (c ω₀) - r * N_red t / (k * z t))) I t
    rw [hN_fun]
    let φ₀ := effectiveRate r f (c ω₀)
    have harg : HasDerivWithinAt (fun s ↦ -r * q s + s * φ₀)
        (-r * (N_red t / (k * z t)) + 1 * φ₀) I t :=
      ((hq t ht).const_mul (-r)).add ((hasDerivWithinAt_id t I).mul_const φ₀)
    have hexp :
        HasDerivWithinAt (fun s ↦ Real.exp (-r * q s + s * φ₀))
          (Real.exp (-r * q t + t * φ₀) * (-r * (N_red t / (k * z t)) + 1 * φ₀)) I t := by
      change HasDerivWithinAt (Real.exp ∘ fun s ↦ -r * q s + s * φ₀) _ I t
      exact (Real.hasDerivAt_exp (-r * q t + t * φ₀)).comp_hasDerivWithinAt t harg
    convert hexp.const_mul N₀ using 1
    dsimp only [N_red, φ₀]
    rw [reducedPopulation_dirac]
    ring
  · have hz_t := hz t ht
    rwa [hE] at hz_t

end MeasureModel

end Papers.arxiv_1212_3807

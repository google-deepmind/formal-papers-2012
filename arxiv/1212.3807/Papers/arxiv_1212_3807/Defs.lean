module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Core Definitions for Heterogeneous Consumer-Resource Punishment Models

This module defines the punishment and reward functions, the heterogeneous consumer-resource
differential system over a general clone measure space, the two-type resident-mutant system,
the exponentially tilted clone probability distribution, and the stationary support locus.

## Main declarations

- `punishModerate`, `punishSevere`, `punishSeparated`, `punishLinear`: the three nonlinear
  punishment/reward families and linear punishment baseline.
- `effectiveRate`, `supportSet`: the net clone growth coefficient `r * c + f c` and its level
  sets `supportSet f r K = {c ≥ 0 | r * c + f c = K}`.
- `totalPopulation`, `resourceFlux`, `cloneProbMeasure`, `cloneExpectation`: macro-observables
  and normalized clone probability measure for a heterogeneous population density.
- `tiltedDistribution`: the exponentially tilted clone measure `P₀.tilted (t * effectiveRate ·)`.
- `IsHeterogeneousSolution`: solution predicate for the heterogeneous consumer-resource ODEs.
- `residentMutantVF`, `IsTwoTypeSolution`: the 3D resident-mutant vector field and solution
  predicate, shown to coincide with `IsHeterogeneousSolution` on a two-point counting measure.

## Source correspondence

Corresponds to the Model Description, Adaptive Dynamics, Reduction Theorem, and Stationary
Distributions sections of `toc_forArXiv_a.tex` (`arXiv:1212.3807v1`,
Equations (1)-(2), (4), (8)-(12), and (16)). Compiled-source discrepancies in downstream
derivations are documented in `README.md#formalization-notes`.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1212_3807

/-! ## Punishment / reward functions -/

/-- Moderate punishment/reward function `f(c) = a * (1 - c) / (1 + c)` (Case 1). -/
noncomputable def punishModerate (a c : ℝ) : ℝ :=
  a * (1 - c) / (1 + c)

theorem punishModerate_def (a : ℝ) :
    punishModerate a = fun c ↦ a * (1 - c) / (1 + c) := by rfl

@[simp]
theorem punishModerate_apply (a c : ℝ) :
    punishModerate a c = a * (1 - c) / (1 + c) := by rfl

/-- Derivative of `punishModerate a` away from `c = -1`. -/
theorem hasDerivAt_punishModerate (a : ℝ) {c : ℝ} (hc : 1 + c ≠ 0) :
    HasDerivAt (punishModerate a) (-2 * a / (1 + c) ^ 2) c := by
  rw [punishModerate_def]
  have hnum : HasDerivAt (fun x : ℝ ↦ a * (1 - x)) (a * (-1)) c :=
    ((hasDerivAt_id c).const_sub (1 : ℝ)).const_mul a
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 c :=
    (hasDerivAt_id c).const_add (1 : ℝ)
  convert hnum.div hden hc using 1
  ring

/-- Severe punishment / generous reward function `f(c) = a * (1 - c)^3` (Case 2). -/
noncomputable def punishSevere (a c : ℝ) : ℝ :=
  a * (1 - c) ^ 3

theorem punishSevere_def (a : ℝ) :
    punishSevere a = fun c ↦ a * (1 - c) ^ 3 := by rfl

@[simp]
theorem punishSevere_apply (a c : ℝ) :
    punishSevere a c = a * (1 - c) ^ 3 := by rfl

/-- Derivative of `punishSevere a`. -/
theorem hasDerivAt_punishSevere (a c : ℝ) :
    HasDerivAt (punishSevere a) (-3 * a * (1 - c) ^ 2) c := by
  rw [punishSevere_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) c :=
    (hasDerivAt_id c).const_sub (1 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (3 * (1 - c) ^ 2 * (-1)) c :=
    h1.pow 3
  convert h3.const_mul a using 1
  ring

/-- Separated punishment and reward function `f(c) = ρ * (1 - c^η)` (Case 3). -/
noncomputable def punishSeparated (ρ η c : ℝ) : ℝ :=
  ρ * (1 - c ^ η)

theorem punishSeparated_def (ρ η : ℝ) :
    punishSeparated ρ η = fun c ↦ ρ * (1 - c ^ η) := by rfl

@[simp]
theorem punishSeparated_apply (ρ η c : ℝ) :
    punishSeparated ρ η c = ρ * (1 - c ^ η) := by rfl

/-- Derivative of `punishSeparated ρ η` on `(0, ∞)`. -/
theorem hasDerivAt_punishSeparated (ρ η : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (punishSeparated ρ η) (-ρ * η * c ^ (η - 1)) c := by
  rw [punishSeparated_def]
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ η) (η * c ^ (η - 1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ η) (-(η * c ^ (η - 1))) c :=
    hrpow.const_sub (1 : ℝ)
  convert hsub.const_mul ρ using 1
  ring

/-- Linear punishment/reward function `f(c) = a * c`. -/
noncomputable def punishLinear (a c : ℝ) : ℝ :=
  a * c

theorem punishLinear_def (a : ℝ) :
    punishLinear a = fun c ↦ a * c := by rfl

@[simp]
theorem punishLinear_apply (a c : ℝ) :
    punishLinear a c = a * c := by rfl

/-- Net intrinsic Malthusian growth coefficient `r * c + f c`. -/
noncomputable def effectiveRate (r : ℝ) (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  r * c + f c

theorem effectiveRate_def (r : ℝ) (f : ℝ → ℝ) :
    effectiveRate r f = fun c ↦ r * c + f c := by rfl

@[simp]
theorem effectiveRate_apply (r : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    effectiveRate r f c = r * c + f c := by rfl

/-- Nonnegative locus `S(K) = {c ≥ 0 | r * c + f c = K}` supporting stationary states. -/
def supportSet (f : ℝ → ℝ) (r K : ℝ) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ effectiveRate r f c = K}

theorem supportSet_def (f : ℝ → ℝ) (r K : ℝ) :
    supportSet f r K = {c : ℝ | 0 ≤ c ∧ effectiveRate r f c = K} := by rfl

@[simp]
theorem mem_supportSet_iff {f : ℝ → ℝ} {r K c : ℝ} :
    c ∈ supportSet f r K ↔ 0 ≤ c ∧ r * c + f c = K := by rfl

/-! ## Heterogeneous consumer-resource system and tilted distributions -/

section MeasureModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total consumer population `N(t) = ∫ x(t, ω) dμ(ω)` at time `t`. -/
noncomputable def totalPopulation (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, x t ω ∂μ

theorem totalPopulation_def (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) :
    totalPopulation μ x t = ∫ ω, x t ω ∂μ := by rfl

/-- Net resource flux `∫ x(t, ω) * (1 - c ω) dμ(ω)` contributed by consumers. -/
noncomputable def resourceFlux (μ : Measure Ω) (c : Ω → ℝ) (x : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, x t ω * (1 - c ω) ∂μ

theorem resourceFlux_def (μ : Measure Ω) (c : Ω → ℝ) (x : ℝ → Ω → ℝ) (t : ℝ) :
    resourceFlux μ c x t = ∫ ω, x t ω * (1 - c ω) ∂μ := by rfl

/-- Normalized clone probability measure `P_t` associated with density `x t` over `μ`. -/
noncomputable def cloneProbMeasure (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) : Measure Ω :=
  (ENNReal.ofReal (totalPopulation μ x t)⁻¹) •
    μ.withDensity (fun ω ↦ ENNReal.ofReal (x t ω))

theorem cloneProbMeasure_def (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) :
    cloneProbMeasure μ x t =
      (ENNReal.ofReal (totalPopulation μ x t)⁻¹) •
        μ.withDensity (fun ω ↦ ENNReal.ofReal (x t ω)) := by rfl

/-- Mean consumption parameter `E^t[c] = (∫ c ω * x t ω dμ) / N(t)`. -/
noncomputable def cloneExpectation (μ : Measure Ω) (c : Ω → ℝ) (x : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  (∫ ω, c ω * x t ω ∂μ) / totalPopulation μ x t

theorem cloneExpectation_def (μ : Measure Ω) (c : Ω → ℝ) (x : ℝ → Ω → ℝ) (t : ℝ) :
    cloneExpectation μ c x t = (∫ ω, c ω * x t ω ∂μ) / totalPopulation μ x t := by rfl

/-- `cloneProbMeasure` is a probability measure whenever `x t` is nonnegative, integrable, and
has positive total population. -/
theorem isProbabilityMeasure_cloneProbMeasure {μ : Measure Ω} {x : ℝ → Ω → ℝ} {t : ℝ}
    (hx_nonneg : ∀ᵐ ω ∂μ, 0 ≤ x t ω) (hx_int : Integrable (x t) μ)
    (hN_pos : 0 < totalPopulation μ x t) :
    IsProbabilityMeasure (cloneProbMeasure μ x t) := by
  refine ⟨?_⟩
  rw [cloneProbMeasure_def, smul_apply, smul_eq_mul]
  have hwd : (μ.withDensity fun ω ↦ ENNReal.ofReal (x t ω)) Set.univ =
      ENNReal.ofReal (totalPopulation μ x t) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, totalPopulation_def,
      ← ofReal_integral_eq_lintegral_ofReal hx_int hx_nonneg]
  rw [hwd, ← ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le), inv_mul_cancel₀ hN_pos.ne',
    ENNReal.ofReal_one]

/-- Integration against `cloneProbMeasure μ x t` reduces to weighted integration against `μ`. -/
theorem integral_cloneProbMeasure {μ : Measure Ω} {x : ℝ → Ω → ℝ} {t : ℝ}
    (hx_nonneg : ∀ ω, 0 ≤ x t ω) (hx_int : Integrable (x t) μ)
    (hN_pos : 0 < totalPopulation μ x t) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(cloneProbMeasure μ x t) = (∫ ω, g ω * x t ω ∂μ) / totalPopulation μ x t := by
  simp only [cloneProbMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
  have hwd : ∫ ω, g ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (x t ω)) =
      ∫ ω, x t ω * g ω ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hx_int.1.aemeasurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun ω ↦ ENNReal.ofReal_lt_top) g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hx_nonneg ω)]
  rw [hwd]
  have hcomm : ∫ ω, x t ω * g ω ∂μ = ∫ ω, g ω * x t ω ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [hcomm, smul_eq_mul, inv_mul_eq_div]

/-- `cloneExpectation` equals the expectation of `c` under `cloneProbMeasure`. -/
theorem cloneExpectation_eq_integral_cloneProbMeasure {μ : Measure Ω} {c : Ω → ℝ}
    {x : ℝ → Ω → ℝ} {t : ℝ} (hx_nonneg : ∀ ω, 0 ≤ x t ω) (hx_int : Integrable (x t) μ)
    (hN_pos : 0 < totalPopulation μ x t) :
    cloneExpectation μ c x t = ∫ ω, c ω ∂(cloneProbMeasure μ x t) := by
  rw [cloneExpectation_def, integral_cloneProbMeasure hx_nonneg hx_int hN_pos]

/-- Relation between `resourceFlux`, `totalPopulation`, and `cloneExpectation`:
`∫ x_c(t)(1 - c) dμ = N(t)(1 - E^t[c])`. -/
theorem resourceFlux_eq_totalPopulation_mul_one_sub {μ : Measure Ω} {c : Ω → ℝ}
    {x : ℝ → Ω → ℝ} {t : ℝ} (hx_int : Integrable (x t) μ)
    (hcx_int : Integrable (fun ω ↦ c ω * x t ω) μ) (hN_ne : totalPopulation μ x t ≠ 0) :
    resourceFlux μ c x t = totalPopulation μ x t * (1 - cloneExpectation μ c x t) := by
  rw [resourceFlux_def, totalPopulation_def, cloneExpectation_def, totalPopulation_def]
  have hsub : (fun ω ↦ x t ω * (1 - c ω)) = fun ω ↦ x t ω - c ω * x t ω := by
    ext ω; ring
  rw [hsub, integral_sub hx_int hcx_int, mul_sub, mul_one]
  congr 1
  exact (mul_div_cancel₀ _ hN_ne).symm

/-- Exponentially tilted clone probability distribution `P_t` obtained from an initial
probability measure `P₀` by `t * (r * c + f c)`. -/
noncomputable def tiltedDistribution (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ)
    (t : ℝ) : Measure Ω :=
  P₀.tilted (fun ω ↦ t * effectiveRate r f (c ω))

theorem tiltedDistribution_def (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) :
    tiltedDistribution P₀ r f c = fun t ↦ P₀.tilted (fun ω ↦ t * effectiveRate r f (c ω)) := by
  rfl

@[simp]
theorem tiltedDistribution_apply (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) (t : ℝ) :
    tiltedDistribution P₀ r f c t = P₀.tilted (fun ω ↦ t * effectiveRate r f (c ω)) := by rfl

theorem tiltedDistribution_zero (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) :
    tiltedDistribution P₀ r f c 0 = P₀ := by
  simp [tiltedDistribution_apply]

/-- Solution predicate for the heterogeneous consumer-resource differential system (Equations
(1)-(2)) on a time set `I`. -/
def IsHeterogeneousSolution (r k e γ δ : ℝ) (f : ℝ → ℝ) (μ : Measure Ω) (c : Ω → ℝ)
    (x : ℝ → Ω → ℝ) (z : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    (∀ ω, 0 ≤ x t ω) ∧
    0 < z t ∧
    0 < totalPopulation μ x t ∧
    Integrable (x t) μ ∧
    Integrable (fun ω ↦ c ω * x t ω) μ ∧
    (∀ ω, HasDerivWithinAt (fun s ↦ x s ω)
      (r * x t ω * (c ω - totalPopulation μ x t / (k * z t)) + x t ω * f (c ω)) I t) ∧
    HasDerivWithinAt z
      (γ + e * resourceFlux μ c x t / (z t + totalPopulation μ x t) - δ * z t) I t

theorem isHeterogeneousSolution_iff {r k e γ δ : ℝ} {f : ℝ → ℝ} {μ : Measure Ω} {c : Ω → ℝ}
    {x : ℝ → Ω → ℝ} {z : ℝ → ℝ} {I : Set ℝ} :
    IsHeterogeneousSolution r k e γ δ f μ c x z I ↔
      ∀ t ∈ I,
        (∀ ω, 0 ≤ x t ω) ∧
        0 < z t ∧
        0 < totalPopulation μ x t ∧
        Integrable (x t) μ ∧
        Integrable (fun ω ↦ c ω * x t ω) μ ∧
        (∀ ω, HasDerivWithinAt (fun s ↦ x s ω)
          (r * x t ω * (c ω - totalPopulation μ x t / (k * z t)) + x t ω * f (c ω)) I t) ∧
        HasDerivWithinAt z
          (γ + e * resourceFlux μ c x t / (z t + totalPopulation μ x t) - δ * z t) I t := by
  rfl

end MeasureModel

/-! ## Two-type resident-mutant ODE system -/

/-- Three-dimensional vector field of the resident-mutant-resource ODE system (Equation (4)),
acting on triples `(x_res, x_m, z)`. -/
noncomputable def residentMutantVF (r k γ e δ : ℝ) (f : ℝ → ℝ) (c_res c_m : ℝ) :
    ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | (x_res, x_m, z) =>
    (r * x_res * (c_res - (x_m + x_res) / (k * z)) + x_res * f c_res,
     r * x_m * (c_m - (x_m + x_res) / (k * z)) + x_m * f c_m,
     γ + e * (x_res * (1 - c_res) + x_m * (1 - c_m)) / (z + x_m + x_res) - δ * z)

theorem residentMutantVF_def (r k γ e δ : ℝ) (f : ℝ → ℝ) (c_res c_m : ℝ) :
    residentMutantVF r k γ e δ f c_res c_m = fun v : ℝ × ℝ × ℝ ↦
      (r * v.1 * (c_res - (v.2.1 + v.1) / (k * v.2.2)) + v.1 * f c_res,
       r * v.2.1 * (c_m - (v.2.1 + v.1) / (k * v.2.2)) + v.2.1 * f c_m,
       γ + e * (v.1 * (1 - c_res) + v.2.1 * (1 - c_m)) / (v.2.2 + v.2.1 + v.1) - δ * v.2.2) := by
  rfl

@[simp]
theorem residentMutantVF_apply (r k γ e δ : ℝ) (f : ℝ → ℝ) (c_res c_m x_res x_m z : ℝ) :
    residentMutantVF r k γ e δ f c_res c_m (x_res, x_m, z) =
      (r * x_res * (c_res - (x_m + x_res) / (k * z)) + x_res * f c_res,
       r * x_m * (c_m - (x_m + x_res) / (k * z)) + x_m * f c_m,
       γ + e * (x_res * (1 - c_res) + x_m * (1 - c_m)) / (z + x_m + x_res) - δ * z) := by rfl

/-- Solution predicate for the two-type resident-mutant system on `I` via `HasDerivWithinAt`. -/
def IsTwoTypeSolution (r k γ e δ : ℝ) (f : ℝ → ℝ) (c_res c_m : ℝ)
    (sol : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt sol (residentMutantVF r k γ e δ f c_res c_m (sol t)) I t

theorem isTwoTypeSolution_iff {r k γ e δ : ℝ} {f : ℝ → ℝ} {c_res c_m : ℝ}
    {sol : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsTwoTypeSolution r k γ e δ f c_res c_m sol I ↔
      ∀ t ∈ I, HasDerivWithinAt sol (residentMutantVF r k γ e δ f c_res c_m (sol t)) I t := by
  rfl

/-- `IsTwoTypeSolution` coincides with Mathlib's `IsIntegralCurveOn` for `residentMutantVF`. -/
theorem isTwoTypeSolution_iff_isIntegralCurveOn {r k γ e δ : ℝ} {f : ℝ → ℝ} {c_res c_m : ℝ}
    {sol : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsTwoTypeSolution r k γ e δ f c_res c_m sol I ↔
      IsIntegralCurveOn sol (fun _ v ↦ residentMutantVF r k γ e δ f c_res c_m v) I := by
  rw [isTwoTypeSolution_iff]
  rfl

/-- Specializing `IsHeterogeneousSolution` to counting measure on `Bool` (resident = `false`,
mutant = `true`) yields an exact solution of the two-type resident-mutant system. -/
theorem isTwoTypeSolution_of_heterogeneous_bool {r k γ e δ : ℝ} {f : ℝ → ℝ} {c_res c_m : ℝ}
    {x : ℝ → Bool → ℝ} {z : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsHeterogeneousSolution r k e γ δ f Measure.count
      (fun b ↦ if b then c_m else c_res) x z I) :
    IsTwoTypeSolution r k γ e δ f c_res c_m (fun t ↦ (x t false, x t true, z t)) I := by
  rw [isTwoTypeSolution_iff]
  rw [isHeterogeneousSolution_iff] at hsol
  intro t ht
  obtain ⟨_, _, _, _, _, hx_deriv, hz_deriv⟩ := hsol t ht
  have hN : totalPopulation Measure.count x t = x t true + x t false := by
    rw [totalPopulation_def, integral_fintype .of_finite]
    simp
  have hF : resourceFlux Measure.count (fun b ↦ if b then c_m else c_res) x t =
      x t false * (1 - c_res) + x t true * (1 - c_m) := by
    rw [resourceFlux_def, integral_fintype .of_finite]
    simp [add_comm]
  have hf := hx_deriv false
  have hm := hx_deriv true
  simp only [Bool.false_eq_true, ↓reduceIte, hN] at hf
  simp only [↓reduceIte, hN] at hm
  rw [hF, hN] at hz_deriv
  have hdz : HasDerivWithinAt z
      (γ + e * (x t false * (1 - c_res) + x t true * (1 - c_m)) /
        (z t + x t true + x t false) - δ * z t) I t := by
    convert hz_deriv using 2
    ring
  rw [residentMutantVF_apply]
  exact hf.prodMk (hm.prodMk hdz)

end Papers.arxiv_1212_3807

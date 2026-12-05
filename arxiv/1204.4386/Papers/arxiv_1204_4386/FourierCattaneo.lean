module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Ferenc Barna and Robert Kersner,
   "Heat conduction: hyperbolic self-similar shock-waves in solids", arXiv:1204.4386 (v1),
   https://arxiv.org/abs/1204.4386 (DOI: https://doi.org/10.4172/1736-4337.S2-010). Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_1204_4386.PDEModel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fourier and Cattaneo Heat Conduction Laws, Material Regimes, and Telegraph Reduction

Formalization of the classical spatial and radial Fourier heat conduction laws, reduction to the
radial parabolic heat equation, thermal conductivity exponent classification and phenomenological
material laws (plasmas, pure and impure metals, carbon nanostructures), the time-delayed Fourier
law and its first-order Taylor expansion to Cattaneo's law, equivalence with the dimensional
radial hyperbolic PDE system, reduction to the radial hyperbolic telegraph equation for constant
coefficients, and classification showing the absence of decaying or non-stationary-flux
self-similar solutions in the autonomous constant-coefficient Cattaneo system from
`choi.tex` (lines 35-118, 141-162).

## Main declarations

- **Fourier law and parabolic heat equation**: `IsSpatialFourierLawOn`, `IsRadialFourierLawOn`,
  `isSpatialFourierLawOn_real_iff`, `IsDimEnergyConservationSolOn`,
  `isDimEnergyConservationSolOn_one_iff`, `IsRadialParabolicHeatSolOn`,
  `isRadialParabolicHeatSolOn_of_radialFourier_and_energy`,
  `isRadialParabolicHeatSolOn_of_radialFourier_and_energy_ne_zero`.
- **Conductivity regimes and material laws**: `IsNormalConductivity`, `IsSlowConductivity`,
  `IsFastConductivity`, `conductivity_regime_trichotomy`, `neg_two_lt_iff_conductivity_regime`,
  `plasmaConductivity`, `plasmaConductivity_pos`, `isSlowConductivity_of_radiation`,
  `isSlowConductivity_electron`, `magnetizedPlasmaConductivity`, `wiedemannFranzConductivity`,
  `impureMetalConductivity`, `impureMetalConductivity_pos`, `inv_impureMetalConductivity`,
  `impureMetalConductivity_mul_resistivity`.
- **Delayed Fourier law and Cattaneo law**: `IsDelayedSpatialFourierLawOn`,
  `IsSpatialCattaneoLawOn`, `IsDelayedRadialFourierLawOn`, `IsRadialCattaneoLawOn`,
  `delayed_to_cattaneo_littleO`, `cattaneo_linear_approx_iff_hasDerivAt`,
  `delayed_to_cattaneo_radial_littleO`, `isDimHyperbolicHeatSolOn_iff_radialCattaneo_and_energy`.
- **Hyperbolic telegraph PDE reduction**: `IsRadialTelegraphSolOn`,
  `IsRadialTelegraphSolOn.isRadialParabolicHeatSolOn_of_zero`,
  `isRadialTelegraphSolOn_of_isDimHyperbolicHeatSolOn_const`,
  `exists_pos_contDiff_dimHyperbolic_and_telegraph_sol`.
- **Absence of decaying self-similar solutions for constant coefficients**:
  `selfSimFlux_ode_eq_zero_of_isFluxRelaxationSolOn_zero`,
  `deriv_snd_selfSimFlux_eq_zero_of_isFluxRelaxationSolOn_zero`,
  `selfSim_const_coeff_classification`, `eq_zero_of_selfSim_const_coeff_pos_decay`,
  `eq_zero_of_selfSim_const_coeff_simExponents_zero`,
  `exists_nonzero_flux_selfSim_const_coeff_iff`.

## Source correspondence

- `choi.tex` (`lines 35-118`, `141-162`):
  - `\label{fur}` (`lines 50-57`): `IsSpatialFourierLawOn`, `IsRadialFourierLawOn`,
    `IsDimEnergyConservationSolOn`, `IsRadialParabolicHeatSolOn`,
    `isRadialParabolicHeatSolOn_of_radialFourier_and_energy`.
  - Conductivity classification and plasma/solid laws (`lines 58-74`, `141-162`):
    `IsNormalConductivity`, `IsSlowConductivity`, `IsFastConductivity`,
    `conductivity_regime_trichotomy`, `plasmaConductivity`, `magnetizedPlasmaConductivity`,
    `wiedemannFranzConductivity`, `impureMetalConductivity`.
  - Delayed Fourier law and Taylor truncation to Cattaneo's law (`lines 79-97`):
    `IsDelayedSpatialFourierLawOn`, `IsSpatialCattaneoLawOn`, `IsDelayedRadialFourierLawOn`,
    `IsRadialCattaneoLawOn`, `delayed_to_cattaneo_littleO`, `delayed_to_cattaneo_radial_littleO`.
  - Generalized radial Fourier-Cattaneo system `\label{eqn000}`, `\label{eqn00}` (`lines 107-118`):
    `isDimHyperbolicHeatSolOn_iff_radialCattaneo_and_energy`.
  - Hyperbolic telegraph equation and absence of self-similar solutions (`lines 98-101`):
    `IsRadialTelegraphSolOn`, `isRadialTelegraphSolOn_of_isDimHyperbolicHeatSolOn_const`,
    `deriv_snd_selfSimFlux_eq_zero_of_isFluxRelaxationSolOn_zero`,
    `selfSim_const_coeff_classification`, `eq_zero_of_selfSim_const_coeff_pos_decay`.
-/

@[expose] public section

namespace Papers.arxiv_1204_4386

open Asymptotics Filter Set
open scoped Topology

/-! ### 1. Spatial and Radial Fourier Heat Conduction Law and Parabolic Heat Equation -/

section SpatialFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Constitutive predicate on `S : Set (E × ℝ)` for the spatial Fourier heat conduction law
`q(x, t) = -κ(x, t) • ∇_x T(x, t)` on a real Hilbert space `E`. -/
def IsSpatialFourierLawOn (κ : E × ℝ → ℝ) (S : Set (E × ℝ)) (T : E × ℝ → ℝ)
    (q : E × ℝ → E) : Prop :=
  ∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
    q p = -κ p • gradient (fun y ↦ T (y, p.2)) p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsSpatialFourierLawOn`. -/
theorem isSpatialFourierLawOn_def (κ : E × ℝ → ℝ) (S : Set (E × ℝ)) (T : E × ℝ → ℝ)
    (q : E × ℝ → E) :
    IsSpatialFourierLawOn κ S T q =
      (∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
        q p = -κ p • gradient (fun y ↦ T (y, p.2)) p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsSpatialFourierLawOn`. -/
@[simp, grind =]
theorem isSpatialFourierLawOn_iff (κ : E × ℝ → ℝ) (S : Set (E × ℝ)) (T : E × ℝ → ℝ)
    (q : E × ℝ → E) :
    IsSpatialFourierLawOn κ S T q ↔
      ∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
        q p = -κ p • gradient (fun y ↦ T (y, p.2)) p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsSpatialFourierLawOn`. -/
theorem IsSpatialFourierLawOn.mono {κ : E × ℝ → ℝ} {S₁ S₂ : Set (E × ℝ)} {T : E × ℝ → ℝ}
    {q : E × ℝ → E} (h : IsSpatialFourierLawOn κ S₂ T q) (hS : S₁ ⊆ S₂) :
    IsSpatialFourierLawOn κ S₁ T q := fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsSpatialFourierLawOn`. -/
theorem IsSpatialFourierLawOn.congr_of_isOpen {κ κ' : E × ℝ → ℝ} {S : Set (E × ℝ)}
    {T T' : E × ℝ → ℝ} {q q' : E × ℝ → E} (h : IsSpatialFourierLawOn κ S T q) (hS : IsOpen S)
    (hκ : ∀ p ∈ S, κ p = κ' p) (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsSpatialFourierLawOn κ' S T' q' := by
  intro p hp
  rcases h p hp with ⟨hTd, hq_eq⟩
  have hev : (fun y ↦ T (y, p.2)) =ᶠ[𝓝 p.1] fun y ↦ T' (y, p.2) := by
    filter_upwards [(hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with y hy
    exact hT (y, p.2) hy
  refine ⟨hev.differentiableAt_iff.mp hTd, ?_⟩
  rw [← hq p hp, ← hκ p hp, ← hev.gradient_eq]; exact hq_eq

end SpatialFourier

private lemma real_slice_fst_eventuallyEq {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {u u' : ℝ × ℝ → ℝ} (hu : ∀ p ∈ S, u p = u' p) {p : ℝ × ℝ} (hp : p ∈ S) :
    (fun ρ ↦ u (ρ, p.2)) =ᶠ[𝓝 p.1] fun ρ ↦ u' (ρ, p.2) := by
  filter_upwards [(hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with ρ hρ
  exact hu (ρ, p.2) hρ

private lemma real_slice_snd_eventuallyEq {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {u u' : ℝ × ℝ → ℝ} (hu : ∀ p ∈ S, u p = u' p) {p : ℝ × ℝ} (hp : p ∈ S) :
    (fun s ↦ u (p.1, s)) =ᶠ[𝓝 p.2] fun s ↦ u' (p.1, s) := by
  filter_upwards [(hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp] with s hs
  exact hu (p.1, s) hs

/-- Radial 1D constitutive predicate on `S : Set (ℝ × ℝ)` for Fourier's heat conduction law
`q(r, t) = -κ(T(r, t)) T_r(r, t)`. -/
def IsRadialFourierLawOn (κ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
    q p = -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsRadialFourierLawOn`. -/
theorem isRadialFourierLawOn_def (κ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsRadialFourierLawOn κ S T q =
      (∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        q p = -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsRadialFourierLawOn`. -/
@[simp, grind =]
theorem isRadialFourierLawOn_iff (κ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsRadialFourierLawOn κ S T q ↔
      ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        q p = -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsRadialFourierLawOn`. -/
theorem IsRadialFourierLawOn.mono {κ : ℝ → ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {T q : ℝ × ℝ → ℝ}
    (h : IsRadialFourierLawOn κ S₂ T q) (hS : S₁ ⊆ S₂) : IsRadialFourierLawOn κ S₁ T q :=
  fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsRadialFourierLawOn`. -/
theorem IsRadialFourierLawOn.congr_of_isOpen {κ : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {T T' q q' : ℝ × ℝ → ℝ} (h : IsRadialFourierLawOn κ S T q) (hS : IsOpen S)
    (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsRadialFourierLawOn κ S T' q' := by
  intro p hp
  rcases h p hp with ⟨hTr, he⟩
  have eTr := real_slice_fst_eventuallyEq hS hT hp
  refine ⟨eTr.differentiableAt_iff.mp hTr, ?_⟩
  rw [← hq p hp, ← hT p hp, ← eTr.deriv_eq]; exact he

/-- In one spatial dimension (`E = ℝ`), `IsSpatialFourierLawOn` with temperature-dependent
conductivity `p ↦ κ (T p)` coincides with `IsRadialFourierLawOn`. -/
theorem isSpatialFourierLawOn_real_iff (κ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsSpatialFourierLawOn (fun p ↦ κ (T p)) S T q ↔ IsRadialFourierLawOn κ S T q := by
  simp only [isSpatialFourierLawOn_iff, isRadialFourierLawOn_iff, gradient_eq_deriv', smul_eq_mul,
    neg_mul]

/-- Classical solution predicate on `S : Set (ℝ × ℝ)` for dimensional radial energy conservation
`c₀ T_t = -q_r - q / r` (`c₀ = ρ c`). -/
def IsDimEnergyConservationSolOn (c₀ : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
    DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
    c₀ * deriv (fun s ↦ T (p.1, s)) p.2 = -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsDimEnergyConservationSolOn`. -/
theorem isDimEnergyConservationSolOn_def (c₀ : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDimEnergyConservationSolOn c₀ S T q =
      (∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
        c₀ * deriv (fun s ↦ T (p.1, s)) p.2 =
          -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsDimEnergyConservationSolOn`. -/
@[simp, grind =]
theorem isDimEnergyConservationSolOn_iff (c₀ : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDimEnergyConservationSolOn c₀ S T q ↔
      ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
        c₀ * deriv (fun s ↦ T (p.1, s)) p.2 =
          -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsDimEnergyConservationSolOn`. -/
theorem IsDimEnergyConservationSolOn.mono {c₀ : ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {T q : ℝ × ℝ → ℝ}
    (h : IsDimEnergyConservationSolOn c₀ S₂ T q) (hS : S₁ ⊆ S₂) :
    IsDimEnergyConservationSolOn c₀ S₁ T q := fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsDimEnergyConservationSolOn`. -/
theorem IsDimEnergyConservationSolOn.congr_of_isOpen {c₀ : ℝ} {S : Set (ℝ × ℝ)}
    {T T' q q' : ℝ × ℝ → ℝ} (h : IsDimEnergyConservationSolOn c₀ S T q) (hS : IsOpen S)
    (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsDimEnergyConservationSolOn c₀ S T' q' := by
  intro p hp
  rcases h p hp with ⟨hr, hTt, hqr, he⟩
  have eTt := real_slice_snd_eventuallyEq hS hT hp
  have eqr := real_slice_fst_eventuallyEq hS hq hp
  refine ⟨hr, eTt.differentiableAt_iff.mp hTt, eqr.differentiableAt_iff.mp hqr, ?_⟩
  rw [← eTt.deriv_eq, ← eqr.deriv_eq, ← hq p hp]; exact he

/-- At unit heat capacity `c₀ = 1`, `IsDimEnergyConservationSolOn` coincides with
`IsEnergyConservationSolOn`. -/
@[grind =]
theorem isDimEnergyConservationSolOn_one_iff (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDimEnergyConservationSolOn 1 S T q ↔ IsEnergyConservationSolOn S T q := by
  simp [isDimEnergyConservationSolOn_iff, isEnergyConservationSolOn_iff]

/-- Classical solution predicate on `S : Set (ℝ × ℝ)` for the radial parabolic heat conduction
equation `c₀ T_t = κ₀ (T_{rr} + T_r / r)` with constant conductivity `κ₀` and heat capacity `c₀`. -/
def IsRadialParabolicHeatSolOn (κ₀ c₀ : ℝ) (S : Set (ℝ × ℝ)) (T : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 ∧
    DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
    c₀ * deriv (fun s ↦ T (p.1, s)) p.2 =
      κ₀ * (deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 +
        deriv (fun ρ ↦ T (ρ, p.2)) p.1 / p.1)

/-- Defining equality for `Papers.arxiv_1204_4386.IsRadialParabolicHeatSolOn`. -/
theorem isRadialParabolicHeatSolOn_def (κ₀ c₀ : ℝ) (S : Set (ℝ × ℝ)) (T : ℝ × ℝ → ℝ) :
    IsRadialParabolicHeatSolOn κ₀ c₀ S T =
      (∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        c₀ * deriv (fun s ↦ T (p.1, s)) p.2 =
          κ₀ * (deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 +
            deriv (fun ρ ↦ T (ρ, p.2)) p.1 / p.1)) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsRadialParabolicHeatSolOn`. -/
@[simp, grind =]
theorem isRadialParabolicHeatSolOn_iff (κ₀ c₀ : ℝ) (S : Set (ℝ × ℝ)) (T : ℝ × ℝ → ℝ) :
    IsRadialParabolicHeatSolOn κ₀ c₀ S T ↔
      ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        c₀ * deriv (fun s ↦ T (p.1, s)) p.2 =
          κ₀ * (deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 +
            deriv (fun ρ ↦ T (ρ, p.2)) p.1 / p.1) := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsRadialParabolicHeatSolOn`. -/
theorem IsRadialParabolicHeatSolOn.mono {κ₀ c₀ : ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {T : ℝ × ℝ → ℝ}
    (h : IsRadialParabolicHeatSolOn κ₀ c₀ S₂ T) (hS : S₁ ⊆ S₂) :
    IsRadialParabolicHeatSolOn κ₀ c₀ S₁ T := fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsRadialParabolicHeatSolOn`. -/
theorem IsRadialParabolicHeatSolOn.congr_of_isOpen {κ₀ c₀ : ℝ} {S : Set (ℝ × ℝ)}
    {T T' : ℝ × ℝ → ℝ} (h : IsRadialParabolicHeatSolOn κ₀ c₀ S T) (hS : IsOpen S)
    (hT : ∀ p ∈ S, T p = T' p) : IsRadialParabolicHeatSolOn κ₀ c₀ S T' := by
  intro p hp
  rcases h p hp with ⟨hr, hTr, hTrr, hTt, he⟩
  have eTr := real_slice_fst_eventuallyEq hS hT hp
  have eTrr := eTr.deriv
  have eTt := real_slice_snd_eventuallyEq hS hT hp
  refine ⟨hr, eTr.differentiableAt_iff.mp hTr, eTrr.differentiableAt_iff.mp hTrr,
    eTt.differentiableAt_iff.mp hTt, ?_⟩
  rw [← eTt.deriv_eq, ← eTrr.deriv_eq, ← eTr.deriv_eq]; exact he

/-- Combining the radial Fourier law with constant conductivity `κ₀` and radial energy conservation
on an open set `S` yields the radial parabolic heat equation whenever `T` is twice radially
differentiable on `S`. -/
theorem isRadialParabolicHeatSolOn_of_radialFourier_and_energy {κ₀ c₀ : ℝ} {S : Set (ℝ × ℝ)}
    {T q : ℝ × ℝ → ℝ} (hS : IsOpen S) (hF : IsRadialFourierLawOn (fun _ ↦ κ₀) S T q)
    (hE : IsDimEnergyConservationSolOn c₀ S T q)
    (hTrr : ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1) :
    IsRadialParabolicHeatSolOn κ₀ c₀ S T := by
  intro p hp
  rcases hF p hp with ⟨hTr, hqp⟩
  rcases hE p hp with ⟨hr, hTt, _, he⟩
  have hq_ev : (fun ρ ↦ q (ρ, p.2)) =ᶠ[𝓝 p.1] fun ρ ↦ -κ₀ * deriv (fun σ ↦ T (σ, p.2)) ρ := by
    filter_upwards [(hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with ρ hρ
    exact (hF (ρ, p.2) hρ).2
  refine ⟨hr, hTr, hTrr p hp, hTt, ?_⟩
  rw [he, hq_ev.deriv_eq, deriv_const_mul_field, hqp]; ring

/-- When `κ₀ ≠ 0`, radial Fourier conduction and dimensional energy conservation on an open set `S`
automatically imply second radial differentiability of `T` and hence the radial parabolic heat
equation. -/
theorem isRadialParabolicHeatSolOn_of_radialFourier_and_energy_ne_zero {κ₀ c₀ : ℝ} (hκ₀ : κ₀ ≠ 0)
    {S : Set (ℝ × ℝ)} {T q : ℝ × ℝ → ℝ} (hS : IsOpen S)
    (hF : IsRadialFourierLawOn (fun _ ↦ κ₀) S T q)
    (hE : IsDimEnergyConservationSolOn c₀ S T q) :
    IsRadialParabolicHeatSolOn κ₀ c₀ S T := by
  refine isRadialParabolicHeatSolOn_of_radialFourier_and_energy hS hF hE fun p hp ↦ ?_
  rcases hE p hp with ⟨_, _, hqr, _⟩
  have hev : (fun ρ ↦ (-κ₀)⁻¹ * q (ρ, p.2)) =ᶠ[𝓝 p.1]
      fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ := by
    filter_upwards [(hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with ρ hρ
    rw [(hF (ρ, p.2) hρ).2, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hκ₀), one_mul]
  exact hev.differentiableAt_iff.mp (hqr.const_mul (-κ₀)⁻¹)

/-! ### 2. Thermal Conductivity Regimes and Phenomenological Material Laws -/

/-- Normal (classical Fourier) power-law conductivity regime `ν = 0`. -/
def IsNormalConductivity (ν : ℝ) : Prop := ν = 0

/-- Defining equality for `Papers.arxiv_1204_4386.IsNormalConductivity`. -/
theorem isNormalConductivity_def (ν : ℝ) : IsNormalConductivity ν = (ν = 0) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsNormalConductivity`. -/
@[simp, grind =] theorem isNormalConductivity_iff (ν : ℝ) : IsNormalConductivity ν ↔ ν = 0 :=
  Iff.rfl

/-- Slow nonlinear heat-conduction regime `0 < ν` for `κ ∼ T ^ ν`. -/
def IsSlowConductivity (ν : ℝ) : Prop := 0 < ν

/-- Defining equality for `Papers.arxiv_1204_4386.IsSlowConductivity`. -/
theorem isSlowConductivity_def (ν : ℝ) : IsSlowConductivity ν = (0 < ν) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsSlowConductivity`. -/
@[simp, grind =] theorem isSlowConductivity_iff (ν : ℝ) : IsSlowConductivity ν ↔ 0 < ν := Iff.rfl

/-- Fast nonlinear heat-conduction regime `-2 < ν < 0` for `κ ∼ T ^ ν`. -/
def IsFastConductivity (ν : ℝ) : Prop := -2 < ν ∧ ν < 0

/-- Defining equality for `Papers.arxiv_1204_4386.IsFastConductivity`. -/
theorem isFastConductivity_def (ν : ℝ) : IsFastConductivity ν = (-2 < ν ∧ ν < 0) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsFastConductivity`. -/
@[simp, grind =] theorem isFastConductivity_iff (ν : ℝ) :
    IsFastConductivity ν ↔ -2 < ν ∧ ν < 0 := Iff.rfl

/-- Fast heat conduction excludes normal heat conduction. -/
theorem IsFastConductivity.not_normal {ν : ℝ} (h : IsFastConductivity ν) :
    ¬IsNormalConductivity ν := h.2.ne

/-- Fast heat conduction excludes slow heat conduction. -/
theorem IsFastConductivity.not_slow {ν : ℝ} (h : IsFastConductivity ν) :
    ¬IsSlowConductivity ν := not_lt.mpr h.2.le

/-- Normal heat conduction excludes fast heat conduction. -/
theorem IsNormalConductivity.not_fast {ν : ℝ} (h : IsNormalConductivity ν) :
    ¬IsFastConductivity ν := fun hf ↦ hf.not_normal h

/-- Normal heat conduction excludes slow heat conduction. -/
theorem IsNormalConductivity.not_slow {ν : ℝ} (h : IsNormalConductivity ν) :
    ¬IsSlowConductivity ν := by
  rw [isNormalConductivity_iff] at h; rw [isSlowConductivity_iff, h]; exact lt_irrefl 0

/-- Slow heat conduction excludes fast heat conduction. -/
theorem IsSlowConductivity.not_fast {ν : ℝ} (h : IsSlowConductivity ν) :
    ¬IsFastConductivity ν := fun hf ↦ hf.not_slow h

/-- Slow heat conduction excludes normal heat conduction. -/
theorem IsSlowConductivity.not_normal {ν : ℝ} (h : IsSlowConductivity ν) :
    ¬IsNormalConductivity ν := h.ne'

/-- Exhaustive trichotomy of power-law thermal conductivity exponents above `-2` into fast, normal,
or slow heat conduction. -/
theorem conductivity_regime_trichotomy {ν : ℝ} (hν : -2 < ν) :
    IsFastConductivity ν ∨ IsNormalConductivity ν ∨ IsSlowConductivity ν := by
  rcases lt_trichotomy ν 0 with hlt | rfl | hgt
  · exact Or.inl ⟨hν, hlt⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hgt)

/-- Exact equivalence between `-2 < ν` and membership in one of the fast, normal, or slow
conductivity regimes. -/
theorem neg_two_lt_iff_conductivity_regime {ν : ℝ} :
    -2 < ν ↔ IsFastConductivity ν ∨ IsNormalConductivity ν ∨ IsSlowConductivity ν := by
  refine ⟨conductivity_regime_trichotomy, ?_⟩
  rintro (⟨h, _⟩ | rfl | h)
  · exact h
  · norm_num
  · rw [isSlowConductivity_iff] at h; linarith

/-- In the normal conductivity regime `ν = 0`, `conductivity κ₀ ν T` equals `κ₀`. -/
theorem conductivity_of_isNormalConductivity {κ₀ ν : ℝ} (h : IsNormalConductivity ν) (T : ℝ) :
    conductivity κ₀ ν T = κ₀ := by
  rw [isNormalConductivity_iff] at h; rw [h, conductivity_apply, Real.rpow_zero, mul_one]

/-- High-temperature plasma thermal conductivity `κ(T, v) = κ₀ T ^ ν v ^ μ` in terms of temperature
`T` and specific volume `v = ρ⁻¹`. -/
noncomputable def plasmaConductivity (κ₀ ν μ T v : ℝ) : ℝ := κ₀ * T ^ ν * v ^ μ

/-- Explicit functional defining formula for `Papers.arxiv_1204_4386.plasmaConductivity`. -/
theorem plasmaConductivity_def (κ₀ ν μ : ℝ) :
    plasmaConductivity κ₀ ν μ = fun T v ↦ κ₀ * T ^ ν * v ^ μ := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.plasmaConductivity`. -/
@[simp, grind =] theorem plasmaConductivity_apply (κ₀ ν μ T v : ℝ) :
    plasmaConductivity κ₀ ν μ T v = κ₀ * T ^ ν * v ^ μ := rfl

/-- Positivity of `plasmaConductivity` for positive prefactor `κ₀`, temperature `T`, and specific
volume `v`. -/
theorem plasmaConductivity_pos {κ₀ ν μ T v : ℝ} (hκ : 0 < κ₀) (hT : 0 < T) (hv : 0 < v) :
    0 < plasmaConductivity κ₀ ν μ T v :=
  mul_pos (mul_pos hκ (Real.rpow_pos_of_pos hT ν)) (Real.rpow_pos_of_pos hv μ)

/-- When the specific-volume exponent vanishes (`μ = 0`, as in fully ionized electron heat
conduction), `plasmaConductivity` reduces to `conductivity`. -/
theorem plasmaConductivity_zero_mu (κ₀ ν T v : ℝ) :
    plasmaConductivity κ₀ ν 0 T v = conductivity κ₀ ν T := by
  rw [plasmaConductivity_apply, Real.rpow_zero, mul_one, conductivity_apply]

/-- Radiation heat conduction in plasma (`4 ≤ ν ≤ 6`) belongs to the slow conductivity regime. -/
theorem isSlowConductivity_of_radiation {ν : ℝ} (hν : ν ∈ Set.Icc 4 6) : IsSlowConductivity ν := by
  rw [isSlowConductivity_iff]; linarith [hν.1]

/-- Electron heat conduction in a fully ionized plasma (`ν = 5 / 2`) belongs to the slow
conductivity regime. -/
theorem isSlowConductivity_electron : IsSlowConductivity (5 / 2) := by
  rw [isSlowConductivity_iff]; norm_num

/-- Classical thermal conductivity `κ(T) = (c₁ / √T) log (c₂ T ^ (3 / 2))` of a magnetically
confined non-neutral plasma. -/
noncomputable def magnetizedPlasmaConductivity (c₁ c₂ T : ℝ) : ℝ :=
  (c₁ / Real.sqrt T) * Real.log (c₂ * T ^ ((3 : ℝ) / 2))

/-- Explicit defining formula for `Papers.arxiv_1204_4386.magnetizedPlasmaConductivity`. -/
theorem magnetizedPlasmaConductivity_def (c₁ c₂ : ℝ) :
    magnetizedPlasmaConductivity c₁ c₂ =
      fun T ↦ (c₁ / Real.sqrt T) * Real.log (c₂ * T ^ ((3 : ℝ) / 2)) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.magnetizedPlasmaConductivity`. -/
@[simp, grind =] theorem magnetizedPlasmaConductivity_apply (c₁ c₂ T : ℝ) :
    magnetizedPlasmaConductivity c₁ c₂ T =
      (c₁ / Real.sqrt T) * Real.log (c₂ * T ^ ((3 : ℝ) / 2)) := rfl

/-- Positivity of `magnetizedPlasmaConductivity` when `0 < c₁`, `0 < T`, and the Coulomb-logarithm
argument satisfies `1 < c₂ * T ^ (3 / 2)`. -/
theorem magnetizedPlasmaConductivity_pos {c₁ c₂ T : ℝ} (hc₁ : 0 < c₁) (hT : 0 < T)
    (hlog : 1 < c₂ * T ^ ((3 : ℝ) / 2)) :
    0 < magnetizedPlasmaConductivity c₁ c₂ T :=
  mul_pos (div_pos hc₁ (Real.sqrt_pos.mpr hT)) (Real.log_pos hlog)

/-- Wiedemann-Franz thermal conductivity `κ(T) = σ L T` for pure metals in terms of electrical
conductivity `σ` and Lorenz number `L`. -/
def wiedemannFranzConductivity (σ L T : ℝ) : ℝ := σ * L * T

/-- Explicit defining formula for `Papers.arxiv_1204_4386.wiedemannFranzConductivity`. -/
theorem wiedemannFranzConductivity_def (σ L : ℝ) :
    wiedemannFranzConductivity σ L = fun T ↦ σ * L * T := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.wiedemannFranzConductivity`. -/
@[simp, grind =] theorem wiedemannFranzConductivity_apply (σ L T : ℝ) :
    wiedemannFranzConductivity σ L T = σ * L * T := rfl

/-- Positivity of `wiedemannFranzConductivity` for positive electrical conductivity, Lorenz number,
and temperature. -/
theorem wiedemannFranzConductivity_pos {σ L T : ℝ} (hσ : 0 < σ) (hL : 0 < L) (hT : 0 < T) :
    0 < wiedemannFranzConductivity σ L T := mul_pos (mul_pos hσ hL) hT

/-- `wiedemannFranzConductivity σ L T` coincides with the linear power law
`conductivity (σ * L) 1 T`. -/
theorem wiedemannFranzConductivity_eq_conductivity (σ L T : ℝ) :
    wiedemannFranzConductivity σ L T = conductivity (σ * L) 1 T := by
  rw [wiedemannFranzConductivity_apply, conductivity_apply, Real.rpow_one]

/-- Thermal conductivity `κ(T) = (A T ^ 2 + B T ^ (-1))⁻¹` of an impure metal whose thermal
resistivity is the sum `A T ^ 2 + B T ^ (-1)`. -/
noncomputable def impureMetalConductivity (A B T : ℝ) : ℝ := (A * T ^ 2 + B * T ^ (-1 : ℝ))⁻¹

/-- Explicit defining formula for `Papers.arxiv_1204_4386.impureMetalConductivity`. -/
theorem impureMetalConductivity_def (A B : ℝ) :
    impureMetalConductivity A B = fun T ↦ (A * T ^ 2 + B * T ^ (-1 : ℝ))⁻¹ := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.impureMetalConductivity`. -/
@[simp, grind =] theorem impureMetalConductivity_apply (A B T : ℝ) :
    impureMetalConductivity A B T = (A * T ^ 2 + B * T ^ (-1 : ℝ))⁻¹ := rfl

/-- Positivity of `impureMetalConductivity A B T` for `0 < A`, `0 < B`, and `0 < T`. -/
theorem impureMetalConductivity_pos {A B T : ℝ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T) :
    0 < impureMetalConductivity A B T :=
  inv_pos.mpr (add_pos (mul_pos hA (sq_pos_of_pos hT))
    (mul_pos hB (Real.rpow_pos_of_pos hT (-1 : ℝ))))

/-- Reciprocal (thermal resistivity) identity `(impureMetalConductivity A B T)⁻¹ =
A * T ^ 2 + B * T ^ (-1)`. -/
theorem inv_impureMetalConductivity (A B T : ℝ) :
    (impureMetalConductivity A B T)⁻¹ = A * T ^ 2 + B * T ^ (-1 : ℝ) := inv_inv _

/-- Non-degenerate product identity `impureMetalConductivity A B T * (A * T ^ 2 + B * T ^ (-1)) = 1`
for `0 < A`, `0 < B`, and `0 < T`. -/
theorem impureMetalConductivity_mul_resistivity {A B T : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hT : 0 < T) :
    impureMetalConductivity A B T * (A * T ^ 2 + B * T ^ (-1 : ℝ)) = 1 :=
  inv_mul_cancel₀ (add_pos (mul_pos hA (sq_pos_of_pos hT))
    (mul_pos hB (Real.rpow_pos_of_pos hT (-1 : ℝ)))).ne'

/-- Quadratic low-temperature carbon-nanotube conductivity (`ν = 2`) belongs to the slow
conductivity regime. -/
theorem isSlowConductivity_two : IsSlowConductivity 2 := by rw [isSlowConductivity_iff]; norm_num

/-- Inverse-temperature high-temperature carbon-nanotube conductivity (`ν = -1`, `κ ∼ 1 / T`)
belongs to the fast conductivity regime. -/
theorem isFastConductivity_neg_one : IsFastConductivity (-1) := by
  rw [isFastConductivity_iff]; norm_num

/-- Low-temperature encased-graphene conductivity (`3 / 2 < ν < 2`) belongs to the slow
conductivity regime. -/
theorem isSlowConductivity_of_encasedGraphene {ν : ℝ} (hν : ν ∈ Set.Ioo (3 / 2) 2) :
    IsSlowConductivity ν := by rw [isSlowConductivity_iff]; linarith [hν.1]

/-! ### 3. Delayed Fourier Law, First-Order Taylor Expansion, and Cattaneo Equivalence -/

section SpatialCattaneo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Non-local-in-time constitutive predicate on `S : Set (E × ℝ)` for the delayed spatial Fourier
law `q(x, t + τ) = -κ(x, t) • ∇_x T(x, t)` with relaxation delay `τ`. -/
def IsDelayedSpatialFourierLawOn (τ : ℝ) (κ : E × ℝ → ℝ) (S : Set (E × ℝ)) (T : E × ℝ → ℝ)
    (q : E × ℝ → E) : Prop :=
  ∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
    q (p.1, p.2 + τ) = -κ p • gradient (fun y ↦ T (y, p.2)) p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsDelayedSpatialFourierLawOn`. -/
theorem isDelayedSpatialFourierLawOn_def (τ : ℝ) (κ : E × ℝ → ℝ) (S : Set (E × ℝ))
    (T : E × ℝ → ℝ) (q : E × ℝ → E) :
    IsDelayedSpatialFourierLawOn τ κ S T q =
      (∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
        q (p.1, p.2 + τ) = -κ p • gradient (fun y ↦ T (y, p.2)) p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsDelayedSpatialFourierLawOn`. -/
@[simp, grind =]
theorem isDelayedSpatialFourierLawOn_iff (τ : ℝ) (κ : E × ℝ → ℝ) (S : Set (E × ℝ))
    (T : E × ℝ → ℝ) (q : E × ℝ → E) :
    IsDelayedSpatialFourierLawOn τ κ S T q ↔
      ∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
        q (p.1, p.2 + τ) = -κ p • gradient (fun y ↦ T (y, p.2)) p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsDelayedSpatialFourierLawOn`. -/
theorem IsDelayedSpatialFourierLawOn.mono {τ : ℝ} {κ : E × ℝ → ℝ} {S₁ S₂ : Set (E × ℝ)}
    {T : E × ℝ → ℝ} {q : E × ℝ → E} (h : IsDelayedSpatialFourierLawOn τ κ S₂ T q) (hS : S₁ ⊆ S₂) :
    IsDelayedSpatialFourierLawOn τ κ S₁ T q := fun p hp ↦ h p (hS hp)

/-- At zero thermal relaxation time `τ = 0`, `IsDelayedSpatialFourierLawOn` coincides with
`IsSpatialFourierLawOn`. -/
theorem isDelayedSpatialFourierLawOn_zero_iff (κ : E × ℝ → ℝ) (S : Set (E × ℝ))
    (T : E × ℝ → ℝ) (q : E × ℝ → E) :
    IsDelayedSpatialFourierLawOn 0 κ S T q ↔ IsSpatialFourierLawOn κ S T q := by
  simp [isDelayedSpatialFourierLawOn_iff, isSpatialFourierLawOn_iff]

/-- Local-in-time constitutive predicate on `S : Set (E × ℝ)` for Cattaneo's heat conduction law
`q(x, t) + τ(x, t) • ∂_t q(x, t) = -κ(x, t) • ∇_x T(x, t)`. -/
def IsSpatialCattaneoLawOn (τ κ : E × ℝ → ℝ) (S : Set (E × ℝ)) (T : E × ℝ → ℝ)
    (q : E × ℝ → E) : Prop :=
  ∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
    q p + τ p • deriv (fun s ↦ q (p.1, s)) p.2 = -κ p • gradient (fun y ↦ T (y, p.2)) p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsSpatialCattaneoLawOn`. -/
theorem isSpatialCattaneoLawOn_def (τ κ : E × ℝ → ℝ) (S : Set (E × ℝ)) (T : E × ℝ → ℝ)
    (q : E × ℝ → E) :
    IsSpatialCattaneoLawOn τ κ S T q =
      (∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        q p + τ p • deriv (fun s ↦ q (p.1, s)) p.2 =
          -κ p • gradient (fun y ↦ T (y, p.2)) p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsSpatialCattaneoLawOn`. -/
@[simp, grind =]
theorem isSpatialCattaneoLawOn_iff (τ κ : E × ℝ → ℝ) (S : Set (E × ℝ)) (T : E × ℝ → ℝ)
    (q : E × ℝ → E) :
    IsSpatialCattaneoLawOn τ κ S T q ↔
      ∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ T (y, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        q p + τ p • deriv (fun s ↦ q (p.1, s)) p.2 =
          -κ p • gradient (fun y ↦ T (y, p.2)) p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsSpatialCattaneoLawOn`. -/
theorem IsSpatialCattaneoLawOn.mono {τ κ : E × ℝ → ℝ} {S₁ S₂ : Set (E × ℝ)} {T : E × ℝ → ℝ}
    {q : E × ℝ → E} (h : IsSpatialCattaneoLawOn τ κ S₂ T q) (hS : S₁ ⊆ S₂) :
    IsSpatialCattaneoLawOn τ κ S₁ T q := fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsSpatialCattaneoLawOn`. -/
theorem IsSpatialCattaneoLawOn.congr_of_isOpen {τ τ' κ κ' : E × ℝ → ℝ} {S : Set (E × ℝ)}
    {T T' : E × ℝ → ℝ} {q q' : E × ℝ → E} (h : IsSpatialCattaneoLawOn τ κ S T q) (hS : IsOpen S)
    (hτ : ∀ p ∈ S, τ p = τ' p) (hκ : ∀ p ∈ S, κ p = κ' p) (hT : ∀ p ∈ S, T p = T' p)
    (hq : ∀ p ∈ S, q p = q' p) : IsSpatialCattaneoLawOn τ' κ' S T' q' := by
  intro p hp
  rcases h p hp with ⟨hTd, hqd, he⟩
  have eT : (fun y ↦ T (y, p.2)) =ᶠ[𝓝 p.1] fun y ↦ T' (y, p.2) := by
    filter_upwards [(hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with y hy
    exact hT (y, p.2) hy
  have eqt : (fun s ↦ q (p.1, s)) =ᶠ[𝓝 p.2] fun s ↦ q' (p.1, s) := by
    filter_upwards [(hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp] with s hs
    exact hq (p.1, s) hs
  refine ⟨eT.differentiableAt_iff.mp hTd, eqt.differentiableAt_iff.mp hqd, ?_⟩
  rw [← hq p hp, ← hτ p hp, ← hκ p hp, ← eqt.deriv_eq, ← eT.gradient_eq]; exact he

/-- When the relaxation time vanishes on `S`, Cattaneo's spatial heat conduction law reduces to
Fourier's spatial heat conduction law. -/
theorem IsSpatialCattaneoLawOn.isSpatialFourierLawOn_of_zero {κ : E × ℝ → ℝ} {S : Set (E × ℝ)}
    {T : E × ℝ → ℝ} {q : E × ℝ → E} (h : IsSpatialCattaneoLawOn 0 κ S T q) :
    IsSpatialFourierLawOn κ S T q := fun p hp ↦ ⟨(h p hp).1, by simpa using (h p hp).2.2⟩

end SpatialCattaneo

section TaylorExpansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order Taylor expansion of the delayed heat flux `τ ↦ q(x, t + τ)` at `τ = 0`: if
`s ↦ q(p.1, s)` is differentiable at `p.2`, then the truncation error between `q(p.1, p.2 + τ)`
and Cattaneo's local inertial term `q p + τ • ∂_t q(p)` is `o(τ)` as `τ → 0`. -/
theorem delayed_to_cattaneo_littleO {q : E × ℝ → E} {p : E × ℝ}
    (hq : DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2) :
    (fun τ : ℝ ↦ q (p.1, p.2 + τ) - (q p + τ • deriv (fun s ↦ q (p.1, s)) p.2)) =o[𝓝 0] id := by
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp hq.hasDerivAt
  refine (isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [isLittleO_iff.mp ho hc] with τ hτ
  simpa only [Prod.mk.eta, sub_sub, id_eq] using hτ

/-- Characterization of the thermal inertia vector `v` in Cattaneo's first-order truncation:
`q(p.1, p.2 + τ) - (q p + τ • v) = o(τ)` as `τ → 0` if and only if `s ↦ q(p.1, s)` has time
derivative `v` at `p.2`. -/
theorem cattaneo_linear_approx_iff_hasDerivAt {q : E × ℝ → E} {p : E × ℝ} {v : E} :
    ((fun τ : ℝ ↦ q (p.1, p.2 + τ) - (q p + τ • v)) =o[𝓝 0] id) ↔
      HasDerivAt (fun s ↦ q (p.1, s)) v p.2 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [isLittleO_iff, Prod.mk.eta, sub_sub, id_eq]

end TaylorExpansion

/-- Scalar radial specialization of the first-order Taylor expansion from the delayed heat flux
`q(r, t + τ)` to Cattaneo's local approximation `q(r, t) + τ q_t(r, t)` as `τ → 0`. -/
theorem delayed_to_cattaneo_radial_littleO {q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hq : DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2) :
    (fun τ : ℝ ↦ q (p.1, p.2 + τ) - (q p + τ * deriv (fun s ↦ q (p.1, s)) p.2)) =o[𝓝 0] id := by
  simpa only [smul_eq_mul] using delayed_to_cattaneo_littleO hq

/-- Radial 1D constitutive predicate on `S : Set (ℝ × ℝ)` for the delayed Fourier law
`q(r, t + τ) = -κ(T(r, t)) T_r(r, t)`. -/
def IsDelayedRadialFourierLawOn (τ : ℝ) (κ : ℝ → ℝ) (S : Set (ℝ × ℝ))
    (T q : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
    q (p.1, p.2 + τ) = -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsDelayedRadialFourierLawOn`. -/
theorem isDelayedRadialFourierLawOn_def (τ : ℝ) (κ : ℝ → ℝ) (S : Set (ℝ × ℝ))
    (T q : ℝ × ℝ → ℝ) :
    IsDelayedRadialFourierLawOn τ κ S T q =
      (∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        q (p.1, p.2 + τ) = -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsDelayedRadialFourierLawOn`. -/
@[simp, grind =]
theorem isDelayedRadialFourierLawOn_iff (τ : ℝ) (κ : ℝ → ℝ) (S : Set (ℝ × ℝ))
    (T q : ℝ × ℝ → ℝ) :
    IsDelayedRadialFourierLawOn τ κ S T q ↔
      ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        q (p.1, p.2 + τ) = -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsDelayedRadialFourierLawOn`. -/
theorem IsDelayedRadialFourierLawOn.mono {τ : ℝ} {κ : ℝ → ℝ} {S₁ S₂ : Set (ℝ × ℝ)}
    {T q : ℝ × ℝ → ℝ} (h : IsDelayedRadialFourierLawOn τ κ S₂ T q) (hS : S₁ ⊆ S₂) :
    IsDelayedRadialFourierLawOn τ κ S₁ T q := fun p hp ↦ h p (hS hp)

/-- At `τ = 0`, `IsDelayedRadialFourierLawOn` coincides with `IsRadialFourierLawOn`. -/
theorem isDelayedRadialFourierLawOn_zero_iff (κ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDelayedRadialFourierLawOn 0 κ S T q ↔ IsRadialFourierLawOn κ S T q := by
  simp [isDelayedRadialFourierLawOn_iff, isRadialFourierLawOn_iff]

/-- In one spatial dimension (`E = ℝ`), `IsDelayedSpatialFourierLawOn` coincides with
`IsDelayedRadialFourierLawOn`. -/
theorem isDelayedSpatialFourierLawOn_real_iff (τ : ℝ) (κ : ℝ → ℝ) (S : Set (ℝ × ℝ))
    (T q : ℝ × ℝ → ℝ) :
    IsDelayedSpatialFourierLawOn τ (fun p ↦ κ (T p)) S T q ↔
      IsDelayedRadialFourierLawOn τ κ S T q := by
  simp only [isDelayedSpatialFourierLawOn_iff, isDelayedRadialFourierLawOn_iff,
    gradient_eq_deriv', smul_eq_mul, neg_mul]

/-- Radial 1D constitutive predicate on `S : Set (ℝ × ℝ)` for the generalized Cattaneo law
`q(r, t) + τ(T(r, t)) q_t(r, t) = -κ(T(r, t)) T_r(r, t)`. -/
def IsRadialCattaneoLawOn (κ τ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
    q p + τ (T p) * deriv (fun s ↦ q (p.1, s)) p.2 =
      -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsRadialCattaneoLawOn`. -/
theorem isRadialCattaneoLawOn_def (κ τ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsRadialCattaneoLawOn κ τ S T q =
      (∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        q p + τ (T p) * deriv (fun s ↦ q (p.1, s)) p.2 =
          -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsRadialCattaneoLawOn`. -/
@[simp, grind =]
theorem isRadialCattaneoLawOn_iff (κ τ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsRadialCattaneoLawOn κ τ S T q ↔
      ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        q p + τ (T p) * deriv (fun s ↦ q (p.1, s)) p.2 =
          -κ (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsRadialCattaneoLawOn`. -/
theorem IsRadialCattaneoLawOn.mono {κ τ : ℝ → ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {T q : ℝ × ℝ → ℝ}
    (h : IsRadialCattaneoLawOn κ τ S₂ T q) (hS : S₁ ⊆ S₂) :
    IsRadialCattaneoLawOn κ τ S₁ T q := fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsRadialCattaneoLawOn`. -/
theorem IsRadialCattaneoLawOn.congr_of_isOpen {κ τ : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {T T' q q' : ℝ × ℝ → ℝ} (h : IsRadialCattaneoLawOn κ τ S T q) (hS : IsOpen S)
    (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsRadialCattaneoLawOn κ τ S T' q' := by
  intro p hp
  rcases h p hp with ⟨hTr, hqt, he⟩
  have eTr := real_slice_fst_eventuallyEq hS hT hp
  have eqt := real_slice_snd_eventuallyEq hS hq hp
  refine ⟨eTr.differentiableAt_iff.mp hTr, eqt.differentiableAt_iff.mp hqt, ?_⟩
  rw [← hq p hp, ← hT p hp, ← eqt.deriv_eq, ← eTr.deriv_eq]; exact he

/-- At vanishing relaxation time `τ = 0`, `IsRadialCattaneoLawOn` implies `IsRadialFourierLawOn`. -/
theorem IsRadialCattaneoLawOn.isRadialFourierLawOn_of_zero {κ : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {T q : ℝ × ℝ → ℝ} (h : IsRadialCattaneoLawOn κ 0 S T q) :
    IsRadialFourierLawOn κ S T q := fun p hp ↦ ⟨(h p hp).1, by simpa using (h p hp).2.2⟩

/-- In one spatial dimension (`E = ℝ`), `IsSpatialCattaneoLawOn` with temperature-dependent
coefficients coincides with `IsRadialCattaneoLawOn`. -/
theorem isSpatialCattaneoLawOn_real_iff (κ τ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsSpatialCattaneoLawOn (fun p ↦ τ (T p)) (fun p ↦ κ (T p)) S T q ↔
      IsRadialCattaneoLawOn κ τ S T q := by
  simp only [isSpatialCattaneoLawOn_iff, isRadialCattaneoLawOn_iff, gradient_eq_deriv',
    smul_eq_mul, neg_mul]

/-- For `0 < τ₀`, `IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S T q` is equivalent to positivity of `T`
on `S` together with the generalized radial Cattaneo law (for `conductivity κ₀ ω` and
`relaxationTime τ₀ ε`) and dimensional radial energy conservation. -/
theorem isDimHyperbolicHeatSolOn_iff_radialCattaneo_and_energy {κ₀ τ₀ c₀ ω ε : ℝ} (hτ₀ : 0 < τ₀)
    (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S T q ↔
      (∀ p ∈ S, 0 < T p) ∧
        IsRadialCattaneoLawOn (conductivity κ₀ ω) (relaxationTime τ₀ ε) S T q ∧
        IsDimEnergyConservationSolOn c₀ S T q := by
  rw [isDimHyperbolicHeatSolOn_iff, isRadialCattaneoLawOn_iff, isDimEnergyConservationSolOn_iff]
  constructor
  · intro h
    refine ⟨fun p hp ↦ (h p hp).2.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rcases h p hp with ⟨_, hTpos, hTr, _, _, hqt, he1, _⟩
      have hτpos : 0 < relaxationTime τ₀ ε (T p) := relaxationTime_pos hτ₀ hTpos
      exact ⟨hTr, hqt, by rw [he1]; field_simp [hτpos.ne']; ring⟩
    · rcases h p hp with ⟨hr, _, _, hTt, hqr, _, _, he2⟩
      exact ⟨hr, hTt, hqr, he2⟩
  · rintro ⟨hpos, hcat, henergy⟩ p hp
    have hTpos : 0 < T p := hpos p hp
    rcases hcat p hp with ⟨hTr, hqt, he1⟩
    rcases henergy p hp with ⟨hr, hTt, hqr, he2⟩
    have hτpos : 0 < relaxationTime τ₀ ε (T p) := relaxationTime_pos hτ₀ hTpos
    refine ⟨hr, hTpos, hTr, hTt, hqr, hqt, ?_, he2⟩
    have hmul : relaxationTime τ₀ ε (T p) * deriv (fun s ↦ q (p.1, s)) p.2 =
        -q p - conductivity κ₀ ω (T p) * deriv (fun ρ ↦ T (ρ, p.2)) p.1 := by linarith
    calc deriv (fun s ↦ q (p.1, s)) p.2
        = (relaxationTime τ₀ ε (T p) * deriv (fun s ↦ q (p.1, s)) p.2) /
            relaxationTime τ₀ ε (T p) := by field_simp [hτpos.ne']
      _ = -(q p / relaxationTime τ₀ ε (T p)) -
            (conductivity κ₀ ω (T p) / relaxationTime τ₀ ε (T p)) *
              deriv (fun ρ ↦ T (ρ, p.2)) p.1 := by rw [hmul]; field_simp [hτpos.ne']

/-! ### 4. Hyperbolic Telegraph PDE Reduction for Constant Coefficients -/

/-- Classical solution predicate on `S : Set (ℝ × ℝ)` for the radial hyperbolic telegraph heat
conduction equation `c₀ (T_t + τ₀ T_{tt}) = κ₀ (T_{rr} + T_r / r)`. -/
def IsRadialTelegraphSolOn (κ₀ τ₀ c₀ : ℝ) (S : Set (ℝ × ℝ)) (T : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 ∧
    DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ T (p.1, u)) s) p.2 ∧
    c₀ * (deriv (fun s ↦ T (p.1, s)) p.2 +
      τ₀ * deriv (fun s ↦ deriv (fun u ↦ T (p.1, u)) s) p.2) =
      κ₀ * (deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 +
        deriv (fun ρ ↦ T (ρ, p.2)) p.1 / p.1)

/-- Defining equality for `Papers.arxiv_1204_4386.IsRadialTelegraphSolOn`. -/
theorem isRadialTelegraphSolOn_def (κ₀ τ₀ c₀ : ℝ) (S : Set (ℝ × ℝ)) (T : ℝ × ℝ → ℝ) :
    IsRadialTelegraphSolOn κ₀ τ₀ c₀ S T =
      (∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ T (p.1, u)) s) p.2 ∧
        c₀ * (deriv (fun s ↦ T (p.1, s)) p.2 +
          τ₀ * deriv (fun s ↦ deriv (fun u ↦ T (p.1, u)) s) p.2) =
          κ₀ * (deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 +
            deriv (fun ρ ↦ T (ρ, p.2)) p.1 / p.1)) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsRadialTelegraphSolOn`. -/
@[simp, grind =]
theorem isRadialTelegraphSolOn_iff (κ₀ τ₀ c₀ : ℝ) (S : Set (ℝ × ℝ)) (T : ℝ × ℝ → ℝ) :
    IsRadialTelegraphSolOn κ₀ τ₀ c₀ S T ↔
      ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ T (p.1, u)) s) p.2 ∧
        c₀ * (deriv (fun s ↦ T (p.1, s)) p.2 +
          τ₀ * deriv (fun s ↦ deriv (fun u ↦ T (p.1, u)) s) p.2) =
          κ₀ * (deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, p.2)) ρ) p.1 +
            deriv (fun ρ ↦ T (ρ, p.2)) p.1 / p.1) := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsRadialTelegraphSolOn`. -/
theorem IsRadialTelegraphSolOn.mono {κ₀ τ₀ c₀ : ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {T : ℝ × ℝ → ℝ}
    (h : IsRadialTelegraphSolOn κ₀ τ₀ c₀ S₂ T) (hS : S₁ ⊆ S₂) :
    IsRadialTelegraphSolOn κ₀ τ₀ c₀ S₁ T := fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsRadialTelegraphSolOn`. -/
theorem IsRadialTelegraphSolOn.congr_of_isOpen {κ₀ τ₀ c₀ : ℝ} {S : Set (ℝ × ℝ)}
    {T T' : ℝ × ℝ → ℝ} (h : IsRadialTelegraphSolOn κ₀ τ₀ c₀ S T) (hS : IsOpen S)
    (hT : ∀ p ∈ S, T p = T' p) : IsRadialTelegraphSolOn κ₀ τ₀ c₀ S T' := by
  intro p hp
  rcases h p hp with ⟨hr, hTr, hTrr, hTt, hTtt, he⟩
  have eTr := real_slice_fst_eventuallyEq hS hT hp
  have eTrr := eTr.deriv
  have eTt := real_slice_snd_eventuallyEq hS hT hp
  have eTtt := eTt.deriv
  refine ⟨hr, eTr.differentiableAt_iff.mp hTr, eTrr.differentiableAt_iff.mp hTrr,
    eTt.differentiableAt_iff.mp hTt, eTtt.differentiableAt_iff.mp hTtt, ?_⟩
  rw [← eTt.deriv_eq, ← eTtt.deriv_eq, ← eTrr.deriv_eq, ← eTr.deriv_eq]; exact he

/-- In the zero-relaxation limit `τ₀ = 0`, any solution of `IsRadialTelegraphSolOn κ₀ 0 c₀ S T`
solves the radial parabolic heat equation `IsRadialParabolicHeatSolOn κ₀ c₀ S T`. -/
theorem IsRadialTelegraphSolOn.isRadialParabolicHeatSolOn_of_zero {κ₀ c₀ : ℝ} {S : Set (ℝ × ℝ)}
    {T : ℝ × ℝ → ℝ} (h : IsRadialTelegraphSolOn κ₀ 0 c₀ S T) :
    IsRadialParabolicHeatSolOn κ₀ c₀ S T := by
  intro p hp
  rcases h p hp with ⟨hr, hTr, hTrr, hTt, _, he⟩
  exact ⟨hr, hTr, hTrr, hTt, by simpa using he⟩

private lemma hasDerivAt_fst_of_differentiableAt {u : ℝ × ℝ → ℝ} {r t : ℝ}
    (hu : DifferentiableAt ℝ u (r, t)) :
    HasDerivAt (fun ρ ↦ u (ρ, t)) (fderiv ℝ u (r, t) (1, 0)) r :=
  hu.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))

private lemma hasDerivAt_snd_of_differentiableAt {u : ℝ × ℝ → ℝ} {r t : ℝ}
    (hu : DifferentiableAt ℝ u (r, t)) :
    HasDerivAt (fun s ↦ u (r, s)) (fderiv ℝ u (r, t) (0, 1)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))

private lemma hasDerivAt_fderiv_fst {u : ℝ × ℝ → ℝ} {r t : ℝ} (v : ℝ × ℝ)
    (hu : ContDiffAt ℝ 2 u (r, t)) :
    HasDerivAt (fun ρ ↦ fderiv ℝ u (ρ, t) v)
      (fderiv ℝ (fderiv ℝ u) (r, t) (1, 0) v) r := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) (r, t) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (r, t)
    hfd.hasFDerivAt).comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))

private lemma hasDerivAt_fderiv_snd {u : ℝ × ℝ → ℝ} {r t : ℝ} (v : ℝ × ℝ)
    (hu : ContDiffAt ℝ 2 u (r, t)) :
    HasDerivAt (fun s ↦ fderiv ℝ u (r, s) v)
      (fderiv ℝ (fderiv ℝ u) (r, t) (0, 1) v) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) (r, t) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (r, t)
    hfd.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))

private lemma hasDerivAt_snd_partials_of_contDiffOn {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u S) {r t : ℝ} (hp : (r, t) ∈ S) :
    HasDerivAt (fun ρ ↦ deriv (fun σ ↦ u (σ, t)) ρ)
      (fderiv ℝ (fderiv ℝ u) (r, t) (1, 0) (1, 0)) r ∧
    HasDerivAt (fun s ↦ deriv (fun w ↦ u (r, w)) s)
      (fderiv ℝ (fderiv ℝ u) (r, t) (0, 1) (0, 1)) t ∧
    HasDerivAt (fun ρ ↦ deriv (fun s ↦ u (ρ, s)) t)
      (fderiv ℝ (fderiv ℝ u) (r, t) (1, 0) (0, 1)) r ∧
    HasDerivAt (fun s ↦ deriv (fun ρ ↦ u (ρ, s)) r)
      (fderiv ℝ (fderiv ℝ u) (r, t) (0, 1) (1, 0)) t := by
  have hu_at : ContDiffAt ℝ 2 u (r, t) := (hu (r, t) hp).contDiffAt (hS.mem_nhds hp)
  have h_nhds_r := (hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
  have h_nhds_t := (hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
  have hev_rr : (fun ρ ↦ deriv (fun σ ↦ u (σ, t)) ρ) =ᶠ[𝓝 r] fun ρ ↦ fderiv ℝ u (ρ, t) (1, 0) := by
    filter_upwards [h_nhds_r] with ρ hρ
    exact (hasDerivAt_fst_of_differentiableAt
      (((hu (ρ, t) hρ).contDiffAt (hS.mem_nhds hρ)).differentiableAt two_ne_zero)).deriv
  have hev_tt : (fun s ↦ deriv (fun w ↦ u (r, w)) s) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ u (r, s) (0, 1) := by
    filter_upwards [h_nhds_t] with s hs
    exact (hasDerivAt_snd_of_differentiableAt
      (((hu (r, s) hs).contDiffAt (hS.mem_nhds hs)).differentiableAt two_ne_zero)).deriv
  have hev_rt : (fun ρ ↦ deriv (fun s ↦ u (ρ, s)) t) =ᶠ[𝓝 r] fun ρ ↦ fderiv ℝ u (ρ, t) (0, 1) := by
    filter_upwards [h_nhds_r] with ρ hρ
    exact (hasDerivAt_snd_of_differentiableAt
      (((hu (ρ, t) hρ).contDiffAt (hS.mem_nhds hρ)).differentiableAt two_ne_zero)).deriv
  have hev_tr : (fun s ↦ deriv (fun ρ ↦ u (ρ, s)) r) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ u (r, s) (1, 0) := by
    filter_upwards [h_nhds_t] with s hs
    exact (hasDerivAt_fst_of_differentiableAt
      (((hu (r, s) hs).contDiffAt (hS.mem_nhds hs)).differentiableAt two_ne_zero)).deriv
  exact ⟨(hasDerivAt_fderiv_fst (1, 0) hu_at).congr_of_eventuallyEq hev_rr,
    (hasDerivAt_fderiv_snd (0, 1) hu_at).congr_of_eventuallyEq hev_tt,
    (hasDerivAt_fderiv_fst (0, 1) hu_at).congr_of_eventuallyEq hev_rt,
    (hasDerivAt_fderiv_snd (1, 0) hu_at).congr_of_eventuallyEq hev_tr⟩

/-- On any open set `S : Set (ℝ × ℝ)`, if `0 < τ₀` and `(T, q)` is a `C^2` solution of the
constant-coefficient dimensional hyperbolic heat system (`ω = 0`, `ε = 0`), then `T` solves the
radial hyperbolic telegraph heat conduction equation `IsRadialTelegraphSolOn κ₀ τ₀ c₀ S T`. -/
theorem isRadialTelegraphSolOn_of_isDimHyperbolicHeatSolOn_const {κ₀ τ₀ c₀ : ℝ} (hτ₀ : 0 < τ₀)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {T q : ℝ × ℝ → ℝ}
    (hT : ContDiffOn ℝ 2 T S) (hq : ContDiffOn ℝ 2 q S)
    (hsol : IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ 0 0 S T q) :
    IsRadialTelegraphSolOn κ₀ τ₀ c₀ S T := by
  intro p hp
  rcases p with ⟨r₀, t₀⟩
  rcases (isDimHyperbolicHeatSolOn_iff κ₀ τ₀ c₀ 0 0 S T q).mp hsol (r₀, t₀) hp with
    ⟨hr₀, _, hTr, hTt, hqr, hqt, _, he2_0⟩
  dsimp only at hr₀ hTr hTt hqr hqt he2_0
  rcases hasDerivAt_snd_partials_of_contDiffOn hS hT hp with ⟨hd_Trr, hd_Ttt, _, _⟩
  rcases hasDerivAt_snd_partials_of_contDiffOn hS hq hp with ⟨_, _, hd_qrt, hd_qtr⟩
  have hq_symm : deriv (fun s ↦ deriv (fun ρ ↦ q (ρ, s)) r₀) t₀ =
      deriv (fun ρ ↦ deriv (fun s ↦ q (ρ, s)) t₀) r₀ := by
    rw [hd_qtr.deriv, hd_qrt.deriv]
    exact ((hq (r₀, t₀) hp).contDiffAt (hS.mem_nhds hp)).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  have h_nhds_r := (hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
  have h_nhds_t := (hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
  have hcatt : ∀ x ∈ S, τ₀ * deriv (fun s ↦ q (x.1, s)) x.2 =
      -q x - κ₀ * deriv (fun ρ ↦ T (ρ, x.2)) x.1 := by
    intro x hx
    have h1 := ((isDimHyperbolicHeatSolOn_iff κ₀ τ₀ c₀ 0 0 S T q).mp hsol x hx).2.2.2.2.2.2.1
    rw [relaxationTime_apply, conductivity_apply, neg_zero, Real.rpow_zero, mul_one, mul_one] at h1
    rw [h1]; field_simp [hτ₀.ne']
  have hev_catt_r : (fun ρ ↦ τ₀ * deriv (fun s ↦ q (ρ, s)) t₀) =ᶠ[𝓝 r₀]
      fun ρ ↦ -q (ρ, t₀) - κ₀ * deriv (fun σ ↦ T (σ, t₀)) ρ := by
    filter_upwards [h_nhds_r] with ρ hρ; exact hcatt (ρ, t₀) hρ
  have hd_catt_r : τ₀ * deriv (fun ρ ↦ deriv (fun s ↦ q (ρ, s)) t₀) r₀ =
      -deriv (fun ρ ↦ q (ρ, t₀)) r₀ - κ₀ * deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, t₀)) ρ) r₀ :=
    ((hd_qrt.differentiableAt.hasDerivAt.const_mul τ₀).congr_of_eventuallyEq hev_catt_r.symm).unique
      (hqr.hasDerivAt.fun_neg.sub (hd_Trr.differentiableAt.hasDerivAt.const_mul κ₀))
  have hev_en_t : (fun s ↦ c₀ * deriv (fun u ↦ T (r₀, u)) s) =ᶠ[𝓝 t₀]
      fun s ↦ -deriv (fun ρ ↦ q (ρ, s)) r₀ - q (r₀, s) / r₀ := by
    filter_upwards [h_nhds_t] with s hs
    exact ((isDimHyperbolicHeatSolOn_iff κ₀ τ₀ c₀ 0 0 S T q).mp hsol (r₀, s) hs).2.2.2.2.2.2.2
  have hd_en_t : c₀ * deriv (fun s ↦ deriv (fun u ↦ T (r₀, u)) s) t₀ =
      -deriv (fun s ↦ deriv (fun ρ ↦ q (ρ, s)) r₀) t₀ - deriv (fun s ↦ q (r₀, s)) t₀ / r₀ :=
    ((hd_Ttt.differentiableAt.hasDerivAt.const_mul c₀).congr_of_eventuallyEq hev_en_t.symm).unique
      (hd_qtr.differentiableAt.hasDerivAt.fun_neg.sub (hqt.hasDerivAt.div_const r₀))
  have hcatt_0 := hcatt (r₀, t₀) hp
  dsimp only at hcatt_0
  refine ⟨hr₀, hTr, hd_Trr.differentiableAt, hTt, hd_Ttt.differentiableAt, ?_⟩
  dsimp only
  have hq_sum : q (r₀, t₀) + τ₀ * deriv (fun s ↦ q (r₀, s)) t₀ =
      -κ₀ * deriv (fun ρ ↦ T (ρ, t₀)) r₀ := by linarith
  calc c₀ * (deriv (fun s ↦ T (r₀, s)) t₀ + τ₀ * deriv (fun s ↦ deriv (fun u ↦ T (r₀, u)) s) t₀)
      = c₀ * deriv (fun s ↦ T (r₀, s)) t₀ +
          τ₀ * (c₀ * deriv (fun s ↦ deriv (fun u ↦ T (r₀, u)) s) t₀) := by ring
    _ = (-deriv (fun ρ ↦ q (ρ, t₀)) r₀ - q (r₀, t₀) / r₀) +
          τ₀ * (-deriv (fun ρ ↦ deriv (fun s ↦ q (ρ, s)) t₀) r₀ -
            deriv (fun s ↦ q (r₀, s)) t₀ / r₀) := by rw [he2_0, hd_en_t, hq_symm]
    _ = -deriv (fun ρ ↦ q (ρ, t₀)) r₀ - (τ₀ * deriv (fun ρ ↦ deriv (fun s ↦ q (ρ, s)) t₀) r₀) -
          (q (r₀, t₀) + τ₀ * deriv (fun s ↦ q (r₀, s)) t₀) / r₀ := by field_simp [hr₀]; ring
    _ = -deriv (fun ρ ↦ q (ρ, t₀)) r₀ -
          (-deriv (fun ρ ↦ q (ρ, t₀)) r₀ -
            κ₀ * deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, t₀)) ρ) r₀) -
          (-κ₀ * deriv (fun ρ ↦ T (ρ, t₀)) r₀) / r₀ := by rw [hd_catt_r, hq_sum]
    _ = κ₀ * (deriv (fun ρ ↦ deriv (fun σ ↦ T (σ, t₀)) ρ) r₀ +
          deriv (fun ρ ↦ T (ρ, t₀)) r₀ / r₀) := by field_simp [hr₀]; ring

/-- Non-vacuity witness on `(0, ∞) × (0, ∞)`: for any positive constants `κ₀, τ₀, c₀ > 0`, there
exist smooth positive temperature and non-stationary flux fields `(T, q)` with non-vanishing `q_t`
solving both `IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ 0 0` and `IsRadialTelegraphSolOn κ₀ τ₀ c₀`. -/
theorem exists_pos_contDiff_dimHyperbolic_and_telegraph_sol {κ₀ τ₀ c₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hτ₀ : 0 < τ₀) (hc₀ : 0 < c₀) :
    ∃ T q : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 T (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧ ContDiffOn ℝ 2 q (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0) T q ∧
      IsRadialTelegraphSolOn κ₀ τ₀ c₀ (Set.Ioi 0 ×ˢ Set.Ioi 0) T ∧
      ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0, deriv (fun s ↦ q (p.1, s)) p.2 ≠ 0 := by
  let T : ℝ × ℝ → ℝ := fun p ↦
    1 + (2 * κ₀ / c₀) * p.2 ^ 2 + p.1 ^ 2 * (p.2 + τ₀) + (c₀ / (16 * κ₀)) * p.1 ^ 4
  let q : ℝ × ℝ → ℝ := fun p ↦ -2 * κ₀ * p.1 * p.2 - (c₀ / 4) * p.1 ^ 3
  have hT_cd : ContDiff ℝ 2 T :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_snd.pow 2))).add
      ((contDiff_fst.pow 2).mul (contDiff_snd.add contDiff_const))).add
      (contDiff_const.mul (contDiff_fst.pow 4)))
  have hq_cd : ContDiff ℝ 2 q :=
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd).sub
      (contDiff_const.mul (contDiff_fst.pow 3))
  have hqt_hd : ∀ r t : ℝ, HasDerivAt (fun s ↦ q (r, s)) (-2 * κ₀ * r) t := fun r t ↦ by
    simpa [q] using ((hasDerivAt_id t).const_mul (-2 * κ₀ * r)).sub_const ((c₀ / 4) * r ^ 3)
  have hsol : IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0) T q := by
    rw [isDimHyperbolicHeatSolOn_iff]
    rintro ⟨r, t⟩ ⟨hr : 0 < r, ht : 0 < t⟩
    have hTpos : 0 < T (r, t) := by dsimp [T]; positivity
    have hTr_hd : HasDerivAt (fun ρ ↦ T (ρ, t))
        (2 * r * (t + τ₀) + (c₀ / (16 * κ₀)) * (4 * r ^ 3)) r := by
      have h1 := ((hasDerivAt_pow 2 r).mul_const (t + τ₀)).add
        ((hasDerivAt_pow 4 r).const_mul (c₀ / (16 * κ₀)))
      simpa [T, add_assoc] using h1.const_add (1 + (2 * κ₀ / c₀) * t ^ 2)
    have hTt_hd : HasDerivAt (fun s ↦ T (r, s)) ((2 * κ₀ / c₀) * (2 * t) + r ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + (2 * κ₀ / c₀) * s ^ 2)
          ((2 * κ₀ / c₀) * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (2 * κ₀ / c₀)).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ r ^ 2 * (s + τ₀)) (r ^ 2) t := by
        simpa using ((hasDerivAt_id t).add_const τ₀).const_mul (r ^ 2)
      simpa [T, add_assoc] using (h1.add h2).add_const ((c₀ / (16 * κ₀)) * r ^ 4)
    have hqr_hd : HasDerivAt (fun ρ ↦ q (ρ, t)) (-2 * κ₀ * t - (c₀ / 4) * (3 * r ^ 2)) r := by
      have h1 : HasDerivAt (fun ρ : ℝ ↦ -2 * κ₀ * ρ * t) (-2 * κ₀ * t) r := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id r).const_mul (-2 * κ₀)).mul_const t
      exact h1.sub (by simpa using (hasDerivAt_pow 3 r).const_mul (c₀ / 4))
    refine ⟨hr.ne', hTpos, hTr_hd.differentiableAt, hTt_hd.differentiableAt,
      hqr_hd.differentiableAt, (hqt_hd r t).differentiableAt, ?_, ?_⟩
    · rw [(hqt_hd r t).deriv, hTr_hd.deriv, relaxationTime_apply, conductivity_apply,
        neg_zero, Real.rpow_zero, mul_one, mul_one]
      dsimp [q]; field_simp [hτ₀.ne', hκ₀.ne']; ring
    · rw [hTt_hd.deriv, hqr_hd.deriv]; dsimp [q]; field_simp [hc₀.ne', hr.ne']; ring
  refine ⟨T, q, hT_cd.contDiffOn, hq_cd.contDiffOn, hsol,
    isRadialTelegraphSolOn_of_isDimHyperbolicHeatSolOn_const hτ₀ (isOpen_Ioi.prod isOpen_Ioi)
      hT_cd.contDiffOn hq_cd.contDiffOn hsol, fun p hp ↦ ?_⟩
  rw [(hqt_hd p.1 p.2).deriv]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hκ₀.ne') hp.1.ne'

/-! ### 5. Non-Existence of Decaying Self-Similar Solutions for Constant Coefficients -/

private lemma differentiableAt_profile_of_flux_snd {δ β η : ℝ} {g : ℝ → ℝ}
    (hβ : β ≠ 0) (hη : 0 < η)
    (hqt : DifferentiableAt ℝ (fun s ↦ selfSimFlux δ β g (η, s)) 1) :
    DifferentiableAt ℝ g η := by
  let ψ : ℝ → ℝ := fun s ↦ s ^ δ * selfSimFlux δ β g (η, s)
  let φ : ℝ → ℝ := fun u ↦ (u / η) ^ (-β⁻¹)
  have hψ : DifferentiableAt ℝ ψ (φ η) := by
    have hφ_val : φ η = 1 := by dsimp only [φ]; rw [div_self hη.ne', Real.one_rpow]
    rw [hφ_val]
    exact (Real.differentiableAt_rpow_const_of_ne δ one_ne_zero).mul hqt
  have hφ : DifferentiableAt ℝ φ η :=
    (differentiableAt_fun_id.div_const η).rpow_const (Or.inl (div_ne_zero hη.ne' hη.ne'))
  have hev : (ψ ∘ φ) =ᶠ[𝓝 η] g := by
    filter_upwards [Ioi_mem_nhds hη] with u (hu : 0 < u)
    have hdiv : 0 < u / η := div_pos hu hη
    have hφ_pos : 0 < φ u := Real.rpow_pos_of_pos hdiv (-β⁻¹)
    dsimp only [Function.comp_def, ψ]
    rw [selfSimFlux_apply, simVar_apply, ← mul_assoc, ← Real.rpow_add hφ_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
    dsimp only [φ]
    rw [← Real.rpow_mul hdiv.le, neg_mul, inv_mul_cancel₀ hβ, Real.rpow_neg_one,
      div_inv_eq_mul, mul_div_cancel₀ u hη.ne']
  exact hev.differentiableAt_iff.mp (hψ.comp η hφ)

private lemma deriv_snd_selfSimFlux_general {δ β η t : ℝ} {g : ℝ → ℝ}
    (hη : 0 < η) (ht : 0 < t)
    (hqt1 : DifferentiableAt ℝ (fun s ↦ selfSimFlux δ β g (η, s)) 1) :
    deriv (fun s ↦ selfSimFlux δ β g (η * t ^ β, s)) t =
      -t ^ (-δ - 1) * (δ * g η + β * η * deriv g η) := by
  by_cases hβ : β = 0
  · subst hβ
    have heq : (fun s : ℝ ↦ selfSimFlux δ 0 g (η * t ^ (0 : ℝ), s)) = fun s ↦ s ^ (-δ) * g η := by
      ext s; rw [selfSimFlux_apply, simVar_apply, Real.rpow_zero, Real.rpow_zero, mul_one, div_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (-δ) * g η) ((-δ) * t ^ (-δ - 1) * g η) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).mul_const (g η)
    rw [heq, hd.deriv]; ring
  · have hg : DifferentiableAt ℝ g η := differentiableAt_profile_of_flux_snd hβ hη hqt1
    have hsim : simVar β (η * t ^ β, t) = η := by
      rw [simVar_apply]; exact mul_div_cancel_right₀ η (Real.rpow_pos_of_pos ht β).ne'
    have hd := hasDerivAt_selfSimFlux_snd (δ := δ) ht (by rwa [hsim])
    rw [hd.deriv, hsim]

private lemma rpow_two_ne_of_ne {e₁ e₂ : ℝ} (he : e₁ ≠ e₂) : (2 : ℝ) ^ e₁ ≠ (2 : ℝ) ^ e₂ := by
  intro h; apply he
  rcases lt_trichotomy e₁ e₂ with hlt | heq | hgt
  · linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt]
  · exact heq
  · linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt]

private lemma two_exp_vanish {A B e₁ e₂ : ℝ} (he : e₁ ≠ e₂)
    (ht : ∀ t : ℝ, 0 < t → A * t ^ e₁ + B * t ^ e₂ = 0) : A = 0 ∧ B = 0 := by
  have h1 : A + B = 0 := by simpa using ht 1 one_pos
  have h2 : A * (2 : ℝ) ^ e₁ + B * (2 : ℝ) ^ e₂ = 0 := ht 2 two_pos
  have hA_mul : A * ((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂) = 0 := by
    calc A * ((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂)
        = (A * (2 : ℝ) ^ e₁ + B * (2 : ℝ) ^ e₂) - (2 : ℝ) ^ e₂ * (A + B) := by ring
      _ = 0 := by rw [h2, h1]; ring
  have hA : A = 0 :=
    (mul_eq_zero.mp hA_mul).resolve_right (sub_ne_zero.mpr (rpow_two_ne_of_ne he))
  exact ⟨hA, by linarith⟩

private lemma four_rpow_eq_sq_two_rpow (e : ℝ) : (4 : ℝ) ^ e = ((2 : ℝ) ^ e) ^ 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]

private lemma three_exp_vanish {A B C e₁ e₂ e₃ : ℝ}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (ht : ∀ t : ℝ, 0 < t → A * t ^ e₁ + B * t ^ e₂ + C * t ^ e₃ = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  set u := (2 : ℝ) ^ e₁; set v := (2 : ℝ) ^ e₂; set w := (2 : ℝ) ^ e₃
  have h1 : A + B + C = 0 := by simpa using ht 1 one_pos
  have h2 : A * u + B * v + C * w = 0 := ht 2 two_pos
  have h4 : A * u ^ 2 + B * v ^ 2 + C * w ^ 2 = 0 := by
    simpa [four_rpow_eq_sq_two_rpow, u, v, w] using ht 4 (by norm_num)
  have hA_mul : A * ((u - v) * (u - w)) = 0 := by
    calc A * ((u - v) * (u - w))
        = (A * u ^ 2 + B * v ^ 2 + C * w ^ 2) - (v + w) * (A * u + B * v + C * w) +
            v * w * (A + B + C) := by ring
      _ = 0 := by rw [h4, h2, h1]; ring
  have hA : A = 0 := (mul_eq_zero.mp hA_mul).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr (rpow_two_ne_of_ne h12))
      (sub_ne_zero.mpr (rpow_two_ne_of_ne h13)))
  have hBC := two_exp_vanish h23 fun t ht_pos ↦ by
    have h := ht t ht_pos; rw [hA, zero_mul, zero_add] at h; exact h
  exact ⟨hA, hBC.1, hBC.2⟩

private lemma flux_zero_scaled_eq {α β δ : ℝ} {f g : ℝ → ℝ}
    (hflux : IsFluxRelaxationSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g)) :
    (∀ η ∈ Set.Ioi 0, DifferentiableAt ℝ f η) ∧
    ∀ η ∈ Set.Ioi 0, ∀ t : ℝ, 0 < t →
      (δ * g η + β * η * deriv g η) * t ^ (-δ - 1) +
        (-g η) * t ^ (-δ) + (-deriv f η) * t ^ (-α - β) = 0 := by
  have hfd : ∀ η ∈ Set.Ioi 0, DifferentiableAt ℝ f η := by
    intro η hη
    have h1 := ((isFluxRelaxationSolOn_iff 0 0 _ _ _).mp hflux (η, 1) ⟨hη, one_pos⟩).1
    have heq : (fun ρ ↦ selfSimTemp α β f (ρ, 1)) = f := by
      ext ρ; simp [selfSimTemp_apply, simVar_apply]
    rwa [heq] at h1
  refine ⟨hfd, fun η hη t ht ↦ ?_⟩
  have hqt1 := ((isFluxRelaxationSolOn_iff 0 0 _ _ _).mp hflux (η, 1) ⟨hη, one_pos⟩).2.1
  have hp_mem : (η * t ^ β, t) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    ⟨mul_pos hη (Real.rpow_pos_of_pos ht β), ht⟩
  have hsim : simVar β (η * t ^ β, t) = η := by
    rw [simVar_apply]; exact mul_div_cancel_right₀ η (Real.rpow_pos_of_pos ht β).ne'
  have hd_qt := deriv_snd_selfSimFlux_general hη ht hqt1
  have hd_Tr :=
    (hasDerivAt_selfSimTemp_fst (α := α) (β := β) ht (by rw [hsim]; exact hfd η hη)).deriv
  have he := ((isFluxRelaxationSolOn_iff 0 0 _ _ _).mp hflux (η * t ^ β, t) hp_mem).2.2
  dsimp only at he
  rw [hd_qt, hd_Tr, Real.rpow_zero, add_zero, Real.rpow_zero, selfSimFlux_apply, hsim] at he
  linarith

private lemma flux_zero_cases {α β δ : ℝ} {f g : ℝ → ℝ}
    (hflux : IsFluxRelaxationSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g)) :
    (∀ η ∈ Set.Ioi 0, δ * g η + β * η * deriv g η = 0) ∧
    (δ ≠ α + β → ∀ η ∈ Set.Ioi 0, g η = 0 ∧ deriv f η = 0) ∧
    (δ = α + β → ∀ η ∈ Set.Ioi 0, g η + deriv f η = 0) := by
  rcases flux_zero_scaled_eq hflux with ⟨_, hsc⟩
  have he12 : -δ - 1 ≠ -δ := by linarith
  by_cases h1 : -α - β = -δ - 1
  · have hg0 : ∀ η ∈ Set.Ioi 0, g η = 0 ∧ (δ * g η + β * η * deriv g η) - deriv f η = 0 := by
      intro η hη
      have hv := two_exp_vanish (A := (δ * g η + β * η * deriv g η) - deriv f η) (B := -g η)
        he12 fun t ht ↦ by
          have h := hsc η hη t ht; rw [h1] at h
          calc ((δ * g η + β * η * deriv g η) - deriv f η) * t ^ (-δ - 1) + (-g η) * t ^ (-δ)
              = (δ * g η + β * η * deriv g η) * t ^ (-δ - 1) +
                  (-g η) * t ^ (-δ) + (-deriv f η) * t ^ (-δ - 1) := by ring
            _ = 0 := h
      exact ⟨by linarith [hv.2], hv.1⟩
    have hdg0 : ∀ η ∈ Set.Ioi 0, deriv g η = 0 := by
      intro η hη
      have hev : g =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hη] with u hu; exact (hg0 u hu).1
      rw [hev.deriv_eq, deriv_const]
    have hode : ∀ η ∈ Set.Ioi 0, δ * g η + β * η * deriv g η = 0 := fun η hη ↦ by
      rw [(hg0 η hη).1, hdg0 η hη]; ring
    refine ⟨hode, fun _ η hη ↦ ⟨(hg0 η hη).1, ?_⟩, fun hδ ↦ absurd h1 (by linarith)⟩
    linarith [(hg0 η hη).2, hode η hη]
  · by_cases h2 : -α - β = -δ
    · have hv : ∀ η ∈ Set.Ioi 0,
          (δ * g η + β * η * deriv g η = 0) ∧ (-g η - deriv f η = 0) := fun η hη ↦
        two_exp_vanish he12 fun t ht ↦ by
          have h := hsc η hη t ht; rw [h2] at h
          calc (δ * g η + β * η * deriv g η) * t ^ (-δ - 1) + (-g η - deriv f η) * t ^ (-δ)
              = (δ * g η + β * η * deriv g η) * t ^ (-δ - 1) +
                  (-g η) * t ^ (-δ) + (-deriv f η) * t ^ (-δ) := by ring
            _ = 0 := h
      exact ⟨fun η hη ↦ (hv η hη).1,
        fun hne ↦ absurd (by linarith : δ = α + β) hne,
        fun _ η hη ↦ by linarith [(hv η hη).2]⟩
    · have hv : ∀ η ∈ Set.Ioi 0,
          (δ * g η + β * η * deriv g η = 0) ∧ (-g η = 0) ∧ (-deriv f η = 0) :=
        fun η hη ↦ three_exp_vanish he12 (Ne.symm h1) (Ne.symm h2) (hsc η hη)
      exact ⟨fun η hη ↦ (hv η hη).1,
        fun _ η hη ↦ ⟨by linarith [(hv η hη).2.1], by linarith [(hv η hη).2.2]⟩,
        fun hδ ↦ absurd (by linarith : -α - β = -δ) h2⟩

/-- For any similarity exponents `α, β, δ` and profile functions `f, g`, if
`(selfSimTemp α β f, selfSimFlux δ β g)` satisfies the autonomous constant-coefficient flux
relaxation PDE `IsFluxRelaxationSolOn 0 0` on `(0, ∞) × (0, ∞)`, then the time-derivative profile
combination `δ * g η + β * η * deriv g η` vanishes identically on `(0, ∞)`. -/
theorem selfSimFlux_ode_eq_zero_of_isFluxRelaxationSolOn_zero {α β δ : ℝ} {f g : ℝ → ℝ}
    (hflux : IsFluxRelaxationSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g)) :
    ∀ η ∈ Set.Ioi 0, δ * g η + β * η * deriv g η = 0 :=
  (flux_zero_cases hflux).1

/-- Any self-similar solution `(selfSimTemp α β f, selfSimFlux δ β g)` of the autonomous
constant-coefficient flux relaxation PDE `IsFluxRelaxationSolOn 0 0` on `(0, ∞) × (0, ∞)` satisfies
`δ * g η + β * η * deriv g η = 0` on `(0, ∞)` and has identically stationary heat flux `q_t = 0`
everywhere on `(0, ∞) × (0, ∞)`, so thermal inertia drops out identically. -/
theorem deriv_snd_selfSimFlux_eq_zero_of_isFluxRelaxationSolOn_zero {α β δ : ℝ} {f g : ℝ → ℝ}
    (hflux : IsFluxRelaxationSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g)) :
    (∀ η ∈ Set.Ioi 0, δ * g η + β * η * deriv g η = 0) ∧
      ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0, deriv (fun s ↦ selfSimFlux δ β g (p.1, s)) p.2 = 0 := by
  have hode := selfSimFlux_ode_eq_zero_of_isFluxRelaxationSolOn_zero hflux
  refine ⟨hode, fun p hp ↦ ?_⟩
  rcases p with ⟨r, t⟩
  rcases hp with ⟨hr : 0 < r, ht : 0 < t⟩
  set η := r / t ^ β
  have hη : 0 < η := div_pos hr (Real.rpow_pos_of_pos ht β)
  have hr_eq : r = η * t ^ β := (div_mul_cancel₀ r (Real.rpow_pos_of_pos ht β).ne').symm
  have hqt1 := ((isFluxRelaxationSolOn_iff 0 0 _ _ _).mp hflux (η, 1) ⟨hη, one_pos⟩).2.1
  rw [hr_eq, deriv_snd_selfSimFlux_general hη ht hqt1, hode η hη, mul_zero]

private lemma energy_scaled_eq {α β δ : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ η ∈ Set.Ioi 0, DifferentiableAt ℝ f η)
    (henergy : IsEnergyConservationSolOn (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g)) :
    (∀ η ∈ Set.Ioi 0, DifferentiableAt ℝ g η) ∧
    ∀ η ∈ Set.Ioi 0, ∀ t : ℝ, 0 < t →
      (α * f η + β * η * deriv f η) * t ^ (-α - 1) +
        (-(deriv g η + g η / η)) * t ^ (-δ - β) = 0 := by
  have hgd : ∀ η ∈ Set.Ioi 0, DifferentiableAt ℝ g η := by
    intro η hη
    have h1 := ((isEnergyConservationSolOn_iff _ _ _).mp henergy (η, 1) ⟨hη, one_pos⟩).2.2.1
    have heq : (fun ρ ↦ selfSimFlux δ β g (ρ, 1)) = g := by
      ext ρ; simp [selfSimFlux_apply, simVar_apply]
    rwa [heq] at h1
  refine ⟨hgd, fun η hη t ht ↦ ?_⟩
  have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  have hp_mem : (η * t ^ β, t) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 := ⟨mul_pos hη htb, ht⟩
  have hsim : simVar β (η * t ^ β, t) = η := by
    rw [simVar_apply]; exact mul_div_cancel_right₀ η htb.ne'
  have hd_Tt :=
    (hasDerivAt_selfSimTemp_snd (α := α) (β := β) ht (by rw [hsim]; exact hf η hη)).deriv
  have hd_qr :=
    (hasDerivAt_selfSimFlux_fst (δ := δ) (β := β) ht (by rw [hsim]; exact hgd η hη)).deriv
  have he := ((isEnergyConservationSolOn_iff _ _ _).mp henergy (η * t ^ β, t) hp_mem).2.2.2
  dsimp only at he
  rw [hd_Tt, hd_qr, selfSimFlux_apply, hsim] at he
  have hdiv : t ^ (-δ) * g η / (η * t ^ β) = t ^ (-δ - β) * (g η / η) := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le]; field_simp [htb.ne', hη.ne']
  rw [hdiv] at he; linarith

/-- Complete classification of self-similar solutions of the constant-coefficient dimensionless
hyperbolic Cattaneo system `IsHyperbolicHeatSolOn 0 0` on `(0, ∞) × (0, ∞)`: for every exponent
triple `(α, β, δ)` other than the stationary triple `(0, 0, 0)` and the growing polynomial triple
`(-1, 1 / 2, -(1 / 2))`, both `g` and `deriv f` vanish identically on `(0, ∞)`, and whenever
`α ≠ 0`, `f` vanishes identically on `(0, ∞)` as well. -/
theorem selfSim_const_coeff_classification {α β δ : ℝ} {f g : ℝ → ℝ}
    (hsol : IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g))
    (hne0 : (α, β, δ) ≠ (0, 0, 0)) (hne1 : (α, β, δ) ≠ (-1, 1 / 2, -(1 / 2))) :
    (∀ η ∈ Set.Ioi 0, g η = 0 ∧ deriv f η = 0) ∧
      (α ≠ 0 → ∀ η ∈ Set.Ioi 0, f η = 0) := by
  rcases (isHyperbolicHeatSolOn_iff 0 0 _ _ _).mp hsol with ⟨hflux, henergy⟩
  rcases flux_zero_scaled_eq hflux with ⟨hfd, _⟩
  rcases flux_zero_cases hflux with ⟨hode, hneq_δ, heq_δ⟩
  rcases energy_scaled_eq hfd henergy with ⟨hgd, hen_sc⟩
  have hmain : ∀ η ∈ Set.Ioi 0, g η = 0 ∧ deriv f η = 0 := by
    by_cases hδ : δ = α + β
    · by_cases hβ : β = 1 / 2
      · have hα_neg1 : α ≠ -1 := fun hα ↦ hne1 (by rw [hδ, hα, hβ]; norm_num)
        have hrel : ∀ u ∈ Set.Ioi (0 : ℝ), α * f u = (u / 2 - 2 * α * u⁻¹) * g u := by
          intro u hu
          have he1 : (α * f u + β * u * deriv f u) + (-(deriv g u + g u / u)) = 0 := by
            simpa using hen_sc u hu 1 one_pos
          have hg_ode := hode u hu
          have hgf := heq_δ hδ u hu
          rw [hδ, hβ] at hg_ode; rw [hβ] at he1
          have hdg : deriv g u = -(2 * α + 1) * g u / u := by field_simp [hu.ne']; linarith
          have hdf : deriv f u = -g u := by linarith
          rw [hdf, hdg] at he1; field_simp [hu.ne'] at he1 ⊢; linarith
        intro η hη
        by_cases hα0 : α = 0
        · have h0 := hrel η hη
          simp only [hα0, mul_zero, zero_mul, sub_zero] at h0
          have hg0 : g η = 0 :=
            (mul_eq_zero.mp h0.symm).resolve_left (div_ne_zero hη.ne' two_ne_zero)
          exact ⟨hg0, by linarith [heq_δ hδ η hη, hg0]⟩
        · have hev : (fun u ↦ α * f u) =ᶠ[𝓝 η] fun u ↦ (u / 2 - 2 * α * u⁻¹) * g u := by
            filter_upwards [Ioi_mem_nhds hη] with u hu; exact hrel u hu
          have hd_lhs : HasDerivAt (fun u ↦ α * f u) (α * deriv f η) η :=
            (hfd η hη).hasDerivAt.const_mul α
          have hd_coef : HasDerivAt (fun u : ℝ ↦ u / 2 - 2 * α * u⁻¹)
              (1 / 2 - 2 * α * (-(η ^ 2)⁻¹)) η := by
            have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) η := by
              simpa using (hasDerivAt_id η).div_const 2
            exact h1.sub ((hasDerivAt_inv hη.ne').const_mul (2 * α))
          have hd_rhs := hd_coef.fun_mul (hgd η hη).hasDerivAt
          have hderiv_eq : α * deriv f η =
              (1 / 2 - 2 * α * (-(η ^ 2)⁻¹)) * g η + (η / 2 - 2 * α * η⁻¹) * deriv g η := by
            rw [← hd_lhs.deriv, hev.deriv_eq, hd_rhs.deriv]
          have hg_ode := hode η hη
          have hgf := heq_δ hδ η hη
          rw [hδ, hβ] at hg_ode
          have hdg : deriv g η = -(2 * α + 1) * g η / η := by field_simp [hη.ne']; linarith
          have hdf : deriv f η = -g η := by linarith
          rw [hdf, hdg] at hderiv_eq
          have hprod : 4 * α * (α + 1) * g η = 0 := by field_simp [hη.ne'] at hderiv_eq; linarith
          have hg0 : g η = 0 := (mul_eq_zero.mp hprod).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) hα0) (fun h ↦ hα_neg1 (by linarith)))
          exact ⟨hg0, by linarith⟩
      · have hexp_ne : -α - 1 ≠ -δ - β := by rw [hδ]; intro h; apply hβ; linarith
        intro η hη
        have hv := two_exp_vanish hexp_ne (hen_sc η hη)
        have hg_ode := hode η hη
        have hgf := heq_δ hδ η hη
        have h_etadg : g η + η * deriv g η = 0 := by
          have h := hv.2; field_simp [hη.ne'] at h; linarith
        have hαg : α * g η = 0 := by
          rw [hδ] at hg_ode
          calc α * g η = ((α + β) * g η + β * η * deriv g η) -
                β * (g η + η * deriv g η) := by ring
            _ = 0 := by rw [hg_ode, h_etadg]; ring
        by_cases hα0 : α = 0
        · have hβ0 : β ≠ 0 := fun hb ↦ hne0 (by ext <;> simp [hα0, hb, hδ])
          have hdf0 : deriv f η = 0 := by
            have h := hv.1; rw [hα0, zero_mul, zero_add] at h
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hβ0 hη.ne')
          exact ⟨by linarith, hdf0⟩
        · have hg0 : g η = 0 := (mul_eq_zero.mp hαg).resolve_left hα0
          exact ⟨hg0, by linarith⟩
    · exact hneq_δ hδ
  refine ⟨hmain, fun hα0 η hη ↦ ?_⟩
  have hdg0 : deriv g η = 0 := by
    have hev : g =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hη] with u hu; exact (hmain u hu).1
    rw [hev.deriv_eq, deriv_const]
  have he1 := hen_sc η hη 1 one_pos
  rw [(hmain η hη).1, (hmain η hη).2, hdg0] at he1
  simp only [Real.one_rpow, mul_one, mul_zero, add_zero, zero_div, neg_zero] at he1
  exact (mul_eq_zero.mp he1).resolve_left hα0

/-- Whenever either decay exponent is positive (`0 < α ∨ 0 < δ`), any self-similar solution of the
constant-coefficient hyperbolic system `IsHyperbolicHeatSolOn 0 0` on `(0, ∞) × (0, ∞)` has
identically zero flux profile `g` and spatially constant temperature profile (`deriv f = 0`) on
`(0, ∞)`. -/
theorem flux_and_deriv_temp_eq_zero_of_selfSim_const_coeff_decay {α β δ : ℝ} {f g : ℝ → ℝ}
    (hsol : IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g))
    (hdec : 0 < α ∨ 0 < δ) :
    ∀ η ∈ Set.Ioi 0, g η = 0 ∧ deriv f η = 0 := by
  have hne0 : (α, β, δ) ≠ (0, 0, 0) := fun h ↦ by
    simp only [Prod.mk.injEq] at h; rcases hdec with hα | hδ <;> linarith [h.1, h.2.2]
  have hne1 : (α, β, δ) ≠ (-1, 1 / 2, -(1 / 2)) := fun h ↦ by
    simp only [Prod.mk.injEq] at h; rcases hdec with hα | hδ <;> linarith [h.1, h.2.2]
  exact (selfSim_const_coeff_classification hsol hne0 hne1).1

/-- In the temperature-decaying self-similar regime `0 < α`, the autonomous constant-coefficient
hyperbolic Cattaneo system `IsHyperbolicHeatSolOn 0 0` on `(0, ∞) × (0, ∞)` admits only the trivial
zero solution (`f = 0`, `g = 0` on `(0, ∞)`, and `selfSimTemp α β f = 0`,
`selfSimFlux δ β g = 0` on `(0, ∞) × (0, ∞)`). -/
theorem eq_zero_of_selfSim_const_coeff_pos_decay {α β δ : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hsol : IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp α β f) (selfSimFlux δ β g)) :
    (∀ η ∈ Set.Ioi 0, f η = 0 ∧ g η = 0) ∧
      ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
        selfSimTemp α β f p = 0 ∧ selfSimFlux δ β g p = 0 := by
  have hne0 : (α, β, δ) ≠ (0, 0, 0) := fun h ↦ by simp only [Prod.mk.injEq] at h; linarith [h.1]
  have hne1 : (α, β, δ) ≠ (-1, 1 / 2, -(1 / 2)) := fun h ↦ by
    simp only [Prod.mk.injEq] at h; linarith [h.1]
  rcases selfSim_const_coeff_classification hsol hne0 hne1 with ⟨hgdf, hf0⟩
  have hfg : ∀ η ∈ Set.Ioi 0, f η = 0 ∧ g η = 0 := fun η hη ↦ ⟨hf0 hα.ne' η hη, (hgdf η hη).1⟩
  refine ⟨hfg, fun p hp ↦ ?_⟩
  have hη : simVar β p ∈ Set.Ioi 0 := div_pos hp.1 (Real.rpow_pos_of_pos hp.2 β)
  rw [selfSimTemp_apply, selfSimFlux_apply, (hfg _ hη).1, (hfg _ hη).2, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- At the canonical similarity exponents `(simAlpha 0, simBeta 0, simDelta 0) = (1, 1 / 2, 3 / 2)`
associated with `ω = 0`, the constant-relaxation-time system `IsHyperbolicHeatSolOn 0 0` (`ε = 0`)
admits only the identically zero solution on `(0, ∞) × (0, ∞)`. -/
theorem eq_zero_of_selfSim_const_coeff_simExponents_zero {f g : ℝ → ℝ}
    (hsol : IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp (simAlpha 0) (simBeta 0) f)
      (selfSimFlux (simDelta 0) (simBeta 0) g)) :
    (∀ η ∈ Set.Ioi 0, f η = 0 ∧ g η = 0) ∧
      ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
        selfSimTemp (simAlpha 0) (simBeta 0) f p = 0 ∧
        selfSimFlux (simDelta 0) (simBeta 0) g p = 0 :=
  eq_zero_of_selfSim_const_coeff_pos_decay (by rw [simAlpha_apply]; norm_num) hsol

private lemma isHyperbolicHeatSolOn_zero_stationary :
    IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp 0 0 (fun η ↦ -Real.log η)) (selfSimFlux 0 0 (fun η ↦ η⁻¹)) := by
  rw [isHyperbolicHeatSolOn_iff, isFluxRelaxationSolOn_iff, isEnergyConservationSolOn_iff]
  have hT : selfSimTemp 0 0 (fun η ↦ -Real.log η) = fun p ↦ -Real.log p.1 := by
    ext p; simp [selfSimTemp_apply, simVar_apply]
  have hq : selfSimFlux 0 0 (fun η ↦ η⁻¹) = fun p ↦ p.1⁻¹ := by
    ext p; simp [selfSimFlux_apply, simVar_apply]
  rw [hT, hq]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hdT : HasDerivAt (fun ρ ↦ -Real.log ρ) (-p.1⁻¹) p.1 :=
      (Real.hasDerivAt_log hp.1.ne').neg
    have hdq : HasDerivAt (fun _ : ℝ ↦ p.1⁻¹) 0 p.2 := hasDerivAt_const p.2 p.1⁻¹
    refine ⟨hdT.differentiableAt, hdq.differentiableAt, ?_⟩
    rw [hdq.deriv, hdT.deriv, Real.rpow_zero, add_zero, Real.rpow_zero]; ring
  · have hdT : HasDerivAt (fun _ : ℝ ↦ -Real.log p.1) 0 p.2 :=
      hasDerivAt_const p.2 (-Real.log p.1)
    have hdq : HasDerivAt (fun ρ : ℝ ↦ ρ⁻¹) (-(p.1 ^ 2)⁻¹) p.1 := hasDerivAt_inv hp.1.ne'
    refine ⟨hp.1.ne', hdT.differentiableAt, hdq.differentiableAt, ?_⟩
    rw [hdT.deriv, hdq.deriv]; field_simp [hp.1.ne']; ring

private lemma isHyperbolicHeatSolOn_zero_exceptional :
    IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp (-1) (1 / 2) (fun η ↦ η ^ 2 / 2 + 2))
      (selfSimFlux (-(1 / 2)) (1 / 2) (fun η ↦ -η)) := by
  have hT_on : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      selfSimTemp (-1) (1 / 2) (fun η ↦ η ^ 2 / 2 + 2) p = p.1 ^ 2 / 2 + 2 * p.2 := by
    intro p hp
    rw [selfSimTemp_apply, simVar_apply, neg_neg, Real.rpow_one, div_pow,
      ← Real.rpow_natCast (p.2 ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hp.2.le]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    rw [h1, Real.rpow_one]; field_simp [hp.2.ne']
  have hq_on : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      selfSimFlux (-(1 / 2)) (1 / 2) (fun η ↦ -η) p = -p.1 := by
    intro p hp
    rw [selfSimFlux_apply, simVar_apply, neg_neg, mul_neg,
      mul_div_cancel₀ p.1 (Real.rpow_pos_of_pos hp.2 (1 / 2 : ℝ)).ne']
  have hbase : IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (fun p ↦ p.1 ^ 2 / 2 + 2 * p.2) (fun p ↦ -p.1) := by
    rw [isHyperbolicHeatSolOn_iff, isFluxRelaxationSolOn_iff, isEnergyConservationSolOn_iff]
    refine ⟨fun p _ ↦ ?_, fun p hp ↦ ?_⟩
    · have hdT : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2 / 2 + 2 * p.2) p.1 p.1 := by
        have h1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2 / 2) (2 * p.1 / 2) p.1 := by
          simpa using (hasDerivAt_pow 2 p.1).div_const 2
        simpa using h1.add_const (2 * p.2)
      have hdq : HasDerivAt (fun _ : ℝ ↦ -p.1) 0 p.2 := hasDerivAt_const p.2 (-p.1)
      refine ⟨hdT.differentiableAt, hdq.differentiableAt, ?_⟩
      rw [hdq.deriv, hdT.deriv, Real.rpow_zero, add_zero, Real.rpow_zero]; ring
    · have hdT : HasDerivAt (fun s : ℝ ↦ p.1 ^ 2 / 2 + 2 * s) 2 p.2 := by
        simpa using ((hasDerivAt_id p.2).const_mul 2).const_add (p.1 ^ 2 / 2)
      have hdq : HasDerivAt (fun ρ : ℝ ↦ -ρ) (-1) p.1 := (hasDerivAt_id p.1).neg
      refine ⟨hp.1.ne', hdT.differentiableAt, hdq.differentiableAt, ?_⟩
      rw [hdT.deriv, hdq.deriv]; field_simp [hp.1.ne']; ring
  exact hbase.congr_of_isOpen (isOpen_Ioi.prod isOpen_Ioi)
    (fun p hp ↦ (hT_on p hp).symm) (fun p hp ↦ (hq_on p hp).symm)

/-- Exact necessary and sufficient condition on the similarity exponents `(α, β, δ)` for the
constant-coefficient hyperbolic Cattaneo system `IsHyperbolicHeatSolOn 0 0` on `(0, ∞) × (0, ∞)`
to admit a self-similar solution with a non-identically-zero flux profile `g` on `(0, ∞)`: this
occurs if and only if `(α, β, δ) = (0, 0, 0)` or `(α, β, δ) = (-1, 1 / 2, -(1 / 2))`. -/
theorem exists_nonzero_flux_selfSim_const_coeff_iff {α β δ : ℝ} :
    (∃ f g : ℝ → ℝ,
      IsHyperbolicHeatSolOn 0 0 (Set.Ioi 0 ×ˢ Set.Ioi 0)
        (selfSimTemp α β f) (selfSimFlux δ β g) ∧
      ∃ η ∈ Set.Ioi 0, g η ≠ 0) ↔
      (α, β, δ) = (0, 0, 0) ∨ (α, β, δ) = (-1, 1 / 2, -(1 / 2)) := by
  constructor
  · rintro ⟨f, g, hsol, η, hη, hg_ne⟩
    by_contra hnot
    push Not at hnot
    exact hg_ne ((selfSim_const_coeff_classification hsol hnot.1 hnot.2).1 η hη).1
  · rintro (h0 | h1)
    · rcases Prod.ext_iff.mp h0 with ⟨rfl, hβδ⟩
      rcases Prod.ext_iff.mp hβδ with ⟨rfl, rfl⟩
      exact ⟨fun η ↦ -Real.log η, fun η ↦ η⁻¹, isHyperbolicHeatSolOn_zero_stationary,
        1, one_pos, by norm_num⟩
    · rcases Prod.ext_iff.mp h1 with ⟨rfl, hβδ⟩
      rcases Prod.ext_iff.mp hβδ with ⟨rfl, rfl⟩
      exact ⟨fun η ↦ η ^ 2 / 2 + 2, fun η ↦ -η, isHyperbolicHeatSolOn_zero_exceptional,
        1, one_pos, by norm_num⟩

end Papers.arxiv_1204_4386

end

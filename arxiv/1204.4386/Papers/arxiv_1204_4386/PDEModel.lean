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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hyperbolic Fourier-Cattaneo PDE Model and Self-Similar ODE Reduction

Formalization of the radial Fourier-Cattaneo hyperbolic heat conduction system with power-law
conductivity and relaxation time, dimensionless rescaling, self-similar ansatz and exponent
uniqueness, PDE-to-ODE reduction, flux-temperature coupling, and constitutive evaluations from
`choi.tex` (lines 107-223).

## Main declarations

- **Constitutive laws**: `conductivity`, `relaxationTime`, `conductivity_pos`,
  `relaxationTime_pos`.
- **PDE systems and rescaling**: `IsDimHyperbolicHeatSolOn`, `IsFluxRelaxationSolOn`,
  `IsEnergyConservationSolOn`, `IsHyperbolicHeatSolOn`, `isHyperbolicHeatSolOn_zero`,
  `isDimHyperbolicHeatSolOn_const_zero`, `isDimHyperbolicHeatSolOn_one_iff`,
  `isDimHyperbolicHeatSolOn_iff_rescaled`.
- **Self-similar exponents and ansatz**: `simAlpha`, `simBeta`, `simDelta`, `simEps`,
  `simAlpha_eq_two_mul_simBeta`, `simAlpha_mul_simEps`, `simDelta_add_simBeta`,
  `simDelta_eq_simAlpha_mul_add_simBeta`, `two_mul_simBeta_add_one`,
  `simEps_mul_two_mul_simBeta_add_one`, `simExponents_unique_iff`, `simVar`, `selfSimTemp`,
  `selfSimFlux`, `hasDerivAt_selfSimTemp_fst`, `hasDerivAt_selfSimTemp_snd`,
  `hasDerivAt_selfSimFlux_fst`, `hasDerivAt_selfSimFlux_snd`.
- **Self-similar ODE reduction and coupling**: `IsSelfSimODESolOn`, `eqn4_deriv_iff`,
  `isHyperbolicHeatSolOn_selfSim_iff_subset`, `isHyperbolicHeatSolOn_selfSim_iff`, `coupledFlux`,
  `coupledFlux_satisfies_eqn4`, `eq_coupledFlux_of_eqn4`,
  `eq_coupledFlux_of_eqn4_tendsto_zero`.
- **Constitutive evaluations and discrepancy witnesses**: `conductivity_selfSimTemp`,
  `relaxationTime_selfSimTemp`, `inv_relaxationTime_selfSimTemp`, `selfSimFlux_ne_posExponent`,
  `erratum_line213_flux_witness`, `erratum_line218_relaxationTime_witness`.

## Source correspondence

- `choi.tex` (`lines 107-223`):
  - `\label{eqn000}`, `\label{eqn00}` (`lines 109-129`): `conductivity`, `relaxationTime`,
    `IsDimHyperbolicHeatSolOn`.
  - `\label{eqn0}`, `\label{eqn1}` (`lines 134-138`): `IsFluxRelaxationSolOn`,
    `IsEnergyConservationSolOn`, `IsHyperbolicHeatSolOn`, `isDimHyperbolicHeatSolOn_one_iff`,
    `isDimHyperbolicHeatSolOn_iff_rescaled`.
  - `\label{eqn2}` (`lines 170-189`): `simAlpha`, `simBeta`, `simDelta`, `simEps`, `simVar`,
    `selfSimTemp`, `selfSimFlux`, `simExponents_unique_iff`.
  - `\label{Eqn3}`, `\label{Eqn4}` (`lines 190-197`): `IsSelfSimODESolOn`, `eqn4_deriv_iff`,
    `isHyperbolicHeatSolOn_selfSim_iff_subset`, `isHyperbolicHeatSolOn_selfSim_iff`.
  - `\label{copl}` (`lines 199-204`): `coupledFlux`, `coupledFlux_satisfies_eqn4`,
    `eq_coupledFlux_of_eqn4`, `eq_coupledFlux_of_eqn4_tendsto_zero`.
  - Lines 209-220: `conductivity_selfSimTemp`, `relaxationTime_selfSimTemp`,
    `inv_relaxationTime_selfSimTemp`, `selfSimFlux_ne_posExponent`,
    `erratum_line213_flux_witness`, `erratum_line218_relaxationTime_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1204_4386

open Filter Set
open scoped Topology

/-! ### 1. Constitutive Laws -/

/-- Power-law thermal conductivity $\kappa(T) = \kappa_0 T^\omega$. -/
noncomputable def conductivity (κ₀ ω T : ℝ) : ℝ := κ₀ * T ^ ω

/-- Explicit functional defining formula for `Papers.arxiv_1204_4386.conductivity`. -/
theorem conductivity_def (κ₀ ω : ℝ) : conductivity κ₀ ω = fun T ↦ κ₀ * T ^ ω := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.conductivity`. -/
@[simp, grind =]
theorem conductivity_apply (κ₀ ω T : ℝ) : conductivity κ₀ ω T = κ₀ * T ^ ω := rfl

/-- Positivity of power-law conductivity for positive prefactor and temperature. -/
theorem conductivity_pos {κ₀ ω T : ℝ} (hκ : 0 < κ₀) (hT : 0 < T) :
    0 < conductivity κ₀ ω T :=
  mul_pos hκ (Real.rpow_pos_of_pos hT ω)

/-- Power-law thermal relaxation time $\tau(T) = \tau_0 T^{-\varepsilon}$. -/
noncomputable def relaxationTime (τ₀ ε T : ℝ) : ℝ := τ₀ * T ^ (-ε)

/-- Explicit functional defining formula for `Papers.arxiv_1204_4386.relaxationTime`. -/
theorem relaxationTime_def (τ₀ ε : ℝ) : relaxationTime τ₀ ε = fun T ↦ τ₀ * T ^ (-ε) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.relaxationTime`. -/
@[simp, grind =]
theorem relaxationTime_apply (τ₀ ε T : ℝ) : relaxationTime τ₀ ε T = τ₀ * T ^ (-ε) := rfl

/-- Positivity of power-law relaxation time for positive prefactor and temperature. -/
theorem relaxationTime_pos {τ₀ ε T : ℝ} (hτ : 0 < τ₀) (hT : 0 < T) :
    0 < relaxationTime τ₀ ε T :=
  mul_pos hτ (Real.rpow_pos_of_pos hT (-ε))

/-! ### 2. Dimensional and Dimensionless Radial Hyperbolic PDE Systems -/

/-- Classical solution predicate on `S : Set (ℝ × ℝ)` for the dimensional radial
Fourier-Cattaneo hyperbolic heat conduction system with power-law conductivity and relaxation
time. -/
def IsDimHyperbolicHeatSolOn (κ₀ τ₀ c₀ ω ε : ℝ) (S : Set (ℝ × ℝ))
    (T q : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, p.1 ≠ 0 ∧ 0 < T p ∧
    DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
    DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
    deriv (fun s ↦ q (p.1, s)) p.2 = -(q p / relaxationTime τ₀ ε (T p)) -
      (conductivity κ₀ ω (T p) / relaxationTime τ₀ ε (T p)) * deriv (fun ρ ↦ T (ρ, p.2)) p.1 ∧
    c₀ * deriv (fun s ↦ T (p.1, s)) p.2 = -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsDimHyperbolicHeatSolOn`. -/
theorem isDimHyperbolicHeatSolOn_def (κ₀ τ₀ c₀ ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S T q =
      (∀ p ∈ S, p.1 ≠ 0 ∧ 0 < T p ∧
        DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        deriv (fun s ↦ q (p.1, s)) p.2 = -(q p / relaxationTime τ₀ ε (T p)) -
          (conductivity κ₀ ω (T p) / relaxationTime τ₀ ε (T p)) *
            deriv (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        c₀ * deriv (fun s ↦ T (p.1, s)) p.2 = -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsDimHyperbolicHeatSolOn`. -/
@[simp, grind =]
theorem isDimHyperbolicHeatSolOn_iff (κ₀ τ₀ c₀ ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S T q ↔
      ∀ p ∈ S, p.1 ≠ 0 ∧ 0 < T p ∧
        DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        deriv (fun s ↦ q (p.1, s)) p.2 = -(q p / relaxationTime τ₀ ε (T p)) -
          (conductivity κ₀ ω (T p) / relaxationTime τ₀ ε (T p)) *
            deriv (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        c₀ * deriv (fun s ↦ T (p.1, s)) p.2 = -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1 :=
  Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsDimHyperbolicHeatSolOn`. -/
theorem IsDimHyperbolicHeatSolOn.mono {κ₀ τ₀ c₀ ω ε : ℝ} {S₁ S₂ : Set (ℝ × ℝ)}
    {T q : ℝ × ℝ → ℝ} (h : IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S₂ T q) (hS : S₁ ⊆ S₂) :
    IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S₁ T q := fun p hp ↦ h p (hS hp)

private lemma slice_fst_eventuallyEq {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {u u' : ℝ × ℝ → ℝ} (hu : ∀ p ∈ S, u p = u' p) {p : ℝ × ℝ} (hp : p ∈ S) :
    (fun ρ ↦ u (ρ, p.2)) =ᶠ[𝓝 p.1] fun ρ ↦ u' (ρ, p.2) := by
  filter_upwards [(hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with ρ hρ
  exact hu (ρ, p.2) hρ

private lemma slice_snd_eventuallyEq {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {u u' : ℝ × ℝ → ℝ} (hu : ∀ p ∈ S, u p = u' p) {p : ℝ × ℝ} (hp : p ∈ S) :
    (fun s ↦ u (p.1, s)) =ᶠ[𝓝 p.2] fun s ↦ u' (p.1, s) := by
  filter_upwards [(hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp] with s hs
  exact hu (p.1, s) hs

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsDimHyperbolicHeatSolOn`. -/
theorem IsDimHyperbolicHeatSolOn.congr_of_isOpen {κ₀ τ₀ c₀ ω ε : ℝ} {S : Set (ℝ × ℝ)}
    {T T' q q' : ℝ × ℝ → ℝ} (h : IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S T q)
    (hS : IsOpen S) (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε S T' q' := by
  intro p hp
  rcases h p hp with ⟨hr, hTpos, hTr, hTt, hqr, hqt, he1, he2⟩
  have eTr := slice_fst_eventuallyEq hS hT hp
  have eTt := slice_snd_eventuallyEq hS hT hp
  have eqr := slice_fst_eventuallyEq hS hq hp
  have eqt := slice_snd_eventuallyEq hS hq hp
  refine ⟨hr, hT p hp ▸ hTpos, eTr.differentiableAt_iff.mp hTr, eTt.differentiableAt_iff.mp hTt,
    eqr.differentiableAt_iff.mp hqr, eqt.differentiableAt_iff.mp hqt, ?_, ?_⟩
  · rw [← eqt.deriv_eq, ← eTr.deriv_eq, ← hT p hp, ← hq p hp]; exact he1
  · rw [← eTt.deriv_eq, ← eqr.deriv_eq, ← hq p hp]; exact he2

/-- Classical solution predicate on `S : Set (ℝ × ℝ)` for the dimensionless flux-relaxation PDE
$q_t = -T^\varepsilon q - T^{\varepsilon + \omega} T_r$. -/
def IsFluxRelaxationSolOn (ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
    deriv (fun s ↦ q (p.1, s)) p.2 =
      -(T p ^ ε) * q p - T p ^ (ε + ω) * deriv (fun ρ ↦ T (ρ, p.2)) p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsFluxRelaxationSolOn`. -/
theorem isFluxRelaxationSolOn_def (ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsFluxRelaxationSolOn ω ε S T q =
      (∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        deriv (fun s ↦ q (p.1, s)) p.2 =
          -(T p ^ ε) * q p - T p ^ (ε + ω) * deriv (fun ρ ↦ T (ρ, p.2)) p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsFluxRelaxationSolOn`. -/
@[simp, grind =]
theorem isFluxRelaxationSolOn_iff (ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsFluxRelaxationSolOn ω ε S T q ↔
      ∀ p ∈ S, DifferentiableAt ℝ (fun ρ ↦ T (ρ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ q (p.1, s)) p.2 ∧
        deriv (fun s ↦ q (p.1, s)) p.2 =
          -(T p ^ ε) * q p - T p ^ (ε + ω) * deriv (fun ρ ↦ T (ρ, p.2)) p.1 := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsFluxRelaxationSolOn`. -/
theorem IsFluxRelaxationSolOn.mono {ω ε : ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {T q : ℝ × ℝ → ℝ}
    (h : IsFluxRelaxationSolOn ω ε S₂ T q) (hS : S₁ ⊆ S₂) : IsFluxRelaxationSolOn ω ε S₁ T q :=
  fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsFluxRelaxationSolOn`. -/
theorem IsFluxRelaxationSolOn.congr_of_isOpen {ω ε : ℝ} {S : Set (ℝ × ℝ)}
    {T T' q q' : ℝ × ℝ → ℝ} (h : IsFluxRelaxationSolOn ω ε S T q)
    (hS : IsOpen S) (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsFluxRelaxationSolOn ω ε S T' q' := by
  intro p hp
  rcases h p hp with ⟨hTr, hqt, he⟩
  have eTr := slice_fst_eventuallyEq hS hT hp
  have eqt := slice_snd_eventuallyEq hS hq hp
  refine ⟨eTr.differentiableAt_iff.mp hTr, eqt.differentiableAt_iff.mp hqt, ?_⟩
  rw [← eqt.deriv_eq, ← eTr.deriv_eq, ← hT p hp, ← hq p hp]; exact he

/-- Classical solution predicate on `S : Set (ℝ × ℝ)` for the dimensionless radial energy
conservation PDE $T_t = -q_r - q / r$. -/
def IsEnergyConservationSolOn (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
    DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
    deriv (fun s ↦ T (p.1, s)) p.2 = -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1

/-- Defining equality for `Papers.arxiv_1204_4386.IsEnergyConservationSolOn`. -/
theorem isEnergyConservationSolOn_def (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsEnergyConservationSolOn S T q =
      (∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
        deriv (fun s ↦ T (p.1, s)) p.2 = -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsEnergyConservationSolOn`. -/
@[simp, grind =]
theorem isEnergyConservationSolOn_iff (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsEnergyConservationSolOn S T q ↔
      ∀ p ∈ S, p.1 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ T (p.1, s)) p.2 ∧
        DifferentiableAt ℝ (fun ρ ↦ q (ρ, p.2)) p.1 ∧
        deriv (fun s ↦ T (p.1, s)) p.2 = -deriv (fun ρ ↦ q (ρ, p.2)) p.1 - q p / p.1 :=
  Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsEnergyConservationSolOn`. -/
theorem IsEnergyConservationSolOn.mono {S₁ S₂ : Set (ℝ × ℝ)} {T q : ℝ × ℝ → ℝ}
    (h : IsEnergyConservationSolOn S₂ T q) (hS : S₁ ⊆ S₂) : IsEnergyConservationSolOn S₁ T q :=
  fun p hp ↦ h p (hS hp)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsEnergyConservationSolOn`. -/
theorem IsEnergyConservationSolOn.congr_of_isOpen {S : Set (ℝ × ℝ)}
    {T T' q q' : ℝ × ℝ → ℝ} (h : IsEnergyConservationSolOn S T q)
    (hS : IsOpen S) (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsEnergyConservationSolOn S T' q' := by
  intro p hp
  rcases h p hp with ⟨hr, hTt, hqr, he⟩
  have eTt := slice_snd_eventuallyEq hS hT hp
  have eqr := slice_fst_eventuallyEq hS hq hp
  refine ⟨hr, eTt.differentiableAt_iff.mp hTt, eqr.differentiableAt_iff.mp hqr, ?_⟩
  rw [← eTt.deriv_eq, ← eqr.deriv_eq, ← hq p hp]; exact he

/-- Classical solution predicate on `S : Set (ℝ × ℝ)` for the dimensionless radial hyperbolic
heat conduction system combining flux relaxation and energy conservation. -/
def IsHyperbolicHeatSolOn (ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) : Prop :=
  IsFluxRelaxationSolOn ω ε S T q ∧ IsEnergyConservationSolOn S T q

/-- Defining equality for `Papers.arxiv_1204_4386.IsHyperbolicHeatSolOn`. -/
theorem isHyperbolicHeatSolOn_def (ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsHyperbolicHeatSolOn ω ε S T q =
      (IsFluxRelaxationSolOn ω ε S T q ∧ IsEnergyConservationSolOn S T q) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsHyperbolicHeatSolOn`. -/
@[simp, grind =]
theorem isHyperbolicHeatSolOn_iff (ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsHyperbolicHeatSolOn ω ε S T q ↔
      IsFluxRelaxationSolOn ω ε S T q ∧ IsEnergyConservationSolOn S T q := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsHyperbolicHeatSolOn`. -/
theorem IsHyperbolicHeatSolOn.mono {ω ε : ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {T q : ℝ × ℝ → ℝ}
    (h : IsHyperbolicHeatSolOn ω ε S₂ T q) (hS : S₁ ⊆ S₂) :
    IsHyperbolicHeatSolOn ω ε S₁ T q :=
  ⟨h.1.mono hS, h.2.mono hS⟩

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsHyperbolicHeatSolOn`. -/
theorem IsHyperbolicHeatSolOn.congr_of_isOpen {ω ε : ℝ} {S : Set (ℝ × ℝ)}
    {T T' q q' : ℝ × ℝ → ℝ} (h : IsHyperbolicHeatSolOn ω ε S T q)
    (hS : IsOpen S) (hT : ∀ p ∈ S, T p = T' p) (hq : ∀ p ∈ S, q p = q' p) :
    IsHyperbolicHeatSolOn ω ε S T' q' :=
  ⟨h.1.congr_of_isOpen hS hT hq, h.2.congr_of_isOpen hS hT hq⟩

/-- The identically zero pair `(0, 0)` solves the dimensionless hyperbolic heat system on
`(0, ∞) × (0, ∞)` whenever `0 < ε` and `0 < ε + ω`. -/
theorem isHyperbolicHeatSolOn_zero {ω ε : ℝ} (hε : 0 < ε) (hεω : 0 < ε + ω) :
    IsHyperbolicHeatSolOn ω ε (Set.Ioi 0 ×ˢ Set.Ioi 0) 0 0 := by
  refine ⟨fun p _ ↦ ⟨differentiableAt_const 0, differentiableAt_const 0, ?_⟩,
    fun p hp ↦ ⟨hp.1.ne', differentiableAt_const 0, differentiableAt_const 0, ?_⟩⟩
  · simp [Real.zero_rpow hε.ne', Real.zero_rpow hεω.ne']
  · simp

/-- Any constant positive temperature field with zero heat flux solves the dimensional hyperbolic
heat system on `(0, ∞) × (0, ∞)`. -/
theorem isDimHyperbolicHeatSolOn_const_zero {κ₀ τ₀ c₀ ω ε T₀ : ℝ} (hT₀ : 0 < T₀) :
    IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε (Set.Ioi 0 ×ˢ Set.Ioi 0) (fun _ ↦ T₀) 0 := by
  intro p hp
  refine ⟨hp.1.ne', hT₀, differentiableAt_const T₀, differentiableAt_const T₀,
    differentiableAt_const 0, differentiableAt_const 0, ?_, ?_⟩ <;> simp

/-- When `κ₀ = 1`, `τ₀ = 1`, and `c₀ = 1`, the dimensional PDE system coincides with the
dimensionless PDE system together with positivity of `T` on `S`. -/
theorem isDimHyperbolicHeatSolOn_one_iff (ω ε : ℝ) (S : Set (ℝ × ℝ)) (T q : ℝ × ℝ → ℝ) :
    IsDimHyperbolicHeatSolOn 1 1 1 ω ε S T q ↔
      IsHyperbolicHeatSolOn ω ε S T q ∧ ∀ p ∈ S, 0 < T p := by
  constructor
  · intro h
    refine ⟨⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun p hp ↦ (h p hp).2.1⟩
    · rcases h p hp with ⟨_, hTpos, hTr, _, _, hqt, he1, _⟩
      refine ⟨hTr, hqt, ?_⟩
      rw [he1, relaxationTime_apply, conductivity_apply, one_mul, one_mul, Real.rpow_neg hTpos.le,
        div_inv_eq_mul, div_inv_eq_mul, ← Real.rpow_add hTpos, add_comm ω ε]; ring
    · rcases h p hp with ⟨hr, _, _, hTt, hqr, _, _, he2⟩
      exact ⟨hr, hTt, hqr, by simpa using he2⟩
  · rintro ⟨⟨hflux, henergy⟩, hpos⟩ p hp
    rcases hflux p hp with ⟨hTr, hqt, he1⟩
    rcases henergy p hp with ⟨hr, hTt, hqr, he2⟩
    have hTpos := hpos p hp
    refine ⟨hr, hTpos, hTr, hTt, hqr, hqt, ?_, by simpa using he2⟩
    rw [he1, relaxationTime_apply, conductivity_apply, one_mul, one_mul, Real.rpow_neg hTpos.le,
      div_inv_eq_mul, div_inv_eq_mul, ← Real.rpow_add hTpos, add_comm ω ε]; ring

private lemma rescaled_diff_fst_iff {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    DifferentiableAt ℝ (fun ρ ↦ d * u (c * ρ, y)) x ↔
      DifferentiableAt ℝ (fun ρ ↦ u (ρ, y)) (c * x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp x (differentiableAt_fun_id.const_mul c)).const_mul d⟩
  have h1 := (differentiableAt_fun_id (𝕜 := ℝ)).const_mul c⁻¹ (x := c * x)
  have h2 : DifferentiableAt ℝ (fun ρ ↦ d⁻¹ * (d * u (c * ρ, y))) (c⁻¹ * (c * x)) := by
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul d⁻¹
  simpa [Function.comp_def, ← mul_assoc, mul_inv_cancel₀ hc, inv_mul_cancel₀ hd] using
    h2.comp (c * x) h1

private lemma rescaled_diff_snd_iff {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ d * u (x, c * s)) y ↔
      DifferentiableAt ℝ (fun s ↦ u (x, s)) (c * y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp y (differentiableAt_fun_id.const_mul c)).const_mul d⟩
  have h1 := (differentiableAt_fun_id (𝕜 := ℝ)).const_mul c⁻¹ (x := c * y)
  have h2 : DifferentiableAt ℝ (fun s ↦ d⁻¹ * (d * u (x, c * s))) (c⁻¹ * (c * y)) := by
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul d⁻¹
  simpa [Function.comp_def, ← mul_assoc, mul_inv_cancel₀ hc, inv_mul_cancel₀ hd] using
    h2.comp (c * y) h1

private lemma rescaled_deriv_fst (c d : ℝ) (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    deriv (fun ρ ↦ d * u (c * ρ, y)) x = d * (c * deriv (fun ρ ↦ u (ρ, y)) (c * x)) := by
  rw [deriv_const_mul_field, deriv_comp_mul_left c (fun ρ ↦ u (ρ, y)), smul_eq_mul]

private lemma rescaled_deriv_snd (c d : ℝ) (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    deriv (fun s ↦ d * u (x, c * s)) y = d * (c * deriv (fun s ↦ u (x, s)) (c * y)) := by
  rw [deriv_const_mul_field, deriv_comp_mul_left c (fun s ↦ u (x, s)), smul_eq_mul]

private lemma isDimHyperbolicHeatSolOn_rescale {κ₀ τ₀ c₀ κ₁ τ₁ c₁ L t₀ B ω ε : ℝ}
    (hL : 0 < L) (ht₀ : 0 < t₀) (hB : 0 < B) (hc₀ : c₀ ≠ 0) (hτ₁ : τ₁ ≠ 0)
    (hκ_rel : κ₀ = B * L * κ₁) (hτ_rel : τ₀ = t₀ * τ₁) (hc_rel : c₁ * t₀ * B = c₀ * L)
    {T q : ℝ × ℝ → ℝ}
    (h : IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε (Set.Ioi 0 ×ˢ Set.Ioi 0) T q) :
    IsDimHyperbolicHeatSolOn κ₁ τ₁ c₁ ω ε (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (fun p ↦ T (L * p.1, t₀ * p.2)) (fun p ↦ B⁻¹ * q (L * p.1, t₀ * p.2)) := by
  intro p hp
  rcases h (L * p.1, t₀ * p.2) ⟨mul_pos hL hp.1, mul_pos ht₀ hp.2⟩ with
    ⟨_, hTpos, hTr, hTt, hqr, hqt, he1, he2⟩
  refine ⟨hp.1.ne', hTpos,
    (by simpa using (rescaled_diff_fst_iff hL.ne' one_ne_zero T p.1 (t₀ * p.2)).mpr hTr),
    (by simpa using (rescaled_diff_snd_iff ht₀.ne' one_ne_zero T (L * p.1) p.2).mpr hTt),
    (rescaled_diff_fst_iff hL.ne' (inv_ne_zero hB.ne') q p.1 (t₀ * p.2)).mpr hqr,
    (rescaled_diff_snd_iff ht₀.ne' (inv_ne_zero hB.ne') q (L * p.1) p.2).mpr hqt, ?_, ?_⟩
  · have hdq := rescaled_deriv_snd t₀ B⁻¹ q (L * p.1) p.2
    have hdT : deriv (fun ρ ↦ T (L * ρ, t₀ * p.2)) p.1 =
        L * deriv (fun ρ ↦ T (ρ, t₀ * p.2)) (L * p.1) := by
      simpa using rescaled_deriv_fst L 1 T p.1 (t₀ * p.2)
    dsimp only
    rw [hdq, hdT, he1, relaxationTime_apply, relaxationTime_apply, conductivity_apply,
      conductivity_apply, hκ_rel, hτ_rel]
    field_simp [hB.ne', ht₀.ne', hτ₁, (Real.rpow_pos_of_pos hTpos (-ε)).ne']
  · have hdT : deriv (fun s ↦ T (L * p.1, t₀ * s)) p.2 =
        t₀ * deriv (fun s ↦ T (L * p.1, s)) (t₀ * p.2) := by
      simpa using rescaled_deriv_snd t₀ 1 T (L * p.1) p.2
    have hdq := rescaled_deriv_fst L B⁻¹ q p.1 (t₀ * p.2)
    have hTt_eq : deriv (fun s ↦ T (L * p.1, s)) (t₀ * p.2) =
        c₀⁻¹ * (-deriv (fun ρ ↦ q (ρ, t₀ * p.2)) (L * p.1) -
          q (L * p.1, t₀ * p.2) / (L * p.1)) := by rw [← he2]; field_simp [hc₀]
    dsimp only
    rw [hdT, hdq, hTt_eq]
    have hc_div : c₁ * t₀ * c₀⁻¹ = B⁻¹ * L := by
      calc c₁ * t₀ * c₀⁻¹ = (c₁ * t₀ * B) * B⁻¹ * c₀⁻¹ := by field_simp [hB.ne']
        _ = (c₀ * L) * B⁻¹ * c₀⁻¹ := by rw [hc_rel]
        _ = B⁻¹ * L := by field_simp [hc₀]
    calc c₁ * (t₀ * (c₀⁻¹ * (-deriv (fun ρ ↦ q (ρ, t₀ * p.2)) (L * p.1) -
          q (L * p.1, t₀ * p.2) / (L * p.1))))
        = (c₁ * t₀ * c₀⁻¹) * (-deriv (fun ρ ↦ q (ρ, t₀ * p.2)) (L * p.1) -
            q (L * p.1, t₀ * p.2) / (L * p.1)) := by ring
      _ = -(B⁻¹ * (L * deriv (fun ρ ↦ q (ρ, t₀ * p.2)) (L * p.1))) -
            B⁻¹ * q (L * p.1, t₀ * p.2) / p.1 := by rw [hc_div]; field_simp [hL.ne', hp.1.ne']

/-- Exact equivalence between the dimensional hyperbolic system (`κ₀, τ₀, c₀ > 0`) and the
dimensionless hyperbolic system under the physical rescaling `L = √(κ₀ * τ₀ / c₀)`, `t₀ = τ₀`,
and `B = √(c₀ * κ₀ / τ₀)`. -/
theorem isDimHyperbolicHeatSolOn_iff_rescaled {κ₀ τ₀ c₀ ω ε : ℝ}
    (hκ : 0 < κ₀) (hτ : 0 < τ₀) (hc : 0 < c₀) (T q : ℝ × ℝ → ℝ) :
    IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω ε (Set.Ioi 0 ×ˢ Set.Ioi 0) T q ↔
      IsHyperbolicHeatSolOn ω ε (Set.Ioi 0 ×ˢ Set.Ioi 0)
        (fun p ↦ T (Real.sqrt (κ₀ * τ₀ / c₀) * p.1, τ₀ * p.2))
        (fun p ↦ (Real.sqrt (c₀ * κ₀ / τ₀))⁻¹ *
          q (Real.sqrt (κ₀ * τ₀ / c₀) * p.1, τ₀ * p.2)) ∧
      ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
        0 < T (Real.sqrt (κ₀ * τ₀ / c₀) * p.1, τ₀ * p.2) := by
  set L := Real.sqrt (κ₀ * τ₀ / c₀)
  set B := Real.sqrt (c₀ * κ₀ / τ₀)
  have hL : 0 < L := Real.sqrt_pos.mpr (div_pos (mul_pos hκ hτ) hc)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos (mul_pos hc hκ) hτ)
  have hBL : B * L = κ₀ := by
    dsimp [B, L]
    rw [← Real.sqrt_mul (div_pos (mul_pos hc hκ) hτ).le]
    have hsq : c₀ * κ₀ / τ₀ * (κ₀ * τ₀ / c₀) = κ₀ ^ 2 := by field_simp [hc.ne', hτ.ne']
    rw [hsq, Real.sqrt_sq hκ.le]
  have hBinvL : B⁻¹ * L = τ₀ / c₀ := by
    dsimp [B, L]
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (div_pos (mul_pos hc hκ) hτ).le)]
    have hsq : (c₀ * κ₀ / τ₀)⁻¹ * (κ₀ * τ₀ / c₀) = (τ₀ / c₀) ^ 2 := by
      field_simp [hκ.ne', hτ.ne', hc.ne']
    rw [hsq, Real.sqrt_sq (div_pos hτ hc).le]
  have h_cL : τ₀ * B = c₀ * L := by
    calc τ₀ * B = (τ₀ / c₀) * (c₀ * B) := by field_simp [hc.ne']
      _ = (B⁻¹ * L) * (c₀ * B) := by rw [hBinvL]
      _ = c₀ * L := by field_simp [hB.ne']
  constructor
  · intro h
    refine (isDimHyperbolicHeatSolOn_one_iff ω ε _ _ _).mp ?_
    exact isDimHyperbolicHeatSolOn_rescale hL hτ hB hc.ne' one_ne_zero
      (by rw [mul_one, hBL]) (mul_one τ₀).symm (by simpa [one_mul] using h_cL) h
  · intro h
    have h1 : IsDimHyperbolicHeatSolOn 1 1 1 ω ε (Set.Ioi 0 ×ˢ Set.Ioi 0) _ _ :=
      (isDimHyperbolicHeatSolOn_one_iff ω ε _ _ _).mpr h
    have hres := isDimHyperbolicHeatSolOn_rescale (κ₁ := κ₀) (τ₁ := τ₀) (c₁ := c₀)
      (inv_pos.mpr hL) (inv_pos.mpr hτ) (inv_pos.mpr hB) one_ne_zero hτ.ne'
      (by rw [← hBL]; field_simp [hB.ne', hL.ne']) (inv_mul_cancel₀ hτ.ne').symm
      (by
        calc c₀ * τ₀⁻¹ * B⁻¹ = (c₀ * L) * L⁻¹ * τ₀⁻¹ * B⁻¹ := by field_simp [hL.ne']
          _ = (τ₀ * B) * L⁻¹ * τ₀⁻¹ * B⁻¹ := by rw [h_cL]
          _ = 1 * L⁻¹ := by field_simp [hτ.ne', hB.ne']) h1
    refine hres.congr_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) (fun p _ ↦ ?_) (fun p _ ↦ ?_)
    · dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    · dsimp only; rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]

/-! ### 3. Self-Similar Exponents, Ansatz, and ODE Reduction -/

/-- Self-similar temperature decay exponent $\alpha(\omega) = (\omega + 1)^{-1}$. -/
noncomputable def simAlpha (ω : ℝ) : ℝ := (ω + 1)⁻¹

/-- Explicit defining formula for `Papers.arxiv_1204_4386.simAlpha`. -/
theorem simAlpha_def : simAlpha = fun ω ↦ (ω + 1)⁻¹ := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.simAlpha`. -/
@[simp, grind =]
theorem simAlpha_apply (ω : ℝ) : simAlpha ω = (ω + 1)⁻¹ := rfl

/-- Self-similar spread exponent $\beta(\omega) = (2(\omega + 1))^{-1}$. -/
noncomputable def simBeta (ω : ℝ) : ℝ := (2 * (ω + 1))⁻¹

/-- Explicit defining formula for `Papers.arxiv_1204_4386.simBeta`. -/
theorem simBeta_def : simBeta = fun ω ↦ (2 * (ω + 1))⁻¹ := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.simBeta`. -/
@[simp, grind =]
theorem simBeta_apply (ω : ℝ) : simBeta ω = (2 * (ω + 1))⁻¹ := rfl

/-- Self-similar heat-flux decay exponent $\delta(\omega) = (2\omega + 3) / (2(\omega + 1))$. -/
noncomputable def simDelta (ω : ℝ) : ℝ := (2 * ω + 3) / (2 * (ω + 1))

/-- Explicit defining formula for `Papers.arxiv_1204_4386.simDelta`. -/
theorem simDelta_def : simDelta = fun ω ↦ (2 * ω + 3) / (2 * (ω + 1)) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.simDelta`. -/
@[simp, grind =]
theorem simDelta_apply (ω : ℝ) : simDelta ω = (2 * ω + 3) / (2 * (ω + 1)) := rfl

/-- Self-similar relaxation exponent $\varepsilon(\omega) = \omega + 1$. -/
def simEps (ω : ℝ) : ℝ := ω + 1

/-- Explicit defining formula for `Papers.arxiv_1204_4386.simEps`. -/
theorem simEps_def : simEps = fun ω ↦ ω + 1 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.simEps`. -/
@[simp, grind =]
theorem simEps_apply (ω : ℝ) : simEps ω = ω + 1 := rfl

/-- Universality relation $\alpha = 2\beta$ for the self-similar exponents. -/
theorem simAlpha_eq_two_mul_simBeta (ω : ℝ) : simAlpha ω = 2 * simBeta ω := by
  rw [simAlpha_apply, simBeta_apply, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

/-- Scaling product $\alpha \varepsilon = 1$ for $\omega \neq -1$. -/
theorem simAlpha_mul_simEps {ω : ℝ} (hω : ω ≠ -1) : simAlpha ω * simEps ω = 1 := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  rw [simAlpha_apply, simEps_apply, inv_mul_cancel₀ h1]

/-- Energy-balance exponent identity $\delta + \beta = \alpha + 1$ for $\omega \neq -1$. -/
theorem simDelta_add_simBeta {ω : ℝ} (hω : ω ≠ -1) : simDelta ω + simBeta ω = simAlpha ω + 1 := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  rw [simDelta_apply, simBeta_apply, simAlpha_apply]; field_simp [h1]; ring

/-- Flux-balance exponent identity $\delta = \alpha(\omega + 1) + \beta$. -/
theorem simDelta_eq_simAlpha_mul_add_simBeta (ω : ℝ) :
    simDelta ω = simAlpha ω * (ω + 1) + simBeta ω := by
  by_cases h1 : ω + 1 = 0
  · simp [simDelta_apply, simAlpha_apply, simBeta_apply, h1]
  · rw [simDelta_apply, simAlpha_apply, simBeta_apply]; field_simp [h1]; ring

/-- Identity $2\beta + 1 = (\omega + 2) / (\omega + 1)$ for $\omega \neq -1$. -/
theorem two_mul_simBeta_add_one {ω : ℝ} (hω : ω ≠ -1) :
    2 * simBeta ω + 1 = (ω + 2) / (ω + 1) := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  rw [simBeta_apply]; field_simp [h1]; ring

/-- Cleared-denominator identity $(\omega + 1)(2\beta + 1) = \omega + 2$ for $\omega \neq -1$. -/
theorem simEps_mul_two_mul_simBeta_add_one {ω : ℝ} (hω : ω ≠ -1) :
    simEps ω * (2 * simBeta ω + 1) = ω + 2 := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  rw [simEps_apply, two_mul_simBeta_add_one hω]; field_simp [h1]

/-- Uniqueness of the self-similar scaling exponents $(\alpha, \beta, \delta, \varepsilon)$
satisfying $\alpha\varepsilon = 1$, $\delta + \beta = \alpha + 1$,
$\delta = \alpha(\omega + 1) + \beta$, and $\alpha = 2\beta$ when $\omega \neq -1$. -/
theorem simExponents_unique_iff {ω α β δ ε : ℝ} (hω : ω ≠ -1) :
    (α * ε = 1 ∧ δ + β = α + 1 ∧ δ = α * (ω + 1) + β ∧ α = 2 * β) ↔
      (α = simAlpha ω ∧ β = simBeta ω ∧ δ = simDelta ω ∧ ε = simEps ω) := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  constructor
  · rintro ⟨hαε, hδβ, hδ, hαβ⟩
    have hα_mul : α * (ω + 1) = 1 := by linarith
    have hα : α = simAlpha ω := by rw [simAlpha_apply]; exact eq_inv_of_mul_eq_one_left hα_mul
    have hβ : β = simBeta ω := by
      rw [simBeta_apply, mul_inv]; linarith [hα.symm ▸ simAlpha_apply ω]
    have hδ_eq : δ = simDelta ω := by rw [hδ, hα, hβ, ← simDelta_eq_simAlpha_mul_add_simBeta ω]
    have hε : ε = simEps ω := by
      rw [hα, simAlpha_apply] at hαε
      have hε_eq : ε = ω + 1 := by
        calc ε = ((ω + 1) * (ω + 1)⁻¹) * ε := by rw [mul_inv_cancel₀ h1, one_mul]
          _ = (ω + 1) * ((ω + 1)⁻¹ * ε) := by ring
          _ = ω + 1 := by rw [hαε, mul_one]
      simpa [simEps_apply] using hε_eq
    exact ⟨hα, hβ, hδ_eq, hε⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨simAlpha_mul_simEps hω, simDelta_add_simBeta hω,
      simDelta_eq_simAlpha_mul_add_simBeta ω, simAlpha_eq_two_mul_simBeta ω⟩

/-- Similarity variable $\eta = r / t^\beta$. -/
noncomputable def simVar (β : ℝ) (p : ℝ × ℝ) : ℝ := p.1 / p.2 ^ β

/-- Explicit defining formula for `Papers.arxiv_1204_4386.simVar`. -/
theorem simVar_def (β : ℝ) : simVar β = fun p ↦ p.1 / p.2 ^ β := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.simVar`. -/
@[simp, grind =] theorem simVar_apply (β : ℝ) (p : ℝ × ℝ) : simVar β p = p.1 / p.2 ^ β := rfl

/-- Self-similar temperature ansatz $T(r, t) = t^{-\alpha} f(r / t^\beta)$. -/
noncomputable def selfSimTemp (α β : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ (-α) * f (simVar β p)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.selfSimTemp`. -/
theorem selfSimTemp_def (α β : ℝ) (f : ℝ → ℝ) :
    selfSimTemp α β f = fun p ↦ p.2 ^ (-α) * f (simVar β p) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.selfSimTemp`. -/
@[simp, grind =] theorem selfSimTemp_apply (α β : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    selfSimTemp α β f p = p.2 ^ (-α) * f (simVar β p) := rfl

/-- Self-similar heat-flux ansatz $q(r, t) = t^{-\delta} g(r / t^\beta)$. -/
noncomputable def selfSimFlux (δ β : ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ (-δ) * g (simVar β p)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.selfSimFlux`. -/
theorem selfSimFlux_def (δ β : ℝ) (g : ℝ → ℝ) :
    selfSimFlux δ β g = fun p ↦ p.2 ^ (-δ) * g (simVar β p) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.selfSimFlux`. -/
@[simp, grind =] theorem selfSimFlux_apply (δ β : ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) :
    selfSimFlux δ β g p = p.2 ^ (-δ) * g (simVar β p) := rfl

private lemma hasDerivAt_simProfile_fst {c β r t : ℝ} {h : ℝ → ℝ}
    (ht : 0 < t) (hh : DifferentiableAt ℝ h (simVar β (r, t))) :
    HasDerivAt (fun ρ ↦ t ^ (-c) * h (simVar β (ρ, t)))
      (t ^ (-c - β) * deriv h (simVar β (r, t))) r := by
  have hvar : HasDerivAt (fun ρ : ℝ ↦ simVar β (ρ, t)) ((t ^ β)⁻¹) r := by
    simpa [simVar_apply, div_eq_mul_inv] using (hasDerivAt_id r).mul_const (t ^ β)⁻¹
  refine ((hh.hasDerivAt.comp r hvar).const_mul (t ^ (-c))).congr_deriv ?_
  rw [Real.rpow_sub ht, Real.rpow_neg ht.le, div_eq_mul_inv]; ring

private lemma hasDerivAt_simProfile_snd {c β r t : ℝ} {h : ℝ → ℝ}
    (ht : 0 < t) (hh : DifferentiableAt ℝ h (simVar β (r, t))) :
    HasDerivAt (fun s ↦ s ^ (-c) * h (simVar β (r, s)))
      (-t ^ (-c - 1) * (c * h (simVar β (r, t)) +
        β * simVar β (r, t) * deriv h (simVar β (r, t)))) t := by
  have hs_pow : HasDerivAt (fun s : ℝ ↦ s ^ (-c)) ((-c) * t ^ (-c - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hs_var_aux : HasDerivAt (fun s : ℝ ↦ r * s ^ (-β)) (r * ((-β) * t ^ (-β - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul r
  have hev : (fun s : ℝ ↦ simVar β (r, s)) =ᶠ[𝓝 t] fun s : ℝ ↦ r * s ^ (-β) := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    rw [simVar_apply, div_eq_mul_inv, Real.rpow_neg hs.le]
  have hs_var : HasDerivAt (fun s : ℝ ↦ simVar β (r, s)) (-β * simVar β (r, t) * t⁻¹) t := by
    refine (hs_var_aux.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [simVar_apply, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, Real.rpow_neg ht.le,
      div_eq_mul_inv]; ring
  refine (hs_pow.mul (hh.hasDerivAt.comp t hs_var)).congr_deriv ?_
  have htc : t ^ (-c) * t⁻¹ = t ^ (-c - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht, sub_eq_add_neg]
  calc (-c) * t ^ (-c - 1) * h (simVar β (r, t)) +
        t ^ (-c) * (deriv h (simVar β (r, t)) * (-β * simVar β (r, t) * t⁻¹))
      = (-c) * t ^ (-c - 1) * h (simVar β (r, t)) -
          (t ^ (-c) * t⁻¹) * (β * simVar β (r, t) * deriv h (simVar β (r, t))) := by ring
    _ = -t ^ (-c - 1) * (c * h (simVar β (r, t)) +
          β * simVar β (r, t) * deriv h (simVar β (r, t))) := by rw [htc]; ring

/-- Radial partial derivative of the self-similar temperature ansatz for `0 < t`. -/
theorem hasDerivAt_selfSimTemp_fst {α β r t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hf : DifferentiableAt ℝ f (simVar β (r, t))) :
    HasDerivAt (fun ρ ↦ selfSimTemp α β f (ρ, t)) (t ^ (-α - β) * deriv f (simVar β (r, t))) r :=
  hasDerivAt_simProfile_fst ht hf

/-- Time partial derivative of the self-similar temperature ansatz for `0 < t`. -/
theorem hasDerivAt_selfSimTemp_snd {α β r t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hf : DifferentiableAt ℝ f (simVar β (r, t))) :
    HasDerivAt (fun s ↦ selfSimTemp α β f (r, s))
      (-t ^ (-α - 1) * (α * f (simVar β (r, t)) +
        β * simVar β (r, t) * deriv f (simVar β (r, t)))) t :=
  hasDerivAt_simProfile_snd ht hf

/-- Radial partial derivative of the self-similar heat-flux ansatz for `0 < t`. -/
theorem hasDerivAt_selfSimFlux_fst {δ β r t : ℝ} {g : ℝ → ℝ}
    (ht : 0 < t) (hg : DifferentiableAt ℝ g (simVar β (r, t))) :
    HasDerivAt (fun ρ ↦ selfSimFlux δ β g (ρ, t)) (t ^ (-δ - β) * deriv g (simVar β (r, t))) r :=
  hasDerivAt_simProfile_fst ht hg

/-- Time partial derivative of the self-similar heat-flux ansatz for `0 < t`. -/
theorem hasDerivAt_selfSimFlux_snd {δ β r t : ℝ} {g : ℝ → ℝ}
    (ht : 0 < t) (hg : DifferentiableAt ℝ g (simVar β (r, t))) :
    HasDerivAt (fun s ↦ selfSimFlux δ β g (r, s))
      (-t ^ (-δ - 1) * (δ * g (simVar β (r, t)) +
        β * simVar β (r, t) * deriv g (simVar β (r, t)))) t :=
  hasDerivAt_simProfile_snd ht hg

/-- Classical solution predicate on `I : Set ℝ` for the reduced self-similar ODE system
$\delta g + \beta \eta g' = g f^{\omega + 1} + f^{2\omega + 1} f'$ and
$(\eta g)' = \beta (\eta^2 f)'$. -/
def IsSelfSimODESolOn (ω : ℝ) (I : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ η ∈ I, DifferentiableAt ℝ f η ∧ DifferentiableAt ℝ g η ∧
    simDelta ω * g η + simBeta ω * η * deriv g η =
      g η * f η ^ (ω + 1) + f η ^ (2 * ω + 1) * deriv f η ∧
    deriv (fun s ↦ s * g s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η

/-- Defining equality for `Papers.arxiv_1204_4386.IsSelfSimODESolOn`. -/
theorem isSelfSimODESolOn_def (ω : ℝ) (I : Set ℝ) (f g : ℝ → ℝ) :
    IsSelfSimODESolOn ω I f g =
      (∀ η ∈ I, DifferentiableAt ℝ f η ∧ DifferentiableAt ℝ g η ∧
        simDelta ω * g η + simBeta ω * η * deriv g η =
          g η * f η ^ (ω + 1) + f η ^ (2 * ω + 1) * deriv f η ∧
        deriv (fun s ↦ s * g s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsSelfSimODESolOn`. -/
@[simp, grind =]
theorem isSelfSimODESolOn_iff (ω : ℝ) (I : Set ℝ) (f g : ℝ → ℝ) :
    IsSelfSimODESolOn ω I f g ↔
      ∀ η ∈ I, DifferentiableAt ℝ f η ∧ DifferentiableAt ℝ g η ∧
        simDelta ω * g η + simBeta ω * η * deriv g η =
          g η * f η ^ (ω + 1) + f η ^ (2 * ω + 1) * deriv f η ∧
        deriv (fun s ↦ s * g s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsSelfSimODESolOn`. -/
theorem IsSelfSimODESolOn.mono {ω : ℝ} {I₁ I₂ : Set ℝ} {f g : ℝ → ℝ}
    (h : IsSelfSimODESolOn ω I₂ f g) (hI : I₁ ⊆ I₂) : IsSelfSimODESolOn ω I₁ f g :=
  fun η hη ↦ h η (hI hη)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsSelfSimODESolOn`. -/
theorem IsSelfSimODESolOn.congr_of_isOpen {ω : ℝ} {I : Set ℝ} {f f' g g' : ℝ → ℝ}
    (h : IsSelfSimODESolOn ω I f g) (hI : IsOpen I)
    (hf : ∀ η ∈ I, f η = f' η) (hg : ∀ η ∈ I, g η = g' η) : IsSelfSimODESolOn ω I f' g' := by
  intro η hη
  rcases h η hη with ⟨hfd, hgd, he3, he4⟩
  have ef : f =ᶠ[𝓝 η] f' := by filter_upwards [hI.mem_nhds hη] with s hs; exact hf s hs
  have eg : g =ᶠ[𝓝 η] g' := by filter_upwards [hI.mem_nhds hη] with s hs; exact hg s hs
  have esg : (fun s ↦ s * g s) =ᶠ[𝓝 η] fun s ↦ s * g' s := by
    filter_upwards [eg] with s hs; simp [hs]
  have es2f : (fun s ↦ s ^ 2 * f s) =ᶠ[𝓝 η] fun s ↦ s ^ 2 * f' s := by
    filter_upwards [ef] with s hs; simp [hs]
  refine ⟨ef.differentiableAt_iff.mp hfd, eg.differentiableAt_iff.mp hgd, ?_, ?_⟩
  · rw [← ef.deriv_eq, ← eg.deriv_eq, ← hf η hη, ← hg η hη]; exact he3
  · rw [← esg.deriv_eq, ← es2f.deriv_eq]; exact he4

/-- Product-rule expansion of the radial conservation ODE `(\eta g)' = \beta (\eta^2 f)'`
at points where `f` and `g` are differentiable. -/
theorem eqn4_deriv_iff {ω η : ℝ} {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f η) (hg : DifferentiableAt ℝ g η) :
    deriv (fun s ↦ s * g s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η ↔
      g η + η * deriv g η = simBeta ω * (2 * η * f η + η ^ 2 * deriv f η) := by
  have hd1 : HasDerivAt (fun s ↦ s * g s) (g η + η * deriv g η) η := by
    simpa using (hasDerivAt_id η).fun_mul hg.hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ s ^ 2 * f s) (2 * η * f η + η ^ 2 * deriv f η) η := by
    simpa [pow_one, mul_assoc] using (hasDerivAt_pow 2 η).fun_mul hf.hasDerivAt
  rw [hd1.deriv, hd2.deriv]

private lemma pos_mul_rpow {a : ℝ} (ha : 0 < a) (b z : ℝ) : (a * b) ^ z = a ^ z * b ^ z := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg ha hb), Real.rpow_def_of_pos ha,
      Real.rpow_def_of_neg hb, Real.log_mul ha.ne' hb.ne, add_mul, Real.exp_add, mul_assoc]
  · rw [mul_zero]; by_cases hz : z = 0 <;> simp [hz]
  · exact Real.mul_rpow ha.le hb.le

/-- Exact equivalence between the dimensionless hyperbolic PDE system on the similarity domain
`{p ∈ (0, ∞) × (0, ∞) | simVar (simBeta ω) p ∈ I}` and the reduced self-similar ODE system on
any subset `I ⊆ (0, ∞)` when `ω ≠ -1`. -/
theorem isHyperbolicHeatSolOn_selfSim_iff_subset {ω : ℝ} (hω : ω ≠ -1)
    {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) (f g : ℝ → ℝ) :
    IsHyperbolicHeatSolOn ω (simEps ω)
        {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | simVar (simBeta ω) p ∈ I}
        (selfSimTemp (simAlpha ω) (simBeta ω) f)
        (selfSimFlux (simDelta ω) (simBeta ω) g) ↔
      IsSelfSimODESolOn ω I f g := by
  set α := simAlpha ω
  set β := simBeta ω
  set δ := simDelta ω
  set T := selfSimTemp α β f
  set q := selfSimFlux δ β g
  have hε1 : simEps ω = ω + 1 := simEps_apply ω
  have hε2 : simEps ω + ω = 2 * ω + 1 := by rw [hε1]; ring
  constructor
  · rintro ⟨hflux, henergy⟩ η hη
    have hη_pos : 0 < η := hI hη
    have hp_mem : (η, (1 : ℝ)) ∈ {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | simVar β p ∈ I} :=
      ⟨⟨hη_pos, one_pos⟩, by simpa [simVar_apply] using hη⟩
    rcases hflux (η, 1) hp_mem with ⟨hTr, _, he1⟩
    rcases henergy (η, 1) hp_mem with ⟨_, _, hqr, he2⟩
    have hf : DifferentiableAt ℝ f η := by
      rwa [← show (fun ρ ↦ T (ρ, (1 : ℝ))) = f from by ext ρ; simp [T, selfSimTemp_apply]]
    have hg : DifferentiableAt ℝ g η := by
      rwa [← show (fun ρ ↦ q (ρ, (1 : ℝ))) = g from by ext ρ; simp [q, selfSimFlux_apply]]
    have hTt_d := (hasDerivAt_selfSimTemp_snd (α := α) (β := β) one_pos
      (by simpa [simVar_apply] using hf)).deriv
    have hqt_d := (hasDerivAt_selfSimFlux_snd (δ := δ) (β := β) one_pos
      (by simpa [simVar_apply] using hg)).deriv
    have hTr_d := (hasDerivAt_selfSimTemp_fst (α := α) (β := β) one_pos
      (by simpa [simVar_apply] using hf)).deriv
    have hqr_d := (hasDerivAt_selfSimFlux_fst (δ := δ) (β := β) one_pos
      (by simpa [simVar_apply] using hg)).deriv
    simp only [Real.one_rpow, neg_mul, one_mul, simVar_apply, div_one]
      at hTt_d hqt_d hTr_d hqr_d
    have hT1 : T (η, 1) = f η := by simp [T, selfSimTemp_apply, simVar_apply]
    have hq1 : q (η, 1) = g η := by simp [q, selfSimFlux_apply, simVar_apply]
    rw [hqt_d, hTr_d, hT1, hq1, hε2, hε1] at he1
    have heqn3 : δ * g η + β * η * deriv g η =
        g η * f η ^ (ω + 1) + f η ^ (2 * ω + 1) * deriv f η := by linarith
    rw [hTt_d, hqr_d, hq1] at he2
    have hαβ : α = 2 * β := simAlpha_eq_two_mul_simBeta ω
    have heqn4_raw : g η + η * deriv g η = β * (2 * η * f η + η ^ 2 * deriv f η) := by
      have hm := congr_arg (fun z ↦ η * z) he2
      dsimp only at hm; rw [hαβ] at hm; field_simp [hη_pos.ne'] at hm; linarith
    exact ⟨hf, hg, heqn3, (eqn4_deriv_iff hf hg).mpr heqn4_raw⟩
  · intro hode
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rcases hp with ⟨⟨hr, ht⟩, hη⟩
      set η := simVar β p
      rcases hode η hη with ⟨hf, hg, he3, _⟩
      have hTr_hd := hasDerivAt_selfSimTemp_fst (α := α) (β := β) ht hf
      have hqt_hd := hasDerivAt_selfSimFlux_snd (δ := δ) (β := β) ht hg
      refine ⟨hTr_hd.differentiableAt, hqt_hd.differentiableAt, ?_⟩
      rw [hqt_hd.deriv, hTr_hd.deriv, show simVar β (p.1, p.2) = η from rfl]
      have hTp : T p = p.2 ^ (-α) * f η := rfl
      have hqp : q p = p.2 ^ (-δ) * g η := rfl
      have hTε : T p ^ simEps ω = p.2 ^ (-1 : ℝ) * f η ^ (ω + 1) := by
        rw [hTp, pos_mul_rpow (Real.rpow_pos_of_pos ht (-α)), ← Real.rpow_mul ht.le,
          neg_mul, simAlpha_mul_simEps hω, hε1]
      have hTεω : T p ^ (simEps ω + ω) =
          p.2 ^ (-α * (simEps ω + ω)) * f η ^ (2 * ω + 1) := by
        rw [hTp, pos_mul_rpow (Real.rpow_pos_of_pos ht (-α)), ← Real.rpow_mul ht.le, hε2]
      have hpow1 : p.2 ^ (-1 : ℝ) * p.2 ^ (-δ) = p.2 ^ (-δ - 1) := by
        rw [← Real.rpow_add ht]; ring_nf
      have hpow2 : p.2 ^ (-α * (simEps ω + ω)) * p.2 ^ (-α - β) = p.2 ^ (-δ - 1) := by
        rw [← Real.rpow_add ht]; congr 1
        linarith [simAlpha_mul_simEps hω, simDelta_eq_simAlpha_mul_add_simBeta ω, hε1]
      rw [hTε, hTεω, hqp]
      calc -p.2 ^ (-δ - 1) * (δ * g η + β * η * deriv g η)
          = -p.2 ^ (-δ - 1) * (g η * f η ^ (ω + 1) + f η ^ (2 * ω + 1) * deriv f η) := by
              rw [he3]
        _ = -(p.2 ^ (-1 : ℝ) * p.2 ^ (-δ)) * (g η * f η ^ (ω + 1)) -
              (p.2 ^ (-α * (simEps ω + ω)) * p.2 ^ (-α - β)) *
                (f η ^ (2 * ω + 1) * deriv f η) := by rw [hpow1, hpow2]; ring
        _ = -(p.2 ^ (-1 : ℝ) * f η ^ (ω + 1)) * (p.2 ^ (-δ) * g η) -
              p.2 ^ (-α * (simEps ω + ω)) * f η ^ (2 * ω + 1) *
                (p.2 ^ (-α - β) * deriv f η) := by ring
    · rcases hp with ⟨⟨hr, ht⟩, hη⟩
      set η := simVar β p
      have hη_pos : 0 < η := hI hη
      rcases hode η hη with ⟨hf, hg, _, he4⟩
      have hTt_hd := hasDerivAt_selfSimTemp_snd (α := α) (β := β) ht hf
      have hqr_hd := hasDerivAt_selfSimFlux_fst (δ := δ) (β := β) ht hg
      refine ⟨hr.ne', hTt_hd.differentiableAt, hqr_hd.differentiableAt, ?_⟩
      rw [hTt_hd.deriv, hqr_hd.deriv, show simVar β (p.1, p.2) = η from rfl]
      have he4' := (eqn4_deriv_iff hf hg).mp he4
      have hqp : q p = p.2 ^ (-δ) * g η := rfl
      have hr_eq : p.1 = η * p.2 ^ β := (div_mul_cancel₀ p.1 (Real.rpow_pos_of_pos ht β).ne').symm
      have hdiv_q : q p / p.1 = p.2 ^ (-δ - β) * (g η / η) := by
        rw [hqp, hr_eq, Real.rpow_sub ht, Real.rpow_neg ht.le]
        field_simp [(Real.rpow_pos_of_pos ht β).ne', hη_pos.ne']
      have hexp : -δ - β = -α - 1 := by linarith [simDelta_add_simBeta hω]
      have hαβ : α = 2 * β := simAlpha_eq_two_mul_simBeta ω
      have hcoeff : α * f η + β * η * deriv f η = deriv g η + g η / η := by
        rw [hαβ]; field_simp [hη_pos.ne']; linarith
      rw [hdiv_q, hexp, hcoeff]; ring

/-- Equivalence between the dimensionless hyperbolic PDE system on `(0, ∞) × (0, ∞)` and the
self-similar ODE system on `(0, ∞)` when `ω ≠ -1`. -/
theorem isHyperbolicHeatSolOn_selfSim_iff {ω : ℝ} (hω : ω ≠ -1) (f g : ℝ → ℝ) :
    IsHyperbolicHeatSolOn ω (simEps ω) (Set.Ioi 0 ×ˢ Set.Ioi 0)
        (selfSimTemp (simAlpha ω) (simBeta ω) f) (selfSimFlux (simDelta ω) (simBeta ω) g) ↔
      IsSelfSimODESolOn ω (Set.Ioi 0) f g := by
  have hset : {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | simVar (simBeta ω) p ∈ Set.Ioi 0} =
      Set.Ioi 0 ×ˢ Set.Ioi 0 := by
    ext p; exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, div_pos hp.1 (Real.rpow_pos_of_pos hp.2 _)⟩⟩
  rw [← hset]; exact isHyperbolicHeatSolOn_selfSim_iff_subset hω Subset.rfl f g

/-! ### 4. Flux-Temperature Coupling and Constitutive Evaluations -/

/-- Coupled self-similar heat-flux profile $g(\eta) = \beta(\omega)\eta f(\eta)$. -/
noncomputable def coupledFlux (ω : ℝ) (f : ℝ → ℝ) (η : ℝ) : ℝ := simBeta ω * η * f η

/-- Explicit defining formula for `Papers.arxiv_1204_4386.coupledFlux`. -/
theorem coupledFlux_def (ω : ℝ) (f : ℝ → ℝ) : coupledFlux ω f = fun η ↦ simBeta ω * η * f η := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.coupledFlux`. -/
@[simp, grind =] theorem coupledFlux_apply (ω : ℝ) (f : ℝ → ℝ) (η : ℝ) :
    coupledFlux ω f η = simBeta ω * η * f η := rfl

/-- The coupled heat-flux profile `coupledFlux ω f` satisfies `(\eta g)' = \beta (\eta^2 f)'` at
every point where `f` is differentiable. -/
theorem coupledFlux_satisfies_eqn4 {ω η : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f η) :
    deriv (fun s ↦ s * coupledFlux ω f s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η := by
  have hg : DifferentiableAt ℝ (coupledFlux ω f) η :=
    (differentiableAt_fun_id.const_mul (simBeta ω)).fun_mul hf
  rw [eqn4_deriv_iff hf hg]
  have hd : HasDerivAt (coupledFlux ω f) (simBeta ω * f η + simBeta ω * η * deriv f η) η := by
    have h1 : HasDerivAt (fun s : ℝ ↦ simBeta ω * s) (simBeta ω) η := by
      simpa using (hasDerivAt_id η).const_mul (simBeta ω)
    rw [coupledFlux_def]; convert h1.fun_mul hf.hasDerivAt using 1
  rw [hd.deriv]; simp only [coupledFlux_apply]; ring

private lemma eq_const_sub_of_eqn4 {ω : ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    (heqn4 : ∀ η ∈ I, deriv (fun s ↦ s * g s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η) :
    ∃ C : ℝ, ∀ η ∈ I, η * g η - simBeta ω * η ^ 2 * f η = C := by
  let H : ℝ → ℝ := fun s ↦ s * g s - simBeta ω * (s ^ 2 * f s)
  have hH_diff : DifferentiableOn ℝ H I := fun η hη ↦ by
    have hf_at := (hf η hη).differentiableAt (hI_open.mem_nhds hη)
    have hg_at := (hg η hη).differentiableAt (hI_open.mem_nhds hη)
    exact ((differentiableAt_fun_id.fun_mul hg_at).fun_sub
      (((hasDerivAt_pow 2 η).differentiableAt.fun_mul hf_at).const_mul
        (simBeta ω))).differentiableWithinAt
  have hH_deriv : I.EqOn (deriv H) 0 := by
    intro η hη
    have h1 : DifferentiableAt ℝ (fun s ↦ s * g s) η :=
      differentiableAt_fun_id.fun_mul ((hg η hη).differentiableAt (hI_open.mem_nhds hη))
    have h2 : DifferentiableAt ℝ (fun s ↦ s ^ 2 * f s) η :=
      (hasDerivAt_pow 2 η).differentiableAt.fun_mul
        ((hf η hη).differentiableAt (hI_open.mem_nhds hη))
    rw [deriv_fun_sub h1 (h2.const_mul (simBeta ω)), deriv_const_mul (simBeta ω) h2,
      heqn4 η hη, sub_self, Pi.zero_apply]
  simpa [H, mul_assoc] using hI_open.exists_is_const_of_deriv_eq_zero hI_conn hH_diff hH_deriv

/-- If `(f, g)` satisfies `(\eta g)' = \beta (\eta^2 f)'` on an open connected subset
`I ⊆ (0, ∞)` and agrees with `coupledFlux ω f` at one point `η₀ ∈ I`, then
`g = coupledFlux ω f` everywhere on `I`. -/
theorem eq_coupledFlux_of_eqn4 {ω : ℝ} {I : Set ℝ} (hI_sub : I ⊆ Set.Ioi 0)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    (heqn4 : ∀ η ∈ I, deriv (fun s ↦ s * g s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η)
    (hη₀ : ∃ η₀ ∈ I, g η₀ = coupledFlux ω f η₀) : ∀ η ∈ I, g η = coupledFlux ω f η := by
  rcases eq_const_sub_of_eqn4 hI_open hI_conn hf hg heqn4 with ⟨C, hC⟩
  rcases hη₀ with ⟨η₀, hη₀, h0⟩
  have hC0 : C = 0 := by have hval := hC η₀ hη₀; rw [h0, coupledFlux_apply] at hval; linarith
  intro η hη
  have hval := hC η hη; rw [hC0] at hval; rw [coupledFlux_apply]
  exact mul_left_cancel₀ (hI_sub hη).ne' (by linarith)

/-- If `(f, g)` satisfies `(\eta g)' = \beta (\eta^2 f)'` on `(0, ∞)` and the first-integral
constant `η * g η - simBeta ω * η ^ 2 * f η` vanishes as `η → 0⁺`, then `g = coupledFlux ω f`
everywhere on `(0, ∞)`. -/
theorem eq_coupledFlux_of_eqn4_tendsto_zero {ω : ℝ} {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hg : DifferentiableOn ℝ g (Set.Ioi 0))
    (heqn4 : ∀ η ∈ Set.Ioi 0,
      deriv (fun s ↦ s * g s) η = simBeta ω * deriv (fun s ↦ s ^ 2 * f s) η)
    (htend : Tendsto (fun η ↦ η * g η - simBeta ω * η ^ 2 * f η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ η ∈ Set.Ioi 0, g η = coupledFlux ω f η := by
  rcases eq_const_sub_of_eqn4 isOpen_Ioi isPreconnected_Ioi hf hg heqn4 with ⟨C, hC⟩
  have htendC : Tendsto (fun η ↦ η * g η - simBeta ω * η ^ 2 * f η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη; exact (hC η hη).symm
  have hC0 : C = 0 := tendsto_nhds_unique htendC htend
  intro η hη
  have hval := hC η hη; rw [hC0] at hval; rw [coupledFlux_apply]
  exact mul_left_cancel₀ (Set.mem_Ioi.mp hη).ne' (by linarith)

/-- Exact evaluation of power-law thermal conductivity on the self-similar temperature ansatz
for `0 < p.2`. -/
theorem conductivity_selfSimTemp {κ₀ ω : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ} (ht : 0 < p.2) :
    conductivity κ₀ ω (selfSimTemp (simAlpha ω) (simBeta ω) f p) =
      κ₀ * p.2 ^ (-ω / (ω + 1)) * f (simVar (simBeta ω) p) ^ ω := by
  rw [conductivity_apply, selfSimTemp_apply, pos_mul_rpow (Real.rpow_pos_of_pos ht _),
    ← Real.rpow_mul ht.le, simAlpha_apply]; ring_nf

/-- Exact evaluation of power-law thermal relaxation time on the self-similar temperature ansatz
for `ω ≠ -1` and `0 < p.2`. -/
theorem relaxationTime_selfSimTemp {τ₀ ω : ℝ} (hω : ω ≠ -1) {f : ℝ → ℝ} {p : ℝ × ℝ}
    (ht : 0 < p.2) :
    relaxationTime τ₀ (simEps ω) (selfSimTemp (simAlpha ω) (simBeta ω) f p) =
      τ₀ * p.2 * f (simVar (simBeta ω) p) ^ (-(ω + 1)) := by
  rw [relaxationTime_apply, selfSimTemp_apply, pos_mul_rpow (Real.rpow_pos_of_pos ht _),
    ← Real.rpow_mul ht.le]
  have hexp : (-simAlpha ω) * (-simEps ω) = 1 := by rw [neg_mul_neg, simAlpha_mul_simEps hω]
  rw [hexp, Real.rpow_one, simEps_apply, mul_assoc]

/-- Exact evaluation of the inverse relaxation time on the self-similar temperature ansatz for
`ω ≠ -1`, `0 < p.2`, and `0 ≤ f (simVar (simBeta ω) p)`. -/
theorem inv_relaxationTime_selfSimTemp {τ₀ ω : ℝ} (hω : ω ≠ -1) {f : ℝ → ℝ} {p : ℝ × ℝ}
    (ht : 0 < p.2) (hf : 0 ≤ f (simVar (simBeta ω) p)) :
    (relaxationTime τ₀ (simEps ω) (selfSimTemp (simAlpha ω) (simBeta ω) f p))⁻¹ =
      τ₀⁻¹ * p.2 ^ (-1 : ℝ) * f (simVar (simBeta ω) p) ^ (ω + 1) := by
  rw [relaxationTime_selfSimTemp hω ht, mul_inv, mul_inv, Real.rpow_neg hf, inv_inv,
    Real.rpow_neg_one]

/-- When `-1 < ω`, `0 < p.2`, `p.2 ≠ 1`, and `g (simVar (simBeta ω) p) ≠ 0`, the unnegated
positive-exponent expression `p.2 ^ simDelta ω * g (simVar (simBeta ω) p)` disagrees with
`selfSimFlux (simDelta ω) (simBeta ω) g p`. -/
theorem selfSimFlux_ne_posExponent {ω : ℝ} (hω : -1 < ω) {g : ℝ → ℝ} {p : ℝ × ℝ}
    (ht : 0 < p.2) (ht1 : p.2 ≠ 1) (hg : g (simVar (simBeta ω) p) ≠ 0) :
    p.2 ^ simDelta ω * g (simVar (simBeta ω) p) ≠ selfSimFlux (simDelta ω) (simBeta ω) g p := by
  have hδ : 0 < simDelta ω := by rw [simDelta_apply]; exact div_pos (by linarith) (by linarith)
  intro h; rw [selfSimFlux_apply] at h
  have hpow : p.2 ^ simDelta ω = p.2 ^ (-simDelta ω) := mul_right_cancel₀ hg h
  have h2δ : p.2 ^ (2 * simDelta ω) = 1 := by
    calc p.2 ^ (2 * simDelta ω) = p.2 ^ simDelta ω * p.2 ^ simDelta ω := by
          rw [two_mul, Real.rpow_add ht]
      _ = p.2 ^ simDelta ω * p.2 ^ (-simDelta ω) := by rw [← hpow]
      _ = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · linarith [Real.rpow_lt_one ht.le hlt (by linarith : 0 < 2 * simDelta ω)]
  · linarith [Real.one_lt_rpow hgt (by linarith : 0 < 2 * simDelta ω)]

/-- At the positive spacetime point `p = (1, 2)` with `ω = 0` and `g ≡ 1`, the positive-exponent
heat-flux expression `p.2 ^ simDelta 0 * g (simVar (simBeta 0) p)` disagrees with
`selfSimFlux (simDelta 0) (simBeta 0) g p`. -/
theorem erratum_line213_flux_witness :
    let p : ℝ × ℝ := (1, 2); let g : ℝ → ℝ := fun _ ↦ 1
    p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧ (∀ η, 0 < g η) ∧
      p.2 ^ simDelta 0 * g (simVar (simBeta 0) p) ≠ selfSimFlux (simDelta 0) (simBeta 0) g p :=
  ⟨⟨one_pos, two_pos⟩, fun _ ↦ one_pos,
    selfSimFlux_ne_posExponent (ω := 0) (g := fun _ ↦ 1) (p := (1, 2))
      (by norm_num) two_pos (by norm_num) one_ne_zero⟩

/-- For positive parameters `κ₀ = τ₀ = 1`, `ω = 0`, `f ≡ 1`, and `p = (1, 2)`, the expression
`κ₀ * p.2 ^ (-1 : ℝ) * f (simVar (simBeta ω) p) ^ (ω + 1)` disagrees with
`relaxationTime τ₀ (simEps ω) (selfSimTemp (simAlpha ω) (simBeta ω) f p)`. -/
theorem erratum_line218_relaxationTime_witness :
    let κ₀ : ℝ := 1; let τ₀ : ℝ := 1; let ω : ℝ := 0
    let p : ℝ × ℝ := (1, 2); let f : ℝ → ℝ := fun _ ↦ 1
    0 < κ₀ ∧ 0 < τ₀ ∧ -1 < ω ∧ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧ (∀ η, 0 < f η) ∧
      κ₀ * p.2 ^ (-1 : ℝ) * f (simVar (simBeta ω) p) ^ (ω + 1) ≠
        relaxationTime τ₀ (simEps ω) (selfSimTemp (simAlpha ω) (simBeta ω) f p) := by
  refine ⟨one_pos, one_pos, by norm_num, ⟨one_pos, two_pos⟩, fun _ ↦ one_pos, ?_⟩
  rw [relaxationTime_selfSimTemp (by norm_num) two_pos]; norm_num

end Papers.arxiv_1204_4386

end

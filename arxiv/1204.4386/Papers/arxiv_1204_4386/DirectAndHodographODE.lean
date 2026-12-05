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

public import Papers.arxiv_1204_4386.PDEModel

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Direct Nonlinear ODE, Hodograph Linearization, and Shock-Wave Truncation

Formalization of the nonlinear first-order self-similar ODE in both similarity variables `η` and
`y = η ^ 2`, the sonic equilibrium temperature, the hodograph linear ODE for the inverse profile
`Y(x)`, bidirectional inverse-function equivalence and cleared-denominator sonic continuation,
turning-point locus, continuous strictly antitone inverse existence on compact and half-open
intervals, and shock-wave profile truncation for the radial hyperbolic heat conduction system from
`choi.tex` (lines 224-243).

## Main declarations

- **Direct nonlinear ODE and sonic equilibrium**: `IsDirectYODESolOn`, `IsDirectEtaODESolOn`,
  `isSelfSimODESolOn_coupledFlux_iff_isDirectEtaODESolOn`,
  `isDirectEtaODESolOn_comp_sq_iff_isDirectYODESolOn`, `isDirectYODESolOn_zero`,
  `isDirectEtaODESolOn_zero`, `sonicTemp`, `sonicTemp_pos`, `sonicTemp_rpow_add_one`,
  `sonicTemp_zero`, `sonicTemp_neg_half`, `isDirectYODESolOn_const_sonicTemp`,
  `isDirectEtaODESolOn_const_sonicTemp`.
- **Hodograph linear ODE and inverse transfer**: `hodographDenom`, `hodographRHS`,
  `hodographDenom_eq_zero_iff`, `IsHodographODESolOn`, `IsHodographClearedODESolOn`,
  `IsHodographODESolOn.isHodographClearedODESolOn`,
  `isDirectYODESolOn_of_isHodographClearedODESolOn_of_inv`,
  `isDirectYODESolOn_of_isHodographODESolOn_of_inv`,
  `isHodographODESolOn_of_isDirectYODESolOn_of_inv`,
  `isDirectYODESolOn_iff_isHodographODESolOn_of_inv`.
- **Turning points, monotone inverses, and shock-wave truncation**:
  `hodograph_turningPoint_eq_sonic`, `hodograph_turningPoint_simBeta_sq`,
  `exists_strictAntiOn_inverse_Icc`, `exists_strictAntiOn_inverse_Ioc_atTop`, `shockProfile`,
  `shockProfile_eq_of_le`, `shockProfile_eq_zero_of_gt`, `continuousOn_shockProfile_Icc`,
  `shockProfile_tendsto_left`, `shockProfile_tendsto_right`, `not_continuousAt_shockProfile`,
  `shockProfile_jump_discontinuity`, `isDirectEtaODESolOn_shockProfile_inner`,
  `isDirectEtaODESolOn_shockProfile_outer`, `isHyperbolicHeatSolOn_of_isDirectYODESolOn`,
  `isHyperbolicHeatSolOn_shockProfile_inner_and_outer`,
  `isHyperbolicHeatSolOn_shockProfile_ne_front`.

## Source correspondence

- `choi.tex` (`lines 224-243`):
  - Eq. (16) (`lines 224-229`, `238`): `IsDirectYODESolOn`, `IsDirectEtaODESolOn`,
    `isSelfSimODESolOn_coupledFlux_iff_isDirectEtaODESolOn`,
    `isDirectEtaODESolOn_comp_sq_iff_isDirectYODESolOn`, `isDirectYODESolOn_zero`,
    `isDirectEtaODESolOn_zero`, `sonicTemp`, `isDirectYODESolOn_const_sonicTemp`,
    `isDirectEtaODESolOn_const_sonicTemp`.
  - Eq. (17) (`lines 230-236`): `hodographDenom`, `hodographRHS`,
    `hodographDenom_eq_zero_iff`, `IsHodographODESolOn`, `IsHodographClearedODESolOn`,
    `isDirectYODESolOn_of_isHodographClearedODESolOn_of_inv`,
    `isDirectYODESolOn_of_isHodographODESolOn_of_inv`,
    `isHodographODESolOn_of_isDirectYODESolOn_of_inv`,
    `isDirectYODESolOn_iff_isHodographODESolOn_of_inv`.
  - Turning points, monotone inversion, and shock truncation (`lines 238-243`):
    `hodograph_turningPoint_eq_sonic`, `hodograph_turningPoint_simBeta_sq`,
    `exists_strictAntiOn_inverse_Icc`, `exists_strictAntiOn_inverse_Ioc_atTop`, `shockProfile`,
    `continuousOn_shockProfile_Icc`, `shockProfile_tendsto_left`, `shockProfile_tendsto_right`,
    `not_continuousAt_shockProfile`, `shockProfile_jump_discontinuity`,
    `isDirectEtaODESolOn_shockProfile_inner`, `isDirectEtaODESolOn_shockProfile_outer`,
    `isHyperbolicHeatSolOn_shockProfile_inner_and_outer`,
    `isHyperbolicHeatSolOn_shockProfile_ne_front`.
-/

@[expose] public section

namespace Papers.arxiv_1204_4386

open Filter Set
open scoped Topology

/-! ### 1. Direct Nonlinear Self-Similar ODE and Sonic Equilibrium -/

/-- Classical solution predicate on `J : Set ℝ` for the direct nonlinear first-order ODE
$\frac{dF}{dy}(\beta^2 y - F^{2\omega + 1}) = \frac{\beta F}{2}(F^{\omega + 1} - (2\beta + 1))$
in the squared similarity variable $y = \eta^2$. -/
def IsDirectYODESolOn (ω : ℝ) (J : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ y ∈ J, DifferentiableAt ℝ F y ∧
    deriv F y * (simBeta ω ^ 2 * y - F y ^ (2 * ω + 1)) =
      (simBeta ω * F y / 2) * (F y ^ (ω + 1) - (2 * simBeta ω + 1))

/-- Defining equality for `Papers.arxiv_1204_4386.IsDirectYODESolOn`. -/
theorem isDirectYODESolOn_def (ω : ℝ) (J : Set ℝ) (F : ℝ → ℝ) :
    IsDirectYODESolOn ω J F =
      (∀ y ∈ J, DifferentiableAt ℝ F y ∧
        deriv F y * (simBeta ω ^ 2 * y - F y ^ (2 * ω + 1)) =
          (simBeta ω * F y / 2) * (F y ^ (ω + 1) - (2 * simBeta ω + 1))) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsDirectYODESolOn`. -/
@[simp, grind =]
theorem isDirectYODESolOn_iff (ω : ℝ) (J : Set ℝ) (F : ℝ → ℝ) :
    IsDirectYODESolOn ω J F ↔
      ∀ y ∈ J, DifferentiableAt ℝ F y ∧
        deriv F y * (simBeta ω ^ 2 * y - F y ^ (2 * ω + 1)) =
          (simBeta ω * F y / 2) * (F y ^ (ω + 1) - (2 * simBeta ω + 1)) := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsDirectYODESolOn`. -/
theorem IsDirectYODESolOn.mono {ω : ℝ} {J₁ J₂ : Set ℝ} {F : ℝ → ℝ}
    (h : IsDirectYODESolOn ω J₂ F) (hJ : J₁ ⊆ J₂) : IsDirectYODESolOn ω J₁ F :=
  fun y hy ↦ h y (hJ hy)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsDirectYODESolOn`. -/
theorem IsDirectYODESolOn.congr_of_isOpen {ω : ℝ} {J : Set ℝ} {F F' : ℝ → ℝ}
    (h : IsDirectYODESolOn ω J F) (hJ : IsOpen J) (hF : ∀ y ∈ J, F y = F' y) :
    IsDirectYODESolOn ω J F' := by
  intro y hy
  rcases h y hy with ⟨hd, heq⟩
  have ev : F =ᶠ[𝓝 y] F' := by filter_upwards [hJ.mem_nhds hy] with z hz; exact hF z hz
  refine ⟨ev.differentiableAt_iff.mp hd, ?_⟩
  rw [← ev.deriv_eq, ← hF y hy]
  exact heq

/-- Classical solution predicate on `I : Set ℝ` for the direct nonlinear first-order ODE
$\frac{df}{d\eta}(\beta^2 \eta^2 - f^{2\omega + 1}) =
\beta \eta f (f^{\omega + 1} - (2\beta + 1))$ in the similarity variable $\eta$. -/
def IsDirectEtaODESolOn (ω : ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ η ∈ I, DifferentiableAt ℝ f η ∧
    deriv f η * (simBeta ω ^ 2 * η ^ 2 - f η ^ (2 * ω + 1)) =
      simBeta ω * η * f η * (f η ^ (ω + 1) - (2 * simBeta ω + 1))

/-- Defining equality for `Papers.arxiv_1204_4386.IsDirectEtaODESolOn`. -/
theorem isDirectEtaODESolOn_def (ω : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsDirectEtaODESolOn ω I f =
      (∀ η ∈ I, DifferentiableAt ℝ f η ∧
        deriv f η * (simBeta ω ^ 2 * η ^ 2 - f η ^ (2 * ω + 1)) =
          simBeta ω * η * f η * (f η ^ (ω + 1) - (2 * simBeta ω + 1))) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsDirectEtaODESolOn`. -/
@[simp, grind =]
theorem isDirectEtaODESolOn_iff (ω : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsDirectEtaODESolOn ω I f ↔
      ∀ η ∈ I, DifferentiableAt ℝ f η ∧
        deriv f η * (simBeta ω ^ 2 * η ^ 2 - f η ^ (2 * ω + 1)) =
          simBeta ω * η * f η * (f η ^ (ω + 1) - (2 * simBeta ω + 1)) := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsDirectEtaODESolOn`. -/
theorem IsDirectEtaODESolOn.mono {ω : ℝ} {I₁ I₂ : Set ℝ} {f : ℝ → ℝ}
    (h : IsDirectEtaODESolOn ω I₂ f) (hI : I₁ ⊆ I₂) : IsDirectEtaODESolOn ω I₁ f :=
  fun η hη ↦ h η (hI hη)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsDirectEtaODESolOn`. -/
theorem IsDirectEtaODESolOn.congr_of_isOpen {ω : ℝ} {I : Set ℝ} {f f' : ℝ → ℝ}
    (h : IsDirectEtaODESolOn ω I f) (hI : IsOpen I) (hf : ∀ η ∈ I, f η = f' η) :
    IsDirectEtaODESolOn ω I f' := by
  intro η hη
  rcases h η hη with ⟨hd, heq⟩
  have ev : f =ᶠ[𝓝 η] f' := by filter_upwards [hI.mem_nhds hη] with z hz; exact hf z hz
  refine ⟨ev.differentiableAt_iff.mp hd, ?_⟩
  rw [← ev.deriv_eq, ← hf η hη]
  exact heq

/-- Under the coupled flux law `g = coupledFlux ω f` and `ω ≠ -1`, the two-component self-similar
ODE system `IsSelfSimODESolOn` is equivalent on any set `I` to the single direct nonlinear ODE
`IsDirectEtaODESolOn`. -/
theorem isSelfSimODESolOn_coupledFlux_iff_isDirectEtaODESolOn {ω : ℝ} (hω : ω ≠ -1)
    (I : Set ℝ) (f : ℝ → ℝ) :
    IsSelfSimODESolOn ω I f (coupledFlux ω f) ↔ IsDirectEtaODESolOn ω I f := by
  rw [isSelfSimODESolOn_iff, isDirectEtaODESolOn_iff]
  have hδβ : simDelta ω + simBeta ω = 2 * simBeta ω + 1 := by
    rw [simDelta_add_simBeta hω, simAlpha_eq_two_mul_simBeta]
  refine forall₂_congr fun η _ ↦ and_congr_right fun hf ↦ ?_
  have hgd : HasDerivAt (coupledFlux ω f)
      (simBeta ω * f η + simBeta ω * η * deriv f η) η := by
    have h1 : HasDerivAt (fun s : ℝ ↦ simBeta ω * s) (simBeta ω) η := by
      simpa using (hasDerivAt_id η).const_mul (simBeta ω)
    rw [coupledFlux_def]
    convert h1.fun_mul hf.hasDerivAt using 1
  have hlin : simDelta ω * (simBeta ω * η * f η) +
        simBeta ω * η * (simBeta ω * f η + simBeta ω * η * deriv f η) =
      simBeta ω * η * f η * (2 * simBeta ω + 1) +
        simBeta ω ^ 2 * η ^ 2 * deriv f η := by
    calc simDelta ω * (simBeta ω * η * f η) +
            simBeta ω * η * (simBeta ω * f η + simBeta ω * η * deriv f η)
        = simBeta ω * η * f η * (simDelta ω + simBeta ω) +
            simBeta ω ^ 2 * η ^ 2 * deriv f η := by ring
      _ = simBeta ω * η * f η * (2 * simBeta ω + 1) +
            simBeta ω ^ 2 * η ^ 2 * deriv f η := by rw [hδβ]
  constructor
  · rintro ⟨_, he3, _⟩
    rw [coupledFlux_apply, hgd.deriv] at he3
    linarith
  · intro heq
    refine ⟨hgd.differentiableAt, ?_, coupledFlux_satisfies_eqn4 hf⟩
    rw [coupledFlux_apply, hgd.deriv]
    linarith

/-- Change of variables $y = \eta^2$ on any positive domain `I ⊆ (0, ∞)`: `fun η ↦ F (η ^ 2)`
solves `IsDirectEtaODESolOn` on `I` if and only if `F` solves `IsDirectYODESolOn` on the squared
image `(fun η ↦ η ^ 2) '' I`. -/
theorem isDirectEtaODESolOn_comp_sq_iff_isDirectYODESolOn {ω : ℝ} {I : Set ℝ}
    (hI : I ⊆ Set.Ioi 0) (F : ℝ → ℝ) :
    IsDirectEtaODESolOn ω I (fun η ↦ F (η ^ 2)) ↔
      IsDirectYODESolOn ω ((fun η ↦ η ^ 2) '' I) F := by
  constructor
  · rintro h _ ⟨η, hη, rfl⟩
    have hη_pos : 0 < η := hI hη
    have hy_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
    rcases h η hη with ⟨hf_diff, hf_ode⟩
    have hsqrt_diff : DifferentiableAt ℝ Real.sqrt (η ^ 2) :=
      (Real.hasDerivAt_sqrt hy_pos.ne').differentiableAt
    have hcomp_diff : DifferentiableAt ℝ (fun y ↦ F (Real.sqrt y ^ 2)) (η ^ 2) := by
      have hsq_eq : Real.sqrt (η ^ 2) = η := Real.sqrt_sq hη_pos.le
      exact (hsq_eq ▸ hf_diff).comp (η ^ 2) hsqrt_diff
    have hev : (fun y ↦ F (Real.sqrt y ^ 2)) =ᶠ[𝓝 (η ^ 2)] F := by
      filter_upwards [Ioi_mem_nhds hy_pos] with y (hy : 0 < y)
      rw [Real.sq_sqrt hy.le]
    have hF_diff : DifferentiableAt ℝ F (η ^ 2) := hev.differentiableAt_iff.mp hcomp_diff
    let sq : ℝ → ℝ := fun s ↦ s ^ 2
    have hF_sq : HasDerivAt F (deriv F (η ^ 2)) (sq η) := hF_diff.hasDerivAt
    have hp : HasDerivAt sq (2 * η) η := by convert hasDerivAt_pow 2 η using 1; ring
    have hchain : deriv (fun s ↦ F (s ^ 2)) η = deriv F (η ^ 2) * (2 * η) :=
      (hF_sq.comp η hp).deriv
    rw [hchain] at hf_ode
    refine ⟨hF_diff, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hη_pos.ne')
    linear_combination hf_ode
  · intro h η hη
    rcases h (η ^ 2) ⟨η, hη, rfl⟩ with ⟨hF_diff, hF_ode⟩
    let sq : ℝ → ℝ := fun s ↦ s ^ 2
    have hF_sq : HasDerivAt F (deriv F (η ^ 2)) (sq η) := hF_diff.hasDerivAt
    have hp : HasDerivAt sq (2 * η) η := by convert hasDerivAt_pow 2 η using 1; ring
    have hf_hd : HasDerivAt (fun s ↦ F (s ^ 2)) (deriv F (η ^ 2) * (2 * η)) η :=
      hF_sq.comp η hp
    refine ⟨hf_hd.differentiableAt, ?_⟩
    rw [hf_hd.deriv]
    linear_combination 2 * η * hF_ode

/-- For `-(1 / 2 : ℝ) < ω`, the zero function solves `IsDirectYODESolOn` on any set `J`. -/
theorem isDirectYODESolOn_zero {ω : ℝ} (hω : -(1 / 2 : ℝ) < ω) (J : Set ℝ) :
    IsDirectYODESolOn ω J 0 := by
  have h1 : (2 * ω + 1 : ℝ) ≠ 0 := by linarith
  have h2 : (ω + 1 : ℝ) ≠ 0 := by linarith
  intro y _
  refine ⟨differentiableAt_const 0, ?_⟩
  change deriv (fun _ : ℝ ↦ (0 : ℝ)) y * (simBeta ω ^ 2 * y - (0 : ℝ) ^ (2 * ω + 1)) =
    (simBeta ω * 0 / 2) * ((0 : ℝ) ^ (ω + 1) - (2 * simBeta ω + 1))
  rw [Real.zero_rpow h1, Real.zero_rpow h2, deriv_const]
  ring

/-- For `-(1 / 2 : ℝ) < ω`, the zero function solves `IsDirectEtaODESolOn` on any set `I`. -/
theorem isDirectEtaODESolOn_zero {ω : ℝ} (hω : -(1 / 2 : ℝ) < ω) (I : Set ℝ) :
    IsDirectEtaODESolOn ω I 0 := by
  have h1 : (2 * ω + 1 : ℝ) ≠ 0 := by linarith
  have h2 : (ω + 1 : ℝ) ≠ 0 := by linarith
  intro η _
  refine ⟨differentiableAt_const 0, ?_⟩
  change deriv (fun _ : ℝ ↦ (0 : ℝ)) η * (simBeta ω ^ 2 * η ^ 2 - (0 : ℝ) ^ (2 * ω + 1)) =
    simBeta ω * η * 0 * ((0 : ℝ) ^ (ω + 1) - (2 * simBeta ω + 1))
  rw [Real.zero_rpow h1, Real.zero_rpow h2, deriv_const]
  ring

/-- Critical sonic / equilibrium temperature
$x_*(\omega) = \left(\frac{\omega + 2}{\omega + 1}\right)^{(\omega + 1)^{-1}}$ at which the
right-hand side of the direct ODE and the denominator of the hodograph ODE vanish. -/
noncomputable def sonicTemp (ω : ℝ) : ℝ := ((ω + 2) / (ω + 1)) ^ (ω + 1)⁻¹

/-- Explicit defining formula for `Papers.arxiv_1204_4386.sonicTemp`. -/
theorem sonicTemp_def : sonicTemp = fun ω ↦ ((ω + 2) / (ω + 1)) ^ (ω + 1)⁻¹ := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.sonicTemp`. -/
@[simp, grind =]
theorem sonicTemp_apply (ω : ℝ) : sonicTemp ω = ((ω + 2) / (ω + 1)) ^ (ω + 1)⁻¹ := rfl

/-- Strict positivity of `sonicTemp ω` for `-1 < ω`. -/
theorem sonicTemp_pos {ω : ℝ} (hω : -1 < ω) : 0 < sonicTemp ω := by
  rw [sonicTemp_apply]
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- Power identity `sonicTemp ω ^ (ω + 1) = (ω + 2) / (ω + 1)` for `-1 < ω`. -/
theorem sonicTemp_rpow_add_one {ω : ℝ} (hω : -1 < ω) :
    sonicTemp ω ^ (ω + 1) = (ω + 2) / (ω + 1) := by
  have h1 : 0 < ω + 1 := by linarith
  have hdiv : 0 < (ω + 2) / (ω + 1) := div_pos (by linarith) h1
  rw [sonicTemp_apply, ← Real.rpow_mul hdiv.le, inv_mul_cancel₀ h1.ne', Real.rpow_one]

/-- Evaluation `sonicTemp 0 = 2` for constant thermal conductivity (`ω = 0`). -/
theorem sonicTemp_zero : sonicTemp 0 = 2 := by
  rw [sonicTemp_apply]
  norm_num

/-- Evaluation `sonicTemp (-(1 / 2)) = 9` at the critical exponent `ω = -1 / 2`. -/
theorem sonicTemp_neg_half : sonicTemp (-(1 / 2 : ℝ)) = 9 := by
  rw [sonicTemp_apply]
  norm_num

/-- For `-1 < ω`, the constant sonic profile `fun _ ↦ sonicTemp ω` solves `IsDirectYODESolOn` on
any set `J`. -/
theorem isDirectYODESolOn_const_sonicTemp {ω : ℝ} (hω : -1 < ω) (J : Set ℝ) :
    IsDirectYODESolOn ω J (fun _ ↦ sonicTemp ω) := by
  have hω_ne : ω ≠ -1 := by linarith
  intro y _
  refine ⟨differentiableAt_const _, ?_⟩
  rw [deriv_const, sonicTemp_rpow_add_one hω, two_mul_simBeta_add_one hω_ne, sub_self, mul_zero,
    zero_mul]

/-- For `-1 < ω`, the constant sonic profile `fun _ ↦ sonicTemp ω` solves `IsDirectEtaODESolOn` on
any set `I`. -/
theorem isDirectEtaODESolOn_const_sonicTemp {ω : ℝ} (hω : -1 < ω) (I : Set ℝ) :
    IsDirectEtaODESolOn ω I (fun _ ↦ sonicTemp ω) := by
  have hω_ne : ω ≠ -1 := by linarith
  intro η _
  refine ⟨differentiableAt_const _, ?_⟩
  rw [deriv_const, sonicTemp_rpow_add_one hω, two_mul_simBeta_add_one hω_ne, sub_self, mul_zero,
    zero_mul]

/-! ### 2. Hodograph Linear ODE and Bidirectional Inverse Equivalence -/

/-- Denominator $x\bigl((\omega + 1)x^{\omega + 1} - \omega - 2\bigr)$ of the hodograph linear
ODE. -/
noncomputable def hodographDenom (ω x : ℝ) : ℝ :=
  x * ((ω + 1) * x ^ (ω + 1) - ω - 2)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.hodographDenom`. -/
theorem hodographDenom_def (ω : ℝ) :
    hodographDenom ω = fun x ↦ x * ((ω + 1) * x ^ (ω + 1) - ω - 2) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.hodographDenom`. -/
@[simp, grind =]
theorem hodographDenom_apply (ω x : ℝ) :
    hodographDenom ω x = x * ((ω + 1) * x ^ (ω + 1) - ω - 2) := rfl

/-- Right-hand side $\frac{y - 4(\omega + 1)^2 x^{2\omega + 1}}{x((\omega + 1)x^{\omega + 1} -
\omega - 2)}$ of the hodograph linear ODE. -/
noncomputable def hodographRHS (ω x y : ℝ) : ℝ :=
  (y - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1)) / hodographDenom ω x

/-- Explicit defining formula for `Papers.arxiv_1204_4386.hodographRHS`. -/
theorem hodographRHS_def (ω x : ℝ) :
    hodographRHS ω x = fun y ↦ (y - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1)) / hodographDenom ω x :=
  rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.hodographRHS`. -/
@[simp, grind =]
theorem hodographRHS_apply (ω x y : ℝ) :
    hodographRHS ω x y = (y - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1)) / hodographDenom ω x := rfl

/-- For `-1 < ω` and `0 < x`, the hodograph denominator `hodographDenom ω x` vanishes if and only
if `x = sonicTemp ω`. -/
theorem hodographDenom_eq_zero_iff {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x) :
    hodographDenom ω x = 0 ↔ x = sonicTemp ω := by
  have h1 : 0 < ω + 1 := by linarith
  rw [hodographDenom_apply, mul_eq_zero, or_iff_right hx.ne']
  constructor
  · intro h
    have hpow : x ^ (ω + 1) = (ω + 2) / (ω + 1) := by
      rw [eq_div_iff h1.ne']
      linarith
    have hinv := congr_arg (fun z : ℝ ↦ z ^ (ω + 1)⁻¹) hpow
    rwa [← Real.rpow_mul hx.le, mul_inv_cancel₀ h1.ne', Real.rpow_one, ← sonicTemp_apply] at hinv
  · rintro rfl
    rw [sonicTemp_rpow_add_one hω, mul_div_cancel₀ _ h1.ne']
    ring

/-- Classical solution predicate on `U : Set ℝ` for the linear first-order hodograph ODE
$\frac{dY}{dx} = \frac{Y(x) - 4(\omega + 1)^2 x^{2\omega + 1}}{x((\omega + 1)x^{\omega + 1} -
\omega - 2)}$ away from zeros of `hodographDenom ω`. -/
def IsHodographODESolOn (ω : ℝ) (U : Set ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ x ∈ U, hodographDenom ω x ≠ 0 ∧ DifferentiableAt ℝ Y x ∧ deriv Y x = hodographRHS ω x (Y x)

/-- Defining equality for `Papers.arxiv_1204_4386.IsHodographODESolOn`. -/
theorem isHodographODESolOn_def (ω : ℝ) (U : Set ℝ) (Y : ℝ → ℝ) :
    IsHodographODESolOn ω U Y =
      (∀ x ∈ U, hodographDenom ω x ≠ 0 ∧ DifferentiableAt ℝ Y x ∧
        deriv Y x = hodographRHS ω x (Y x)) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsHodographODESolOn`. -/
@[simp, grind =]
theorem isHodographODESolOn_iff (ω : ℝ) (U : Set ℝ) (Y : ℝ → ℝ) :
    IsHodographODESolOn ω U Y ↔
      ∀ x ∈ U, hodographDenom ω x ≠ 0 ∧ DifferentiableAt ℝ Y x ∧
        deriv Y x = hodographRHS ω x (Y x) := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsHodographODESolOn`. -/
theorem IsHodographODESolOn.mono {ω : ℝ} {U₁ U₂ : Set ℝ} {Y : ℝ → ℝ}
    (h : IsHodographODESolOn ω U₂ Y) (hU : U₁ ⊆ U₂) : IsHodographODESolOn ω U₁ Y :=
  fun x hx ↦ h x (hU hx)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsHodographODESolOn`. -/
theorem IsHodographODESolOn.congr_of_isOpen {ω : ℝ} {U : Set ℝ} {Y Y' : ℝ → ℝ}
    (h : IsHodographODESolOn ω U Y) (hU : IsOpen U) (hY : ∀ x ∈ U, Y x = Y' x) :
    IsHodographODESolOn ω U Y' := by
  intro x hx
  rcases h x hx with ⟨hne, hd, heq⟩
  have ev : Y =ᶠ[𝓝 x] Y' := by filter_upwards [hU.mem_nhds hx] with z hz; exact hY z hz
  refine ⟨hne, ev.differentiableAt_iff.mp hd, ?_⟩
  rw [← ev.deriv_eq, ← hY x hx]
  exact heq

/-- Cleared-denominator classical solution predicate on `U : Set ℝ` for the hodograph linear ODE
$x\bigl((\omega + 1)x^{\omega + 1} - \omega - 2\bigr) Y'(x) = Y(x) - 4(\omega + 1)^2
x^{2\omega + 1}$, valid across the sonic point $x = x_*(\omega)$. -/
def IsHodographClearedODESolOn (ω : ℝ) (U : Set ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ Y x ∧
    hodographDenom ω x * deriv Y x = Y x - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1)

/-- Defining equality for `Papers.arxiv_1204_4386.IsHodographClearedODESolOn`. -/
theorem isHodographClearedODESolOn_def (ω : ℝ) (U : Set ℝ) (Y : ℝ → ℝ) :
    IsHodographClearedODESolOn ω U Y =
      (∀ x ∈ U, DifferentiableAt ℝ Y x ∧
        hodographDenom ω x * deriv Y x = Y x - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1)) := rfl

/-- Unfolding characterization of `Papers.arxiv_1204_4386.IsHodographClearedODESolOn`. -/
@[simp, grind =]
theorem isHodographClearedODESolOn_iff (ω : ℝ) (U : Set ℝ) (Y : ℝ → ℝ) :
    IsHodographClearedODESolOn ω U Y ↔
      ∀ x ∈ U, DifferentiableAt ℝ Y x ∧
        hodographDenom ω x * deriv Y x = Y x - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1) := Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_1204_4386.IsHodographClearedODESolOn`. -/
theorem IsHodographClearedODESolOn.mono {ω : ℝ} {U₁ U₂ : Set ℝ} {Y : ℝ → ℝ}
    (h : IsHodographClearedODESolOn ω U₂ Y) (hU : U₁ ⊆ U₂) : IsHodographClearedODESolOn ω U₁ Y :=
  fun x hx ↦ h x (hU hx)

/-- Congruence on open sets for `Papers.arxiv_1204_4386.IsHodographClearedODESolOn`. -/
theorem IsHodographClearedODESolOn.congr_of_isOpen {ω : ℝ} {U : Set ℝ} {Y Y' : ℝ → ℝ}
    (h : IsHodographClearedODESolOn ω U Y) (hU : IsOpen U) (hY : ∀ x ∈ U, Y x = Y' x) :
    IsHodographClearedODESolOn ω U Y' := by
  intro x hx
  rcases h x hx with ⟨hd, heq⟩
  have ev : Y =ᶠ[𝓝 x] Y' := by filter_upwards [hU.mem_nhds hx] with z hz; exact hY z hz
  refine ⟨ev.differentiableAt_iff.mp hd, ?_⟩
  rw [← ev.deriv_eq, ← hY x hx]
  exact heq

/-- Every solution of `IsHodographODESolOn` satisfies the cleared-denominator equation
`IsHodographClearedODESolOn`. -/
theorem IsHodographODESolOn.isHodographClearedODESolOn {ω : ℝ} {U : Set ℝ} {Y : ℝ → ℝ}
    (h : IsHodographODESolOn ω U Y) : IsHodographClearedODESolOn ω U Y := by
  intro x hx
  rcases h x hx with ⟨hne, hd, heq⟩
  refine ⟨hd, ?_⟩
  rw [heq, hodographRHS_apply, mul_div_cancel₀ _ hne]

private lemma four_sq_mul_direct_lhs {ω x y : ℝ} (hω : ω ≠ -1) :
    4 * (ω + 1) ^ 2 * (simBeta ω ^ 2 * y - x ^ (2 * ω + 1)) =
      y - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1) := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  rw [simBeta_apply]
  field_simp [h1]
  ring

private lemma four_sq_mul_direct_rhs {ω x : ℝ} (hω : ω ≠ -1) :
    4 * (ω + 1) ^ 2 * ((simBeta ω * x / 2) * (x ^ (ω + 1) - (2 * simBeta ω + 1))) =
      hodographDenom ω x := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  rw [two_mul_simBeta_add_one hω, simBeta_apply, hodographDenom_apply]
  field_simp [h1]
  ring

/-- Cleared-denominator hodograph inverse transfer: if `Y` solves `IsHodographClearedODESolOn ω U Y`
with nonvanishing derivative on `U` and `F` is a continuous right-inverse to `Y` on an open set `J`
mapping `J` into `U`, then `F` solves `IsDirectYODESolOn ω J F` (including across sonic points
where `hodographDenom ω x = 0`). -/
theorem isDirectYODESolOn_of_isHodographClearedODESolOn_of_inv {ω : ℝ} (hω : ω ≠ -1)
    {U J : Set ℝ} (hJ : IsOpen J) {Y F : ℝ → ℝ}
    (hF_maps : Set.MapsTo F J U) (h_right : Set.RightInvOn F Y J)
    (hF_cont : ContinuousOn F J) (hY : IsHodographClearedODESolOn ω U Y)
    (hY_deriv : ∀ x ∈ U, deriv Y x ≠ 0) :
    IsDirectYODESolOn ω J F := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  have h4 : 4 * (ω + 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)
  intro y hy
  have hx : F y ∈ U := hF_maps hy
  rcases hY (F y) hx with ⟨hY_diff, hY_ode⟩
  have hd_ne : deriv Y (F y) ≠ 0 := hY_deriv (F y) hx
  have hF_contAt : ContinuousAt F y := (hF_cont y hy).continuousAt (hJ.mem_nhds hy)
  have hev : ∀ᶠ z in 𝓝 y, Y (F z) = z := by
    filter_upwards [hJ.mem_nhds hy] with z hz
    exact h_right hz
  have hF_hd : HasDerivAt F (deriv Y (F y))⁻¹ y :=
    hY_diff.hasDerivAt.of_local_left_inverse hF_contAt hd_ne hev
  refine ⟨hF_hd.differentiableAt, ?_⟩
  rw [hF_hd.deriv]
  apply mul_left_cancel₀ h4
  have hlhs : 4 * (ω + 1) ^ 2 * ((deriv Y (F y))⁻¹ *
        (simBeta ω ^ 2 * y - F y ^ (2 * ω + 1))) =
      (deriv Y (F y))⁻¹ * (y - 4 * (ω + 1) ^ 2 * F y ^ (2 * ω + 1)) := by
    calc 4 * (ω + 1) ^ 2 * ((deriv Y (F y))⁻¹ * (simBeta ω ^ 2 * y - F y ^ (2 * ω + 1)))
        = (deriv Y (F y))⁻¹ * (4 * (ω + 1) ^ 2 * (simBeta ω ^ 2 * y - F y ^ (2 * ω + 1))) := by
            ring
      _ = (deriv Y (F y))⁻¹ * (y - 4 * (ω + 1) ^ 2 * F y ^ (2 * ω + 1)) := by
            rw [four_sq_mul_direct_lhs hω]
  rw [h_right hy] at hY_ode
  rw [hlhs, four_sq_mul_direct_rhs hω, ← hY_ode]
  field_simp [hd_ne]

/-- Direct inverse transfer from `IsHodographODESolOn` to `IsDirectYODESolOn` for a continuous
right-inverse `F` on an open set `J`. -/
theorem isDirectYODESolOn_of_isHodographODESolOn_of_inv {ω : ℝ} (hω : ω ≠ -1)
    {U J : Set ℝ} (hJ : IsOpen J) {Y F : ℝ → ℝ}
    (hF_maps : Set.MapsTo F J U) (h_right : Set.RightInvOn F Y J)
    (hF_cont : ContinuousOn F J) (hY : IsHodographODESolOn ω U Y)
    (hY_deriv : ∀ x ∈ U, deriv Y x ≠ 0) :
    IsDirectYODESolOn ω J F :=
  isDirectYODESolOn_of_isHodographClearedODESolOn_of_inv hω hJ hF_maps h_right hF_cont
    hY.isHodographClearedODESolOn hY_deriv

/-- Forward hodograph transfer: if `F` solves `IsDirectYODESolOn ω J F` and `Y` is a continuous
right-inverse to `F` (`LeftInvOn F Y U`) on an open set `U` where `hodographDenom ω` never
vanishes, then `Y` is differentiable on `U` and solves `IsHodographODESolOn ω U Y`. -/
theorem isHodographODESolOn_of_isDirectYODESolOn_of_inv {ω : ℝ} (hω : ω ≠ -1)
    {U J : Set ℝ} (hU : IsOpen U) {Y F : ℝ → ℝ}
    (hY_maps : Set.MapsTo Y U J) (h_left : Set.LeftInvOn F Y U)
    (hY_cont : ContinuousOn Y U) (hdenom : ∀ x ∈ U, hodographDenom ω x ≠ 0)
    (hF : IsDirectYODESolOn ω J F) :
    IsHodographODESolOn ω U Y := by
  intro x hx
  have hy : Y x ∈ J := hY_maps hx
  rcases hF (Y x) hy with ⟨hF_diff, hF_ode⟩
  have hFY : F (Y x) = x := h_left hx
  rw [hFY] at hF_ode
  have hscaled : deriv F (Y x) * (Y x - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1)) =
      hodographDenom ω x := by
    calc deriv F (Y x) * (Y x - 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1))
        = deriv F (Y x) * (4 * (ω + 1) ^ 2 * (simBeta ω ^ 2 * Y x - x ^ (2 * ω + 1))) := by
            rw [four_sq_mul_direct_lhs hω]
      _ = 4 * (ω + 1) ^ 2 *
            (deriv F (Y x) * (simBeta ω ^ 2 * Y x - x ^ (2 * ω + 1))) := by ring
      _ = 4 * (ω + 1) ^ 2 *
            ((simBeta ω * x / 2) * (x ^ (ω + 1) - (2 * simBeta ω + 1))) := by rw [hF_ode]
      _ = hodographDenom ω x := four_sq_mul_direct_rhs hω
  have hd_denom : hodographDenom ω x ≠ 0 := hdenom x hx
  have hF_deriv_ne : deriv F (Y x) ≠ 0 :=
    left_ne_zero_of_mul (hscaled.symm ▸ hd_denom)
  have hY_contAt : ContinuousAt Y x := (hY_cont x hx).continuousAt (hU.mem_nhds hx)
  have hev : ∀ᶠ z in 𝓝 x, F (Y z) = z := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact h_left hz
  have hY_hd : HasDerivAt Y (deriv F (Y x))⁻¹ x :=
    hF_diff.hasDerivAt.of_local_left_inverse hY_contAt hF_deriv_ne hev
  refine ⟨hd_denom, hY_hd.differentiableAt, ?_⟩
  rw [hY_hd.deriv, hodographRHS_apply, eq_div_iff hd_denom, ← hscaled,
    inv_mul_cancel_left₀ hF_deriv_ne]

/-- Bidirectional hodograph equivalence between the direct nonlinear ODE `IsDirectYODESolOn` on an
open set `J` and the linear hodograph ODE `IsHodographODESolOn` on an open set `U` for mutually
inverse continuous profiles `F` and `Y`. -/
theorem isDirectYODESolOn_iff_isHodographODESolOn_of_inv {ω : ℝ} (hω : ω ≠ -1)
    {U J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J) {Y F : ℝ → ℝ}
    (hY_maps : Set.MapsTo Y U J) (hF_maps : Set.MapsTo F J U)
    (h_left : Set.LeftInvOn F Y U) (h_right : Set.RightInvOn F Y J)
    (hF_cont : ContinuousOn F J) (hY_cont : ContinuousOn Y U)
    (hY_deriv : ∀ x ∈ U, deriv Y x ≠ 0) (hdenom : ∀ x ∈ U, hodographDenom ω x ≠ 0) :
    IsDirectYODESolOn ω J F ↔ IsHodographODESolOn ω U Y :=
  ⟨isHodographODESolOn_of_isDirectYODESolOn_of_inv hω hU hY_maps h_left hY_cont hdenom,
    fun hY ↦ isDirectYODESolOn_of_isHodographODESolOn_of_inv hω hJ hF_maps h_right hF_cont hY
      hY_deriv⟩

/-! ### 3. Turning Points, Monotone Inverse Existence, and Shock-Wave Truncation -/

/-- At any turning point `x₀ ∈ U` (`deriv Y x₀ = 0`) of a cleared-denominator hodograph solution
`Y`, the value `Y x₀` lies on the sonic curve $Y(x_0) = 4(\omega + 1)^2 x_0^{2\omega + 1}$. -/
theorem hodograph_turningPoint_eq_sonic {ω x₀ : ℝ} {U : Set ℝ} {Y : ℝ → ℝ}
    (hY : IsHodographClearedODESolOn ω U Y) (hx₀ : x₀ ∈ U) (hd : deriv Y x₀ = 0) :
    Y x₀ = 4 * (ω + 1) ^ 2 * x₀ ^ (2 * ω + 1) := by
  have heq := (hY x₀ hx₀).2
  rw [hd, mul_zero] at heq
  linarith

/-- Equivalent sonic-locus identity $\beta(\omega)^2 Y(x_0) = x_0^{2\omega + 1}$ at a turning point
`deriv Y x₀ = 0` when `ω ≠ -1`, matching the vanishing of the derivative coefficient in
`IsDirectYODESolOn`. -/
theorem hodograph_turningPoint_simBeta_sq {ω x₀ : ℝ} (hω : ω ≠ -1) {U : Set ℝ} {Y : ℝ → ℝ}
    (hY : IsHodographClearedODESolOn ω U Y) (hx₀ : x₀ ∈ U) (hd : deriv Y x₀ = 0) :
    simBeta ω ^ 2 * Y x₀ = x₀ ^ (2 * ω + 1) := by
  have h1 : ω + 1 ≠ 0 := by intro h; apply hω; linarith
  rw [hodograph_turningPoint_eq_sonic hY hx₀ hd, simBeta_apply]
  field_simp [h1]
  ring

/-- Existence of a continuous strictly antitone inverse `F` on `[Y x₂, Y x₁]` for any continuous
strictly antitone function `Y` on `[x₁, x₂]` (`x₁ < x₂`), mapping `(Y x₂, Y x₁)` into
`(x₁, x₂)`. -/
theorem exists_strictAntiOn_inverse_Icc {x₁ x₂ : ℝ} {Y : ℝ → ℝ} (hx : x₁ < x₂)
    (hY_cont : ContinuousOn Y (Set.Icc x₁ x₂)) (hY_anti : StrictAntiOn Y (Set.Icc x₁ x₂)) :
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Icc (Y x₂) (Y x₁)) ∧
      StrictAntiOn F (Set.Icc (Y x₂) (Y x₁)) ∧
      Set.MapsTo F (Set.Icc (Y x₂) (Y x₁)) (Set.Icc x₁ x₂) ∧
      Set.MapsTo F (Set.Ioo (Y x₂) (Y x₁)) (Set.Ioo x₁ x₂) ∧
      Set.LeftInvOn F Y (Set.Icc x₁ x₂) ∧
      Set.RightInvOn F Y (Set.Icc (Y x₂) (Y x₁)) ∧
      F (Y x₂) = x₂ ∧ F (Y x₁) = x₁ := by
  set I := Set.Icc x₁ x₂
  set J := Set.Icc (Y x₂) (Y x₁)
  have hx₁_mem : x₁ ∈ I := ⟨le_rfl, hx.le⟩
  have hx₂_mem : x₂ ∈ I := ⟨hx.le, le_rfl⟩
  have hsurj : Set.SurjOn Y I J := intermediate_value_Icc' hx.le hY_cont
  let F : ℝ → ℝ := Function.invFunOn Y I
  have hmaps : Set.MapsTo F J I := hsurj.mapsTo_invFunOn
  have hright : Set.RightInvOn F Y J := hsurj.rightInvOn_invFunOn
  have hleft : Set.LeftInvOn F Y I := hY_anti.injOn.leftInvOn_invFunOn
  have hFx₂ : F (Y x₂) = x₂ := hleft hx₂_mem
  have hFx₁ : F (Y x₁) = x₁ := hleft hx₁_mem
  have hF_anti : StrictAntiOn F J := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle
    push Not at hle
    have hY_le : Y (F y₂) ≤ Y (F y₁) := hY_anti.antitoneOn (hmaps hy₁) (hmaps hy₂) hle
    rw [hright hy₁, hright hy₂] at hY_le
    linarith
  have hmaps_open : Set.MapsTo F (Set.Ioo (Y x₂) (Y x₁)) (Set.Ioo x₁ x₂) := by
    intro y hy
    have hyJ : y ∈ J := ⟨hy.1.le, hy.2.le⟩
    have hy₂J : Y x₂ ∈ J := ⟨le_rfl, (hY_anti hx₁_mem hx₂_mem hx).le⟩
    have hy₁J : Y x₁ ∈ J := ⟨(hY_anti hx₁_mem hx₂_mem hx).le, le_rfl⟩
    exact ⟨hFx₁ ▸ hF_anti hyJ hy₁J hy.2, hFx₂ ▸ hF_anti hy₂J hyJ hy.1⟩
  have hF_cont : ContinuousOn F J := by
    intro y₀ hy₀
    rw [ContinuousWithinAt, tendsto_order]
    have hFy₀ : F y₀ ∈ I := hmaps hy₀
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hux₁ : u < x₁
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hux₁.trans_le (hmaps hy).1
      · push Not at hux₁
        have huI : u ∈ I := ⟨hux₁, hu.le.trans hFy₀.2⟩
        have hy₀_lt : y₀ < Y u := hright hy₀ ▸ hY_anti huI hFy₀ hu
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy₀_lt)] with y hyJ hy_lt
        by_contra hle
        push Not at hle
        have hY_le : Y u ≤ Y (F y) := hY_anti.antitoneOn (hmaps hyJ) huI hle
        rw [hright hyJ] at hY_le
        exact not_lt_of_ge hY_le hy_lt
    · by_cases hvx₂ : x₂ < v
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hmaps hy).2.trans_lt hvx₂
      · push Not at hvx₂
        have hvI : v ∈ I := ⟨hFy₀.1.trans hv.le, hvx₂⟩
        have hYv_lt : Y v < y₀ := hright hy₀ ▸ hY_anti hFy₀ hvI hv
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hYv_lt)] with y hyJ hy_gt
        by_contra hge
        push Not at hge
        have hY_le : Y (F y) ≤ Y v := hY_anti.antitoneOn hvI (hmaps hyJ) hge
        rw [hright hyJ] at hY_le
        exact not_lt_of_ge hY_le hy_gt
  exact ⟨F, hF_cont, hF_anti, hmaps, hmaps_open, hleft, hright, hFx₂, hFx₁⟩

/-- Existence of a global continuous strictly antitone inverse `F` on `[0, ∞)` decaying to `0` at
`+∞` for any continuous strictly antitone function `Y` on `(0, x₀]` (`0 < x₀`) satisfying
`Y x₀ = 0` and `Y(x) → +∞` as `x → 0⁺`. -/
theorem exists_strictAntiOn_inverse_Ioc_atTop {x₀ : ℝ} {Y : ℝ → ℝ} (hx₀ : 0 < x₀)
    (hY_cont : ContinuousOn Y (Set.Ioc 0 x₀)) (hY_anti : StrictAntiOn Y (Set.Ioc 0 x₀))
    (hYx₀ : Y x₀ = 0) (htend : Filter.Tendsto Y (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) :
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Ici 0) ∧
      StrictAntiOn F (Set.Ici 0) ∧
      Set.MapsTo F (Set.Ici 0) (Set.Ioc 0 x₀) ∧
      Set.MapsTo F (Set.Ioi 0) (Set.Ioo 0 x₀) ∧
      Set.LeftInvOn F Y (Set.Ioc 0 x₀) ∧
      Set.RightInvOn F Y (Set.Ici 0) ∧
      F 0 = x₀ ∧
      Filter.Tendsto F Filter.atTop (nhds 0) := by
  set I := Set.Ioc 0 x₀
  set J := Set.Ici (0 : ℝ)
  have hx₀_mem : x₀ ∈ I := ⟨hx₀, le_rfl⟩
  have hY_nonneg : ∀ x ∈ I, 0 ≤ Y x := fun x hx ↦
    hYx₀ ▸ hY_anti.antitoneOn hx hx₀_mem hx.2
  have hsurj : Set.SurjOn Y I J := by
    intro y (hy : 0 ≤ y)
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact ⟨x₀, hx₀_mem, hYx₀⟩
    · have hev : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), y < Y x ∧ x ∈ Set.Ioo 0 x₀ :=
        (htend.eventually_gt_atTop y).and (Ioo_mem_nhdsGT hx₀)
      rcases hev.exists with ⟨δ, hyδ, hδ_pos, hδ_lt⟩
      have hsub : Set.Icc δ x₀ ⊆ I := fun z hz ↦ ⟨hδ_pos.trans_le hz.1, hz.2⟩
      have hivt : y ∈ Y '' Set.Icc δ x₀ :=
        intermediate_value_Icc' hδ_lt.le (hY_cont.mono hsub) ⟨hYx₀ ▸ hy_pos.le, hyδ.le⟩
      rcases hivt with ⟨x, hx_mem, hYx⟩
      exact ⟨x, hsub hx_mem, hYx⟩
  let F : ℝ → ℝ := Function.invFunOn Y I
  have hmaps : Set.MapsTo F J I := hsurj.mapsTo_invFunOn
  have hright : Set.RightInvOn F Y J := hsurj.rightInvOn_invFunOn
  have hleft : Set.LeftInvOn F Y I := hY_anti.injOn.leftInvOn_invFunOn
  have hF0 : F 0 = x₀ := by rw [← hYx₀]; exact hleft hx₀_mem
  have hF_anti : StrictAntiOn F J := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle
    push Not at hle
    have hY_le : Y (F y₂) ≤ Y (F y₁) := hY_anti.antitoneOn (hmaps hy₁) (hmaps hy₂) hle
    rw [hright hy₁, hright hy₂] at hY_le
    linarith
  have hmaps_open : Set.MapsTo F (Set.Ioi 0) (Set.Ioo 0 x₀) := by
    intro y (hy : 0 < y)
    have hyJ : y ∈ J := hy.le
    exact ⟨(hmaps hyJ).1, hF0 ▸ hF_anti (le_refl (0 : ℝ)) hyJ hy⟩
  have hF_cont : ContinuousOn F J := by
    intro y₀ hy₀
    rw [ContinuousWithinAt, tendsto_order]
    have hFy₀ : F y₀ ∈ I := hmaps hy₀
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hu0 : u ≤ 0
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hu0.trans_lt (hmaps hy).1
      · push Not at hu0
        have huI : u ∈ I := ⟨hu0, hu.le.trans hFy₀.2⟩
        have hy₀_lt : y₀ < Y u := hright hy₀ ▸ hY_anti huI hFy₀ hu
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy₀_lt)] with y hyJ hy_lt
        by_contra hle
        push Not at hle
        have hY_le : Y u ≤ Y (F y) := hY_anti.antitoneOn (hmaps hyJ) huI hle
        rw [hright hyJ] at hY_le
        exact not_lt_of_ge hY_le hy_lt
    · by_cases hvx₀ : x₀ < v
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hmaps hy).2.trans_lt hvx₀
      · push Not at hvx₀
        have hvI : v ∈ I := ⟨lt_trans hFy₀.1 hv, hvx₀⟩
        have hYv_lt : Y v < y₀ := hright hy₀ ▸ hY_anti hFy₀ hvI hv
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hYv_lt)] with y hyJ hy_gt
        by_contra hge
        push Not at hge
        have hY_le : Y (F y) ≤ Y v := hY_anti.antitoneOn hvI (hmaps hyJ) hge
        rw [hright hyJ] at hY_le
        exact not_lt_of_ge hY_le hy_gt
  have hF_tend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
      exact hu.trans (hmaps hy).1
    · by_cases hvx₀ : x₀ < v
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
        exact (hmaps hy).2.trans_lt hvx₀
      · push Not at hvx₀
        have hvI : v ∈ I := ⟨hv, hvx₀⟩
        have hYv_nonneg : 0 ≤ Y v := hY_nonneg v hvI
        filter_upwards [Filter.eventually_gt_atTop (Y v)] with y hy_gt
        have hyJ : y ∈ J := hYv_nonneg.trans hy_gt.le
        by_contra hge
        push Not at hge
        have hY_le : Y (F y) ≤ Y v := hY_anti.antitoneOn hvI (hmaps hyJ) hge
        rw [hright hyJ] at hY_le
        exact not_lt_of_ge hY_le hy_gt
  exact ⟨F, hF_cont, hF_anti, hmaps, hmaps_open, hleft, hright, hF0, hF_tend⟩

/-- Truncated self-similar shock-wave temperature profile equal to `F (η ^ 2)` on the compact
support `η ^ 2 ≤ y₀` and extended by `0` ahead of the shock front `η ^ 2 > y₀`. -/
noncomputable def shockProfile (F : ℝ → ℝ) (y₀ η : ℝ) : ℝ :=
  if η ^ 2 ≤ y₀ then F (η ^ 2) else 0

/-- Explicit defining formula for `Papers.arxiv_1204_4386.shockProfile`. -/
theorem shockProfile_def (F : ℝ → ℝ) (y₀ : ℝ) :
    shockProfile F y₀ = fun η ↦ if η ^ 2 ≤ y₀ then F (η ^ 2) else 0 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.shockProfile`. -/
@[simp, grind =]
theorem shockProfile_apply (F : ℝ → ℝ) (y₀ η : ℝ) :
    shockProfile F y₀ η = if η ^ 2 ≤ y₀ then F (η ^ 2) else 0 := rfl

/-- Inside or on the shock front (`η ^ 2 ≤ y₀`), `shockProfile F y₀ η` equals `F (η ^ 2)`. -/
theorem shockProfile_eq_of_le {F : ℝ → ℝ} {y₀ η : ℝ} (h : η ^ 2 ≤ y₀) :
    shockProfile F y₀ η = F (η ^ 2) := by
  rw [shockProfile_apply]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Ahead of the shock front (`y₀ < η ^ 2`), `shockProfile F y₀ η` vanishes. -/
theorem shockProfile_eq_zero_of_gt {F : ℝ → ℝ} {y₀ η : ℝ} (h : y₀ < η ^ 2) :
    shockProfile F y₀ η = 0 := by
  rw [shockProfile_apply]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)

private lemma lt_sq_of_sqrt_lt {y₀ η : ℝ} (h : Real.sqrt y₀ < η) : y₀ < η ^ 2 := by
  rcases lt_or_ge y₀ 0 with hy₀ | hy₀
  · exact hy₀.trans_le (sq_nonneg η)
  · calc y₀ = Real.sqrt y₀ ^ 2 := (Real.sq_sqrt hy₀).symm
      _ < η ^ 2 := pow_lt_pow_left₀ h (Real.sqrt_nonneg y₀) two_ne_zero

/-- Continuity of `shockProfile F y₀` on `[0, √y₀]` when `0 ≤ y₀` and `F` is continuous on
`[0, y₀]`. -/
theorem continuousOn_shockProfile_Icc {F : ℝ → ℝ} {y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (hF : ContinuousOn F (Set.Icc 0 y₀)) :
    ContinuousOn (shockProfile F y₀) (Set.Icc 0 (Real.sqrt y₀)) := by
  have hmaps : Set.MapsTo (fun η : ℝ ↦ η ^ 2) (Set.Icc 0 (Real.sqrt y₀)) (Set.Icc 0 y₀) := by
    intro η hη
    refine ⟨sq_nonneg η, ?_⟩
    calc η ^ 2 ≤ Real.sqrt y₀ ^ 2 := pow_le_pow_left₀ hη.1 hη.2 2
      _ = y₀ := Real.sq_sqrt hy₀
  refine (hF.comp (continuous_pow 2).continuousOn hmaps).congr fun η hη ↦ ?_
  exact shockProfile_eq_of_le (hmaps hη).2

/-- Left-hand limit `shockProfile F y₀ η → F y₀` as `η → (√y₀)⁻` when `0 < y₀` and `F` is
continuous on `[0, y₀]`. -/
theorem shockProfile_tendsto_left {F : ℝ → ℝ} {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hF : ContinuousOn F (Set.Icc 0 y₀)) :
    Filter.Tendsto (shockProfile F y₀)
      (nhdsWithin (Real.sqrt y₀) (Set.Iio (Real.sqrt y₀))) (nhds (F y₀)) := by
  have hsqrt_pos : 0 < Real.sqrt y₀ := Real.sqrt_pos.mpr hy₀
  have hcont := continuousOn_shockProfile_Icc hy₀.le hF (Real.sqrt y₀) ⟨hsqrt_pos.le, le_rfl⟩
  have hval : shockProfile F y₀ (Real.sqrt y₀) = F y₀ := by
    rw [shockProfile_eq_of_le (Real.sq_sqrt hy₀.le).le, Real.sq_sqrt hy₀.le]
  rw [ContinuousWithinAt, hval] at hcont
  refine hcont.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsLT hsqrt_pos] with η hη
  exact ⟨hη.1.le, hη.2.le⟩

/-- Right-hand limit `shockProfile F y₀ η → 0` as `η → (√y₀)⁺`. -/
theorem shockProfile_tendsto_right (F : ℝ → ℝ) (y₀ : ℝ) :
    Filter.Tendsto (shockProfile F y₀)
      (nhdsWithin (Real.sqrt y₀) (Set.Ioi (Real.sqrt y₀))) (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : Real.sqrt y₀ < η)
  exact (shockProfile_eq_zero_of_gt (lt_sq_of_sqrt_lt hη)).symm

/-- Discontinuity of `shockProfile F y₀` at the shock front `√y₀` whenever `0 ≤ y₀` and
`F y₀ ≠ 0`. -/
theorem not_continuousAt_shockProfile {F : ℝ → ℝ} {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (hFy₀ : F y₀ ≠ 0) :
    ¬ ContinuousAt (shockProfile F y₀) (Real.sqrt y₀) := by
  intro hcont
  have hval : shockProfile F y₀ (Real.sqrt y₀) = F y₀ := by
    rw [shockProfile_eq_of_le (Real.sq_sqrt hy₀).le, Real.sq_sqrt hy₀]
  have ht1 : Filter.Tendsto (shockProfile F y₀)
      (nhdsWithin (Real.sqrt y₀) (Set.Ioi (Real.sqrt y₀))) (nhds (F y₀)) :=
    hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hFy₀ (tendsto_nhds_unique ht1 (shockProfile_tendsto_right F y₀))

/-- Finite jump discontinuity of `shockProfile F y₀` at `√y₀` when `0 < y₀`, `F` is continuous on
`[0, y₀]`, and `F y₀ ≠ 0`: the profile approaches `F y₀` from the left, `0` from the right, and
fails to be continuous at `√y₀`. -/
theorem shockProfile_jump_discontinuity {F : ℝ → ℝ} {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hF : ContinuousOn F (Set.Icc 0 y₀)) (hFy₀ : F y₀ ≠ 0) :
    Filter.Tendsto (shockProfile F y₀)
        (nhdsWithin (Real.sqrt y₀) (Set.Iio (Real.sqrt y₀))) (nhds (F y₀)) ∧
      Filter.Tendsto (shockProfile F y₀)
        (nhdsWithin (Real.sqrt y₀) (Set.Ioi (Real.sqrt y₀))) (nhds 0) ∧
      ¬ ContinuousAt (shockProfile F y₀) (Real.sqrt y₀) :=
  ⟨shockProfile_tendsto_left hy₀ hF, shockProfile_tendsto_right F y₀,
    not_continuousAt_shockProfile hy₀.le hFy₀⟩

/-- On the open inner region `(0, √y₀)`, `shockProfile F y₀` solves `IsDirectEtaODESolOn` whenever
`F` solves `IsDirectYODESolOn` on `(0, y₀)`. -/
theorem isDirectEtaODESolOn_shockProfile_inner {ω y₀ : ℝ} {F : ℝ → ℝ}
    (hF : IsDirectYODESolOn ω (Set.Ioo 0 y₀) F) :
    IsDirectEtaODESolOn ω (Set.Ioo 0 (Real.sqrt y₀)) (shockProfile F y₀) := by
  have himg : (fun η : ℝ ↦ η ^ 2) '' Set.Ioo 0 (Real.sqrt y₀) ⊆ Set.Ioo 0 y₀ := by
    rintro _ ⟨η, hη, rfl⟩
    have hy₀_pos : 0 < y₀ := by
      by_contra hnp
      push Not at hnp
      linarith [Real.sqrt_eq_zero_of_nonpos hnp, hη.1, hη.2]
    refine ⟨sq_pos_of_pos hη.1, ?_⟩
    calc η ^ 2 < Real.sqrt y₀ ^ 2 := pow_lt_pow_left₀ hη.2 hη.1.le two_ne_zero
      _ = y₀ := Real.sq_sqrt hy₀_pos.le
  have hcomp : IsDirectEtaODESolOn ω (Set.Ioo 0 (Real.sqrt y₀)) (fun η ↦ F (η ^ 2)) :=
    (isDirectEtaODESolOn_comp_sq_iff_isDirectYODESolOn Ioo_subset_Ioi_self F).mpr (hF.mono himg)
  refine hcomp.congr_of_isOpen isOpen_Ioo fun η hη ↦ ?_
  exact (shockProfile_eq_of_le (himg ⟨η, hη, rfl⟩).2.le).symm

/-- On the open outer region `(√y₀, ∞)` ahead of the shock front, `shockProfile F y₀` solves
`IsDirectEtaODESolOn` whenever `-(1 / 2 : ℝ) < ω`. -/
theorem isDirectEtaODESolOn_shockProfile_outer {ω : ℝ} (hω : -(1 / 2 : ℝ) < ω)
    (F : ℝ → ℝ) (y₀ : ℝ) :
    IsDirectEtaODESolOn ω (Set.Ioi (Real.sqrt y₀)) (shockProfile F y₀) := by
  refine (isDirectEtaODESolOn_zero hω (Set.Ioi (Real.sqrt y₀))).congr_of_isOpen isOpen_Ioi
    fun η (hη : Real.sqrt y₀ < η) ↦ ?_
  exact (shockProfile_eq_zero_of_gt (lt_sq_of_sqrt_lt hη)).symm

/-- Direct bridge from any solution `F` of `IsDirectYODESolOn` on `(fun η ↦ η ^ 2) '' I`
(`I ⊆ (0, ∞)`, `ω ≠ -1`) to a classical self-similar solution of the radial hyperbolic heat PDE
system `IsHyperbolicHeatSolOn`. -/
theorem isHyperbolicHeatSolOn_of_isDirectYODESolOn {ω : ℝ} (hω : ω ≠ -1)
    {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) {F : ℝ → ℝ}
    (hF : IsDirectYODESolOn ω ((fun η ↦ η ^ 2) '' I) F) :
    IsHyperbolicHeatSolOn ω (simEps ω)
      {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | simVar (simBeta ω) p ∈ I}
      (selfSimTemp (simAlpha ω) (simBeta ω) (fun η ↦ F (η ^ 2)))
      (selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (fun η ↦ F (η ^ 2)))) := by
  rw [isHyperbolicHeatSolOn_selfSim_iff_subset hω hI,
    isSelfSimODESolOn_coupledFlux_iff_isDirectEtaODESolOn hω,
    isDirectEtaODESolOn_comp_sq_iff_isDirectYODESolOn hI]
  exact hF

/-- For `-(1 / 2 : ℝ) < ω` and any solution `F` of `IsDirectYODESolOn ω (Set.Ioo 0 y₀) F`, the
self-similar fields generated by `shockProfile F y₀` and `coupledFlux ω (shockProfile F y₀)` solve
the dimensionless hyperbolic heat conduction PDE system `IsHyperbolicHeatSolOn` on both the inner
post-shock similarity cone `0 < η < √y₀` and the outer pre-shock similarity region `√y₀ < η`. -/
theorem isHyperbolicHeatSolOn_shockProfile_inner_and_outer {ω y₀ : ℝ}
    (hω : -(1 / 2 : ℝ) < ω) {F : ℝ → ℝ} (hF : IsDirectYODESolOn ω (Set.Ioo 0 y₀) F) :
    IsHyperbolicHeatSolOn ω (simEps ω)
        {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | simVar (simBeta ω) p ∈ Set.Ioo 0 (Real.sqrt y₀)}
        (selfSimTemp (simAlpha ω) (simBeta ω) (shockProfile F y₀))
        (selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (shockProfile F y₀))) ∧
      IsHyperbolicHeatSolOn ω (simEps ω)
        {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | simVar (simBeta ω) p ∈ Set.Ioi (Real.sqrt y₀)}
        (selfSimTemp (simAlpha ω) (simBeta ω) (shockProfile F y₀))
        (selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (shockProfile F y₀))) := by
  have hω_ne : ω ≠ -1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [isHyperbolicHeatSolOn_selfSim_iff_subset hω_ne Ioo_subset_Ioi_self,
      isSelfSimODESolOn_coupledFlux_iff_isDirectEtaODESolOn hω_ne]
    exact isDirectEtaODESolOn_shockProfile_inner hF
  · rw [isHyperbolicHeatSolOn_selfSim_iff_subset hω_ne (Ioi_subset_Ioi (Real.sqrt_nonneg y₀)),
      isSelfSimODESolOn_coupledFlux_iff_isDirectEtaODESolOn hω_ne]
    exact isDirectEtaODESolOn_shockProfile_outer hω F y₀

/-- Everywhere on `(0, ∞) × (0, ∞)` away from the shock-front locus `simVar (simBeta ω) p = √y₀`,
the self-similar temperature and coupled heat-flux fields associated with `shockProfile F y₀`
satisfy `IsHyperbolicHeatSolOn`. -/
theorem isHyperbolicHeatSolOn_shockProfile_ne_front {ω y₀ : ℝ}
    (hω : -(1 / 2 : ℝ) < ω) {F : ℝ → ℝ} (hF : IsDirectYODESolOn ω (Set.Ioo 0 y₀) F) :
    IsHyperbolicHeatSolOn ω (simEps ω)
      {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | simVar (simBeta ω) p ≠ Real.sqrt y₀}
      (selfSimTemp (simAlpha ω) (simBeta ω) (shockProfile F y₀))
      (selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (shockProfile F y₀))) := by
  rcases isHyperbolicHeatSolOn_shockProfile_inner_and_outer hω hF with ⟨hin, hout⟩
  rw [isHyperbolicHeatSolOn_iff] at hin hout ⊢
  rw [isFluxRelaxationSolOn_iff, isEnergyConservationSolOn_iff] at hin hout ⊢
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hη_pos : 0 < simVar (simBeta ω) p := by
      rw [simVar_apply]
      exact div_pos hp.1.1 (Real.rpow_pos_of_pos hp.1.2 _)
    rcases lt_or_gt_of_ne hp.2 with hlt | hgt
    · exact hin.1 p ⟨hp.1, hη_pos, hlt⟩
    · exact hout.1 p ⟨hp.1, hgt⟩
  · have hη_pos : 0 < simVar (simBeta ω) p := by
      rw [simVar_apply]
      exact div_pos hp.1.1 (Real.rpow_pos_of_pos hp.1.2 _)
    rcases lt_or_gt_of_ne hp.2 with hlt | hgt
    · exact hin.2 p ⟨hp.1, hη_pos, hlt⟩
    · exact hout.2 p ⟨hp.1, hgt⟩

end Papers.arxiv_1204_4386

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Borresen, D. Broomhead, "Desynchronizing
   Networks Using Phase Resetting", arXiv:1210.6467 (v2), https://arxiv.org/abs/1210.6467v2.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_1210_6467.TwoOscillator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Sections 4–5: Time-Delayed Shifted-Cubic Circle Maps and Coherence Order Parameter

Formalization of Sections 4 and 5 (`sec:TD`, `sec:sims`, `PLASub.tex:422-523`) of Borresen and
Broomhead, *"Desynchronizing Networks Using Phase Resetting"* (`arXiv:1210.6467v2`), covering:

1. **Time-delay stability reversal of the synchronous state** (`PLASub.tex:425-434`):
   `delay_single_pulse_advance`, `delay_two_pulse_multiplier_lt_one_at_one_fifth`.
2. **Shifted-cubic Hermite lift and continuous circle map** (`PLASub.tex:444-466`, `fig:Delay`):
   `delayCubicLift_zero`, `delayCubicLift_one`, `delayCubicLift_midpoint`,
   `hasDerivAt_delayCubicLift`, `hasDerivAt_delayCubicLift_midpoint`, `continuous_delayCircleMap`,
   `delayCircleMap_coe_eq`, `delayInteractionFn_half`, `delayInteractionFn_one_sub_tau`,
   `tendsto_delayInteractionFn_left_one_sub_tau`, `delayInteractionFn_zero_ne_zero`,
   `delayInteractionFn_one_ne_one`, `delayA_coeffs`, `delayB_coeffs`,
   `deriv_delayCubicLift_delayA_pos`, `deriv_delayCubicLift_delayB_pos`,
   `delayA_constant_term_ne_neg_tau`, `literal_delay_cubic_eval_zero_gt_half`.
3. **Coherence order parameter $P$** (`PLASub.tex:516-520`):
   `coherenceOrderParam_nonneg`, `coherenceOrderParam_le_one`,
   `coherenceOrderParam_eq_one_iff`, `coherenceOrderParam_lt_one_iff`,
   `coherenceOrderParam_splayed_eq_zero`.

## Main declarations

- `Papers.arxiv_1210_6467.delay_single_pulse_advance`,
  `Papers.arxiv_1210_6467.delay_two_pulse_multiplier_lt_one_at_one_fifth`
- `Papers.arxiv_1210_6467.delayCubicLift_midpoint`,
  `Papers.arxiv_1210_6467.hasDerivAt_delayCubicLift_midpoint`,
  `Papers.arxiv_1210_6467.continuous_delayCircleMap`,
  `Papers.arxiv_1210_6467.tendsto_delayInteractionFn_left_one_sub_tau`,
  `Papers.arxiv_1210_6467.delayInteractionFn_zero_ne_zero`,
  `Papers.arxiv_1210_6467.delayInteractionFn_one_ne_one`,
  `Papers.arxiv_1210_6467.delayA_coeffs`, `Papers.arxiv_1210_6467.delayB_coeffs`,
  `Papers.arxiv_1210_6467.delayA_constant_term_ne_neg_tau`,
  `Papers.arxiv_1210_6467.literal_delay_cubic_eval_zero_gt_half`
- `Papers.arxiv_1210_6467.coherenceOrderParam_eq_one_iff`,
  `Papers.arxiv_1210_6467.coherenceOrderParam_lt_one_iff`,
  `Papers.arxiv_1210_6467.coherenceOrderParam_splayed_eq_zero`

## Source correspondence & errata

- `PLASub.tex`: `sec:TD` (`422-466`, `fig:Delay`),
  `sec:sims` (`513-523`).
- See `README.md#formalization-notes` for the shifted constant term in `PLASub.tex:449`.
-/

public section

namespace Papers.arxiv_1210_6467

open PaperLib

/-! ### Section 4a: Delay-induced destabilization reversal near synchrony -/

/-- Under time delay `τ ∈ (0, 1/2)`, when two oscillators start with phase gap `δ ∈ (0, τ)`,
oscillator 2 crosses `1` before receiving oscillator 1's pulse at phase `τ - δ`, and
`interactionFn` advances oscillator 2 forward toward oscillator 1 (`PLASub.tex:428-433`). -/
theorem delay_single_pulse_advance {τ δ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hδ0 : 0 < δ) (hδτ : δ < τ) :
    τ - δ < interactionFn (τ - δ) :=
  lt_interactionFn_of_Ioo_zero_half ⟨by linarith, by linarith [hτ.2]⟩

/-- After both delayed pulses arrive for small gap `δ < τ`, the two-pulse return map
`δ ↦ f(τ + δ) - f(τ - δ) - δ` has linear multiplier `2 f'(τ) - 1` at `δ = 0`; at `τ = 1/5`
this multiplier lies strictly in `(0, 1)`, reversing the instability of the synchronous fixed
point `x = 0` (`PLASub.tex:426-433`). -/
theorem delay_two_pulse_multiplier_lt_one_at_one_fifth :
    HasDerivAt (fun δ ↦ interactionFn (1 / 5 + δ) - interactionFn (1 / 5 - δ) - δ)
      (2 * deriv interactionFn (1 / 5) - 1) 0 ∧
      0 < 2 * deriv interactionFn (1 / 5) - 1 ∧
      2 * deriv interactionFn (1 / 5) - 1 < 1 := by
  have hm : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdf : HasDerivAt interactionFn (deriv interactionFn (1 / 5)) (1 / 5) := by
    have h0 := hasDerivAt_interactionFn hm
    rwa [← h0.deriv] at h0
  have h1 : HasDerivAt (fun δ : ℝ ↦ interactionFn (1 / 5 + δ)) (deriv interactionFn (1 / 5)) 0 := by
    have hadd : HasDerivAt (fun δ : ℝ ↦ (1 / 5 : ℝ) + δ) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (1 / 5 : ℝ)
    have hdf' : HasDerivAt interactionFn (deriv interactionFn (1 / 5)) ((1 / 5 : ℝ) + 0) := by
      rwa [add_zero]
    have hcomp := HasDerivAt.comp (0 : ℝ) hdf' hadd
    simpa [Function.comp_def, mul_one] using hcomp
  have h2 : HasDerivAt (fun δ : ℝ ↦ interactionFn (1 / 5 - δ))
      (-deriv interactionFn (1 / 5)) 0 := by
    have hsub : HasDerivAt (fun δ : ℝ ↦ (1 / 5 : ℝ) - δ) (-1) 0 := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id (0 : ℝ)).neg.const_add (1 / 5 : ℝ))
    have hdf' : HasDerivAt interactionFn (deriv interactionFn (1 / 5)) ((1 / 5 : ℝ) - 0) := by
      rwa [sub_zero]
    have hcomp := HasDerivAt.comp (0 : ℝ) hdf' hsub
    simpa [Function.comp_def] using hcomp
  have hderiv : HasDerivAt (fun δ ↦ interactionFn (1 / 5 + δ) - interactionFn (1 / 5 - δ) - δ)
      (2 * deriv interactionFn (1 / 5) - 1) 0 := by
    have hraw := (h1.sub h2).sub (hasDerivAt_id (0 : ℝ))
    have hfun : (fun δ : ℝ ↦ interactionFn (1 / 5 + δ) - interactionFn (1 / 5 - δ) - δ) =
        ((fun δ : ℝ ↦ interactionFn (1 / 5 + δ)) - fun δ ↦ interactionFn (1 / 5 - δ)) - id :=
      rfl
    rw [hfun]
    convert hraw using 1
    ring
  have hval : deriv interactionFn (1 / 5) =
      (Real.exp 2 - 1) * (Real.exp 2 + 1) /
        (4 * (1 + (Real.exp 2 - 1) * (1 / 5 : ℝ)) *
          (Real.exp 2 - (Real.exp 2 - 1) * (1 / 5 : ℝ))) :=
    (hasDerivAt_interactionFn hm).deriv
  have he7 : (7 : ℝ) < Real.exp 2 := exp_two_gt_seven
  have he8 : Real.exp 2 < 8 := exp_two_lt_eight
  have hden : 0 < 4 * (1 + (Real.exp 2 - 1) * (1 / 5 : ℝ)) *
      (Real.exp 2 - (Real.exp 2 - 1) * (1 / 5 : ℝ)) := by nlinarith
  have hlt1 : deriv interactionFn (1 / 5) < 1 := by
    rw [hval, div_lt_one hden]; nlinarith
  have hgt_half : (1 / 2 : ℝ) < deriv interactionFn (1 / 5) := by
    rw [hval, lt_div_iff₀ hden]; nlinarith
  exact ⟨hderiv, by linarith, by linarith⟩

/-! ### Section 4b: Shifted-cubic Hermite lift and continuous circle map -/

private lemma delay_denom_ne_zero {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (1 / 2)) :
    (1 / 4 - τ ^ 2 : ℝ) ≠ 0 := by
  have : τ ^ 2 < 1 / 4 := by nlinarith [hτ.1, hτ.2]
  linarith

/-- Boundary value `g(0) = 0` for `delayCubicLift`. -/
@[simp]
theorem delayCubicLift_zero (τ β : ℝ) : delayCubicLift τ β 0 = 0 := by
  rw [delayCubicLift_def]; ring

/-- Boundary value `g(1) = 1` for `delayCubicLift`. -/
@[simp]
theorem delayCubicLift_one (τ β : ℝ) : delayCubicLift τ β 1 = 1 := by
  rw [delayCubicLift_def, delayCubicCoeffC_def]; ring

/-- Midpoint interpolation `g(1/2 + τ) = 1/2` for `delayCubicLift` when `τ ∈ (0, 1/2)`. -/
theorem delayCubicLift_midpoint {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (1 / 2)) (β : ℝ) :
    delayCubicLift τ β (1 / 2 + τ) = 1 / 2 := by
  have hd : (1 / 4 - τ ^ 2 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (delay_denom_ne_zero hτ)
  rw [delayCubicLift_def, delayCubicCoeffC_def, delayCubicCoeffA_def, delayCubicCoeffB_def]
  set d := (1 / 4 - τ ^ 2 : ℝ) ^ 2
  have hring : ∀ A B : ℝ,
      (A / d) * (1 / 2 + τ) ^ 3 + (B / d) * (1 / 2 + τ) ^ 2 + (1 - A / d - B / d) * (1 / 2 + τ) =
      (A * ((1 / 2 + τ) ^ 3 - (1 / 2 + τ)) +
        B * ((1 / 2 + τ) ^ 2 - (1 / 2 + τ))) / d + (1 / 2 + τ) := fun A B ↦ by ring
  rw [hring, div_add' _ _ _ hd, div_eq_iff hd]
  have hd_eq : d = (1 / 4 - τ ^ 2) ^ 2 := rfl
  rw [hd_eq]; ring

/-- Exact derivative of the cubic lift `delayCubicLift τ β`. -/
theorem hasDerivAt_delayCubicLift (τ β u : ℝ) :
    HasDerivAt (delayCubicLift τ β)
      (3 * delayCubicCoeffA τ β * u ^ 2 + 2 * delayCubicCoeffB τ β * u +
        delayCubicCoeffC τ β) u := by
  have hfun : delayCubicLift τ β = fun v ↦
      delayCubicCoeffA τ β * v ^ 3 + delayCubicCoeffB τ β * v ^ 2 +
        delayCubicCoeffC τ β * v := funext (delayCubicLift_def τ β)
  rw [hfun]
  have h1 := (hasDerivAt_pow 3 u).const_mul (delayCubicCoeffA τ β)
  have h2 := (hasDerivAt_pow 2 u).const_mul (delayCubicCoeffB τ β)
  have h3 := (hasDerivAt_id u).const_mul (delayCubicCoeffC τ β)
  convert (h1.add h2).add h3 using 1 <;> [ext v; skip] <;> [simp; (simp; ring)]

/-- Midpoint slope condition `g'(1/2 + τ) = β` for `delayCubicLift` when `τ ∈ (0, 1/2)`. -/
theorem hasDerivAt_delayCubicLift_midpoint {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (1 / 2)) (β : ℝ) :
    HasDerivAt (delayCubicLift τ β) β (1 / 2 + τ) := by
  have hd : (1 / 4 - τ ^ 2 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (delay_denom_ne_zero hτ)
  convert hasDerivAt_delayCubicLift τ β (1 / 2 + τ) using 1
  rw [delayCubicCoeffC_def, delayCubicCoeffA_def, delayCubicCoeffB_def]
  set d := (1 / 4 - τ ^ 2 : ℝ) ^ 2
  have hring : ∀ A B : ℝ,
      3 * (A / d) * (1 / 2 + τ) ^ 2 + 2 * (B / d) * (1 / 2 + τ) + (1 - A / d - B / d) =
      (A * (3 * (1 / 2 + τ) ^ 2 - 1) + B * (2 * (1 / 2 + τ) - 1)) / d + 1 := fun A B ↦ by ring
  rw [hring, div_add' _ _ _ hd, eq_comm, div_eq_iff hd]
  have hd_eq : d = (1 / 4 - τ ^ 2) ^ 2 := rfl
  rw [hd_eq]; ring

/-- `delayCircleMap τ β` is continuous on `UnitAddCircle`. -/
theorem continuous_delayCircleMap (τ β : ℝ) :
    Continuous (delayCircleMap τ β) := by
  have hfun : delayCircleMap τ β = fun z : UnitAddCircle ↦
      AddCircle.liftIco (1 : ℝ) 0 (fun u : ℝ ↦ (delayCubicLift τ β u : UnitAddCircle))
        (z + (τ : UnitAddCircle)) := funext (delayCircleMap_def τ β)
  rw [hfun]
  have hlift : Continuous (AddCircle.liftIco (1 : ℝ) 0
      (fun u : ℝ ↦ (delayCubicLift τ β u : UnitAddCircle))) := by
    refine AddCircle.liftIco_zero_continuous ?_ ?_
    · rw [delayCubicLift_zero, delayCubicLift_one]; simp [AddCircle.coe_period]
    · have hpoly : Continuous (delayCubicLift τ β) :=
        continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_delayCubicLift τ β u).continuousAt
      exact ((AddCircle.continuous_mk' (1 : ℝ)).comp hpoly).continuousOn
  exact hlift.comp (continuous_id.add continuous_const)

/-- Projection identity linking `delayCircleMap` and `delayInteractionFn`. -/
theorem delayCircleMap_coe_eq (τ β x : ℝ) :
    delayCircleMap τ β (x : UnitAddCircle) = (delayInteractionFn τ β x : UnitAddCircle) := by
  rw [delayCircleMap_def, delayInteractionFn_def, ← AddCircle.coe_add,
    ← AddCircle.coe_fract (x + τ),
    AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one (x + τ)⟩]

/-- Fixed-point property `delayInteractionFn τ β (1/2) = 1/2` for `τ ∈ (0, 1/2)`. -/
theorem delayInteractionFn_half {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (1 / 2)) (β : ℝ) :
    delayInteractionFn τ β (1 / 2) = 1 / 2 := by
  rw [delayInteractionFn_def, Int.fract_eq_self.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    delayCubicLift_midpoint hτ]

/-- Right-hand value `delayInteractionFn τ β (1 - τ) = 0` at the jump `x = 1 - τ`. -/
@[simp]
theorem delayInteractionFn_one_sub_tau (τ β : ℝ) :
    delayInteractionFn τ β (1 - τ) = 0 := by
  rw [delayInteractionFn_def, show (1 - τ) + τ = (1 : ℝ) by ring, Int.fract_one,
    delayCubicLift_zero]

/-- Left-hand limit `lim_{x → (1-τ)⁻} delayInteractionFn τ β x = 1`, witnessing the jump at
`x = 1 - τ`. -/
theorem tendsto_delayInteractionFn_left_one_sub_tau (τ β : ℝ) :
    Filter.Tendsto (delayInteractionFn τ β) (nhdsWithin (1 - τ) (Set.Iio (1 - τ))) (nhds 1) := by
  rw [show delayInteractionFn τ β = fun x ↦ delayCubicLift τ β (Int.fract (x + τ)) from
    funext (delayInteractionFn_def τ β)]
  have htend_g : Filter.Tendsto (delayCubicLift τ β) (nhds 1) (nhds 1) := by
    simpa [delayCubicLift_one] using (hasDerivAt_delayCubicLift τ β 1).continuousAt.tendsto
  have htend_shift : Filter.Tendsto (fun x : ℝ ↦ x + τ)
      (nhdsWithin (1 - τ) (Set.Iio (1 - τ))) (nhdsWithin (1 : ℝ) (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x (hx : x < 1 - τ) ↦ by
      change x + τ < 1; linarith⟩
    have hcont : ContinuousAt (fun x : ℝ ↦ x + τ) (1 - τ) := continuousAt_id.add continuousAt_const
    simpa [sub_add_cancel] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_fract : Filter.Tendsto Int.fract (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 1) := by
    simpa using tendsto_fract_left' (1 : ℤ)
  exact htend_g.comp (htend_fract.comp htend_shift)

/-- Non-fixedness of synchronous phase `0` when `delayCubicLift τ β τ ∈ (0, 1)`. -/
theorem delayInteractionFn_zero_ne_zero {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (1 / 2)) {β : ℝ}
    (hg : delayCubicLift τ β τ ∈ Set.Ioo 0 1) : delayInteractionFn τ β 0 ≠ 0 := by
  rw [delayInteractionFn_def, zero_add, Int.fract_eq_self.mpr ⟨hτ.1.le, by linarith [hτ.2]⟩]
  exact hg.1.ne'

/-- Non-fixedness of synchronous phase `1` when `delayCubicLift τ β τ ∈ (0, 1)`. -/
theorem delayInteractionFn_one_ne_one {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (1 / 2)) {β : ℝ}
    (hg : delayCubicLift τ β τ ∈ Set.Ioo 0 1) : delayInteractionFn τ β 1 ≠ 1 := by
  rw [delayInteractionFn_def, add_comm, Int.fract_add_one,
    Int.fract_eq_self.mpr ⟨hτ.1.le, by linarith [hτ.2]⟩]
  exact hg.2.ne

/-- Exact cubic coefficients and initial value for the first benchmark curve (`τ = 0.1, β = 0.5`,
left panel of `fig:Delay`). -/
theorem delayA_coeffs :
    delayCubicCoeffA (1 / 10) (1 / 2) = 175 / 72 ∧
      delayCubicCoeffB (1 / 10) (1 / 2) = -125 / 36 ∧
      delayCubicCoeffC (1 / 10) (1 / 2) = 49 / 24 ∧
      delayInteractionFn (1 / 10) (1 / 2) 0 = 11 / 64 := by
  have hA : delayCubicCoeffA (1 / 10) (1 / 2) = 175 / 72 := by rw [delayCubicCoeffA_def]; norm_num
  have hB : delayCubicCoeffB (1 / 10) (1 / 2) = -125 / 36 := by rw [delayCubicCoeffB_def]; norm_num
  have hC : delayCubicCoeffC (1 / 10) (1 / 2) = 49 / 24 := by
    rw [delayCubicCoeffC_def, hA, hB]; norm_num
  have h0 : delayInteractionFn (1 / 10) (1 / 2) 0 = 11 / 64 := by
    rw [delayInteractionFn_def, zero_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩,
      delayCubicLift_def, hA, hB, hC]; norm_num
  exact ⟨hA, hB, hC, h0⟩

/-- Exact cubic coefficients and initial value for the second benchmark curve (`τ = 0.05, β = 0.25`,
right panel of `fig:Delay`). -/
theorem delayB_coeffs :
    delayCubicCoeffA (1 / 20) (1 / 4) = 30500 / 9801 ∧
      delayCubicCoeffB (1 / 20) (1 / 4) = -45295 / 9801 ∧
      delayCubicCoeffC (1 / 20) (1 / 4) = 2236 / 891 ∧
      delayInteractionFn (1 / 20) (1 / 4) 0 = 8963 / 78408 := by
  have hA : delayCubicCoeffA (1 / 20) (1 / 4) = 30500 / 9801 := by
    rw [delayCubicCoeffA_def]; norm_num
  have hB : delayCubicCoeffB (1 / 20) (1 / 4) = -45295 / 9801 := by
    rw [delayCubicCoeffB_def]; norm_num
  have hC : delayCubicCoeffC (1 / 20) (1 / 4) = 2236 / 891 := by
    rw [delayCubicCoeffC_def, hA, hB]; norm_num
  have h0 : delayInteractionFn (1 / 20) (1 / 4) 0 = 8963 / 78408 := by
    rw [delayInteractionFn_def, zero_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩,
      delayCubicLift_def, hA, hB, hC]; norm_num
  exact ⟨hA, hB, hC, h0⟩

/-- Strict monotonicity of the first benchmark delay lift (`τ = 0.1, β = 0.5`) on `ℝ`. -/
theorem deriv_delayCubicLift_delayA_pos (u : ℝ) :
    0 < deriv (delayCubicLift (1 / 10) (1 / 2)) u := by
  rw [(hasDerivAt_delayCubicLift (1 / 10) (1 / 2) u).deriv,
    delayA_coeffs.1, delayA_coeffs.2.1, delayA_coeffs.2.2.1]
  nlinarith [sq_nonneg (u - 10 / 21)]

/-- Strict monotonicity of the second benchmark delay lift (`τ = 0.05, β = 0.25`) on `ℝ`. -/
theorem deriv_delayCubicLift_delayB_pos (u : ℝ) :
    0 < deriv (delayCubicLift (1 / 20) (1 / 4)) u := by
  rw [(hasDerivAt_delayCubicLift (1 / 20) (1 / 4) u).deriv,
    delayB_coeffs.1, delayB_coeffs.2.1, delayB_coeffs.2.2.1]
  nlinarith [sq_nonneg (u - 45295 / 91500)]

/-- Constant-term source discrepancy (`PLASub.tex:449`): for `τ = 1/10, β = 1/2`,
`delayInteractionFn (1/10) (1/2) 0 = 11/64 ≠ Int.fract (-(1/10)) = 9/10`. -/
theorem delayA_constant_term_ne_neg_tau :
    delayInteractionFn (1 / 10) (1 / 2) 0 ≠ Int.fract (-(1 / 10 : ℝ)) := by
  rw [delayA_coeffs.2.2.2, Int.fract_neg (by norm_num [Int.fract_eq_self]),
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- General source discrepancy (`PLASub.tex:449`): for any coefficients `a, b, c` and any
`τ ∈ (0, 1/2)`, evaluating `a x³ + b x² + c x - τ mod 1` at `x = 0` gives `1 - τ > 1/2`,
incompatible with the `fig:Delay` curves (`f(0) < 1/2`). -/
theorem literal_delay_cubic_eval_zero_gt_half (a b c : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Int.fract (a * (0 : ℝ) ^ 3 + b * (0 : ℝ) ^ 2 + c * 0 - τ) = 1 - τ ∧
      1 / 2 < Int.fract (a * (0 : ℝ) ^ 3 + b * (0 : ℝ) ^ 2 + c * 0 - τ) := by
  have hfract : Int.fract τ = τ := Int.fract_eq_self.mpr ⟨hτ.1.le, by linarith [hτ.2]⟩
  have hne : Int.fract τ ≠ 0 := by rw [hfract]; exact hτ.1.ne'
  have heq : Int.fract (a * (0 : ℝ) ^ 3 + b * (0 : ℝ) ^ 2 + c * 0 - τ) = 1 - τ := by
    simp [Int.fract_neg hne, hfract]
  exact ⟨heq, by rw [heq]; linarith [hτ.2]⟩

/-! ### Section 5: Coherence order parameter $P$ -/

/-- The coherence order parameter `coherenceOrderParam N x` is nonnegative. -/
theorem coherenceOrderParam_nonneg (N : ℕ) (x : Fin N → ℝ) :
    0 ≤ coherenceOrderParam N x := by
  rw [coherenceOrderParam_def]; exact Dynamics.kuramotoOrderParam_nonneg N _

/-- The coherence order parameter `coherenceOrderParam N x` is at most `1`. -/
theorem coherenceOrderParam_le_one (N : ℕ) (x : Fin N → ℝ) :
    coherenceOrderParam N x ≤ 1 := by
  rw [coherenceOrderParam_def]; exact Dynamics.kuramotoOrderParam_le_one N _

private lemma complex_norm_sum_eq_card_iff_const {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : ∀ k : Fin N, ‖z k‖ = 1) : ‖∑ k : Fin N, z k‖ = N ↔ ∀ j k : Fin N, z j = z k := by
  refine ⟨fun hnorm ↦ ?_, fun hconst ↦ ?_⟩
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmean : ∀ j : Fin N, (N : ℝ) • z j = ∑ k : Fin N, z k := by
      intro j
      have hsplit : ∑ k : Fin N, z k = z j + ∑ k ∈ Finset.univ.erase j, z k :=
        (Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)).symm
      have hsum_erase : ∑ k ∈ Finset.univ.erase j, ‖z k‖ = (N : ℝ) - 1 := by
        simp [hz, Finset.card_erase_of_mem (Finset.mem_univ j), Nat.cast_sub hN]
      have htri1 := norm_add_le (z j) (∑ k ∈ Finset.univ.erase j, z k)
      have htri2 := norm_sum_le (Finset.univ.erase j) z
      have hnorm_rem : ‖∑ k ∈ Finset.univ.erase j, z k‖ = (N : ℝ) - 1 := by
        rw [← hsplit, hnorm, hz j] at htri1; linarith
      have hnorm_add : ‖z j + ∑ k ∈ Finset.univ.erase j, z k‖ =
          ‖z j‖ + ‖∑ k ∈ Finset.univ.erase j, z k‖ := by
        rw [← hsplit, hnorm, hz j, hnorm_rem]; ring
      have hray := norm_add_eq_iff_real.mp hnorm_add
      rw [hz j, hnorm_rem, one_smul] at hray
      have hadd := congrArg (· + z j) hray
      dsimp at hadd
      rw [hsplit]
      calc (N : ℝ) • z j = ((N : ℝ) - 1) • z j + z j := by
            rw [sub_smul, one_smul, sub_add_cancel]
        _ = (∑ k ∈ Finset.univ.erase j, z k) + z j := by
            simpa [Complex.real_smul] using hadd
        _ = z j + ∑ k ∈ Finset.univ.erase j, z k := add_comm _ _
    intro j k
    exact smul_right_injective ℂ hN0 ((hmean j).trans (hmean k).symm)
  · have h0 : Fin N := ⟨0, hN⟩
    have hsum : ∑ k : Fin N, z k = N • z h0 := by
      rw [Finset.sum_congr rfl fun k _ ↦ hconst k h0, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hsum, nsmul_eq_mul, norm_mul, Complex.norm_natCast, hz h0, mul_one]

private lemma exp_two_pi_I_eq_iff (x y : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) ↔
      (x : UnitAddCircle) = (y : UnitAddCircle) := by
  have h1 : Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (x : ℂ) := by
    push_cast; ring
  have h2 : Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (y : ℂ) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hreal : x - y = n := by
      exact_mod_cast mul_left_cancel₀ hpi (by linear_combination hn :
        (2 * Real.pi * Complex.I : ℂ) * ((x : ℂ) - (y : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (n : ℂ))
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp [hreal]⟩
  · intro hxy
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hxy
    obtain ⟨n, hn⟩ := hxy
    have hsub : (x : ℂ) - (y : ℂ) = (n : ℂ) := by
      exact_mod_cast (by simpa [zsmul_eq_mul] using hn.symm : x - y = n)
    exact ⟨n, by linear_combination (2 * Real.pi * Complex.I : ℂ) * hsub⟩

/-- For `N > 0`, `coherenceOrderParam N x = 1` iff the oscillator phases modulo `1` are
synchronized (`PLASub.tex:519`). -/
theorem coherenceOrderParam_eq_one_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    coherenceOrderParam N x = 1 ↔
      Dynamics.IsSynchronized (fun k : Fin N ↦ (x k : UnitAddCircle)) := by
  rw [coherenceOrderParam_def, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNpos.le,
    inv_mul_eq_one₀ hNpos.ne', eq_comm,
    complex_norm_sum_eq_card_iff_const hN _ (fun k ↦ by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _),
    Dynamics.isSynchronized_def]
  exact forall₂_congr fun j k ↦ exp_two_pi_I_eq_iff (x j) (x k)

/-- For `N > 0`, `0 ≤ coherenceOrderParam N x < 1` iff the oscillator phases modulo `1` are not
synchronized (`PLASub.tex:519-520`). -/
theorem coherenceOrderParam_lt_one_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    coherenceOrderParam N x < 1 ↔
      ¬ Dynamics.IsSynchronized (fun k : Fin N ↦ (x k : UnitAddCircle)) := by
  rw [← coherenceOrderParam_eq_one_iff hN x]
  exact ⟨fun h heq ↦ h.ne heq, fun hne ↦ lt_of_le_of_ne (coherenceOrderParam_le_one N x) hne⟩

/-- On any uniformly splayed state `x k = k / N` (`N ≥ 2`), `coherenceOrderParam` vanishes by the
geometric sum of `N`-th roots of unity. -/
theorem coherenceOrderParam_splayed_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    coherenceOrderParam N (fun k : Fin N ↦ (k.val : ℝ) / N) = 0 := by
  rw [coherenceOrderParam_def, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
  set ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / N : ℝ) : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (∑ k : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * ((k.val : ℝ) / N) : ℝ) : ℂ))) =
      ∑ k ∈ Finset.range N, ζ ^ k := by
    have hterm : ∀ k : Fin N,
        Complex.exp (Complex.I * ((2 * Real.pi * ((k.val : ℝ) / N) : ℝ) : ℂ)) = ζ ^ k.val :=
      fun k ↦ by
        rw [show Complex.I * ((2 * Real.pi * ((k.val : ℝ) / N) : ℝ) : ℂ) =
          (k.val : ℕ) * (Complex.I * ((2 * Real.pi / N : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_nat_mul]
    simp_rw [hterm]; exact Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) N
  have hζ_pow : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul, show (N : ℕ) * (Complex.I * ((2 * Real.pi / N : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I by push_cast; field_simp [hN0], Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * Real.pi * Complex.I : ℂ) * ((1 : ℂ) / N) =
        (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
      calc (2 * Real.pi * Complex.I : ℂ) * ((1 : ℂ) / N) =
            Complex.I * ((2 * Real.pi / N : ℝ) : ℂ) := by push_cast; ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := mul_comm _ _
    have hm_real : (m : ℝ) = 1 / (N : ℝ) :=
      Complex.ofReal_injective (by simpa using (mul_left_cancel₀ hpi hmul).symm)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hm_pos : 0 < m := by exact_mod_cast (by rw [hm_real]; positivity : (0 : ℝ) < m)
    have hm_lt : m < 1 := by
      exact_mod_cast (by rw [hm_real, div_lt_one (by linarith)]; linarith : (m : ℝ) < 1)
    omega
  have hgeom : ∑ k ∈ Finset.range N, ζ ^ k = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul ζ N, hζ_pow, sub_self])).resolve_right
      (sub_ne_zero.mpr hζ_ne)
  rw [hsum, hgeom, mul_zero, norm_zero]

end Papers.arxiv_1210_6467

end

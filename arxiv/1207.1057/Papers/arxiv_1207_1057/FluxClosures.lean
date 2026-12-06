module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Kitavtsev, "Coarsening rates for the
   dynamics of slipping droplets", arXiv:1207.1057, https://arxiv.org/abs/1207.1057, DOI:
   https://doi.org/10.1017/S0956792513000314. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1207_1057.ReducedODEs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lubrication Mass Conservation and Asymptotic Flux Closures

This file formalizes the mass-conservation laws for the weak-slip, no-slip, and intermediate-slip
lubrication PDEs and the asymptotic contact-line pressure jump and interior droplet velocity
closures from Sections 1 and 2 of Georgy Kitavtsev, "Coarsening rates for the dynamics of slipping
droplets" (`arXiv:1207.1057`), under standard Lean axioms.

## Main declarations

* `integral_const_of_isWeakSlipSolution`, `integral_const_of_isNoSlipSolution`,
  `integral_const_of_isIntermediateSlipSolution`: conservation of total film mass
  $(1/L) \int_0^L h(x, t)\,dx$ under zero-flux boundary conditions and $C^1$-dominated
  regularity.
* `contactLinePressureJump_eq`: asymptotic pressure jump across the contact-line layer in terms
  of `contactLineIntegral / Real.sqrt σ`, the contact-line speed, and the far-field precursor
  flux.
* `plFlux_eq_closure_of_pressureJumps`: derivation of the implicit and explicit precursor-layer
  flux closures from a linear precursor pressure profile and contact-line pressure jumps.
* `interiorDropletVelocity_eq_fluxSum`, `interiorDropletVelocity_eq_reducedODEXRHS`,
  `interiorDropletVelocity_eq_reducedODEXRHS_of_matching`: derivation of the leading-order
  interior droplet velocity formula from the droplet-core force balance, contact-line matching,
  pressure jumps, and precursor flux closures.

## Source correspondence

* Eq. (1.10): `integral_const_of_isWeakSlipSolution`, `integral_const_of_isNoSlipSolution`,
  `integral_const_of_isIntermediateSlipSolution`.
* Eq. (2.5b), (2.15): `contactLinePressureJump_eq`.
* Eq. (2.11), (2.26), (2.28): `plFlux_eq_closure_of_pressureJumps`.
* Eq. (2.18), (2.25), (2.27), (2.30): `interiorDropletVelocity_eq_fluxSum`,
  `interiorDropletVelocity_eq_reducedODEXRHS`,
  `interiorDropletVelocity_eq_reducedODEXRHS_of_matching`.

## Formalization Notes

No additional notes beyond those documented in `Papers/arxiv_1207_1057/Models.lean`. Note that
`contactLinePressureJump_eq` retains the explicit `1 / Real.sqrt σ` scaling from
`integral_univ_contactLineProfile` (Appendix A sets $\sigma = 1$), and the mass-conservation
theorems follow the $[0, L]$ domain convention of `Models.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

open scoped Interval

namespace Papers.arxiv_1207_1057

/-! ### Section 1: Mass conservation for weak-slip, no-slip, and intermediate-slip PDEs -/

section MassConservation

private lemma continuousOn_integral_of_continuousOn {L T : ℝ} (hL : 0 < L) {h : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, h x t) (Set.Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hcont_ioc : ContinuousOn (fun t => ∫ x in Set.Ioc 0 L, h x t) (Set.Icc 0 T) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ => C) (s := Set.Icc 0 T) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · intro t ht
      have hxt : ContinuousOn (fun x => h x t) (Set.Icc 0 L) :=
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, ht⟩)
      exact (hxt.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro t ht
      exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
        hC (x, t) ⟨Set.Ioc_subset_Icc_self hx, ht⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨Set.Ioc_subset_Icc_self hx, ht⟩)
  exact hcont_ioc.congr fun t _ => intervalIntegral.integral_of_le hL.le

private lemma integral_const_of_fluxEq {L T : ℝ} (hL : 0 < L) {h flux : ℝ → ℝ → ℝ}
    (hflux_eq : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
      ∃ ht flux_x, HasDerivAt (fun s => h x s) ht t ∧
        HasDerivAt (fun y => flux y t) flux_x x ∧ ht = -flux_x)
    (hbc : ∀ t ∈ Set.Ioo 0 T, flux 0 t = 0 ∧ flux L t = 0)
    (hcont_h : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hcont_flux : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x => flux x t) (Set.Icc 0 L))
    (hbound : ∃ bound : ℝ → ℝ, IntervalIntegrable bound MeasureTheory.volume 0 L ∧
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ‖deriv (fun s => h x s) t‖ ≤ bound x) :
    ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      (1 / L) * ∫ x in (0 : ℝ)..L, h x t₁ = (1 / L) * ∫ x in (0 : ℝ)..L, h x t₂ := by
  let M : ℝ → ℝ := fun t => (1 / L) * ∫ x in (0 : ℝ)..L, h x t
  have hM_cont : ContinuousOn M (Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_integral_of_continuousOn hL hcont_h)
  have hslice : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x => h x t) (Set.Icc 0 L) := fun t ht =>
    hcont_h.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, ht⟩)
  have h_ae_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 L → x ∈ Set.Ioo 0 L := by
    rw [Set.uIoc_of_le hL.le]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ L := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with x hx hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  have hM_deriv : ∀ t₀ ∈ Set.Ioo 0 T, HasDerivAt M 0 t₀ := by
    intro t₀ ht₀
    obtain ⟨bound, hbound_int, hbound_le⟩ := hbound
    have hs : Set.Ioo 0 T ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
    have hF_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun x => h x t) (volume.restrict (Set.uIoc 0 L)) := by
      filter_upwards [hs] with t ht
      rw [Set.uIoc_of_le hL.le]
      have hxt := (hslice t (Set.Ioo_subset_Icc_self ht)).mono Set.Ioc_subset_Icc_self
      exact hxt.aestronglyMeasurable measurableSet_Ioc
    have hF_int : IntervalIntegrable (fun x => h x t₀) volume 0 L :=
      (hslice t₀ (Set.Ioo_subset_Icc_self ht₀)).intervalIntegrable_of_Icc hL.le
    have hF'_meas : AEStronglyMeasurable (fun x => deriv (fun s => h x s) t₀)
        (volume.restrict (Set.uIoc 0 L)) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (sub_pos.mpr ht₀.2)
      let g : ℕ → ℝ → ℝ := fun n x =>
        ((n + N₀ + 1 : ℕ) : ℝ) * (h x (t₀ + 1 / ((n + N₀ + 1 : ℕ) : ℝ)) - h x t₀)
      have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.uIoc 0 L)) := by
        intro n
        have hδ_pos : (0 : ℝ) < 1 / ((n + N₀ + 1 : ℕ) : ℝ) := by positivity
        have hδ_le : (1 : ℝ) / ((n + N₀ + 1 : ℕ) : ℝ) ≤ 1 / ((N₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have ht1 : t₀ + 1 / ((n + N₀ + 1 : ℕ) : ℝ) ∈ Set.Icc 0 T :=
          ⟨by linarith [ht₀.1], by linarith [hδ_le, hN₀]⟩
        have hg_cont : ContinuousOn (g n) (Set.Icc 0 L) :=
          continuousOn_const.mul ((hslice _ ht1).sub (hslice t₀ (Set.Ioo_subset_Icc_self ht₀)))
        rw [Set.uIoc_of_le hL.le]
        exact (hg_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hg_meas ?_
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [h_ae_diff] with x hxm hmem
      obtain ⟨_, _, hht, _, _⟩ := hflux_eq x (hxm hmem) t₀ ht₀
      have hslope : Tendsto (fun δ : ℝ => δ⁻¹ * (h x (t₀ + δ) - h x t₀)) (𝓝[≠] 0)
          (𝓝 (deriv (fun s => h x s) t₀)) := by
        have hadd : Tendsto (fun δ : ℝ => t₀ + δ) (𝓝[≠] 0) (𝓝[≠] t₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun δ : ℝ => t₀ + δ) (𝓝[≠] 0) (𝓝 (t₀ + 0)) :=
              (tendsto_const_nhds (x := t₀)).add (tendsto_id.mono_left nhdsWithin_le_nhds)
            simpa only [add_zero] using h0
          · filter_upwards [self_mem_nhdsWithin] with δ hδ
            exact add_ne_left.mpr hδ
        have hcomp := (hasDerivAt_iff_tendsto_slope.mp hht).comp hadd
        rw [hht.deriv]
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ _
        simp [slope_def_module, smul_eq_mul, add_sub_cancel_left]
      have hδ_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + N₀ + 1 : ℕ) : ℝ))
          Filter.atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => ne_of_gt (by positivity))
        have h_add : Tendsto (fun n : ℕ => ((n + N₀ + 1 : ℕ) : ℝ))
            Filter.atTop Filter.atTop :=
          tendsto_atTop_mono (fun n => by push_cast; linarith) tendsto_natCast_atTop_atTop
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_add
      refine (hslope.comp hδ_tend).congr fun n => ?_
      simp [g, one_div]
    have h_diff_int : IntervalIntegrable (fun x => deriv (fun s => h x s) t₀) volume 0 L ∧
        HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, h x t)
          (∫ x in (0 : ℝ)..L, deriv (fun s => h x s) t₀) t₀ :=
      intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t x => h x t) (F' := fun t x => deriv (fun s => h x s) t)
        hs hF_meas hF_int hF'_meas
        (h_ae_diff.mono fun x hx hmem t ht => hbound_le x (hx hmem) t ht) hbound_int
        (h_ae_diff.mono fun x hx hmem t ht => by
          obtain ⟨_, _, hht, _, _⟩ := hflux_eq x (hx hmem) t ht
          simpa [hht.deriv] using hht)
    have h_int_zero : ∫ x in (0 : ℝ)..L, deriv (fun s => h x s) t₀ = 0 := by
      have h_ftc : ∫ x in (0 : ℝ)..L, -deriv (fun s => h x s) t₀ =
          flux L t₀ - flux 0 t₀ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun x => flux x t₀) (f' := fun x => -deriv (fun s => h x s) t₀)
          hL.le (hcont_flux t₀ ht₀)
          (fun x hx => by
            obtain ⟨_, flux_x, hht, hfx, heq⟩ := hflux_eq x hx t₀ ht₀
            have hderiv_eq : -deriv (fun s => h x s) t₀ = flux_x := by
              rw [hht.deriv]
              linarith
            rwa [hderiv_eq])
          h_diff_int.1.neg
      rw [(hbc t₀ ht₀).1, (hbc t₀ ht₀).2, sub_self, intervalIntegral.integral_neg, neg_eq_zero]
        at h_ftc
      exact h_ftc
    have hderiv_M := h_diff_int.2.const_mul (1 / L)
    rw [h_int_zero, mul_zero] at hderiv_M
    exact hderiv_M
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) hlt
      (hM_cont.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2))
      (fun t ht => hM_deriv t ⟨lt_of_le_of_lt ht₁.1 ht.1, lt_of_lt_of_le ht.2 ht₂.2⟩)
    have hsub : M t₂ - M t₁ = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) hgt
      (hM_cont.mono (Set.Icc_subset_Icc ht₂.1 ht₁.2))
      (fun t ht => hM_deriv t ⟨lt_of_le_of_lt ht₂.1 ht.1, lt_of_lt_of_le ht.2 ht₁.2⟩)
    have hsub : M t₁ - M t₂ = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith

private lemma differentiableAt_disjoiningPressure {ε u : ℝ} (hu : u ≠ 0) :
    DifferentiableAt ℝ (disjoiningPressure ε) u := by
  have h3 : DifferentiableAt ℝ (fun x : ℝ => ε ^ 2 / x ^ 3) u :=
    (differentiableAt_const _).div (differentiableAt_id.pow 3) (pow_ne_zero 3 hu)
  have h4 : DifferentiableAt ℝ (fun x : ℝ => ε ^ 3 / x ^ 4) u :=
    (differentiableAt_const _).div (differentiableAt_id.pow 4) (pow_ne_zero 4 hu)
  exact h3.sub h4

private lemma hasDerivAt_pressure_zero {σ ε : ℝ} {h : ℝ → ℝ} {x : ℝ}
    (hhpos : 0 < h x) (hhx : HasDerivAt h 0 x)
    (hhxxx : HasDerivAt (fun y => deriv (deriv h) y) 0 x) :
    HasDerivAt (fun y => σ * deriv (deriv h) y - disjoiningPressure ε (h y)) 0 x := by
  have h1 : HasDerivAt (fun y => σ * deriv (deriv h) y) (σ * 0) x := hhxxx.const_mul σ
  have h2 : HasDerivAt (fun y => disjoiningPressure ε (h y))
      (deriv (disjoiningPressure ε) (h x) * 0) x :=
    (differentiableAt_disjoiningPressure hhpos.ne').hasDerivAt.comp x hhx
  convert h1.sub h2 using 1
  ring

/-- Conservation of total film mass $(1/L) \int_0^L h(x, t)\,dx$ for classical $C^1$-dominated
solutions of the weak-slip lubrication equation with zero-flux boundary conditions and positive
boundary height. -/
theorem integral_const_of_isWeakSlipSolution {σ ε b L T : ℝ} (hL : 0 < L)
    {h : ℝ → ℝ → ℝ} (hsol : IsWeakSlipSolution σ ε b L T h)
    (hcont_h : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hpos_bc : ∀ t ∈ Set.Ioo 0 T, 0 < h 0 t ∧ 0 < h L t)
    (hcont_flux : ∀ t ∈ Set.Ioo 0 T, ContinuousOn
      (fun x => weakSlipMobility b (h x t) *
        deriv (fun z =>
          σ * deriv (fun w => deriv (fun r => h r t) w) z -
            disjoiningPressure ε (h z t)) x)
      (Set.Icc 0 L))
    (hbound : ∃ bound : ℝ → ℝ, IntervalIntegrable bound MeasureTheory.volume 0 L ∧
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ‖deriv (fun s => h x s) t‖ ≤ bound x) :
    ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      (1 / L) * ∫ x in (0 : ℝ)..L, h x t₁ = (1 / L) * ∫ x in (0 : ℝ)..L, h x t₂ := by
  let flux : ℝ → ℝ → ℝ := fun x t =>
    weakSlipMobility b (h x t) *
      deriv (fun z =>
        σ * deriv (fun w => deriv (fun r => h r t) w) z -
          disjoiningPressure ε (h z t)) x
  obtain ⟨hInt, hBC⟩ := (isWeakSlipSolution_iff σ ε b L T h).mp hsol
  refine integral_const_of_fluxEq hL (flux := flux) ?_ ?_ hcont_h hcont_flux hbound
  · intro x hx t ht
    obtain ⟨_, ht', _, _, _, flux_x, hht, _, _, _, hfx, heq⟩ := hInt x hx t ht
    exact ⟨ht', flux_x, hht, hfx, heq⟩
  · intro t ht
    obtain ⟨h0_pos, hL_pos⟩ := hpos_bc t ht
    obtain ⟨hx0, hxL, hxxx0, hxxxL⟩ := hBC t ht
    have hp0 : HasDerivAt (fun z =>
        σ * deriv (fun w => deriv (fun r => h r t) w) z -
          disjoiningPressure ε (h z t)) 0 0 :=
      hasDerivAt_pressure_zero h0_pos hx0 hxxx0
    have hpL : HasDerivAt (fun z =>
        σ * deriv (fun w => deriv (fun r => h r t) w) z -
          disjoiningPressure ε (h z t)) 0 L :=
      hasDerivAt_pressure_zero hL_pos hxL hxxxL
    refine ⟨?_, ?_⟩
    · simp only [flux, hp0.deriv, mul_zero]
    · simp only [flux, hpL.deriv, mul_zero]

/-- Conservation of total film mass $(1/L) \int_0^L h(x, t)\,dx$ for classical $C^1$-dominated
solutions of the no-slip lubrication equation with zero-flux boundary conditions and positive
boundary height. -/
theorem integral_const_of_isNoSlipSolution {ε L T : ℝ} (hL : 0 < L)
    {h : ℝ → ℝ → ℝ} (hsol : IsNoSlipSolution ε L T h)
    (hcont_h : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hpos_bc : ∀ t ∈ Set.Ioo 0 T, 0 < h 0 t ∧ 0 < h L t)
    (hcont_flux : ∀ t ∈ Set.Ioo 0 T, ContinuousOn
      (fun x => (h x t) ^ 3 *
        deriv (fun z =>
          deriv (fun w => deriv (fun r => h r t) w) z -
            disjoiningPressure ε (h z t)) x)
      (Set.Icc 0 L))
    (hbound : ∃ bound : ℝ → ℝ, IntervalIntegrable bound MeasureTheory.volume 0 L ∧
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ‖deriv (fun s => h x s) t‖ ≤ bound x) :
    ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      (1 / L) * ∫ x in (0 : ℝ)..L, h x t₁ = (1 / L) * ∫ x in (0 : ℝ)..L, h x t₂ := by
  have hweak : IsWeakSlipSolution 1 ε 0 L T h :=
    (isWeakSlipSolution_zero_iff_isNoSlipSolution ε L T h).mpr hsol
  refine integral_const_of_isWeakSlipSolution hL hweak hcont_h hpos_bc ?_ hbound
  simpa [weakSlipMobility_def] using hcont_flux

/-- Conservation of total film mass $(1/L) \int_0^L h(x, t)\,dx$ for classical $C^1$-dominated
solutions of the intermediate-slip lubrication equation with zero-flux boundary conditions and
positive boundary height. -/
theorem integral_const_of_isIntermediateSlipSolution {ε L T : ℝ} (hL : 0 < L)
    {h : ℝ → ℝ → ℝ} (hsol : IsIntermediateSlipSolution ε L T h)
    (hcont_h : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hpos_bc : ∀ t ∈ Set.Ioo 0 T, 0 < h 0 t ∧ 0 < h L t)
    (hcont_flux : ∀ t ∈ Set.Ioo 0 T, ContinuousOn
      (fun x => (h x t) ^ 2 *
        deriv (fun z =>
          deriv (fun w => deriv (fun r => h r t) w) z -
            disjoiningPressure ε (h z t)) x)
      (Set.Icc 0 L))
    (hbound : ∃ bound : ℝ → ℝ, IntervalIntegrable bound MeasureTheory.volume 0 L ∧
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ‖deriv (fun s => h x s) t‖ ≤ bound x) :
    ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      (1 / L) * ∫ x in (0 : ℝ)..L, h x t₁ = (1 / L) * ∫ x in (0 : ℝ)..L, h x t₂ := by
  let flux : ℝ → ℝ → ℝ := fun x t =>
    (h x t) ^ 2 *
      deriv (fun z =>
        deriv (fun w => deriv (fun r => h r t) w) z -
          disjoiningPressure ε (h z t)) x
  obtain ⟨hInt, hBC⟩ := (isIntermediateSlipSolution_iff ε L T h).mp hsol
  refine integral_const_of_fluxEq hL (flux := flux) ?_ ?_ hcont_h hcont_flux hbound
  · intro x hx t ht
    obtain ⟨_, ht', _, _, _, flux_x, hht, _, _, _, hfx, heq⟩ := hInt x hx t ht
    exact ⟨ht', flux_x, hht, hfx, heq⟩
  · intro t ht
    obtain ⟨h0_pos, hL_pos⟩ := hpos_bc t ht
    obtain ⟨hx0, hxL, hxxx0, hxxxL⟩ := hBC t ht
    have hp0 : HasDerivAt (fun z =>
        deriv (fun w => deriv (fun r => h r t) w) z -
          disjoiningPressure ε (h z t)) 0 0 := by
      simpa only [one_mul] using
        hasDerivAt_pressure_zero (σ := 1) (h := fun y => h y t) h0_pos hx0 hxxx0
    have hpL : HasDerivAt (fun z =>
        deriv (fun w => deriv (fun r => h r t) w) z -
          disjoiningPressure ε (h z t)) 0 L := by
      simpa only [one_mul] using
        hasDerivAt_pressure_zero (σ := 1) (h := fun y => h y t) hL_pos hxL hxxxL
    refine ⟨?_, ?_⟩
    · simp only [flux, hp0.deriv, mul_zero]
    · simp only [flux, hpL.deriv, mul_zero]

end MassConservation

/-! ### Section 2: Contact-line pressure jump and interior droplet velocity closure -/

section AsymptoticClosures

/-- Asymptotic pressure jump across the contact-line region: integrating the first-order
Fredholm solvability relation $P_0'(z) = (\nu / H_1(z)) (H_1(z) U_1'(z))'$ over $\mathbb{R}$
with $U_1(z) = -(1 - 1 / H_1(z)) v + \mathrm{sgn} \cdot J_{2,\infty} / H_1(z)$ yields
$P_{\mathrm{top}} - P_{\mathrm{bot}} = -\nu (I / \sqrt{\sigma}) (v + \mathrm{sgn} \cdot
J_{2,\infty})$. -/
theorem contactLinePressureJump_eq {σ ν v sgn J₂inf P_bot P_top : ℝ} (hσ : 0 < σ)
    {H₁ U₁ P₀ : ℝ → ℝ}
    (hH₁_gt : ∀ z, 1 < H₁ z) (hH₁_mono : ∀ z, 0 < deriv H₁ z)
    (hH₁_d1 : ∀ z, DifferentiableAt ℝ H₁ z)
    (hH₁_d2 : ∀ z, HasDerivAt (deriv H₁) (deriv intermolecularPotential (H₁ z) / σ) z)
    (hH₁_bot : Tendsto H₁ atBot (𝓝 1)) (hH₁_top : Tendsto H₁ atTop atTop)
    (hD_bot : Tendsto (deriv H₁) atBot (𝓝 0))
    (hU₁ : ∀ z, U₁ z = -(1 - 1 / H₁ z) * v + sgn * J₂inf / H₁ z)
    (hP₀_deriv : ∀ z, HasDerivAt P₀ ((ν / H₁ z) * deriv (fun w => H₁ w * deriv U₁ w) z) z)
    (hP₀_bot : Tendsto P₀ atBot (𝓝 P_bot)) (hP₀_top : Tendsto P₀ atTop (𝓝 P_top)) :
    P_top - P_bot = -ν * (contactLineIntegral / Real.sqrt σ) * (v + sgn * J₂inf) := by
  have hH₁_pos : ∀ z, 0 < H₁ z := fun z => zero_lt_one.trans (hH₁_gt z)
  have hU₁_eq : U₁ = fun w => -v + (v + sgn * J₂inf) / H₁ w := by
    ext w
    rw [hU₁ w]
    ring
  have hU₁_deriv : ∀ w, deriv U₁ w = -(v + sgn * J₂inf) * deriv H₁ w / (H₁ w) ^ 2 := by
    intro w
    have hdiv : HasDerivAt (fun x => (v + sgn * J₂inf) / H₁ x)
        (-(v + sgn * J₂inf) * deriv H₁ w / (H₁ w) ^ 2) w := by
      convert (hasDerivAt_const w (v + sgn * J₂inf)).div (hH₁_d1 w).hasDerivAt
        (hH₁_pos w).ne' using 1
      ring
    have hfull : HasDerivAt U₁ (-(v + sgn * J₂inf) * deriv H₁ w / (H₁ w) ^ 2) w := by
      rw [hU₁_eq]
      convert (hasDerivAt_const w (-v)).add hdiv using 1
      ring
    exact hfull.deriv
  have hHU_eq : (fun w => H₁ w * deriv U₁ w) =
      fun w => -(v + sgn * J₂inf) * (deriv H₁ w / H₁ w) := by
    ext w
    rw [hU₁_deriv w]
    have hne : H₁ w ≠ 0 := (hH₁_pos w).ne'
    field_simp
  have hintegrand_eq : ∀ z, (ν / H₁ z) * deriv (fun w => H₁ w * deriv U₁ w) z =
      (-ν * (v + sgn * J₂inf)) * ((1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z) := by
    intro z
    rw [hHU_eq]
    have hq : DifferentiableAt ℝ (fun w => deriv H₁ w / H₁ w) z :=
      ((hH₁_d2 z).differentiableAt).div (hH₁_d1 z) (hH₁_pos z).ne'
    have hd : HasDerivAt (fun w => -(v + sgn * J₂inf) * (deriv H₁ w / H₁ w))
        (-(v + sgn * J₂inf) * deriv (fun w => deriv H₁ w / H₁ w) z) z :=
      hq.hasDerivAt.const_mul (-(v + sgn * J₂inf))
    rw [hd.deriv]
    ring
  have hint_profile :
      ∫ z : ℝ, (1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z =
        contactLineIntegral / Real.sqrt σ :=
    integral_univ_contactLineProfile hσ hH₁_gt hH₁_mono hH₁_d1 hH₁_d2 hH₁_bot hH₁_top hD_bot
  have hprof_int :
      Integrable (fun z : ℝ => (1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z) := by
    by_contra hnot
    have h0 : ∫ z : ℝ, (1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z = 0 :=
      MeasureTheory.integral_undef hnot
    rw [hint_profile, contactLineIntegral_eq] at h0
    have hpos_val : 0 < ((3 + Real.sqrt 3) / 35) / Real.sqrt σ := by positivity
    exact hpos_val.ne' h0
  have hP₀_int : Integrable (fun z => (ν / H₁ z) * deriv (fun w => H₁ w * deriv U₁ w) z) := by
    simpa only [← hintegrand_eq] using hprof_int.const_mul (-ν * (v + sgn * J₂inf))
  have hftc : ∫ z : ℝ, (ν / H₁ z) * deriv (fun w => H₁ w * deriv U₁ w) z = P_top - P_bot :=
    MeasureTheory.integral_of_hasDerivAt_of_tendsto hP₀_deriv hP₀_int hP₀_bot hP₀_top
  rw [← hftc]
  simp_rw [hintegrand_eq]
  rw [MeasureTheory.integral_const_mul, hint_profile]
  ring

/-- Derivation of the precursor-layer flux closure from a linear pressure gradient
$p_{\mathrm{PL}}'(x) = J / \beta$ on $[a, b]$ of length $d = b - a \neq 0$ and the two
contact-line pressure jumps at the ends of the precursor layer. Returns both the implicit and
explicit flux representations. -/
theorem plFlux_eq_closure_of_pressureJumps
    {J β P_left P_right ν cI v_left v_right a b d : ℝ} {p_PL : ℝ → ℝ}
    (hβ : β ≠ 0) (hd : d ≠ 0) (hd_eq : d = b - a)
    (hdenom : d + 2 * ν * cI * β ≠ 0)
    (hp_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt p_PL (J / β) x)
    (hjump_left : P_left - p_PL a = -ν * cI * (J + v_left))
    (hjump_right : P_right - p_PL b = -ν * cI * (-J - v_right)) :
    J = β * (P_right - P_left - 2 * ν * cI * J - ν * cI * (v_right + v_left)) / d ∧
      J = β * (P_right - P_left - ν * cI * (v_right + v_left)) / (d + 2 * ν * cI * β) := by
  have hftc : p_PL b - p_PL a = ∫ _ in a..b, (J / β) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hp_deriv
      continuousOn_const.intervalIntegrable).symm
  rw [intervalIntegral.integral_const, smul_eq_mul, ← hd_eq] at hftc
  have hpa : p_PL a = P_left + ν * cI * (J + v_left) := by linarith
  have hpb : p_PL b = P_right - ν * cI * (J + v_right) := by linarith
  have hdiff : d * (J / β) = P_right - P_left - 2 * ν * cI * J - ν * cI * (v_right + v_left) := by
    calc
      d * (J / β) = p_PL b - p_PL a := hftc.symm
      _ = P_right - P_left - 2 * ν * cI * J - ν * cI * (v_right + v_left) := by
        rw [hpa, hpb]
        ring
  have himp : J = β * (P_right - P_left - 2 * ν * cI * J - ν * cI * (v_right + v_left)) / d := by
    rw [← hdiff]
    field_simp
  exact ⟨himp, (fluxClosure_iff hd hdenom).mp himp⟩

/-- Algebraic derivation of the interior droplet velocity closure
$v_C = -(I \beta \nu) / (2 R_C + 2 I \beta \nu) \cdot (J_R + J_L)$ from the droplet-core force
balance, the contact-line matching relations, and the left and right contact-line pressure jumps. -/
theorem interiorDropletVelocity_eq_fluxSum
    {σ ν β cI R_C H10 slopeL slopeR PL_inf PC PR_inf JL JR vC : ℝ}
    (hβ : β ≠ 0) (hdenom : 2 * R_C + 2 * cI * β * ν ≠ 0)
    (hforce : 2 * vC * R_C / β = -(σ * slopeR - σ * slopeL))
    (hmcL : σ * slopeL = PL_inf - PC * H10)
    (hmcR : σ * slopeR = PR_inf - PC * H10)
    (hjumpL : PC - PL_inf = -ν * cI * (-JL - vC))
    (hjumpR : PC - PR_inf = -ν * cI * (JR + vC)) :
    vC = -(cI * β * ν) / (2 * R_C + 2 * cI * β * ν) * (JR + JL) := by
  have h1 : 2 * vC * R_C = -(σ * slopeR - σ * slopeL) * β := by
    calc
      2 * vC * R_C = (2 * vC * R_C / β) * β := by field_simp
      _ = -(σ * slopeR - σ * slopeL) * β := by rw [hforce]
  rw [hmcL, hmcR] at h1
  have hdiff : -(PR_inf - PC * H10 - (PL_inf - PC * H10)) = (PC - PR_inf) - (PC - PL_inf) := by
    ring
  rw [hdiff, hjumpR, hjumpL] at h1
  have h2 : vC * (2 * R_C + 2 * cI * β * ν) = -(cI * β * ν) * (JR + JL) := by
    calc
      vC * (2 * R_C + 2 * cI * β * ν) = 2 * vC * R_C + 2 * vC * cI * β * ν := by ring
      _ = (-ν * cI * (JR + vC) - -ν * cI * (-JL - vC)) * β + 2 * vC * cI * β * ν := by rw [h1]
      _ = -(cI * β * ν) * (JR + JL) := by ring
  rw [eq_div_of_mul_eq hdenom h2]
  ring

/-- Substitution of $R_C = 1 / (P_C \sqrt{3\sigma})$ and the explicit precursor-layer flux
formulas into the interior droplet velocity flux-sum identity recovers `reducedODEXRHS`. -/
theorem interiorDropletVelocity_eq_reducedODEXRHS
    {σ ν β cI R_C dL dR PL PC PR JL JR vL vC vR : ℝ}
    (hσ : 0 < σ) (hν : ν ≠ 0) (hβ : β ≠ 0) (hcI : cI ≠ 0) (hPC : PC ≠ 0)
    (hdenomL : dL + 2 * ν * cI * β ≠ 0) (hdenomR : dR + 2 * ν * cI * β ≠ 0)
    (hdenomC : 2 * R_C + 2 * cI * β * ν ≠ 0)
    (hRC : R_C = 1 / (PC * Real.sqrt (3 * σ)))
    (hvC : vC = -(cI * β * ν) / (2 * R_C + 2 * cI * β * ν) * (JR + JL))
    (hJL : JL = β * (PC - PL - ν * cI * (vC + vL)) / (dL + 2 * ν * cI * β))
    (hJR : JR = β * (PR - PC - ν * cI * (vR + vC)) / (dR + 2 * ν * cI * β)) :
    vC = reducedODEXRHS σ ν β cI dL dR PL PC PR vL vC vR := by
  have hsqrt : Real.sqrt (3 * σ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hdL_eq : dL + 2 * ν * cI * β = (cI * ν * β) * (dL / (cI * ν * β) + 2) := by
    field_simp
  have hdR_eq : dR + 2 * ν * cI * β = (cI * ν * β) * (dR / (cI * ν * β) + 2) := by
    field_simp
  have hC_eq : 2 * (1 / (PC * Real.sqrt (3 * σ))) + 2 * cI * β * ν =
      (β / PC) * (2 / (Real.sqrt (3 * σ) * β) + 2 * cI * ν * PC) := by
    field_simp
  have hdL_scaled : dL / (cI * ν * β) + 2 ≠ 0 := by
    intro h0
    apply hdenomL
    rw [hdL_eq, h0, mul_zero]
  have hdR_scaled : dR / (cI * ν * β) + 2 ≠ 0 := by
    intro h0
    apply hdenomR
    rw [hdR_eq, h0, mul_zero]
  have hC_scaled : 2 / (Real.sqrt (3 * σ) * β) + 2 * cI * ν * PC ≠ 0 := by
    intro h0
    apply hdenomC
    rw [hRC, hC_eq, h0, mul_zero]
  calc
    vC = -(cI * β * ν) / (2 * R_C + 2 * cI * β * ν) * (JR + JL) := hvC
    _ = -(cI * β * ν) / ((β / PC) * (2 / (Real.sqrt (3 * σ) * β) + 2 * cI * ν * PC)) *
          (β * (PR - PC - ν * cI * (vR + vC)) / ((cI * ν * β) * (dR / (cI * ν * β) + 2)) +
           β * (PC - PL - ν * cI * (vC + vL)) / ((cI * ν * β) * (dL / (cI * ν * β) + 2))) := by
          rw [hRC, hC_eq, hJR, hJL, hdR_eq, hdL_eq]
    _ = reducedODEXRHS σ ν β cI dL dR PL PC PR vL vC vR := by
          rw [reducedODEXRHS_def]
          field_simp

/-- End-to-end derivation of the reduced ODE interior velocity equation from the droplet-core
force balance, contact-line matching, contact-line pressure jumps, capillary pressure radius law,
and implicit precursor-layer flux closures. -/
theorem interiorDropletVelocity_eq_reducedODEXRHS_of_matching
    {σ ν β cI R_C H10 slopeL slopeR PL_inf PR_inf dL dR PL PC PR JL JR vL vC vR : ℝ}
    (hσ : 0 < σ) (hν : ν ≠ 0) (hβ : β ≠ 0) (hcI : cI ≠ 0) (hPC : PC ≠ 0)
    (hdL : dL ≠ 0) (hdR : dR ≠ 0)
    (hdenomL : dL + 2 * ν * cI * β ≠ 0) (hdenomR : dR + 2 * ν * cI * β ≠ 0)
    (hdenomC : 2 * R_C + 2 * cI * β * ν ≠ 0)
    (hRC : R_C = 1 / (PC * Real.sqrt (3 * σ)))
    (hforce : 2 * vC * R_C / β = -(σ * slopeR - σ * slopeL))
    (hmcL : σ * slopeL = PL_inf - PC * H10)
    (hmcR : σ * slopeR = PR_inf - PC * H10)
    (hjumpL : PC - PL_inf = -ν * cI * (-JL - vC))
    (hjumpR : PC - PR_inf = -ν * cI * (JR + vC))
    (hJL : JL = β * (PC - PL - 2 * ν * cI * JL - ν * cI * (vC + vL)) / dL)
    (hJR : JR = β * (PR - PC - 2 * ν * cI * JR - ν * cI * (vR + vC)) / dR) :
    vC = reducedODEXRHS σ ν β cI dL dR PL PC PR vL vC vR := by
  have hvC : vC = -(cI * β * ν) / (2 * R_C + 2 * cI * β * ν) * (JR + JL) :=
    interiorDropletVelocity_eq_fluxSum hβ hdenomC hforce hmcL hmcR hjumpL hjumpR
  have hJL' : JL = β * (PC - PL - ν * cI * (vC + vL)) / (dL + 2 * ν * cI * β) :=
    (fluxClosure_iff hdL hdenomL).mp hJL
  have hJR' : JR = β * (PR - PC - ν * cI * (vR + vC)) / (dR + 2 * ν * cI * β) :=
    (fluxClosure_iff hdR hdenomR).mp hJR
  exact interiorDropletVelocity_eq_reducedODEXRHS hσ hν hβ hcI hPC hdenomL hdenomR hdenomC
    hRC hvC hJL' hJR'

end AsymptoticClosures

end Papers.arxiv_1207_1057

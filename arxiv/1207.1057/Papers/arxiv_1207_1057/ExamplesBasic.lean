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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1207_1057.ContinuumLaw

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coarsening Rates: General Inversion, Power-Law, and Exponential Distributions

This module formalizes the inversion of the continuum coarsening law and the exact and
asymptotic coarsening rates for power-law and exponential initial distance distributions from
Section 4(a)–(b) of Georgy Kitavtsev, *Coarsening rates for the dynamics of slipping droplets*
(`arXiv:1207.1057`), under standard Lean axioms.

## Main declarations

- `coarseningTimeCRL_at_base`, `coarseningTimeCRL_eq_sub`, `coarseningTimeCRL_continuousOn`,
  `coarseningTimeCRL_strictMonoOn`, `tendsto_coarseningTimeCRL_atTop`,
  `existsUnique_coarseningTimeCRL_eq`: general monotonicity, continuity, divergence, and
  invertibility of the continuum coarsening law `T(d)` for positive continuous survival fractions.
- `coarseningInverseDist`, `coarseningRate`, `coarseningInverseDist_spec`,
  `coarseningInverseDist_eq_of_eq`, `tendsto_coarseningInverseDist_atTop`,
  `tendsto_coarseningRate_atTop_zero`: canonical inverse characteristic distance `d(t)` and
  coarsening rate `n(t) = n(d(t))`, together with uniqueness, positivity, and long-time decay.
- `powerLawDensity`, `powerLawSurvival`, `integral_Ioi_powerLawDensity`,
  `survivalFraction_powerLawDensity`, `coarseningTimeCRL_powerLawSurvival_one`,
  `coarseningTimeCRL_powerLawSurvival_ne_one`, `coarseningTimeCRL_powerLawSurvival_as_n`,
  `coarseningRate_powerLawSurvival_one`, `isEquivalent_coarseningRate_powerLaw_lt_one`,
  `isEquivalent_coarseningRate_powerLaw_gt_one`: normalized power-law density and survival
  fraction, exact coarsening times, exact law for `\alpha = 1`, and algebraic vs. exponential
  large-time coarsening asymptotics for `0 < \alpha < 1` and `1 < \alpha`.
- `expDensity`, `expSurvival`, `integral_Ioi_expDensity`, `survivalFraction_expDensity`,
  `coarseningTimeCRL_expSurvival`, `coarseningTimeCRL_expSurvival_as_n`,
  `isEquivalent_coarseningRate_exp`: exponential initial distance distribution, exact coarsening
  time, and large-time exponential coarsening asymptotics.

## Source correspondence

- Section 3, eq. (3.13)–(3.14): `coarseningTimeCRL_continuousOn`,
  `coarseningTimeCRL_strictMonoOn`, `existsUnique_coarseningTimeCRL_eq`, `coarseningInverseDist`,
  `coarseningRate`.
- Section 4(a), eq. (4.1)–(4.5):
  `powerLawDensity`, `powerLawSurvival`, `coarseningTimeCRL_powerLawSurvival_ne_one`,
  `coarseningTimeCRL_powerLawSurvival_one`, `coarseningRate_powerLawSurvival_one`,
  `isEquivalent_coarseningRate_powerLaw_lt_one`, `isEquivalent_coarseningRate_powerLaw_gt_one`.
- Section 4(b), eq. (4.6): `expDensity`, `expSurvival`, `coarseningTimeCRL_expSurvival`,
  `isEquivalent_coarseningRate_exp`.

## Formalization Notes

- Section 4(a), eq. (4.1) writes `f(x) = A^\alpha / x^{1+\alpha}`, omitting the normalization factor
  `\alpha` needed for `\int_A^\infty f(x)\,dx = 1`. Here `powerLawDensity` uses the repaired
  density `\alpha A^\alpha / x^{1+\alpha}` for `x \ge A`.
- In Section 4(a), the unlabelled formula for `T(n)` with `\alpha \ne 1` reverses both signs inside
  the outer parentheses relative to eq. (4.3), yielding negative values for `n \in (0, 1)` when
  `\alpha > 1`. Here `coarseningTimeCRL_powerLawSurvival_as_n` gives the repaired expression.
- Section 4(a), eq. (4.5) (for `\alpha > 1`) and Section 4(b), eq. (4.6) omit the multiplicative
  asymptotic prefactors `\exp(-1/(\alpha - 1))` and `\exp(-1)`, respectively; both prefactors are
  retained in `isEquivalent_coarseningRate_powerLaw_gt_one` and `isEquivalent_coarseningRate_exp`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_1207_1057

/-! ## General inversion of the continuum coarsening law -/

/-- For a survival fraction `n` equal to `1` on `[0, d₀]`, the continuum coarsening time vanishes
at the threshold distance `d₀`. -/
theorem coarseningTimeCRL_at_base (B : ℝ) {n : ℝ → ℝ} {d₀ : ℝ}
    (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1) :
    coarseningTimeCRL B n d₀ = 0 := by
  have hnd₀ : n d₀ = 1 := hn_base d₀ ⟨hd₀, le_rfl⟩
  have hint : ∫ x in (0 : ℝ)..d₀, n x * Real.log (n x / n d₀) = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..d₀, n x * Real.log (n x / n d₀) =
        ∫ _ in (0 : ℝ)..d₀, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hd₀] at hx
      rw [hn_base x hx, hnd₀, div_self one_ne_zero, Real.log_one, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [coarseningTimeCRL_def, hint, mul_zero]

/-- Decomposition of the continuum coarsening law on `[0, d]` into `∫ n log n` and
`log (n d) * ∫ n` for positive continuous survival fractions. -/
theorem coarseningTimeCRL_eq_sub (B : ℝ) {n : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hn_pos : ∀ x ∈ Icc 0 d, 0 < n x) (hn_cont : ContinuousOn n (Icc 0 d)) :
    coarseningTimeCRL B n d =
      (1 / B) * ((∫ x in (0 : ℝ)..d, n x * Real.log (n x)) -
        Real.log (n d) * ∫ x in (0 : ℝ)..d, n x) := by
  rw [coarseningTimeCRL_def]
  congr 1
  have hnd : 0 < n d := hn_pos d ⟨hd, le_rfl⟩
  have h1 : IntervalIntegrable (fun x ↦ n x * Real.log (n x)) volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
    have hc : ContinuousOn (fun x ↦ n x * Real.log (n x)) (Icc 0 d) :=
      hn_cont.mul (hn_cont.log fun x hx ↦ (hn_pos x hx).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntervalIntegrable (fun x ↦ Real.log (n d) * n x) volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
    exact (continuousOn_const.mul hn_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcongr : ∫ x in (0 : ℝ)..d, n x * Real.log (n x / n d) =
      ∫ x in (0 : ℝ)..d, (n x * Real.log (n x) - Real.log (n d) * n x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hd] at hx
    rw [Real.log_div (hn_pos x hx).ne' hnd.ne']
    ring
  rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]

private theorem continuousOn_intervalIntegral_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun d ↦ ∫ x in (0 : ℝ)..d, g x) (Ici 0) := by
  let gC : ℝ → ℝ := fun x ↦ g (max 0 x)
  have hgC : Continuous gC :=
    hg.comp_continuous (continuous_const.max continuous_id) fun x ↦ le_max_left 0 x
  have hG : Continuous (fun d ↦ ∫ x in (0 : ℝ)..d, gC x) :=
    Differentiable.continuous fun d ↦
      (intervalIntegral.integral_hasDerivAt_right (hgC.intervalIntegrable 0 d)
        hgC.aestronglyMeasurable.stronglyMeasurableAtFilter hgC.continuousAt).differentiableAt
  refine hG.continuousOn.congr fun d (hd : 0 ≤ d) ↦ ?_
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hd] at hx
  dsimp only [gC]
  rw [max_eq_right hx.1]

/-- Continuity of the continuum coarsening law `T(d)` on `[d₀, ∞)` for a positive continuous
survival fraction on `[0, ∞)`. -/
theorem coarseningTimeCRL_continuousOn (B : ℝ) {n : ℝ → ℝ} {d₀ : ℝ}
    (hd₀ : 0 ≤ d₀) (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0)) :
    ContinuousOn (coarseningTimeCRL B n) (Ici d₀) := by
  have hsub : Ici d₀ ⊆ Ici 0 := Ici_subset_Ici.mpr hd₀
  have h1 : ContinuousOn (fun d ↦ ∫ x in (0 : ℝ)..d, n x * Real.log (n x)) (Ici 0) :=
    continuousOn_intervalIntegral_zero
      (hn_cont.mul (hn_cont.log fun x (hx : 0 ≤ x) ↦ (hn_pos x hx).ne'))
  have h2 : ContinuousOn (fun d ↦ Real.log (n d)) (Ici 0) :=
    hn_cont.log fun x (hx : 0 ≤ x) ↦ (hn_pos x hx).ne'
  have h3 : ContinuousOn (fun d ↦ ∫ x in (0 : ℝ)..d, n x) (Ici 0) :=
    continuousOn_intervalIntegral_zero hn_cont
  have hRHS : ContinuousOn
      (fun d ↦ (1 / B) * ((∫ x in (0 : ℝ)..d, n x * Real.log (n x)) -
        Real.log (n d) * ∫ x in (0 : ℝ)..d, n x)) (Ici 0) :=
    continuousOn_const.mul (h1.sub (h2.mul h3))
  refine (hRHS.mono hsub).congr fun d hd ↦ ?_
  have hd0 : 0 ≤ d := hsub hd
  exact coarseningTimeCRL_eq_sub B hd0 (fun x hx ↦ hn_pos x hx.1)
    (hn_cont.mono (fun x hx ↦ hx.1))

private theorem intervalIntegrable_survival_log_ratio {n : ℝ → ℝ} {a b d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < n d)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0)) :
    IntervalIntegrable (fun x ↦ n x * Real.log (n x / n d)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hsub : Icc a b ⊆ Ici 0 := fun x hx ↦ ha.trans hx.1
  have hc : ContinuousOn (fun x ↦ n x * Real.log (n x / n d)) (Icc a b) :=
    (hn_cont.mono hsub).mul
      (((hn_cont.mono hsub).div_const (n d)).log fun x (hx : x ∈ Icc a b) ↦
        div_ne_zero (hn_pos x (hsub hx)).ne' hd.ne')
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Strict monotonicity of `coarseningTimeCRL B n` on `[d₀, ∞)` when `B > 0` and `n` is positive,
continuous on `[0, ∞)`, and strictly decreasing on `[d₀, ∞)`. -/
theorem coarseningTimeCRL_strictMonoOn {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_pos : ∀ x, 0 ≤ x → 0 < n x)
    (hn_cont : ContinuousOn n (Ici 0)) (hn_anti : StrictAntiOn n (Ici d₀)) :
    StrictMonoOn (coarseningTimeCRL B n) (Ici d₀) := by
  intro d₁ hd₁ d₂ hd₂ hd₁₂
  have hd₁0 : 0 ≤ d₁ := hd₀.trans hd₁
  have hd₂0 : 0 ≤ d₂ := hd₀.trans hd₂
  have hnd₁ : 0 < n d₁ := hn_pos d₁ hd₁0
  have hnd₂ : 0 < n d₂ := hn_pos d₂ hd₂0
  have hn₁₂ : n d₂ < n d₁ := hn_anti hd₁ hd₂ hd₁₂
  rw [coarseningTimeCRL_def, coarseningTimeCRL_def]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hB)
  have hint_01 : IntervalIntegrable (fun x ↦ n x * Real.log (n x / n d₁)) volume 0 d₁ :=
    intervalIntegrable_survival_log_ratio le_rfl hd₁0 hnd₁ hn_pos hn_cont
  have hint_02 : IntervalIntegrable (fun x ↦ n x * Real.log (n x / n d₂)) volume 0 d₁ :=
    intervalIntegrable_survival_log_ratio le_rfl hd₁0 hnd₂ hn_pos hn_cont
  have hint_12 : IntervalIntegrable (fun x ↦ n x * Real.log (n x / n d₂)) volume d₁ d₂ :=
    intervalIntegrable_survival_log_ratio hd₁0 hd₁₂.le hnd₂ hn_pos hn_cont
  have hsplit : ∫ x in (0 : ℝ)..d₂, n x * Real.log (n x / n d₂) =
      (∫ x in (0 : ℝ)..d₁, n x * Real.log (n x / n d₂)) +
        ∫ x in d₁..d₂, n x * Real.log (n x / n d₂) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_02 hint_12).symm
  have hdiff : (∫ x in (0 : ℝ)..d₁, n x * Real.log (n x / n d₂)) -
      (∫ x in (0 : ℝ)..d₁, n x * Real.log (n x / n d₁)) =
      Real.log (n d₁ / n d₂) * ∫ x in (0 : ℝ)..d₁, n x := by
    rw [← intervalIntegral.integral_sub hint_02 hint_01, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hd₁0] at hx
    have hnx : 0 < n x := hn_pos x hx.1
    rw [Real.log_div hnx.ne' hnd₂.ne', Real.log_div hnx.ne' hnd₁.ne',
      Real.log_div hnd₁.ne' hnd₂.ne']
    ring
  have hterm1 : 0 ≤ Real.log (n d₁ / n d₂) * ∫ x in (0 : ℝ)..d₁, n x := by
    have hlog : 0 < Real.log (n d₁ / n d₂) := Real.log_pos ((one_lt_div hnd₂).mpr hn₁₂)
    have hint_n : 0 ≤ ∫ x in (0 : ℝ)..d₁, n x :=
      intervalIntegral.integral_nonneg hd₁0 fun x hx ↦ (hn_pos x hx.1).le
    exact mul_nonneg hlog.le hint_n
  have hterm2 : 0 < ∫ x in d₁..d₂, n x * Real.log (n x / n d₂) := by
    refine intervalIntegral.integral_pos hd₁₂ ?_ ?_ ?_
    · have hsub : Icc d₁ d₂ ⊆ Ici 0 := fun x hx ↦ hd₁0.trans hx.1
      exact (hn_cont.mono hsub).mul
        (((hn_cont.mono hsub).div_const (n d₂)).log fun x (hx : x ∈ Icc d₁ d₂) ↦
          div_ne_zero (hn_pos x (hsub hx)).ne' hnd₂.ne')
    · intro x hx
      have hnx : 0 < n x := hn_pos x (hd₁0.trans hx.1.le)
      have hxd₀ : d₀ ≤ x := (hd₁ : d₀ ≤ d₁).trans hx.1.le
      have hle : n d₂ ≤ n x := hn_anti.antitoneOn hxd₀ hd₂ hx.2
      exact mul_nonneg hnx.le (Real.log_nonneg ((one_le_div hnd₂).mpr hle))
    · refine ⟨d₁, ⟨le_rfl, hd₁₂.le⟩, ?_⟩
      exact mul_pos hnd₁ (Real.log_pos ((one_lt_div hnd₂).mpr hn₁₂))
  linarith

/-- Divergence `T(d) → +∞` as `d → +∞` for the continuum coarsening law. -/
theorem tendsto_coarseningTimeCRL_atTop {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) :
    Tendsto (coarseningTimeCRL B n) atTop atTop := by
  let d₁ : ℝ := d₀ + 1
  have hd₁0 : 0 < d₁ := by linarith
  have hC_pos : 0 < ∫ x in (0 : ℝ)..d₁, n x := by
    refine intervalIntegral.integral_pos hd₁0 (hn_cont.mono fun x hx ↦ hx.1)
      (fun x hx ↦ (hn_pos x hx.1.le).le) ⟨0, ⟨le_rfl, hd₁0.le⟩, hn_pos 0 le_rfl⟩
  have hn_ge_d₁ : ∀ x ∈ Icc 0 d₁, n d₁ ≤ n x := by
    intro x hx
    rcases le_or_gt x d₀ with hxd₀ | hd₀x
    · rw [hn_base x ⟨hx.1, hxd₀⟩, ← hn_base d₀ ⟨hd₀, le_rfl⟩]
      exact (hn_anti (le_rfl : d₀ ≤ d₀) (by linarith : d₀ ≤ d₁) (by linarith)).le
    · exact hn_anti.antitoneOn hd₀x.le (by linarith : d₀ ≤ d₁) hx.2
  have hlower : ∀ d ≥ d₁,
      (1 / B) * ((∫ x in (0 : ℝ)..d₁, n x) * (Real.log (n d₁) - Real.log (n d))) ≤
        coarseningTimeCRL B n d := by
    intro d hd
    have hnd : 0 < n d := hn_pos d (hd₁0.le.trans hd)
    have hnd₁ : 0 < n d₁ := hn_pos d₁ hd₁0.le
    rw [coarseningTimeCRL_def]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hB.le)
    have hint_01 : IntervalIntegrable (fun x ↦ n x * Real.log (n x / n d)) volume 0 d₁ :=
      intervalIntegrable_survival_log_ratio le_rfl hd₁0.le hnd hn_pos hn_cont
    have hint_1d : IntervalIntegrable (fun x ↦ n x * Real.log (n x / n d)) volume d₁ d :=
      intervalIntegrable_survival_log_ratio hd₁0.le hd hnd hn_pos hn_cont
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1d]
    have h01_lb : (∫ x in (0 : ℝ)..d₁, n x) * (Real.log (n d₁) - Real.log (n d)) ≤
        ∫ x in (0 : ℝ)..d₁, n x * Real.log (n x / n d) := by
      rw [← Real.log_div hnd₁.ne' hnd.ne', ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hd₁0.le
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hd₁0.le).mpr
          ((hn_cont.mono fun x (hx : x ∈ Icc 0 d₁) ↦ hx.1).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)).mul_const _)
        hint_01 fun x hx ↦ ?_
      have hnx : 0 < n x := hn_pos x hx.1
      refine mul_le_mul_of_nonneg_left ?_ hnx.le
      exact Real.log_le_log (div_pos hnd₁ hnd)
        ((div_le_div_iff_of_pos_right hnd).mpr (hn_ge_d₁ x hx))
    have h1d_nn : 0 ≤ ∫ x in d₁..d, n x * Real.log (n x / n d) := by
      refine intervalIntegral.integral_nonneg hd fun x hx ↦ ?_
      have hnx : 0 < n x := hn_pos x (hd₁0.le.trans hx.1)
      have hxd₀ : d₀ ≤ x := (by linarith : d₀ ≤ d₁).trans hx.1
      have hd_d₀ : d₀ ≤ d := (by linarith : d₀ ≤ d₁).trans hd
      have hle : n d ≤ n x := hn_anti.antitoneOn hxd₀ hd_d₀ hx.2
      exact mul_nonneg hnx.le (Real.log_nonneg ((one_le_div hnd).mpr hle))
    linarith
  have hn_gt0 : Tendsto n atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hn_tend, (eventually_ge_atTop 0).mono fun x hx ↦ hn_pos x hx⟩
  have hlog_bot : Tendsto (fun d ↦ Real.log (n d)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hn_gt0
  have hneg_top : Tendsto (fun d ↦ -Real.log (n d)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp hlog_bot
  have hsub_top : Tendsto (fun d ↦ Real.log (n d₁) - Real.log (n d)) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_left atTop (Real.log (n d₁)) hneg_top
  have hbound_top : Tendsto
      (fun d ↦ (1 / B) * ((∫ x in (0 : ℝ)..d₁, n x) * (Real.log (n d₁) - Real.log (n d))))
      atTop atTop :=
    ((hsub_top.const_mul_atTop hC_pos).const_mul_atTop (one_div_pos.mpr hB))
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop d₁).mono hlower) hbound_top

/-- For every `t ≥ 0`, there is a unique distance `d ≥ d₀` solving `coarseningTimeCRL B n d = t`. -/
theorem existsUnique_coarseningTimeCRL_eq {B : ℝ} {n : ℝ → ℝ} {d₀ t : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) (ht : 0 ≤ t) :
    ∃! d ∈ Ici d₀, coarseningTimeCRL B n d = t := by
  have hmono := coarseningTimeCRL_strictMonoOn hB hd₀ hn_pos hn_cont hn_anti
  have hcont := coarseningTimeCRL_continuousOn B hd₀ hn_pos hn_cont
  have htend := tendsto_coarseningTimeCRL_atTop hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend
  obtain ⟨d₂, hd₂⟩ := ((htend.eventually_ge_atTop t).and (eventually_ge_atTop d₀)).exists
  have h0 : coarseningTimeCRL B n d₀ = 0 := coarseningTimeCRL_at_base B hd₀ hn_base
  have hmem : t ∈ Icc (coarseningTimeCRL B n d₀) (coarseningTimeCRL B n d₂) := by
    rw [h0]; exact ⟨ht, hd₂.1⟩
  obtain ⟨d, hd_icc, hd_eq⟩ :=
    intermediate_value_Icc hd₂.2
      (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl))) hmem
  refine ⟨d, ⟨hd_icc.1, hd_eq⟩, fun d' hd' ↦ ?_⟩
  exact hmono.injOn hd'.1 hd_icc.1 (hd'.2.trans hd_eq.symm)

/-- Inverse characteristic distance `d(t) ≥ d₀` solving `coarseningTimeCRL B n (d(t)) = t` for
`t ≥ 0` (and returning `d₀` when no solution in `[d₀, ∞)` exists). -/
def coarseningInverseDist (B : ℝ) (n : ℝ → ℝ) (d₀ t : ℝ) : ℝ :=
  @dite ℝ (∃ d ∈ Ici d₀, coarseningTimeCRL B n d = t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ d₀)

theorem coarseningInverseDist_def (B : ℝ) (n : ℝ → ℝ) (d₀ t : ℝ) :
    coarseningInverseDist B n d₀ t =
      @dite ℝ (∃ d ∈ Ici d₀, coarseningTimeCRL B n d = t) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ d₀) := rfl

/-- Continuum coarsening rate `n(t) = n(d(t))`, the surviving fraction of droplets at time `t`. -/
def coarseningRate (B : ℝ) (n : ℝ → ℝ) (d₀ t : ℝ) : ℝ :=
  n (coarseningInverseDist B n d₀ t)

theorem coarseningRate_def (B : ℝ) (n : ℝ → ℝ) (d₀ t : ℝ) :
    coarseningRate B n d₀ t = n (coarseningInverseDist B n d₀ t) := rfl

/-- The inverse characteristic distance always satisfies `d₀ ≤ coarseningInverseDist B n d₀ t`. -/
theorem le_coarseningInverseDist (B : ℝ) (n : ℝ → ℝ) (d₀ t : ℝ) :
    d₀ ≤ coarseningInverseDist B n d₀ t := by
  classical
  rw [coarseningInverseDist_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

/-- Nonnegativity of `coarseningInverseDist B n d₀ t` when `0 ≤ d₀`. -/
theorem coarseningInverseDist_nonneg {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (t : ℝ) :
    0 ≤ coarseningInverseDist B n d₀ t :=
  hd₀.trans (le_coarseningInverseDist B n d₀ t)

/-- Specification of `coarseningInverseDist`: for `t ≥ 0`, it lies in `[d₀, ∞)` and solves
`coarseningTimeCRL B n (coarseningInverseDist B n d₀ t) = t`. -/
theorem coarseningInverseDist_spec {B : ℝ} {n : ℝ → ℝ} {d₀ t : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) (ht : 0 ≤ t) :
    d₀ ≤ coarseningInverseDist B n d₀ t ∧
      coarseningTimeCRL B n (coarseningInverseDist B n d₀ t) = t := by
  obtain ⟨d, hd, _⟩ :=
    existsUnique_coarseningTimeCRL_eq hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend ht
  have hex : ∃ d' ∈ Ici d₀, coarseningTimeCRL B n d' = t := ⟨d, hd⟩
  rw [coarseningInverseDist_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Equation form of `coarseningInverseDist_spec`: `T(d(t)) = t` for `t ≥ 0`. -/
theorem coarseningTimeCRL_coarseningInverseDist {B : ℝ} {n : ℝ → ℝ} {d₀ t : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) (ht : 0 ≤ t) :
    coarseningTimeCRL B n (coarseningInverseDist B n d₀ t) = t :=
  (coarseningInverseDist_spec hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend ht).2

/-- Uniqueness characterization: any `d ≥ d₀` solving `coarseningTimeCRL B n d = t` equals
`coarseningInverseDist B n d₀ t`. -/
theorem coarseningInverseDist_eq_of_eq {B : ℝ} {n : ℝ → ℝ} {d₀ d t : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_pos : ∀ x, 0 ≤ x → 0 < n x)
    (hn_cont : ContinuousOn n (Ici 0)) (hn_anti : StrictAntiOn n (Ici d₀))
    (hd : d₀ ≤ d) (heq : coarseningTimeCRL B n d = t) :
    coarseningInverseDist B n d₀ t = d := by
  have hex : ∃ d' ∈ Ici d₀, coarseningTimeCRL B n d' = t := ⟨d, hd, heq⟩
  rw [coarseningInverseDist_def, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  exact (coarseningTimeCRL_strictMonoOn hB hd₀ hn_pos hn_cont hn_anti).injOn hspec.1 hd
    (hspec.2.trans heq.symm)

/-- Left-inverse identity: `coarseningInverseDist B n d₀ (coarseningTimeCRL B n d) = d` for
`d ≥ d₀`. -/
theorem coarseningInverseDist_coarseningTimeCRL {B : ℝ} {n : ℝ → ℝ} {d₀ d : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_pos : ∀ x, 0 ≤ x → 0 < n x)
    (hn_cont : ContinuousOn n (Ici 0)) (hn_anti : StrictAntiOn n (Ici d₀)) (hd : d₀ ≤ d) :
    coarseningInverseDist B n d₀ (coarseningTimeCRL B n d) = d :=
  coarseningInverseDist_eq_of_eq hB hd₀ hn_pos hn_cont hn_anti hd rfl

/-- At `t = 0`, the inverse characteristic distance equals `d₀`. -/
theorem coarseningInverseDist_zero {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) :
    coarseningInverseDist B n d₀ 0 = d₀ :=
  coarseningInverseDist_eq_of_eq hB hd₀ hn_pos hn_cont hn_anti le_rfl
    (coarseningTimeCRL_at_base B hd₀ hn_base)

/-- Strict monotonicity of `coarseningInverseDist B n d₀` on `[0, ∞)`. -/
theorem coarseningInverseDist_strictMonoOn {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) :
    StrictMonoOn (coarseningInverseDist B n d₀) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  by_contra! hle
  have hs1 := coarseningInverseDist_spec hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend ht₁
  have hs2 := coarseningInverseDist_spec hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend ht₂
  have hmono := (coarseningTimeCRL_strictMonoOn hB hd₀ hn_pos hn_cont hn_anti).monotoneOn
    hs2.1 hs1.1 hle
  linarith [hs1.2, hs2.2]

/-- Divergence `d(t) → +∞` as `t → +∞`. -/
theorem tendsto_coarseningInverseDist_atTop {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) :
    Tendsto (coarseningInverseDist B n d₀) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let D : ℝ := max M d₀
  have hDd₀ : d₀ ≤ D := le_max_right M d₀
  let T₀ : ℝ := coarseningTimeCRL B n D
  have hT₀_nn : 0 ≤ T₀ := by
    have h0 := coarseningTimeCRL_at_base B hd₀ hn_base
    have hm := (coarseningTimeCRL_strictMonoOn hB hd₀ hn_pos hn_cont hn_anti).monotoneOn
      (le_rfl : d₀ ≤ d₀) hDd₀ hDd₀
    linarith
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT₀_nn.trans ht
  have hs := coarseningInverseDist_spec hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend ht0
  have hD_le : D ≤ coarseningInverseDist B n d₀ t := by
    by_contra! hlt
    have hmono := (coarseningTimeCRL_strictMonoOn hB hd₀ hn_pos hn_cont hn_anti)
      hs.1 hDd₀ hlt
    linarith [hs.2]
  exact (le_max_left M d₀).trans hD_le

/-- Positivity of `coarseningRate B n d₀ t` for all `t`. -/
theorem coarseningRate_pos {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hd₀ : 0 ≤ d₀) (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (t : ℝ) :
    0 < coarseningRate B n d₀ t :=
  hn_pos _ (coarseningInverseDist_nonneg hd₀ t)

/-- Upper bound `coarseningRate B n d₀ t ≤ 1` for all `t`. -/
theorem coarseningRate_le_one {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1) (hn_anti : StrictAntiOn n (Ici d₀))
    (t : ℝ) :
    coarseningRate B n d₀ t ≤ 1 := by
  rw [coarseningRate_def, ← hn_base d₀ ⟨hd₀, le_rfl⟩]
  exact hn_anti.antitoneOn le_rfl (le_coarseningInverseDist B n d₀ t)
    (le_coarseningInverseDist B n d₀ t)

/-- At `t = 0`, the coarsening rate equals `1`. -/
theorem coarseningRate_zero {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) :
    coarseningRate B n d₀ 0 = 1 := by
  rw [coarseningRate_def, coarseningInverseDist_zero hB hd₀ hn_base hn_pos hn_cont hn_anti]
  exact hn_base d₀ ⟨hd₀, le_rfl⟩

/-- Evaluation of `coarseningRate B n d₀ t` from any explicit solution `d ≥ d₀` of
`coarseningTimeCRL B n d = t`. -/
theorem coarseningRate_eq_of_eq {B : ℝ} {n : ℝ → ℝ} {d₀ d t : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_pos : ∀ x, 0 ≤ x → 0 < n x)
    (hn_cont : ContinuousOn n (Ici 0)) (hn_anti : StrictAntiOn n (Ici d₀))
    (hd : d₀ ≤ d) (heq : coarseningTimeCRL B n d = t) :
    coarseningRate B n d₀ t = n d := by
  rw [coarseningRate_def, coarseningInverseDist_eq_of_eq hB hd₀ hn_pos hn_cont hn_anti hd heq]

/-- Strict antitone monotonicity of `coarseningRate B n d₀` on `[0, ∞)`. -/
theorem coarseningRate_strictAntiOn {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) :
    StrictAntiOn (coarseningRate B n d₀) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  exact hn_anti
    (le_coarseningInverseDist B n d₀ t₁)
    (le_coarseningInverseDist B n d₀ t₂)
    (coarseningInverseDist_strictMonoOn hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend ht₁ ht₂ ht₁₂)

/-- Long-time decay `coarseningRate B n d₀ t → 0` as `t → +∞`. -/
theorem tendsto_coarseningRate_atTop_zero {B : ℝ} {n : ℝ → ℝ} {d₀ : ℝ}
    (hB : 0 < B) (hd₀ : 0 ≤ d₀) (hn_base : ∀ x ∈ Icc 0 d₀, n x = 1)
    (hn_pos : ∀ x, 0 ≤ x → 0 < n x) (hn_cont : ContinuousOn n (Ici 0))
    (hn_anti : StrictAntiOn n (Ici d₀)) (hn_tend : Tendsto n atTop (𝓝 0)) :
    Tendsto (coarseningRate B n d₀) atTop (𝓝 0) :=
  hn_tend.comp (tendsto_coarseningInverseDist_atTop hB hd₀ hn_base hn_pos hn_cont hn_anti hn_tend)

/-! ## Section 4(a): Power-law initial distance distribution -/

/-- Normalized power-law probability density supported on `[A, ∞)` with exponent `α > 0`. -/
def powerLawDensity (α A x : ℝ) : ℝ :=
  if A ≤ x then α * A ^ α / x ^ (1 + α) else 0

theorem powerLawDensity_def (α A x : ℝ) :
    powerLawDensity α A x = if A ≤ x then α * A ^ α / x ^ (1 + α) else 0 := rfl

/-- Survival fraction `n(x)` associated with the power-law distribution `powerLawDensity α A`. -/
def powerLawSurvival (α A x : ℝ) : ℝ :=
  if x ≤ A then 1 else (A / x) ^ α

theorem powerLawSurvival_def (α A x : ℝ) :
    powerLawSurvival α A x = if x ≤ A then 1 else (A / x) ^ α := rfl

/-- For `A ≤ x` with `0 < A`, `powerLawSurvival α A x = (A / x) ^ α`. -/
theorem powerLawSurvival_eq_rpow {α A x : ℝ} (hA : 0 < A) (hx : A ≤ x) :
    powerLawSurvival α A x = (A / x) ^ α := by
  rw [powerLawSurvival_def]
  split_ifs with h
  · have hxa : x = A := le_antisymm h hx
    rw [hxa, div_self hA.ne', Real.one_rpow]
  · rfl

/-- Positivity of `powerLawSurvival α A x` for all `x` when `0 < A`. -/
theorem powerLawSurvival_pos {α A : ℝ} (hA : 0 < A) (x : ℝ) :
    0 < powerLawSurvival α A x := by
  rw [powerLawSurvival_def]
  split_ifs with hx
  · exact zero_lt_one
  · have hxgt : A < x := lt_of_not_ge hx
    exact Real.rpow_pos_of_pos (div_pos hA (hA.trans hxgt)) α

/-- Continuity of `powerLawSurvival α A` on `ℝ` when `0 < A`. -/
theorem powerLawSurvival_continuous (α : ℝ) {A : ℝ} (hA : 0 < A) :
    Continuous (powerLawSurvival α A) := by
  refine continuousOn_univ.mp ?_
  have hcov : (univ : Set ℝ) = Iic A ∪ Ici A := by
    ext x
    simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]
    exact le_total x A
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · refine ContinuousOn.congr (f := fun _ ↦ (1 : ℝ)) continuousOn_const fun x (hx : x ≤ A) ↦ ?_
    rw [powerLawSurvival_def, ite_eq_left hx]
  · have hcont : ContinuousOn (fun x ↦ (A / x) ^ α) (Ici A) :=
      (continuousOn_const.div continuousOn_id fun x (hx : A ≤ x) ↦ (hA.trans_le hx).ne').rpow_const
        fun x (hx : A ≤ x) ↦ Or.inl (div_pos hA (hA.trans_le hx)).ne'
    exact hcont.congr fun x hx ↦ powerLawSurvival_eq_rpow hA hx

/-- Strict antitone monotonicity of `powerLawSurvival α A` on `[A, ∞)` when `0 < α` and `0 < A`. -/
theorem powerLawSurvival_strictAntiOn {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    StrictAntiOn (powerLawSurvival α A) (Ici A) := by
  intro x hx y hy hxy
  rw [powerLawSurvival_eq_rpow hA hx, powerLawSurvival_eq_rpow hA hy]
  have hxpos : 0 < x := hA.trans_le hx
  have hdiv : A / y < A / x := div_lt_div_of_pos_left hA hxpos hxy
  exact Real.rpow_lt_rpow (div_pos hA (hA.trans_le hy)).le hdiv hα

/-- Decay `powerLawSurvival α A x → 0` as `x → +∞` for `0 < α` and `0 < A`. -/
theorem tendsto_powerLawSurvival_atTop {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    Tendsto (powerLawSurvival α A) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ A ^ α * x ^ (-α)) atTop (𝓝 (A ^ α * 0)) :=
    tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hα)
  rw [mul_zero] at hlim
  refine hlim.congr' ((eventually_ge_atTop A).mono fun x hx ↦ ?_)
  have hxpos : 0 < x := hA.trans_le hx
  rw [powerLawSurvival_eq_rpow hA hx, Real.div_rpow hA.le hxpos.le, Real.rpow_neg hxpos.le,
    div_eq_mul_inv]

/-- Total integral of `powerLawDensity α A` over `(A, ∞)` equals `1`. -/
theorem integral_Ioi_A_powerLawDensity {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∫ x in Ioi A, powerLawDensity α A x = 1 := by
  have hcongr : ∫ x in Ioi A, powerLawDensity α A x =
      ∫ x in Ioi A, (α * A ^ α) * x ^ (-(1 + α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := hA.trans hx
    rw [powerLawDensity_def, ite_eq_left hx.le, Real.rpow_neg hxpos.le, div_eq_mul_inv]
  rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hA]
  have hneg : -(1 + α) + 1 = -α := by ring
  rw [hneg, Real.rpow_neg hA.le]
  have hApow : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hA α).ne'
  field_simp [hα.ne', hApow]

/-- Total probability integral of `powerLawDensity α A` over `(0, ∞)` equals `1`. -/
theorem integral_Ioi_powerLawDensity {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∫ x in Ioi (0 : ℝ), powerLawDensity α A x = 1 := by
  have hint_Ioo : IntegrableOn (powerLawDensity α A) (Ioo 0 A) := by
    refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Ioo 0 A))
      (fun x hx ↦ ?_) measurableSet_Ioo
    rw [powerLawDensity_def, ite_eq_right (not_le.mpr hx.2)]
  have hint_Ioc : IntegrableOn (powerLawDensity α A) (Ioc 0 A) :=
    hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint_IoiA : IntegrableOn (powerLawDensity α A) (Ioi A) := by
    have hmul : IntegrableOn (fun x ↦ (α * A ^ α) * x ^ (-(1 + α))) (Ioi A) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) hA).const_mul (α * A ^ α)
    refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hxpos : 0 < x := hA.trans hx
    rw [powerLawDensity_def, ite_eq_left hx.le, div_eq_mul_inv, ← Real.rpow_neg hxpos.le]
  have h0_Ioc : ∫ x in Ioc 0 A, powerLawDensity α A x = 0 := by
    rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [powerLawDensity_def, ite_eq_right (not_le.mpr hx.2)]
  rw [← Ioc_union_Ioi_eq_Ioi hA.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint_Ioc hint_IoiA, h0_Ioc, zero_add, integral_Ioi_A_powerLawDensity hα hA]

/-- Exact relation `survivalFraction (powerLawDensity α A) d = powerLawSurvival α A d` for
`A > 0` and `d ≥ 0`. -/
theorem survivalFraction_powerLawDensity {α A d : ℝ} (hA : 0 < A) (hd : 0 ≤ d) :
    survivalFraction (powerLawDensity α A) d = powerLawSurvival α A d := by
  rw [survivalFraction_def]
  rcases le_or_gt d A with hdA | hAd
  · have hzero : ∫ x in (0 : ℝ)..d, powerLawDensity α A x = 0 := by
      rw [intervalIntegral.integral_of_le hd, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [powerLawDensity_def, ite_eq_right (not_le.mpr (hx.2.trans_le hdA))]
    rw [hzero, sub_zero, powerLawSurvival_def, ite_eq_left hdA]
  · have hint0A : IntervalIntegrable (powerLawDensity α A) volume 0 A := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le]
      have hint_Ioo : IntegrableOn (powerLawDensity α A) (Ioo 0 A) := by
        refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Ioo 0 A))
          (fun x hx ↦ ?_) measurableSet_Ioo
        rw [powerLawDensity_def, ite_eq_right (not_le.mpr hx.2)]
      exact hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hintAd : IntervalIntegrable (powerLawDensity α A) volume A d := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAd.le]
      have hc : ContinuousOn (fun x ↦ α * A ^ α * x ^ (-(1 + α))) (Icc A d) :=
        continuousOn_const.mul
          (continuousOn_id.rpow_const fun x (hx : x ∈ Icc A d) ↦ Or.inl (hA.trans_le hx.1).ne')
      refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioc
      have hxpos : 0 < x := hA.trans hx.1
      rw [powerLawDensity_def, ite_eq_left hx.1.le, div_eq_mul_inv,
        ← Real.rpow_neg hxpos.le]
    have h0A : ∫ x in (0 : ℝ)..A, powerLawDensity α A x = 0 := by
      rw [intervalIntegral.integral_of_le hA.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [powerLawDensity_def, ite_eq_right (not_le.mpr hx.2)]
    have hAd_int : ∫ x in A..d, powerLawDensity α A x = 1 - (A / d) ^ α := by
      have hcongr : ∫ x in A..d, powerLawDensity α A x =
          ∫ x in A..d, α * A ^ α * x ^ (-(1 + α)) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hAd.le] at hx
        have hxpos : 0 < x := hA.trans_le hx.1
        rw [powerLawDensity_def, ite_eq_left hx.1, div_eq_mul_inv,
          ← Real.rpow_neg hxpos.le, mul_assoc]
      have hF_cont : ContinuousOn (fun x ↦ -(A ^ α * x ^ (-α))) (Icc A d) :=
        (continuousOn_const.mul
          (continuousOn_id.rpow_const fun x (hx : x ∈ Icc A d) ↦
            Or.inl (hA.trans_le hx.1).ne')).neg
      have hF_deriv : ∀ x ∈ Ioo A d,
          HasDerivAt (fun t ↦ -(A ^ α * t ^ (-α))) (α * A ^ α * x ^ (-(1 + α))) x := by
        intro x hx
        have hxpos : 0 < x := hA.trans hx.1
        have hr :=
          ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hxpos.ne')).const_mul (A ^ α)).neg
        convert hr using 1
        have hexp : -α - 1 = -(1 + α) := by ring
        rw [hexp]; ring
      have hc_int : IntervalIntegrable (fun x ↦ α * A ^ α * x ^ (-(1 + α))) volume A d := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAd.le]
        exact (continuousOn_const.mul
          (continuousOn_id.rpow_const fun x (hx : x ∈ Icc A d) ↦
            Or.inl (hA.trans_le hx.1).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAd.le hF_cont hF_deriv hc_int]
      have hdpos : 0 < d := hA.trans hAd
      rw [Real.div_rpow hA.le hdpos.le, Real.rpow_neg hdpos.le, Real.rpow_neg hA.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hA α).ne', div_eq_mul_inv]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0A hintAd, h0A, zero_add, hAd_int,
      powerLawSurvival_def, ite_eq_right (not_le.mpr hAd)]
    ring

/-- Exact continuum coarsening time for the power-law distribution with `α = 1`. -/
theorem coarseningTimeCRL_powerLawSurvival_one {A B d : ℝ}
    (hA : 0 < A) (hB : B ≠ 0) (hd : A ≤ d) :
    coarseningTimeCRL B (powerLawSurvival 1 A) d =
      (A / B) * ((Real.log (d / A)) ^ 2 / 2 + Real.log (d / A)) := by
  have hdpos : 0 < d := hA.trans_le hd
  have hn_cont : ContinuousOn (powerLawSurvival 1 A) (Ici 0) :=
    (powerLawSurvival_continuous 1 hA).continuousOn
  have hnd : powerLawSurvival 1 A d = A / d := by
    rw [powerLawSurvival_eq_rpow hA hd, Real.rpow_one]
  have hnd_pos : 0 < powerLawSurvival 1 A d := powerLawSurvival_pos hA d
  have hint0A : IntervalIntegrable
      (fun x ↦ powerLawSurvival 1 A x * Real.log (powerLawSurvival 1 A x / powerLawSurvival 1 A d))
      volume 0 A :=
    intervalIntegrable_survival_log_ratio le_rfl hA.le hnd_pos (fun x _ ↦ powerLawSurvival_pos hA x)
      hn_cont
  have hintAd : IntervalIntegrable
      (fun x ↦ powerLawSurvival 1 A x * Real.log (powerLawSurvival 1 A x / powerLawSurvival 1 A d))
      volume A d :=
    intervalIntegrable_survival_log_ratio hA.le hd hnd_pos (fun x _ ↦ powerLawSurvival_pos hA x)
      hn_cont
  have h0A : ∫ x in (0 : ℝ)..A,
      powerLawSurvival 1 A x * Real.log (powerLawSurvival 1 A x / powerLawSurvival 1 A d) =
      A * Real.log (d / A) := by
    have hcongr : ∫ x in (0 : ℝ)..A,
        powerLawSurvival 1 A x * Real.log (powerLawSurvival 1 A x / powerLawSurvival 1 A d) =
        ∫ _ in (0 : ℝ)..A, Real.log (d / A) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hA.le] at hx
      rw [powerLawSurvival_def, ite_eq_left hx.2, hnd, one_mul, one_div, inv_div]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hAd : ∫ x in A..d,
      powerLawSurvival 1 A x * Real.log (powerLawSurvival 1 A x / powerLawSurvival 1 A d) =
      A * (Real.log (d / A)) ^ 2 / 2 := by
    have hcongr : ∫ x in A..d,
        powerLawSurvival 1 A x * Real.log (powerLawSurvival 1 A x / powerLawSurvival 1 A d) =
        ∫ x in A..d, (A / x) * (Real.log d - Real.log x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hd] at hx
      have hxpos : 0 < x := hA.trans_le hx.1
      have hrat : (A / x) / (A / d) = d / x := by field_simp [hA.ne', hxpos.ne', hdpos.ne']
      rw [powerLawSurvival_eq_rpow hA hx.1, Real.rpow_one, hnd, hrat,
        Real.log_div hdpos.ne' hxpos.ne']
    let F : ℝ → ℝ := fun x ↦ -(A / 2) * (Real.log d - Real.log x) ^ 2
    have hF_cont : ContinuousOn F (Icc A d) :=
      continuousOn_const.mul ((continuousOn_const.sub
        (continuousOn_id.log fun x (hx : x ∈ Icc A d) ↦ (hA.trans_le hx.1).ne')).pow 2)
    have hF_deriv : ∀ x ∈ Ioo A d, HasDerivAt F ((A / x) * (Real.log d - Real.log x)) x := by
      intro x hx
      have hxpos : 0 < x := hA.trans hx.1
      have hlog : HasDerivAt (fun t ↦ Real.log d - Real.log t) (-x⁻¹) x := by
        convert (hasDerivAt_const x (Real.log d)).sub (Real.hasDerivAt_log hxpos.ne') using 1
        simp
      have hsq : HasDerivAt (fun t ↦ (Real.log d - Real.log t) ^ 2)
          (2 * (Real.log d - Real.log x) ^ 1 * (-x⁻¹)) x := hlog.pow 2
      convert hsq.const_mul (-(A / 2)) using 1
      simp only [pow_one]
      field_simp [hxpos.ne']
    have hci : IntervalIntegrable (fun x ↦ (A / x) * (Real.log d - Real.log x)) volume A d := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
      have hc : ContinuousOn (fun x ↦ (A / x) * (Real.log d - Real.log x)) (Icc A d) :=
        (continuousOn_const.div continuousOn_id
          fun x (hx : x ∈ Icc A d) ↦ (hA.trans_le hx.1).ne').mul
          (continuousOn_const.sub
            (continuousOn_id.log fun x (hx : x ∈ Icc A d) ↦ (hA.trans_le hx.1).ne'))
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd hF_cont hF_deriv hci]
    dsimp only [F]
    rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_sub, neg_mul, neg_neg,
      ← Real.log_div hdpos.ne' hA.ne']
    ring
  rw [coarseningTimeCRL_def, ← intervalIntegral.integral_add_adjacent_intervals hint0A hintAd,
    h0A, hAd]
  field_simp [hB]
  ring

/-- Exact continuum coarsening time for the power-law distribution with `0 < α`, `α ≠ 1`. -/
theorem coarseningTimeCRL_powerLawSurvival_ne_one {α A B d : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hA : 0 < A) (hB : B ≠ 0) (hd : A ≤ d) :
    coarseningTimeCRL B (powerLawSurvival α A) d =
      (α * A / (B * (α - 1))) * (1 / (α - 1) * ((d / A) ^ (1 - α) - 1) + α * Real.log (d / A)) := by
  have hdpos : 0 < d := hA.trans_le hd
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hn_cont : ContinuousOn (powerLawSurvival α A) (Ici 0) :=
    (powerLawSurvival_continuous α hA).continuousOn
  have hnd : powerLawSurvival α A d = (A / d) ^ α := powerLawSurvival_eq_rpow hA hd
  have hnd_pos : 0 < powerLawSurvival α A d := powerLawSurvival_pos hA d
  have hint0A : IntervalIntegrable
      (fun x ↦ powerLawSurvival α A x * Real.log (powerLawSurvival α A x / powerLawSurvival α A d))
      volume 0 A :=
    intervalIntegrable_survival_log_ratio le_rfl hA.le hnd_pos (fun x _ ↦ powerLawSurvival_pos hA x)
      hn_cont
  have hintAd : IntervalIntegrable
      (fun x ↦ powerLawSurvival α A x * Real.log (powerLawSurvival α A x / powerLawSurvival α A d))
      volume A d :=
    intervalIntegrable_survival_log_ratio hA.le hd hnd_pos (fun x _ ↦ powerLawSurvival_pos hA x)
      hn_cont
  have h0A : ∫ x in (0 : ℝ)..A,
      powerLawSurvival α A x * Real.log (powerLawSurvival α A x / powerLawSurvival α A d) =
      α * A * Real.log (d / A) := by
    have hcongr : ∫ x in (0 : ℝ)..A,
        powerLawSurvival α A x * Real.log (powerLawSurvival α A x / powerLawSurvival α A d) =
        ∫ _ in (0 : ℝ)..A, α * Real.log (d / A) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hA.le] at hx
      rw [powerLawSurvival_def, ite_eq_left hx.2, hnd, one_mul, one_div,
        ← Real.inv_rpow (div_pos hA hdpos).le, inv_div, Real.log_rpow (div_pos hdpos hA)]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hAd : ∫ x in A..d,
      powerLawSurvival α A x * Real.log (powerLawSurvival α A x / powerLawSurvival α A d) =
      α * A / (1 - α) ^ 2 * ((d / A) ^ (1 - α) - 1) - α * A / (1 - α) * Real.log (d / A) := by
    have hcongr : ∫ x in A..d,
        powerLawSurvival α A x * Real.log (powerLawSurvival α A x / powerLawSurvival α A d) =
        ∫ x in A..d, (α * A ^ α) * (x ^ (-α) * (Real.log d - Real.log x)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hd] at hx
      have hxpos : 0 < x := hA.trans_le hx.1
      have hrat : (A / x) ^ α / (A / d) ^ α = (d / x) ^ α := by
        rw [← Real.div_rpow (div_pos hA hxpos).le (div_pos hA hdpos).le]
        congr 1; field_simp [hA.ne', hxpos.ne', hdpos.ne']
      rw [powerLawSurvival_eq_rpow hA hx.1, hnd, hrat, Real.log_rpow (div_pos hdpos hxpos),
        Real.div_rpow hA.le hxpos.le, Real.rpow_neg hxpos.le, Real.log_div hdpos.ne' hxpos.ne']
      ring
    let G : ℝ → ℝ := fun x ↦
      (α * A ^ α) * (x ^ (1 - α) / (1 - α) * (Real.log d - Real.log x + 1 / (1 - α)))
    have hG_cont : ContinuousOn G (Icc A d) := by
      refine continuousOn_const.mul ?_
      refine ((continuousOn_id.rpow_const fun x (hx : x ∈ Icc A d) ↦
        Or.inl (hA.trans_le hx.1).ne').div_const (1 - α)).mul ?_
      exact (continuousOn_const.sub
        (continuousOn_id.log fun x (hx : x ∈ Icc A d) ↦ (hA.trans_le hx.1).ne')).add
        continuousOn_const
    have hG_deriv : ∀ x ∈ Ioo A d,
        HasDerivAt G ((α * A ^ α) * (x ^ (-α) * (Real.log d - Real.log x))) x := by
      intro x hx
      have hxpos : 0 < x := hA.trans hx.1
      have hr1 : HasDerivAt (fun t ↦ t ^ (1 - α) / (1 - α)) (x ^ (-α)) x := by
        have hpow := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxpos.ne')).div_const (1 - α)
        convert hpow using 1
        have hexp : 1 - α - 1 = -α := by ring
        rw [hexp]; field_simp [h1α]
      have hr2 : HasDerivAt (fun t ↦ Real.log d - Real.log t + 1 / (1 - α)) (-x⁻¹) x := by
        convert ((hasDerivAt_const x (Real.log d)).sub (Real.hasDerivAt_log hxpos.ne')).add_const
          (1 / (1 - α)) using 1
        simp
      have hprod := (hr1.mul hr2).const_mul (α * A ^ α)
      have hpow_inv : x ^ (1 - α) * x⁻¹ = x ^ (-α) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
        congr 1; ring
      have heq : α * A ^ α * (x ^ (-α) * (Real.log d - Real.log x + 1 / (1 - α)) +
            x ^ (1 - α) / (1 - α) * -x⁻¹) =
          α * A ^ α * (x ^ (-α) * (Real.log d - Real.log x)) := by
        calc
          α * A ^ α * (x ^ (-α) * (Real.log d - Real.log x + 1 / (1 - α)) +
              x ^ (1 - α) / (1 - α) * -x⁻¹)
            = α * A ^ α * (x ^ (-α) * (Real.log d - Real.log x) + x ^ (-α) / (1 - α) -
                (x ^ (1 - α) * x⁻¹) / (1 - α)) := by ring
          _ = α * A ^ α * (x ^ (-α) * (Real.log d - Real.log x)) := by rw [hpow_inv]; ring
      rw [heq] at hprod
      exact hprod
    have hci : IntervalIntegrable
        (fun x ↦ (α * A ^ α) * (x ^ (-α) * (Real.log d - Real.log x))) volume A d := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
      have hc : ContinuousOn
          (fun x ↦ (α * A ^ α) * (x ^ (-α) * (Real.log d - Real.log x))) (Icc A d) :=
        continuousOn_const.mul
          ((continuousOn_id.rpow_const fun x (hx : x ∈ Icc A d) ↦
            Or.inl (hA.trans_le hx.1).ne').mul
            (continuousOn_const.sub
              (continuousOn_id.log fun x (hx : x ∈ Icc A d) ↦ (hA.trans_le hx.1).ne')))
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd hG_cont hG_deriv hci]
    dsimp only [G]
    have hAA : A ^ α * A ^ (1 - α) = A := by
      rw [← Real.rpow_add hA]; norm_num
    have hAd_pow : A ^ α * d ^ (1 - α) = A * (d / A) ^ (1 - α) := by
      have hdiv_A : A / A ^ (1 - α) = A ^ α := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hA.le]
        nth_rw 1 [← Real.rpow_one A]
        rw [← Real.rpow_add hA]
        congr 1; ring
      calc
        A ^ α * d ^ (1 - α) = (A / A ^ (1 - α)) * d ^ (1 - α) := by rw [hdiv_A]
        _ = A * (d ^ (1 - α) / A ^ (1 - α)) := by ring
        _ = A * (d / A) ^ (1 - α) := by rw [Real.div_rpow hdpos.le hA.le]
    rw [sub_self, zero_add, ← Real.log_div hdpos.ne' hA.ne']
    calc
      α * A ^ α * (d ^ (1 - α) / (1 - α) * (1 / (1 - α))) -
          α * A ^ α * (A ^ (1 - α) / (1 - α) * (Real.log (d / A) + 1 / (1 - α)))
        = α * (A ^ α * d ^ (1 - α)) / (1 - α) ^ 2 -
            α * (A ^ α * A ^ (1 - α)) / (1 - α) * (Real.log (d / A) + 1 / (1 - α)) := by
              field_simp [h1α]
      _ = α * (A * (d / A) ^ (1 - α)) / (1 - α) ^ 2 -
            α * A / (1 - α) * (Real.log (d / A) + 1 / (1 - α)) := by rw [hAd_pow, hAA]
      _ = α * A / (1 - α) ^ 2 * ((d / A) ^ (1 - α) - 1) -
            α * A / (1 - α) * Real.log (d / A) := by
              field_simp [h1α]; ring
  rw [coarseningTimeCRL_def, ← intervalIntegral.integral_add_adjacent_intervals hint0A hintAd,
    h0A, hAd]
  field_simp [hB, hα1', h1α]; ring

/-- Repaired continuum coarsening time expressed in terms of the surviving fraction `n ∈ (0, 1]`
for the power-law distribution with `0 < α`, `α ≠ 1`. -/
theorem coarseningTimeCRL_powerLawSurvival_as_n {α A B n : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hA : 0 < A) (hB : B ≠ 0) (hn0 : 0 < n) (hn1 : n ≤ 1) :
    coarseningTimeCRL B (powerLawSurvival α A) (A * n ^ (-1 / α)) =
      (α * A / (B * (α - 1))) * (1 / (α - 1) * (n ^ ((α - 1) / α) - 1) - Real.log n) := by
  have hpow_ge : 1 ≤ n ^ (-1 / α) := by
    have hnonpos : -1 / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le
    nth_rw 1 [← Real.rpow_zero n]
    exact Real.rpow_le_rpow_of_exponent_ge hn0 hn1 hnonpos
  have hd : A ≤ A * n ^ (-1 / α) := le_mul_of_one_le_right hA.le hpow_ge
  rw [coarseningTimeCRL_powerLawSurvival_ne_one hα hα1 hA hB hd, mul_div_cancel_left₀ _ hA.ne']
  have hpow_mul : (n ^ (-1 / α)) ^ (1 - α) = n ^ ((α - 1) / α) := by
    rw [← Real.rpow_mul hn0.le]
    congr 1
    field_simp [hα.ne']; ring
  have hlog : α * Real.log (n ^ (-1 / α)) = -Real.log n := by
    rw [Real.log_rpow hn0]
    field_simp [hα.ne']
  rw [hpow_mul, hlog]
  ring_nf

/-- Exact coarsening rate `n(t)` for the power-law distribution with `α = 1`. -/
theorem coarseningRate_powerLawSurvival_one {A B t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ht : 0 ≤ t) :
    coarseningRate B (powerLawSurvival 1 A) A t =
      Real.exp (1 - Real.sqrt (1 + 2 * B * t / A)) := by
  let s : ℝ := Real.sqrt (1 + 2 * B * t / A)
  let d : ℝ := A * Real.exp (s - 1)
  have harg : 0 ≤ 1 + 2 * B * t / A := by positivity
  have hs1 : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 2 * B * t / A by positivity])
  have hdA : A ≤ d := le_mul_of_one_le_right hA.le (Real.one_le_exp (sub_nonneg.mpr hs1))
  have hT : coarseningTimeCRL B (powerLawSurvival 1 A) d = t := by
    rw [coarseningTimeCRL_powerLawSurvival_one hA hB.ne' hdA]
    dsimp only [d]
    rw [mul_div_cancel_left₀ _ hA.ne', Real.log_exp]
    have hsq : s ^ 2 = 1 + 2 * B * t / A := Real.sq_sqrt harg
    have hquad : (s - 1) ^ 2 / 2 + (s - 1) = B * t / A := by
      calc
        (s - 1) ^ 2 / 2 + (s - 1) = (s ^ 2 - 1) / 2 := by ring
        _ = (1 + 2 * B * t / A - 1) / 2 := by rw [hsq]
        _ = B * t / A := by ring
    rw [hquad]
    field_simp [hA.ne', hB.ne']
  rw [coarseningRate_eq_of_eq hB hA.le (fun x _ ↦ powerLawSurvival_pos hA x)
    (powerLawSurvival_continuous 1 hA).continuousOn
    (powerLawSurvival_strictAntiOn zero_lt_one hA) hdA hT]
  rw [powerLawSurvival_eq_rpow hA hdA, Real.rpow_one]
  dsimp only [d]
  rw [div_mul_eq_div_div, div_self hA.ne', one_div, ← Real.exp_neg]
  congr 1; ring

private lemma powerLawSurvival_base (α A : ℝ) :
    ∀ x ∈ Icc 0 A, powerLawSurvival α A x = 1 :=
  fun _ hx ↦ by rw [powerLawSurvival_def, ite_eq_left hx.2]

private lemma tendsto_coarseningRate_powerLaw_zero {α A B : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (coarseningRate B (powerLawSurvival α A) A) atTop (𝓝 0) :=
  tendsto_coarseningRate_atTop_zero hB hA.le (powerLawSurvival_base α A)
    (fun x _ ↦ powerLawSurvival_pos hA x) (powerLawSurvival_continuous α hA).continuousOn
    (powerLawSurvival_strictAntiOn hα hA) (tendsto_powerLawSurvival_atTop hα hA)

private lemma powerLaw_time_eq_of_rate {α A B t : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hA : 0 < A) (hB : 0 < B) (ht : 0 ≤ t) :
    t = (α * A / (B * (α - 1))) *
      (1 / (α - 1) * ((coarseningRate B (powerLawSurvival α A) A t) ^ ((α - 1) / α) - 1) -
        Real.log (coarseningRate B (powerLawSurvival α A) A t)) := by
  have hs := coarseningInverseDist_spec hB hA.le (powerLawSurvival_base α A)
    (fun x _ ↦ powerLawSurvival_pos hA x) (powerLawSurvival_continuous α hA).continuousOn
    (powerLawSurvival_strictAntiOn hα hA) (tendsto_powerLawSurvival_atTop hα hA) ht
  let d : ℝ := coarseningInverseDist B (powerLawSurvival α A) A t
  let nt : ℝ := coarseningRate B (powerLawSurvival α A) A t
  have hnt_eq : nt = (A / d) ^ α := by
    dsimp only [nt]
    rw [coarseningRate_def]
    exact powerLawSurvival_eq_rpow hA hs.1
  have hd_eq : A * nt ^ (-1 / α) = d := by
    have hdpos : 0 < d := hA.trans_le hs.1
    rw [hnt_eq, ← Real.rpow_mul (div_pos hA hdpos).le]
    have hexp : α * (-1 / α) = -1 := by field_simp [hα.ne']
    rw [hexp, Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hA.ne']
  have hnt_pos : 0 < nt := coarseningRate_pos hA.le (fun x _ ↦ powerLawSurvival_pos hA x) t
  have hnt_le : nt ≤ 1 :=
    coarseningRate_le_one hA.le (powerLawSurvival_base α A) (powerLawSurvival_strictAntiOn hα hA) t
  have hcalc := coarseningTimeCRL_powerLawSurvival_as_n hα hα1 hA hB.ne' hnt_pos hnt_le
  rw [hd_eq, hs.2] at hcalc
  exact hcalc

/-- Algebraic large-time coarsening asymptotics for the power-law distribution with `0 < α < 1`. -/
theorem isEquivalent_coarseningRate_powerLaw_lt_one {α A B : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hB : 0 < B) :
    coarseningRate B (powerLawSurvival α A) A ~[atTop]
      fun t ↦ (t * B * (α - 1) ^ 2 / (α * A)) ^ (α / (α - 1)) := by
  let nt : ℝ → ℝ := coarseningRate B (powerLawSurvival α A) A
  let C : ℝ := B * (α - 1) ^ 2 / (α * A)
  let p : ℝ := (1 - α) / α
  have hα_ne : α ≠ 1 := hα1.ne
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα_ne
  have hC : 0 < C := div_pos (mul_pos hB (sq_pos_of_ne_zero hα_sub)) (mul_pos hα0 hA)
  have hp : 0 < p := div_pos (sub_pos.mpr hα1) hα0
  have hnt_tend0 : Tendsto nt atTop (𝓝 0) := tendsto_coarseningRate_powerLaw_zero hα0 hA hB
  have hnt_pos : ∀ t, 0 < nt t :=
    fun t ↦ coarseningRate_pos hA.le (fun x _ ↦ powerLawSurvival_pos hA x) t
  have hnt_gt0 : Tendsto nt atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hnt_tend0, Eventually.of_forall hnt_pos⟩
  have hpow_tend0 : Tendsto (fun t ↦ nt t ^ p) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hcont.tendsto.comp hnt_tend0
  have hlog_tend0 : Tendsto (fun t ↦ Real.log (nt t) * nt t ^ p) atTop (𝓝 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero hp).comp hnt_gt0
  have hprod_id : ∀ t ≥ 0,
      nt t ^ p * (C * t) = 1 - nt t ^ p - (α - 1) * (Real.log (nt t) * nt t ^ p) := by
    intro t ht
    have hteq := powerLaw_time_eq_of_rate hα0 hα_ne hA hB ht
    have hexp : (α - 1) / α = -p := by dsimp only [p]; ring
    have hCt : C * t = nt t ^ (-p) - 1 - (α - 1) * Real.log (nt t) := by
      calc
        C * t = C * ((α * A / (B * (α - 1))) *
            (1 / (α - 1) * (nt t ^ (-p) - 1) - Real.log (nt t))) := by
            conv_lhs => rw [hteq, hexp]
        _ = (α - 1) * (1 / (α - 1) * (nt t ^ (-p) - 1) - Real.log (nt t)) := by
            dsimp only [C]; field_simp [hα0.ne', hA.ne', hB.ne', hα_sub]
        _ = nt t ^ (-p) - 1 - (α - 1) * Real.log (nt t) := by
            field_simp [hα_sub]
    have hp_inv : nt t ^ p * nt t ^ (-p) = 1 := by
      rw [← Real.rpow_add (hnt_pos t), add_neg_cancel, Real.rpow_zero]
    rw [hCt]
    calc
      nt t ^ p * (nt t ^ (-p) - 1 - (α - 1) * Real.log (nt t))
        = nt t ^ p * nt t ^ (-p) - nt t ^ p - (α - 1) * (Real.log (nt t) * nt t ^ p) := by ring
      _ = 1 - nt t ^ p - (α - 1) * (Real.log (nt t) * nt t ^ p) := by rw [hp_inv]
  have hprod_tend1 : Tendsto (fun t ↦ nt t ^ p * (C * t)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun t ↦ 1 - nt t ^ p - (α - 1) * (Real.log (nt t) * nt t ^ p))
        atTop (𝓝 (1 - 0 - (α - 1) * 0)) :=
      (tendsto_const_nhds.sub hpow_tend0).sub (tendsto_const_nhds.mul hlog_tend0)
    rw [sub_zero, mul_zero, sub_zero] at hlim
    exact hlim.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (hprod_id t ht).symm)
  have hdiv_tend1 : Tendsto
      (fun t ↦ nt t / (t * B * (α - 1) ^ 2 / (α * A)) ^ (α / (α - 1))) atTop (𝓝 1) := by
    have hpow1 : Tendsto (fun t ↦ (nt t ^ p * (C * t)) ^ (1 / p)) atTop (𝓝 ((1 : ℝ) ^ (1 / p))) :=
      (Real.continuousAt_rpow_const 1 (1 / p) (Or.inl one_ne_zero)).tendsto.comp hprod_tend1
    rw [Real.one_rpow] at hpow1
    refine hpow1.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    have hCt_pos : 0 < C * t := mul_pos hC ht
    have harg_eq : t * B * (α - 1) ^ 2 / (α * A) = C * t := by
      dsimp only [C]; ring
    have hexp_eq : α / (α - 1) = -(1 / p) := by
      dsimp only [p]; field_simp [hα0.ne', hα_sub]; ring
    dsimp only
    rw [harg_eq, hexp_eq, Real.rpow_neg hCt_pos.le, div_inv_eq_mul,
      Real.mul_rpow (Real.rpow_nonneg (hnt_pos t).le p) hCt_pos.le,
      ← Real.rpow_mul (hnt_pos t).le]
    have hpp : p * (1 / p) = 1 := mul_one_div_cancel hp.ne'
    rw [hpp, Real.rpow_one]
  exact Asymptotics.isEquivalent_of_tendsto_one hdiv_tend1

/-- Exponential large-time coarsening asymptotics (with exact prefactor `exp (-1 / (α - 1))`)
for the power-law distribution with `1 < α`. -/
theorem isEquivalent_coarseningRate_powerLaw_gt_one {α A B : ℝ}
    (hα1 : 1 < α) (hA : 0 < A) (hB : 0 < B) :
    coarseningRate B (powerLawSurvival α A) A ~[atTop]
      fun t ↦ Real.exp (-1 / (α - 1)) * Real.exp (-t * B * (α - 1) / (α * A)) := by
  let nt : ℝ → ℝ := coarseningRate B (powerLawSurvival α A) A
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hα_ne : α ≠ 1 := hα1.ne'
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα1
  have hnt_tend0 : Tendsto nt atTop (𝓝 0) := tendsto_coarseningRate_powerLaw_zero hα0 hA hB
  have hnt_pos : ∀ t, 0 < nt t :=
    fun t ↦ coarseningRate_pos hA.le (fun x _ ↦ powerLawSurvival_pos hA x) t
  have hdiv_eq : ∀ t ≥ 0,
      nt t / (Real.exp (-1 / (α - 1)) * Real.exp (-t * B * (α - 1) / (α * A))) =
        Real.exp (1 / (α - 1) * nt t ^ ((α - 1) / α)) := by
    intro t ht
    have hteq := powerLaw_time_eq_of_rate hα0 hα_ne hA hB ht
    have hmul : t * B * (α - 1) / (α * A) =
        1 / (α - 1) * (nt t ^ ((α - 1) / α) - 1) - Real.log (nt t) := by
      calc
        t * B * (α - 1) / (α * A) =
            ((α * A / (B * (α - 1))) *
              (1 / (α - 1) * (nt t ^ ((α - 1) / α) - 1) - Real.log (nt t))) *
            B * (α - 1) / (α * A) := by conv_lhs => rw [hteq]
        _ = 1 / (α - 1) * (nt t ^ ((α - 1) / α) - 1) - Real.log (nt t) := by
            field_simp [hα0.ne', hA.ne', hB.ne', hα_sub.ne']
    have hlog : Real.log (nt t) =
        -1 / (α - 1) + (-t * B * (α - 1) / (α * A)) + 1 / (α - 1) * nt t ^ ((α - 1) / α) := by
      have hsub : Real.log (nt t) =
          1 / (α - 1) * (nt t ^ ((α - 1) / α) - 1) - t * B * (α - 1) / (α * A) := by
        linarith [hmul]
      rw [hsub]; ring
    have hnt_exp : nt t = Real.exp (-1 / (α - 1)) * Real.exp (-t * B * (α - 1) / (α * A)) *
        Real.exp (1 / (α - 1) * nt t ^ ((α - 1) / α)) := by
      calc
        nt t = Real.exp (Real.log (nt t)) := (Real.exp_log (hnt_pos t)).symm
        _ = Real.exp (-1 / (α - 1) + (-t * B * (α - 1) / (α * A)) +
              1 / (α - 1) * nt t ^ ((α - 1) / α)) := by rw [hlog]
        _ = Real.exp (-1 / (α - 1)) * Real.exp (-t * B * (α - 1) / (α * A)) *
              Real.exp (1 / (α - 1) * nt t ^ ((α - 1) / α)) := by
              rw [Real.exp_add, Real.exp_add]
    nth_rw 1 [hnt_exp]
    rw [mul_div_cancel_left₀ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne']
  have hpow_tend0 : Tendsto (fun t ↦ nt t ^ ((α - 1) / α)) atTop (𝓝 0) := by
    have hexp_pos : 0 < (α - 1) / α := div_pos hα_sub hα0
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((α - 1) / α)) 0 :=
      Real.continuousAt_rpow_const 0 ((α - 1) / α) (Or.inr hexp_pos.le)
    simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcont.tendsto.comp hnt_tend0
  have hexp_tend1 : Tendsto (fun t ↦ Real.exp (1 / (α - 1) * nt t ^ ((α - 1) / α)))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun t ↦ 1 / (α - 1) * nt t ^ ((α - 1) / α)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hpow_tend0
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
  refine Asymptotics.isEquivalent_of_tendsto_one
    (hexp_tend1.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (hdiv_eq t ht).symm))

/-! ## Section 4(b): Exponential initial distance distribution -/

/-- Standard exponential probability density supported on `[0, ∞)`. -/
def expDensity (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x) else 0

theorem expDensity_def (x : ℝ) :
    expDensity x = if 0 ≤ x then Real.exp (-x) else 0 := rfl

/-- Survival fraction `n(x)` associated with the exponential density `expDensity`. -/
def expSurvival (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else Real.exp (-x)

theorem expSurvival_def (x : ℝ) :
    expSurvival x = if x ≤ 0 then 1 else Real.exp (-x) := rfl

/-- For `0 ≤ x`, `expSurvival x = Real.exp (-x)`. -/
theorem expSurvival_eq_exp {x : ℝ} (hx : 0 ≤ x) :
    expSurvival x = Real.exp (-x) := by
  rw [expSurvival_def]
  split_ifs with h
  · have hx0 : x = 0 := le_antisymm h hx
    rw [hx0, neg_zero, Real.exp_zero]
  · rfl

/-- Positivity of `expSurvival x` for all `x`. -/
theorem expSurvival_pos (x : ℝ) : 0 < expSurvival x := by
  rw [expSurvival_def]
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- Continuity of `expSurvival` on `ℝ`. -/
theorem expSurvival_continuous : Continuous expSurvival := by
  refine continuousOn_univ.mp ?_
  have hcov : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by
    ext x
    simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]
    exact le_total x 0
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · refine ContinuousOn.congr (f := fun _ ↦ (1 : ℝ)) continuousOn_const fun x (hx : x ≤ 0) ↦ ?_
    rw [expSurvival_def, ite_eq_left hx]
  · have hcont : ContinuousOn (fun x ↦ Real.exp (-x)) (Ici 0) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    exact hcont.congr fun x hx ↦ expSurvival_eq_exp hx

/-- Strict antitone monotonicity of `expSurvival` on `[0, ∞)`. -/
theorem expSurvival_strictAntiOn : StrictAntiOn expSurvival (Ici 0) := by
  intro x hx y hy hxy
  rw [expSurvival_eq_exp hx, expSurvival_eq_exp hy]
  exact Real.exp_lt_exp.mpr (neg_lt_neg hxy)

/-- Decay `expSurvival x → 0` as `x → +∞`. -/
theorem tendsto_expSurvival_atTop : Tendsto expSurvival atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun x hx ↦ ?_)
  exact (expSurvival_eq_exp hx).symm

/-- Total probability integral of `expDensity` over `(0, ∞)` equals `1`. -/
theorem integral_Ioi_expDensity :
    ∫ x in Ioi (0 : ℝ), expDensity x = 1 := by
  have hcongr : ∫ x in Ioi (0 : ℝ), expDensity x = ∫ x in Ioi (0 : ℝ), Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [expDensity_def, ite_eq_left hx.le]
  rw [hcongr, integral_exp_neg_Ioi_zero]

/-- Exact relation `survivalFraction expDensity d = expSurvival d` for `d ≥ 0`. -/
theorem survivalFraction_expDensity {d : ℝ} (hd : 0 ≤ d) :
    survivalFraction expDensity d = expSurvival d := by
  rw [survivalFraction_def]
  have hcongr : ∫ x in (0 : ℝ)..d, expDensity x = ∫ x in (0 : ℝ)..d, Real.exp (-x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hd] at hx
    rw [expDensity_def, ite_eq_left hx.1]
  have hF_deriv : ∀ x, HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-x)) x := fun x ↦ by
    convert (hasDerivAt_neg x).exp.neg using 1
    simp
  have hci : IntervalIntegrable (fun x ↦ Real.exp (-x)) volume 0 d :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 d
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x) hci,
    neg_zero, Real.exp_zero, expSurvival_eq_exp hd]
  ring

/-- Exact continuum coarsening time for the exponential distribution. -/
theorem coarseningTimeCRL_expSurvival {B d : ℝ} (hB : B ≠ 0) (hd : 0 ≤ d) :
    coarseningTimeCRL B expSurvival d = (1 / B) * (d - 1 + Real.exp (-d)) := by
  have hcongr : ∫ x in (0 : ℝ)..d, expSurvival x * Real.log (expSurvival x / expSurvival d) =
      ∫ x in (0 : ℝ)..d, Real.exp (-x) * (d - x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hd] at hx
    rw [expSurvival_eq_exp hx.1, expSurvival_eq_exp hd, ← Real.exp_sub, Real.log_exp]
    ring_nf
  let F : ℝ → ℝ := fun x ↦ Real.exp (-x) * (x - d + 1)
  have hF_deriv : ∀ x, HasDerivAt F (Real.exp (-x) * (d - x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      convert (hasDerivAt_neg x).exp using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t - d + 1) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const d).add_const 1
    convert h1.mul h2 using 1
    ring
  have hci : IntervalIntegrable (fun x ↦ Real.exp (-x) * (d - x)) volume 0 d :=
    ((Real.continuous_exp.comp continuous_neg).mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 d
  rw [coarseningTimeCRL_def, hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x) hci]
  dsimp only [F]
  rw [sub_self, zero_add, mul_one, zero_sub, neg_zero, Real.exp_zero]
  field_simp [hB]
  ring

/-- Exact continuum coarsening time expressed in terms of the surviving fraction `n ∈ (0, 1]`
for the exponential distribution. -/
theorem coarseningTimeCRL_expSurvival_as_n {B n : ℝ} (hB : B ≠ 0) (hn0 : 0 < n) (hn1 : n ≤ 1) :
    coarseningTimeCRL B expSurvival (-Real.log n) = (1 / B) * (n - 1 - Real.log n) := by
  have hd : 0 ≤ -Real.log n := neg_nonneg.mpr (Real.log_nonpos hn0.le hn1)
  rw [coarseningTimeCRL_expSurvival hB hd, neg_neg, Real.exp_log hn0]
  ring_nf

/-- Exponential large-time coarsening asymptotics (with exact prefactor `exp (-1)`) for the
exponential initial distance distribution. -/
theorem isEquivalent_coarseningRate_exp {B : ℝ} (hB : 0 < B) :
    coarseningRate B expSurvival 0 ~[atTop] fun t ↦ Real.exp (-1) * Real.exp (-B * t) := by
  let nt : ℝ → ℝ := coarseningRate B expSurvival 0
  have hn_base : ∀ x ∈ Icc (0 : ℝ) 0, expSurvival x = 1 := fun x hx ↦ by
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    rw [hx0, expSurvival_def, ite_eq_left le_rfl]
  have hn_pos : ∀ x, 0 ≤ x → 0 < expSurvival x := fun x _ ↦ expSurvival_pos x
  have hn_cont : ContinuousOn expSurvival (Ici 0) := expSurvival_continuous.continuousOn
  have hn_tend : Tendsto expSurvival atTop (𝓝 0) := tendsto_expSurvival_atTop
  have hnt_tend0 : Tendsto nt atTop (𝓝 0) :=
    tendsto_coarseningRate_atTop_zero hB le_rfl hn_base hn_pos hn_cont expSurvival_strictAntiOn
      hn_tend
  have hnt_pos : ∀ t, 0 < nt t := fun t ↦ coarseningRate_pos le_rfl hn_pos t
  have hdiv_eq : ∀ t ≥ 0,
      nt t / (Real.exp (-1) * Real.exp (-B * t)) = Real.exp (nt t) := by
    intro t ht
    have hs := coarseningInverseDist_spec hB le_rfl hn_base hn_pos hn_cont expSurvival_strictAntiOn
      hn_tend ht
    let d : ℝ := coarseningInverseDist B expSurvival 0 t
    have hnt_exp : nt t = Real.exp (-d) := by
      dsimp only [nt]
      rw [coarseningRate_def]
      exact expSurvival_eq_exp hs.1
    have hd_eq : -Real.log (nt t) = d := by
      rw [hnt_exp, Real.log_exp, neg_neg]
    have hnt_le : nt t ≤ 1 := coarseningRate_le_one le_rfl hn_base expSurvival_strictAntiOn t
    have htime := coarseningTimeCRL_expSurvival_as_n hB.ne' (hnt_pos t) hnt_le
    rw [hd_eq, hs.2] at htime
    have hBt : B * t = nt t - 1 - Real.log (nt t) := by
      calc
        B * t = B * ((1 / B) * (nt t - 1 - Real.log (nt t))) := by conv_lhs => rw [htime]
        _ = nt t - 1 - Real.log (nt t) := by field_simp [hB.ne']
    have hlog : Real.log (nt t) = -1 + (-B * t) + nt t := by
      have hsub : Real.log (nt t) = nt t - 1 - B * t := by linarith [hBt]
      rw [hsub]; ring
    have hnt_prod : nt t = Real.exp (-1) * Real.exp (-B * t) * Real.exp (nt t) := by
      calc
        nt t = Real.exp (Real.log (nt t)) := (Real.exp_log (hnt_pos t)).symm
        _ = Real.exp (-1 + (-B * t) + nt t) := by rw [hlog]
        _ = Real.exp (-1) * Real.exp (-B * t) * Real.exp (nt t) := by
              rw [Real.exp_add, Real.exp_add]
    nth_rw 1 [hnt_prod]
    rw [mul_div_cancel_left₀ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne']
  have hexp_tend1 : Tendsto (fun t ↦ Real.exp (nt t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hnt_tend0
  exact Asymptotics.isEquivalent_of_tendsto_one
    (hexp_tend1.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (hdiv_eq t ht).symm))

end Papers.arxiv_1207_1057

end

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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1204_4386.ConstantConductivity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Regime Classification Across Critical Exponent `ω = -1 / 2`

Formalization of the sonic curve and its zero-temperature limit trichotomy across `ω = -1 / 2`,
the exact hodograph integrating factor and homogeneous basis, the sonic-gap derivative and
monotonicity laws, the subsonic central-value obstruction and subcritical turning-point exclusion,
the explicit integral construction of globally continuous, strictly antitone, positive self-similar
solutions for every `ω ∈ (-1, -1 / 2]` and `x₀ > sonicTemp ω`, refutation of universal
discontinuity in the supercritical range `ω > -1 / 2`, and genuine PDE-solution witnesses for the
display discrepancies in `choi.tex` (lines 209-220, 272-280).

## Main declarations

- **Sonic curve and zero-temperature trichotomy**: `sonicCurve`, `sonicCurve_pos`,
  `sonicCurve_neg_half`, `sonicCurve_zero`, `hasDerivAt_sonicCurve`,
  `tendsto_sonicCurve_zero_of_gt`, `sonicCurve_eq_one_of_eq`, `tendsto_sonicCurve_atTop_of_lt`.
- **Hodograph integrating factor and sonic-gap law**: `hodographDenom_neg_of_lt`,
  `hodographDenom_pos_of_gt`, `hodographIntegratingFactor`, `hodographIntegratingFactor_pos`,
  `hasDerivAt_hodographIntegratingFactor`, `strictMonoOn_hodographIntegratingFactor_Ioo`,
  `strictAntiOn_hodographIntegratingFactor_Ioi`, `hodographHomogBasis`,
  `hodographHomogBasis_eq_inv`, `hodographIntegratingFactor_mul_hodographHomogBasis`,
  `hodographHomogBasis_pos`, `hodographHomogBasis_sonicTemp`,
  `continuousOn_hodographHomogBasis_Ioi`, `hasDerivAt_hodographHomogBasis`,
  `tendsto_hodographHomogBasis_zero_right`, `sonicGapIntegrand`, `hasDerivAt_sonicGap`,
  `strictMonoOn_sonicGap_of_lt`,
  `deriv_sonicGap_eq_zero_of_eq`, `strictAntiOn_sonicGap_of_gt`, `monotoneOn_sonicGap_of_le`.
- **Subsonic central-value obstruction and turning-point exclusion**:
  `not_nonneg_of_isHodographODESolOn_subsonic_zero`,
  `deriv_neg_and_strictAntiOn_of_subcritical_supersonic`.
- **Global continuous self-similar solutions for `-1 < ω ≤ -1 / 2` and supercritical witness**:
  `subcritInnerConst`, `subcritGlobalY`, `subcritGlobalY_of_lt`, `subcritGlobalY_sonicTemp`,
  `subcritGlobalY_of_gt`, `subcritGlobalY_self_eq_zero`, `isHodographODESolOn_subcritGlobalY_inner`,
  `deriv_subcritGlobalY_neg_of_lt`, `tendsto_subcritGlobalY_zero_right`,
  `isHodographODESolOn_subcritGlobalY_outer`, `deriv_subcritGlobalY_neg_of_gt`,
  `continuousOn_subcritGlobalY_Ioc`, `strictAntiOn_subcritGlobalY_Ioc`,
  `exists_continuous_positive_selfSim_of_le_neg_half`, `supercritical_not_always_discontinuous`.
- **Genuine PDE-solution discrepancy witnesses**: `erratum_line213_solution_witness`,
  `erratum_line218_solution_witness`.

## Source correspondence

- `choi.tex` (`lines 209-220`, `272-280`):
  - Critical exponent `ω = -1 / 2` and continuous subcritical regime (`lines 272-273`, `278`):
    `sonicCurve`, `tendsto_sonicCurve_zero_of_gt`, `sonicCurve_eq_one_of_eq`,
    `tendsto_sonicCurve_atTop_of_lt`, `hodographIntegratingFactor`, `hodographHomogBasis`,
    `hasDerivAt_sonicGap`, `strictMonoOn_sonicGap_of_lt`, `deriv_sonicGap_eq_zero_of_eq`,
    `strictAntiOn_sonicGap_of_gt`, `not_nonneg_of_isHodographODESolOn_subsonic_zero`,
    `deriv_neg_and_strictAntiOn_of_subcritical_supersonic`, `subcritGlobalY`,
    `exists_continuous_positive_selfSim_of_le_neg_half`.
  - Supercritical regime summary (`lines 273`, `279`): `supercritical_not_always_discontinuous`.
  - Self-similar flux and constitutive parameter displays (`lines 209-220`):
    `erratum_line213_solution_witness`, `erratum_line218_solution_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1204_4386

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Sonic Curve and Zero-Temperature Limit Trichotomy Across `ω = -1 / 2` -/

/-- Sonic turning-point curve $S_\omega(x) = 4(\omega + 1)^2 x^{2\omega + 1}$ appearing in the
numerator of the hodograph linear ODE. -/
noncomputable def sonicCurve (ω x : ℝ) : ℝ := 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.sonicCurve`. -/
theorem sonicCurve_def (ω : ℝ) : sonicCurve ω = fun x ↦ 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.sonicCurve`. -/
@[simp, grind =]
theorem sonicCurve_apply (ω x : ℝ) : sonicCurve ω x = 4 * (ω + 1) ^ 2 * x ^ (2 * ω + 1) := rfl

/-- Expresses `hodographRHS` in terms of the sonic gap `y - sonicCurve ω x`. -/
theorem hodographRHS_eq_sub_sonicCurve_div (ω x y : ℝ) :
    hodographRHS ω x y = (y - sonicCurve ω x) / hodographDenom ω x := by
  rw [hodographRHS_apply, sonicCurve_apply]

/-- Strict positivity of `sonicCurve ω x` for `-1 < ω` and `0 < x`. -/
theorem sonicCurve_pos {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x) : 0 < sonicCurve ω x := by
  rw [sonicCurve_apply]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos hx _)

/-- At the critical exponent `ω = -1 / 2`, `sonicCurve (-(1 / 2)) x = 1` for every `x : ℝ`. -/
theorem sonicCurve_neg_half (x : ℝ) : sonicCurve (-(1 / 2 : ℝ)) x = 1 := by
  rw [sonicCurve_apply, show (2 * (-(1 / 2 : ℝ)) + 1 : ℝ) = 0 by norm_num, Real.rpow_zero]
  norm_num

/-- At constant conductivity `ω = 0`, `sonicCurve 0 x = 4 * x` for every `x : ℝ`. -/
theorem sonicCurve_zero (x : ℝ) : sonicCurve 0 x = 4 * x := by
  rw [sonicCurve_apply, show (2 * (0 : ℝ) + 1 : ℝ) = 1 by norm_num, Real.rpow_one]
  ring

/-- Derivative of `sonicCurve ω` at any positive temperature `0 < x`. -/
theorem hasDerivAt_sonicCurve {ω x : ℝ} (hx : 0 < x) :
    HasDerivAt (sonicCurve ω) (4 * (ω + 1) ^ 2 * (2 * ω + 1) * x ^ (2 * ω)) x := by
  refine ((Real.hasDerivAt_rpow_const (p := 2 * ω + 1) (Or.inl hx.ne')).const_mul
    (4 * (ω + 1) ^ 2)).congr_deriv ?_
  rw [show 2 * ω + 1 - 1 = 2 * ω by ring]; ring

/-- Continuity of `sonicCurve ω` on `(0, ∞)`. -/
theorem continuousOn_sonicCurve_Ioi (ω : ℝ) : ContinuousOn (sonicCurve ω) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_sonicCurve hx).continuousAt.continuousWithinAt

/-- Antitonicity of `sonicCurve ω` on `(0, ∞)` when `ω ≤ -(1 / 2 : ℝ)`. -/
theorem antitoneOn_sonicCurve_Ioi_of_le {ω : ℝ} (hω : ω ≤ -(1 / 2 : ℝ)) :
    AntitoneOn (sonicCurve ω) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (continuousOn_sonicCurve_Ioi ω)
    (fun _ hx ↦ (hasDerivAt_sonicCurve (interior_subset hx)).differentiableAt
      |>.differentiableWithinAt) fun x hx ↦ ?_
  have hx_pos : 0 < x := interior_subset hx
  rw [(hasDerivAt_sonicCurve hx_pos).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith))
    (Real.rpow_pos_of_pos hx_pos _).le

private lemma tendsto_rpow_nhdsGT_zero_atTop {p : ℝ} (hp : p < 0) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ p) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine ((tendsto_rpow_atTop (by linarith : 0 < -p)).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Function.comp_apply, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]

/-- Supercritical zero-temperature sonic limit: when `-(1 / 2 : ℝ) < ω`, `sonicCurve ω x → 0` as
`x → 0⁺`. -/
theorem tendsto_sonicCurve_zero_of_gt {ω : ℝ} (hω : -(1 / 2 : ℝ) < ω) :
    Filter.Tendsto (sonicCurve ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp : 0 < 2 * ω + 1 := by linarith
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (2 * ω + 1)) 0 :=
    Real.continuousAt_rpow_const 0 (2 * ω + 1) (Or.inr hp.le)
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (2 * ω + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow hp.ne'] at ht
  simpa [sonicCurve_def] using hrpow.const_mul (4 * (ω + 1) ^ 2)

/-- Critical sonic constancy: when `ω = -(1 / 2 : ℝ)`, `sonicCurve ω x = 1` for every `x : ℝ`. -/
theorem sonicCurve_eq_one_of_eq {ω : ℝ} (hω : ω = -(1 / 2 : ℝ)) (x : ℝ) : sonicCurve ω x = 1 :=
  hω ▸ sonicCurve_neg_half x

/-- Subcritical zero-temperature sonic divergence: when `-1 < ω` and `ω < -(1 / 2 : ℝ)`,
`sonicCurve ω x → +∞` as `x → 0⁺`. -/
theorem tendsto_sonicCurve_atTop_of_lt {ω : ℝ} (hω_gt : -1 < ω) (hω_lt : ω < -(1 / 2 : ℝ)) :
    Filter.Tendsto (sonicCurve ω) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hc : 0 < 4 * (ω + 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  exact (tendsto_rpow_nhdsGT_zero_atTop (by linarith : 2 * ω + 1 < 0)).const_mul_atTop hc

/-! ### 2. Exact Hodograph Integrating Factor and Sonic-Gap Monotonicity Law -/

/-- Strict negativity of `hodographDenom ω x` in the subsonic regime `0 < x < sonicTemp ω`
(`-1 < ω`). -/
theorem hodographDenom_neg_of_lt {ω x : ℝ} (hω : -1 < ω) (hx_pos : 0 < x)
    (hx_lt : x < sonicTemp ω) :
    hodographDenom ω x < 0 := by
  have h1 : 0 < ω + 1 := by linarith
  have hpow : x ^ (ω + 1) < (ω + 2) / (ω + 1) :=
    sonicTemp_rpow_add_one hω ▸ Real.rpow_lt_rpow hx_pos.le hx_lt h1
  have hm := (lt_div_iff₀' h1).mp hpow
  rw [hodographDenom_apply]
  exact mul_neg_of_pos_of_neg hx_pos (by linarith)

/-- Strict positivity of `hodographDenom ω x` in the supersonic regime `sonicTemp ω < x`
(`-1 < ω`). -/
theorem hodographDenom_pos_of_gt {ω x : ℝ} (hω : -1 < ω) (hx_gt : sonicTemp ω < x) :
    0 < hodographDenom ω x := by
  have h1 : 0 < ω + 1 := by linarith
  have hs_pos : 0 < sonicTemp ω := sonicTemp_pos hω
  have hpow : (ω + 2) / (ω + 1) < x ^ (ω + 1) :=
    sonicTemp_rpow_add_one hω ▸ Real.rpow_lt_rpow hs_pos.le hx_gt h1
  have hm := (div_lt_iff₀' h1).mp hpow
  rw [hodographDenom_apply]
  exact mul_pos (hs_pos.trans hx_gt) (by linarith)

/-- Exact integrating factor
$M_\omega(x) = x^{1 / (\omega + 2)}
\bigl|(\omega + 1)x^{\omega + 1} - (\omega + 2)\bigr|^{-1 / ((\omega + 1)(\omega + 2))}$
for the hodograph linear ODE. -/
noncomputable def hodographIntegratingFactor (ω x : ℝ) : ℝ :=
  x ^ (1 / (ω + 2)) * |(ω + 1) * x ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2))))

/-- Explicit defining formula for `Papers.arxiv_1204_4386.hodographIntegratingFactor`. -/
theorem hodographIntegratingFactor_def (ω : ℝ) :
    hodographIntegratingFactor ω = fun x ↦
      x ^ (1 / (ω + 2)) * |(ω + 1) * x ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2)))) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.hodographIntegratingFactor`. -/
@[simp, grind =]
theorem hodographIntegratingFactor_apply (ω x : ℝ) :
    hodographIntegratingFactor ω x =
      x ^ (1 / (ω + 2)) * |(ω + 1) * x ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2)))) := rfl

private lemma sonicFactor_ne_zero {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x) (hne : x ≠ sonicTemp ω) :
    (ω + 1) * x ^ (ω + 1) - (ω + 2) ≠ 0 := by
  have hd : hodographDenom ω x ≠ 0 := mt (hodographDenom_eq_zero_iff hω hx).mp hne
  intro h0; apply hd
  rw [hodographDenom_apply, show (ω + 1) * x ^ (ω + 1) - ω - 2 =
    (ω + 1) * x ^ (ω + 1) - (ω + 2) by ring, h0, mul_zero]

/-- Strict positivity of `hodographIntegratingFactor ω x` for `-1 < ω`, `0 < x`, and
`x ≠ sonicTemp ω`. -/
theorem hodographIntegratingFactor_pos {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x)
    (hne : x ≠ sonicTemp ω) :
    0 < hodographIntegratingFactor ω x :=
  mul_pos (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos (abs_pos.mpr (sonicFactor_ne_zero hω hx hne)) _)

private lemma hasDerivAt_abs_rpow_comp {u : ℝ → ℝ} {u' x q : ℝ}
    (hu : HasDerivAt u u' x) (hne : u x ≠ 0) :
    HasDerivAt (fun z ↦ |u z| ^ q) (|u x| ^ q * (q * u' / u x)) x := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hneg_pos : 0 < -u x := neg_pos.mpr hneg
    have hev : (fun z ↦ |u z| ^ q) =ᶠ[𝓝 x] fun z ↦ (-u z) ^ q := by
      filter_upwards [hu.continuousAt.tendsto (Iio_mem_nhds hneg)] with z (hz : u z < 0)
      rw [abs_of_neg hz]
    refine (((hu.neg).rpow_const (p := q) (Or.inl hneg_pos.ne')).congr_of_eventuallyEq
      hev).congr_deriv ?_
    change -u' * q * (-u x) ^ (q - 1) = |u x| ^ q * (q * u' / u x)
    rw [abs_of_neg hneg, Real.rpow_sub hneg_pos, Real.rpow_one]
    field_simp [hne, hneg_pos.ne']
  · have hev : (fun z ↦ |u z| ^ q) =ᶠ[𝓝 x] fun z ↦ u z ^ q := by
      filter_upwards [hu.continuousAt.tendsto (Ioi_mem_nhds hpos)] with z (hz : 0 < u z)
      rw [abs_of_pos hz]
    refine ((hu.rpow_const (p := q) (Or.inl hpos.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos, Real.rpow_sub hpos, Real.rpow_one]
    field_simp [hne]

/-- Exact derivative identity `M'(x) = -M(x) / hodographDenom ω x` for
`hodographIntegratingFactor ω` away from `0` and `sonicTemp ω` (`-1 < ω`). -/
theorem hasDerivAt_hodographIntegratingFactor {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x)
    (hne : x ≠ sonicTemp ω) :
    HasDerivAt (hodographIntegratingFactor ω)
      (-hodographIntegratingFactor ω x / hodographDenom ω x) x := by
  set p : ℝ := 1 / (ω + 2)
  set q : ℝ := -(1 / ((ω + 1) * (ω + 2)))
  let u : ℝ → ℝ := fun z ↦ (ω + 1) * z ^ (ω + 1) - (ω + 2)
  have h1 : ω + 1 ≠ 0 := by linarith
  have h2 : ω + 2 ≠ 0 := by linarith
  have hu_ne : u x ≠ 0 := sonicFactor_ne_zero hω hx hne
  have hdA : HasDerivAt (fun z : ℝ ↦ z ^ p) (x ^ p * (p / x)) x := by
    refine (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).congr_deriv ?_
    rw [Real.rpow_sub hx, Real.rpow_one]; field_simp [hx.ne']
  have hdu : HasDerivAt u ((ω + 1) ^ 2 * x ^ ω) x := by
    refine (((Real.hasDerivAt_rpow_const (p := ω + 1) (Or.inl hx.ne')).const_mul
      (ω + 1)).sub_const (ω + 2)).congr_deriv ?_
    rw [show ω + 1 - 1 = ω by ring]; ring
  have hdB := hasDerivAt_abs_rpow_comp (q := q) hdu hu_ne
  refine (hdA.mul hdB).congr_deriv ?_
  have hxpow : x * x ^ ω = x ^ (ω + 1) := by
    calc x * x ^ ω = x ^ (1 : ℝ) * x ^ ω := by rw [Real.rpow_one]
      _ = x ^ (1 + ω) := (Real.rpow_add hx 1 ω).symm
      _ = x ^ (ω + 1) := by ring_nf
  have hdenom_eq : hodographDenom ω x = x * u x := by
    rw [hodographDenom_apply]; dsimp only [u]; ring
  have hlog : p / x + q * ((ω + 1) ^ 2 * x ^ ω) / u x = -1 / hodographDenom ω x := by
    rw [hdenom_eq]; dsimp only [p, q]
    have hnum : u x - (ω + 1) * (x * x ^ ω) = -(ω + 2) := by rw [hxpow]; dsimp only [u]; ring
    calc 1 / (ω + 2) / x + -(1 / ((ω + 1) * (ω + 2))) * ((ω + 1) ^ 2 * x ^ ω) / u x
        = (u x - (ω + 1) * (x * x ^ ω)) / ((ω + 2) * (x * u x)) := by
            field_simp [h1, h2, hx.ne', hu_ne]; ring
      _ = -(ω + 2) / ((ω + 2) * (x * u x)) := by rw [hnum]
      _ = -1 / (x * u x) := by field_simp [h2, hx.ne', hu_ne]
  rw [hodographIntegratingFactor_apply]
  change x ^ p * (p / x) * |u x| ^ q + x ^ p * (|u x| ^ q * (q * ((ω + 1) ^ 2 * x ^ ω) / u x)) =
    -(x ^ p * |u x| ^ q) / hodographDenom ω x
  calc x ^ p * (p / x) * |u x| ^ q + x ^ p * (|u x| ^ q * (q * ((ω + 1) ^ 2 * x ^ ω) / u x))
      = (x ^ p * |u x| ^ q) * (p / x + q * ((ω + 1) ^ 2 * x ^ ω) / u x) := by ring
    _ = (x ^ p * |u x| ^ q) * (-1 / hodographDenom ω x) := by rw [hlog]
    _ = -(x ^ p * |u x| ^ q) / hodographDenom ω x := by ring

/-- Strict monotonicity of `hodographIntegratingFactor ω` on the subsonic interval
`(0, sonicTemp ω)` (`-1 < ω`). -/
theorem strictMonoOn_hodographIntegratingFactor_Ioo {ω : ℝ} (hω : -1 < ω) :
    StrictMonoOn (hodographIntegratingFactor ω) (Set.Ioo 0 (sonicTemp ω)) := by
  have hcont : ContinuousOn (hodographIntegratingFactor ω) (Set.Ioo 0 (sonicTemp ω)) :=
    fun x hx ↦ (hasDerivAt_hodographIntegratingFactor hω hx.1 hx.2.ne).continuousAt
      |>.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (sonicTemp ω)) hcont fun x hx_int ↦ ?_
  have hx : x ∈ Set.Ioo 0 (sonicTemp ω) := interior_subset hx_int
  rw [(hasDerivAt_hodographIntegratingFactor hω hx.1 hx.2.ne).deriv]
  exact div_pos_of_neg_of_neg
    (neg_neg_of_pos (hodographIntegratingFactor_pos hω hx.1 hx.2.ne))
    (hodographDenom_neg_of_lt hω hx.1 hx.2)

/-- Strict antitonicity of `hodographIntegratingFactor ω` on the supersonic half-line
`(sonicTemp ω, ∞)` (`-1 < ω`). -/
theorem strictAntiOn_hodographIntegratingFactor_Ioi {ω : ℝ} (hω : -1 < ω) :
    StrictAntiOn (hodographIntegratingFactor ω) (Set.Ioi (sonicTemp ω)) := by
  have hs_pos : 0 < sonicTemp ω := sonicTemp_pos hω
  have hcont : ContinuousOn (hodographIntegratingFactor ω) (Set.Ioi (sonicTemp ω)) :=
    fun x (hx : sonicTemp ω < x) ↦
      (hasDerivAt_hodographIntegratingFactor hω (hs_pos.trans hx) hx.ne').continuousAt
        |>.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi (sonicTemp ω)) hcont fun x hx_int ↦ ?_
  have hx : sonicTemp ω < x := interior_subset hx_int
  rw [(hasDerivAt_hodographIntegratingFactor hω (hs_pos.trans hx) hx.ne').deriv]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (hodographIntegratingFactor_pos hω (hs_pos.trans hx) hx.ne'))
    (hodographDenom_pos_of_gt hω hx)

/-- Homogeneous basis solution
$N_\omega(x) = x^{-1 / (\omega + 2)}
\bigl|(\omega + 1)x^{\omega + 1} - (\omega + 2)\bigr|^{1 / ((\omega + 1)(\omega + 2))}$
of the homogeneous hodograph ODE, equal to `(hodographIntegratingFactor ω x)⁻¹` off `sonicTemp ω`
and vanishing continuously at `sonicTemp ω`. -/
noncomputable def hodographHomogBasis (ω x : ℝ) : ℝ :=
  x ^ (-(1 / (ω + 2))) * |(ω + 1) * x ^ (ω + 1) - (ω + 2)| ^ (1 / ((ω + 1) * (ω + 2)))

/-- Explicit defining formula for `Papers.arxiv_1204_4386.hodographHomogBasis`. -/
theorem hodographHomogBasis_def (ω : ℝ) :
    hodographHomogBasis ω = fun x ↦
      x ^ (-(1 / (ω + 2))) * |(ω + 1) * x ^ (ω + 1) - (ω + 2)| ^ (1 / ((ω + 1) * (ω + 2))) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.hodographHomogBasis`. -/
@[simp, grind =]
theorem hodographHomogBasis_apply (ω x : ℝ) :
    hodographHomogBasis ω x =
      x ^ (-(1 / (ω + 2))) * |(ω + 1) * x ^ (ω + 1) - (ω + 2)| ^ (1 / ((ω + 1) * (ω + 2))) := rfl

/-- Reciprocal identity `hodographHomogBasis ω x = (hodographIntegratingFactor ω x)⁻¹` for
`0 ≤ x`. -/
theorem hodographHomogBasis_eq_inv {ω x : ℝ} (hx : 0 ≤ x) :
    hodographHomogBasis ω x = (hodographIntegratingFactor ω x)⁻¹ := by
  rw [hodographHomogBasis_apply, hodographIntegratingFactor_apply, mul_inv,
    Real.rpow_neg hx, Real.rpow_neg (abs_nonneg _), inv_inv]

/-- Product identity `hodographIntegratingFactor ω x * hodographHomogBasis ω x = 1` away from `0`
and `sonicTemp ω` (`-1 < ω`). -/
theorem hodographIntegratingFactor_mul_hodographHomogBasis {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x)
    (hne : x ≠ sonicTemp ω) :
    hodographIntegratingFactor ω x * hodographHomogBasis ω x = 1 := by
  rw [hodographHomogBasis_eq_inv hx.le,
    mul_inv_cancel₀ (hodographIntegratingFactor_pos hω hx hne).ne']

/-- Strict positivity of `hodographHomogBasis ω x` for `-1 < ω`, `0 < x`, and `x ≠ sonicTemp ω`. -/
theorem hodographHomogBasis_pos {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x) (hne : x ≠ sonicTemp ω) :
    0 < hodographHomogBasis ω x :=
  hodographHomogBasis_eq_inv hx.le ▸ inv_pos.mpr (hodographIntegratingFactor_pos hω hx hne)

/-- Sonic vanishing `hodographHomogBasis ω (sonicTemp ω) = 0` for `-1 < ω`. -/
theorem hodographHomogBasis_sonicTemp {ω : ℝ} (hω : -1 < ω) :
    hodographHomogBasis ω (sonicTemp ω) = 0 := by
  have h1 : 0 < ω + 1 := by linarith
  have hexp : (1 / ((ω + 1) * (ω + 2)) : ℝ) ≠ 0 :=
    one_div_ne_zero (mul_pos h1 (by linarith)).ne'
  rw [hodographHomogBasis_apply, sonicTemp_rpow_add_one hω, mul_div_cancel₀ _ h1.ne',
    sub_self, abs_zero, Real.zero_rpow hexp, mul_zero]

/-- Continuity of `hodographHomogBasis ω` across the entire positive half-line `(0, ∞)`
(`-1 < ω`), including across `sonicTemp ω`. -/
theorem continuousOn_hodographHomogBasis_Ioi {ω : ℝ} (hω : -1 < ω) :
    ContinuousOn (hodographHomogBasis ω) (Set.Ioi 0) := by
  have hq_nn : 0 ≤ 1 / ((ω + 1) * (ω + 2)) :=
    (one_div_pos.mpr (mul_pos (by linarith) (by linarith))).le
  have hA : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 / (ω + 2)))) (Set.Ioi 0) :=
    fun x (hx : 0 < x) ↦ (Real.continuousAt_rpow_const x _ (Or.inl hx.ne')).continuousWithinAt
  have hr : ContinuousOn (fun x : ℝ ↦ x ^ (ω + 1)) (Set.Ioi 0) :=
    fun x (hx : 0 < x) ↦ (Real.continuousAt_rpow_const x _ (Or.inl hx.ne')).continuousWithinAt
  exact hA.mul ((Real.continuous_rpow_const hq_nn).comp_continuousOn
    (((continuousOn_const.mul hr).sub continuousOn_const).abs))

/-- Derivative `N'(x) = N(x) / hodographDenom ω x` of `hodographHomogBasis ω` away from `0` and
`sonicTemp ω` (`-1 < ω`). -/
theorem hasDerivAt_hodographHomogBasis {ω x : ℝ} (hω : -1 < ω) (hx : 0 < x)
    (hne : x ≠ sonicTemp ω) :
    HasDerivAt (hodographHomogBasis ω) (hodographHomogBasis ω x / hodographDenom ω x) x := by
  have hM_pos := hodographIntegratingFactor_pos hω hx hne
  have hev : hodographHomogBasis ω =ᶠ[𝓝 x] fun z ↦ (hodographIntegratingFactor ω z)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with z (hz : 0 < z)
    exact hodographHomogBasis_eq_inv hz.le
  refine (((hasDerivAt_hodographIntegratingFactor hω hx hne).inv hM_pos.ne').congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [hodographHomogBasis_eq_inv hx.le]
  field_simp [hM_pos.ne']

/-- Zero-temperature divergence `hodographHomogBasis ω x → +∞` as `x → 0⁺` (`-1 < ω`). -/
theorem tendsto_hodographHomogBasis_zero_right {ω : ℝ} (hω : -1 < ω) :
    Filter.Tendsto (hodographHomogBasis ω) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h1 : 0 < ω + 1 := by linarith
  have h2 : 0 < ω + 2 := by linarith
  have hA := tendsto_rpow_nhdsGT_zero_atTop (neg_neg_of_pos (one_div_pos.mpr h2))
  have hq : 0 < 1 / ((ω + 1) * (ω + 2)) := one_div_pos.mpr (mul_pos h1 h2)
  let g : ℝ → ℝ := fun x ↦ |(ω + 1) * x ^ (ω + 1) - (ω + 2)| ^ (1 / ((ω + 1) * (ω + 2)))
  have hg_cont : ContinuousAt g 0 :=
    (Real.continuous_rpow_const hq.le).continuousAt.comp
      ((((Real.continuousAt_rpow_const 0 (ω + 1) (Or.inr h1.le)).const_mul (ω + 1)).sub
        continuousAt_const).abs)
  have hg0 : g 0 = (ω + 2) ^ (1 / ((ω + 1) * (ω + 2))) := by
    dsimp only [g]
    rw [Real.zero_rpow h1.ne', mul_zero, zero_sub, abs_neg, abs_of_pos h2]
  have hB : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((ω + 2) ^ (1 / ((ω + 1) * (ω + 2))))) :=
    hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact hA.atTop_mul_pos (Real.rpow_pos_of_pos h2 _) hB

/-- Sonic-gap derivative integrand
$-4(\omega + 1)^2 (2\omega + 1) x^{2\omega} M_\omega(x) = -S_\omega'(x) M_\omega(x)$. -/
noncomputable def sonicGapIntegrand (ω x : ℝ) : ℝ :=
  -4 * (ω + 1) ^ 2 * (2 * ω + 1) * x ^ (2 * ω) * hodographIntegratingFactor ω x

/-- Explicit defining formula for `Papers.arxiv_1204_4386.sonicGapIntegrand`. -/
theorem sonicGapIntegrand_def (ω : ℝ) :
    sonicGapIntegrand ω = fun x ↦
      -4 * (ω + 1) ^ 2 * (2 * ω + 1) * x ^ (2 * ω) * hodographIntegratingFactor ω x := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.sonicGapIntegrand`. -/
@[simp, grind =]
theorem sonicGapIntegrand_apply (ω x : ℝ) :
    sonicGapIntegrand ω x =
      -4 * (ω + 1) ^ 2 * (2 * ω + 1) * x ^ (2 * ω) * hodographIntegratingFactor ω x := rfl

/-- Sonic-gap derivative identity: for any solution `Y` of `IsHodographODESolOn ω U Y` on a
positive set `U ⊆ (0, ∞)` (`-1 < ω`), the weighted sonic gap
`z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z)` has exact derivative
`-4 * (ω + 1) ^ 2 * (2 * ω + 1) * x ^ (2 * ω) * hodographIntegratingFactor ω x` at every
`x ∈ U`. -/
theorem hasDerivAt_sonicGap {ω : ℝ} (hω : -1 < ω) {U : Set ℝ} (hU : U ⊆ Set.Ioi 0)
    {Y : ℝ → ℝ} (hY : IsHodographODESolOn ω U Y) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z))
      (-4 * (ω + 1) ^ 2 * (2 * ω + 1) * x ^ (2 * ω) * hodographIntegratingFactor ω x) x := by
  have hx_pos : 0 < x := hU hx
  rcases hY x hx with ⟨hdenom, hY_diff, hY_ode⟩
  have hne : x ≠ sonicTemp ω := mt (hodographDenom_eq_zero_iff hω hx_pos).mpr hdenom
  have hdM := hasDerivAt_hodographIntegratingFactor hω hx_pos hne
  rw [hodographRHS_eq_sub_sonicCurve_div] at hY_ode
  have hddiff := (hY_ode ▸ hY_diff.hasDerivAt).sub (hasDerivAt_sonicCurve (ω := ω) hx_pos)
  exact (hdM.mul hddiff).congr_deriv (by rw [Pi.sub_apply]; ring)

private lemma deriv_sonicGap_eq_and_ne {ω : ℝ} (hω : -1 < ω) {U : Set ℝ}
    (hU : U ⊆ Set.Ioi 0) {Y : ℝ → ℝ} (hY : IsHodographODESolOn ω U Y) {x : ℝ}
    (hx_int : x ∈ interior U) :
    deriv (fun z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z)) x =
      sonicGapIntegrand ω x ∧ 0 < x ∧ x ≠ sonicTemp ω := by
  have hx : x ∈ U := interior_subset hx_int
  have hx_pos : 0 < x := hU hx
  exact ⟨(hasDerivAt_sonicGap hω hU hY hx).deriv, hx_pos,
    mt (hodographDenom_eq_zero_iff hω hx_pos).mpr (hY x hx).1⟩

private lemma sonicGapIntegrand_nonneg {ω x : ℝ} (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ))
    (hx : 0 < x) (hne : x ≠ sonicTemp ω) :
    0 ≤ sonicGapIntegrand ω x := by
  rw [sonicGapIntegrand_apply]
  have hc : 0 ≤ -4 * (ω + 1) ^ 2 * (2 * ω + 1) := by
    have hsq : 0 ≤ (ω + 1) ^ 2 := sq_nonneg _; nlinarith
  exact mul_nonneg (mul_nonneg hc (Real.rpow_pos_of_pos hx _).le)
    (hodographIntegratingFactor_pos hω_gt hx hne).le

/-- Strict monotonicity of the weighted sonic gap on any convex positive domain `U ⊆ (0, ∞)`
(such as `Set.Ioo 0 (sonicTemp ω)` or `Set.Ioi (sonicTemp ω)`) when `-1 < ω` and
`ω < -(1 / 2 : ℝ)`. -/
theorem strictMonoOn_sonicGap_of_lt {ω : ℝ} (hω_gt : -1 < ω) (hω_lt : ω < -(1 / 2 : ℝ))
    {U : Set ℝ} (hU_sub : U ⊆ Set.Ioi 0) (hU_conv : Convex ℝ U)
    {Y : ℝ → ℝ} (hY : IsHodographODESolOn ω U Y) :
    StrictMonoOn (fun z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z)) U := by
  refine strictMonoOn_of_deriv_pos hU_conv
    (fun x hx ↦ (hasDerivAt_sonicGap hω_gt hU_sub hY hx).continuousAt.continuousWithinAt)
    fun x hx_int ↦ ?_
  rcases deriv_sonicGap_eq_and_ne hω_gt hU_sub hY hx_int with ⟨hderiv, hx_pos, hne⟩
  rw [hderiv, sonicGapIntegrand_apply]
  have hc : 0 < -4 * (ω + 1) ^ 2 * (2 * ω + 1) := by
    have hsq : 0 < (ω + 1) ^ 2 := sq_pos_of_pos (by linarith); nlinarith
  exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos hx_pos _))
    (hodographIntegratingFactor_pos hω_gt hx_pos hne)

/-- Exact vanishing of the derivative of the weighted sonic gap on any positive domain `U ⊆ (0, ∞)`
at the critical exponent `ω = -(1 / 2 : ℝ)`. -/
theorem deriv_sonicGap_eq_zero_of_eq {ω : ℝ} (hω : ω = -(1 / 2 : ℝ))
    {U : Set ℝ} (hU : U ⊆ Set.Ioi 0) {Y : ℝ → ℝ} (hY : IsHodographODESolOn ω U Y)
    {x : ℝ} (hx : x ∈ U) :
    deriv (fun z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z)) x = 0 := by
  rw [(hasDerivAt_sonicGap (by linarith) hU hY hx).deriv, hω]
  norm_num

/-- Strict antitonicity of the weighted sonic gap on any convex positive domain `U ⊆ (0, ∞)`
(such as `Set.Ioo 0 (sonicTemp ω)` or `Set.Ioi (sonicTemp ω)`) when `-(1 / 2 : ℝ) < ω`. -/
theorem strictAntiOn_sonicGap_of_gt {ω : ℝ} (hω : -(1 / 2 : ℝ) < ω)
    {U : Set ℝ} (hU_sub : U ⊆ Set.Ioi 0) (hU_conv : Convex ℝ U)
    {Y : ℝ → ℝ} (hY : IsHodographODESolOn ω U Y) :
    StrictAntiOn (fun z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z)) U := by
  have hω_gt : -1 < ω := by linarith
  refine strictAntiOn_of_deriv_neg hU_conv
    (fun x hx ↦ (hasDerivAt_sonicGap hω_gt hU_sub hY hx).continuousAt.continuousWithinAt)
    fun x hx_int ↦ ?_
  rcases deriv_sonicGap_eq_and_ne hω_gt hU_sub hY hx_int with ⟨hderiv, hx_pos, hne⟩
  rw [hderiv, sonicGapIntegrand_apply]
  have hc : -4 * (ω + 1) ^ 2 * (2 * ω + 1) < 0 := by
    have hsq : 0 < (ω + 1) ^ 2 := sq_pos_of_pos (by linarith); nlinarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (Real.rpow_pos_of_pos hx_pos _))
    (hodographIntegratingFactor_pos hω_gt hx_pos hne)

/-- Monotonicity of the weighted sonic gap on any convex positive domain `U ⊆ (0, ∞)` across the
full subcritical and critical range `-1 < ω` and `ω ≤ -(1 / 2 : ℝ)`. -/
theorem monotoneOn_sonicGap_of_le {ω : ℝ} (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ))
    {U : Set ℝ} (hU_sub : U ⊆ Set.Ioi 0) (hU_conv : Convex ℝ U)
    {Y : ℝ → ℝ} (hY : IsHodographODESolOn ω U Y) :
    MonotoneOn (fun z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z)) U := by
  refine monotoneOn_of_deriv_nonneg hU_conv
    (fun x hx ↦ (hasDerivAt_sonicGap hω_gt hU_sub hY hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_sonicGap hω_gt hU_sub hY (interior_subset hx)).differentiableAt
      |>.differentiableWithinAt)
    fun x hx_int ↦ ?_
  rcases deriv_sonicGap_eq_and_ne hω_gt hU_sub hY hx_int with ⟨hderiv, hx_pos, hne⟩
  rw [hderiv]
  exact sonicGapIntegrand_nonneg hω_gt hω_le hx_pos hne

/-! ### 3. Subsonic Central-Value Obstruction and Subcritical Turning-Point Exclusion -/

/-- Subsonic central-value obstruction: for any `-1 < ω` and subsonic central temperature
`0 < x₀ < sonicTemp ω`, no hodograph ODE solution `Y` on `(0, x₀)` that is continuous on `(0, x₀]`
with `Y x₀ = 0` can remain nonnegative on `(0, x₀)`. -/
theorem not_nonneg_of_isHodographODESolOn_subsonic_zero {ω x₀ : ℝ} (hω : -1 < ω)
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < sonicTemp ω) {Y : ℝ → ℝ}
    (hY : IsHodographODESolOn ω (Set.Ioo 0 x₀) Y)
    (hY_cont : ContinuousOn Y (Set.Ioc 0 x₀)) (hYx₀ : Y x₀ = 0) :
    ¬ (∀ x ∈ Set.Ioo 0 x₀, 0 ≤ Y x) := by
  intro hnonneg
  have hg_cont : ContinuousOn (fun z ↦ Y z - sonicCurve ω z) (Set.Ioc 0 x₀) :=
    hY_cont.sub ((continuousOn_sonicCurve_Ioi ω).mono Ioc_subset_Ioi_self)
  have hg_x₀ : Y x₀ - sonicCurve ω x₀ < 0 := by
    rw [hYx₀, zero_sub]; exact neg_neg_of_pos (sonicCurve_pos hω hx₀_pos)
  have hev : ∀ᶠ z in nhdsWithin x₀ (Set.Ioc 0 x₀), Y z - sonicCurve ω z < 0 :=
    (hg_cont x₀ ⟨hx₀_pos, le_rfl⟩) (Iio_mem_nhds hg_x₀)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ_pos, hball⟩
  set x₁ := max (x₀ / 2) (x₀ - δ / 2)
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (half_pos hx₀_pos) (le_max_left _ _)
  have hx₁_lt : x₁ < x₀ := max_lt (half_lt_self hx₀_pos) (by linarith)
  have hmono : StrictMonoOn Y (Set.Icc x₁ x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₁ x₀)
      (hY_cont.mono fun z hz ↦ ⟨hx₁_pos.trans_le hz.1, hz.2⟩) fun z hz_int ↦ ?_
    have hz : z ∈ Set.Ioo x₁ x₀ := by rwa [interior_Icc] at hz_int
    have hz_Ioo : z ∈ Set.Ioo 0 x₀ := ⟨hx₁_pos.trans hz.1, hz.2⟩
    rw [(hY z hz_Ioo).2.2, hodographRHS_eq_sub_sonicCurve_div]
    have hz_ball : z ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hz.2])]
      linarith [le_max_right (x₀ / 2) (x₀ - δ / 2), hz.1]
    exact div_pos_of_neg_of_neg (hball ⟨hz_ball, hx₁_pos.trans hz.1, hz.2.le⟩)
      (hodographDenom_neg_of_lt hω hz_Ioo.1 (hz.2.trans hx₀_lt))
  linarith [hmono ⟨le_rfl, hx₁_lt.le⟩ ⟨hx₁_lt.le, le_rfl⟩ hx₁_lt,
    hnonneg x₁ ⟨hx₁_pos, hx₁_lt⟩]

/-- Exclusion of supersonic turning points for `-1 < ω ≤ -1 / 2`: for any `sonicTemp ω < x₀` and
any hodograph solution `Y` on `(sonicTemp ω, x₀)` that is continuous on `[sonicTemp ω, x₀]` with
`Y x₀ ≤ 0`, `Y` stays strictly below `sonicCurve ω` with `deriv Y < 0` throughout
`(sonicTemp ω, x₀)` and is strictly antitone on `[sonicTemp ω, x₀]`. -/
theorem deriv_neg_and_strictAntiOn_of_subcritical_supersonic {ω x₀ : ℝ}
    (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ)) (hx₀ : sonicTemp ω < x₀) {Y : ℝ → ℝ}
    (hY : IsHodographODESolOn ω (Set.Ioo (sonicTemp ω) x₀) Y)
    (hY_cont : ContinuousOn Y (Set.Icc (sonicTemp ω) x₀)) (hYx₀ : Y x₀ ≤ 0) :
    (∀ x ∈ Set.Ioo (sonicTemp ω) x₀, Y x < sonicCurve ω x ∧ deriv Y x < 0) ∧
      StrictAntiOn Y (Set.Icc (sonicTemp ω) x₀) := by
  have hs_pos : 0 < sonicTemp ω := sonicTemp_pos hω_gt
  have hx₀_pos : 0 < x₀ := hs_pos.trans hx₀
  set G : ℝ → ℝ := fun z ↦ hodographIntegratingFactor ω z * (Y z - sonicCurve ω z)
  have hG_cont : ContinuousOn G (Set.Ioc (sonicTemp ω) x₀) := by
    have hM_cont : ContinuousOn (hodographIntegratingFactor ω) (Set.Ioc (sonicTemp ω) x₀) :=
      fun z hz ↦ (hasDerivAt_hodographIntegratingFactor hω_gt (hs_pos.trans hz.1)
        hz.1.ne').continuousAt.continuousWithinAt
    exact hM_cont.mul ((hY_cont.mono Ioc_subset_Icc_self).sub
      ((continuousOn_sonicCurve_Ioi ω).mono fun z hz ↦ hs_pos.trans hz.1))
  have hG_x₀ : G x₀ < 0 :=
    mul_neg_of_pos_of_neg (hodographIntegratingFactor_pos hω_gt hx₀_pos hx₀.ne')
      (by linarith [sonicCurve_pos hω_gt hx₀_pos])
  have hpoint : ∀ x ∈ Set.Ioo (sonicTemp ω) x₀, Y x < sonicCurve ω x ∧ deriv Y x < 0 := by
    intro x hx
    have hsub_pos : Set.Ioo (sonicTemp ω) x₀ ⊆ Set.Ioi 0 := fun z hz ↦ hs_pos.trans hz.1
    have hG_mono : MonotoneOn G (Set.Icc x x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x x₀)
        (hG_cont.mono fun z hz ↦ ⟨hx.1.trans_le hz.1, hz.2⟩) ?_ fun z hz_int ↦ ?_
      · rw [interior_Icc]
        exact fun z hz ↦ (hasDerivAt_sonicGap hω_gt hsub_pos hY
          ⟨hx.1.trans hz.1, hz.2⟩).differentiableAt.differentiableWithinAt
      · have hz : z ∈ Set.Ioo x x₀ := by rwa [interior_Icc] at hz_int
        have hz_mem : z ∈ Set.Ioo (sonicTemp ω) x₀ := ⟨hx.1.trans hz.1, hz.2⟩
        rw [(hasDerivAt_sonicGap hω_gt hsub_pos hY hz_mem).deriv]
        exact sonicGapIntegrand_nonneg hω_gt hω_le (hs_pos.trans hz_mem.1) hz_mem.1.ne'
    have hGx_lt : G x < 0 :=
      (hG_mono ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2.le).trans_lt hG_x₀
    have hM_pos := hodographIntegratingFactor_pos hω_gt (hs_pos.trans hx.1) hx.1.ne'
    have hgap_neg : Y x - sonicCurve ω x < 0 := by dsimp only [G] at hGx_lt; nlinarith
    refine ⟨sub_neg.mp hgap_neg, ?_⟩
    rw [(hY x hx).2.2, hodographRHS_eq_sub_sonicCurve_div]
    exact div_neg_of_neg_of_pos hgap_neg (hodographDenom_pos_of_gt hω_gt hx.1)
  refine ⟨hpoint, strictAntiOn_of_deriv_neg (convex_Icc (sonicTemp ω) x₀) hY_cont fun x hx_int ↦ ?_⟩
  rw [interior_Icc] at hx_int
  exact (hpoint x hx_int).2

/-! ### 4. Explicit Global Continuous Positive Self-Similar Solutions for `-1 < ω ≤ -1 / 2` -/

/-- Explicit positive inner integration constant ensuring strict super-sonic-curve positivity and
`0⁺` divergence of the inner hodograph branch on `(0, sonicTemp ω)` without improper integrals. -/
noncomputable def subcritInnerConst (ω : ℝ) : ℝ :=
  let a₁ := sonicTemp ω / 2
  let r := 2 * ω + 1 / (ω + 2)
  let K := -4 * (ω + 1) ^ 2 * (2 * ω + 1) *
    |(ω + 1) * a₁ ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2))))
  (K / (r + 1)) * a₁ ^ (r + 1) + 1

/-- Explicit defining formula for `Papers.arxiv_1204_4386.subcritInnerConst`. -/
theorem subcritInnerConst_def :
    subcritInnerConst = fun ω ↦
      let a₁ := sonicTemp ω / 2
      let r := 2 * ω + 1 / (ω + 2)
      let K := -4 * (ω + 1) ^ 2 * (2 * ω + 1) *
        |(ω + 1) * a₁ ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2))))
      (K / (r + 1)) * a₁ ^ (r + 1) + 1 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.subcritInnerConst`. -/
@[simp, grind =]
theorem subcritInnerConst_apply (ω : ℝ) :
    subcritInnerConst ω =
      ((-4 * (ω + 1) ^ 2 * (2 * ω + 1) *
        |(ω + 1) * (sonicTemp ω / 2) ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2))))) /
        (2 * ω + 1 / (ω + 2) + 1)) *
        (sonicTemp ω / 2) ^ (2 * ω + 1 / (ω + 2) + 1) + 1 := rfl

/-- Global hodograph profile on `(0, ∞)` for `-1 < ω ≤ -1 / 2` and central temperature
`x₀ > sonicTemp ω`, gluing the inner branch on `(0, sonicTemp ω)`, the sonic value
`sonicCurve ω (sonicTemp ω)` at `sonicTemp ω`, and the outer branch vanishing at `x₀` on
`(sonicTemp ω, ∞)`. -/
noncomputable def subcritGlobalY (ω x₀ x : ℝ) : ℝ :=
  if x < sonicTemp ω then
    sonicCurve ω x + hodographHomogBasis ω x *
      (subcritInnerConst ω + ∫ t in (sonicTemp ω / 2)..x, sonicGapIntegrand ω t)
  else if x = sonicTemp ω then
    sonicCurve ω (sonicTemp ω)
  else
    sonicCurve ω x + hodographHomogBasis ω x *
      (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
        ∫ t in x₀..x, sonicGapIntegrand ω t)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.subcritGlobalY`. -/
theorem subcritGlobalY_def (ω x₀ : ℝ) :
    subcritGlobalY ω x₀ = fun x ↦
      if x < sonicTemp ω then
        sonicCurve ω x + hodographHomogBasis ω x *
          (subcritInnerConst ω + ∫ t in (sonicTemp ω / 2)..x, sonicGapIntegrand ω t)
      else if x = sonicTemp ω then
        sonicCurve ω (sonicTemp ω)
      else
        sonicCurve ω x + hodographHomogBasis ω x *
          (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
            ∫ t in x₀..x, sonicGapIntegrand ω t) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.subcritGlobalY`. -/
@[simp, grind =]
theorem subcritGlobalY_apply (ω x₀ x : ℝ) :
    subcritGlobalY ω x₀ x =
      if x < sonicTemp ω then
        sonicCurve ω x + hodographHomogBasis ω x *
          (subcritInnerConst ω + ∫ t in (sonicTemp ω / 2)..x, sonicGapIntegrand ω t)
      else if x = sonicTemp ω then
        sonicCurve ω (sonicTemp ω)
      else
        sonicCurve ω x + hodographHomogBasis ω x *
          (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
            ∫ t in x₀..x, sonicGapIntegrand ω t) := rfl

/-- Subsonic branch formula for `subcritGlobalY` when `x < sonicTemp ω`. -/
theorem subcritGlobalY_of_lt {ω x₀ x : ℝ} (hx : x < sonicTemp ω) :
    subcritGlobalY ω x₀ x =
      sonicCurve ω x + hodographHomogBasis ω x *
        (subcritInnerConst ω + ∫ t in (sonicTemp ω / 2)..x, sonicGapIntegrand ω t) := by
  rw [subcritGlobalY_apply]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hx hn

/-- Sonic value `subcritGlobalY ω x₀ (sonicTemp ω) = sonicCurve ω (sonicTemp ω)`. -/
theorem subcritGlobalY_sonicTemp (ω x₀ : ℝ) :
    subcritGlobalY ω x₀ (sonicTemp ω) = sonicCurve ω (sonicTemp ω) := by
  rw [subcritGlobalY_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Supersonic branch formula for `subcritGlobalY` when `sonicTemp ω < x`. -/
theorem subcritGlobalY_of_gt {ω x₀ x : ℝ} (hx : sonicTemp ω < x) :
    subcritGlobalY ω x₀ x =
      sonicCurve ω x + hodographHomogBasis ω x *
        (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
          ∫ t in x₀..x, sonicGapIntegrand ω t) := by
  rw [subcritGlobalY_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']

/-- Exact zero value `subcritGlobalY ω x₀ x₀ = 0` when `-1 < ω` and `sonicTemp ω < x₀`. -/
theorem subcritGlobalY_self_eq_zero {ω x₀ : ℝ} (hω : -1 < ω) (hx₀ : sonicTemp ω < x₀) :
    subcritGlobalY ω x₀ x₀ = 0 := by
  have hx₀_pos : 0 < x₀ := (sonicTemp_pos hω).trans hx₀
  rw [subcritGlobalY_of_gt hx₀, intervalIntegral.integral_same, add_zero]
  have hMN := hodographIntegratingFactor_mul_hodographHomogBasis hω hx₀_pos hx₀.ne'
  linear_combination -sonicCurve ω x₀ * hMN

private lemma continuousOn_sonicGapIntegrand_of_disjoint {ω : ℝ} (hω : -1 < ω) {U : Set ℝ}
    (hU_pos : U ⊆ Set.Ioi 0) (hU_ne : ∀ x ∈ U, x ≠ sonicTemp ω) :
    ContinuousOn (sonicGapIntegrand ω) U :=
  (continuousOn_const.mul fun x hx ↦
    (Real.continuousAt_rpow_const x _ (Or.inl (hU_pos hx).ne')).continuousWithinAt).mul
    fun x hx ↦ (hasDerivAt_hodographIntegratingFactor hω (hU_pos hx)
      (hU_ne x hx)).continuousAt.continuousWithinAt

private lemma hasDerivAt_sonicParticular {ω a c : ℝ} (hω : -1 < ω) {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_pos : U ⊆ Set.Ioi 0)
    (hU_ne : ∀ z ∈ U, z ≠ sonicTemp ω) (ha : a ∈ U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt
      (fun z ↦ sonicCurve ω z + hodographHomogBasis ω z *
        (c + ∫ t in a..z, sonicGapIntegrand ω t))
      ((hodographHomogBasis ω x * (c + ∫ t in a..x, sonicGapIntegrand ω t)) /
        hodographDenom ω x) x := by
  have hx_pos : 0 < x := hU_pos hx
  have hx_ne : x ≠ sonicTemp ω := hU_ne x hx
  have hf_cont := continuousOn_sonicGapIntegrand_of_disjoint hω hU_pos hU_ne
  have huIcc : Set.uIcc a x ⊆ U := hU_conv.ordConnected.uIcc_subset ha hx
  have hdI : HasDerivAt (fun z ↦ ∫ t in a..z, sonicGapIntegrand ω t)
      (sonicGapIntegrand ω x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hf_cont.mono huIcc).intervalIntegrable
      (hf_cont.stronglyMeasurableAtFilter hU_open x hx)
      ((hf_cont x hx).continuousAt (hU_open.mem_nhds hx))
  have hdS := hasDerivAt_sonicCurve (ω := ω) hx_pos
  have hdN := hasDerivAt_hodographHomogBasis hω hx_pos hx_ne
  have hMN := hodographIntegratingFactor_mul_hodographHomogBasis hω hx_pos hx_ne
  refine (hdS.add (hdN.mul (hdI.const_add c))).congr_deriv ?_
  rw [sonicGapIntegrand_apply]
  linear_combination -(4 * (ω + 1) ^ 2 * (2 * ω + 1) * x ^ (2 * ω)) * hMN

/-- On the subsonic interval `(0, sonicTemp ω)`, `subcritGlobalY ω x₀` solves
`IsHodographODESolOn` (`-1 < ω`). -/
theorem isHodographODESolOn_subcritGlobalY_inner {ω x₀ : ℝ} (hω : -1 < ω) :
    IsHodographODESolOn ω (Set.Ioo 0 (sonicTemp ω)) (subcritGlobalY ω x₀) := by
  have hs_pos : 0 < sonicTemp ω := sonicTemp_pos hω
  have ha₁ : sonicTemp ω / 2 ∈ Set.Ioo 0 (sonicTemp ω) := ⟨half_pos hs_pos, half_lt_self hs_pos⟩
  intro x hx
  have hdenom : hodographDenom ω x ≠ 0 := mt (hodographDenom_eq_zero_iff hω hx.1).mp hx.2.ne
  have hd_raw := hasDerivAt_sonicParticular (c := subcritInnerConst ω) hω isOpen_Ioo
    (convex_Ioo 0 (sonicTemp ω)) Ioo_subset_Ioi_self (fun _ hz ↦ hz.2.ne) ha₁ hx
  have hev : subcritGlobalY ω x₀ =ᶠ[𝓝 x] fun z ↦ sonicCurve ω z + hodographHomogBasis ω z *
      (subcritInnerConst ω + ∫ t in (sonicTemp ω / 2)..z, sonicGapIntegrand ω t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact subcritGlobalY_of_lt hz.2
  have hd := hd_raw.congr_of_eventuallyEq hev
  refine ⟨hdenom, hd.differentiableAt, ?_⟩
  rw [hd.deriv, hodographRHS_eq_sub_sonicCurve_div, subcritGlobalY_of_lt hx.2]
  ring

private lemma one_le_subcritInnerFactor {ω x : ℝ} (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ))
    (hx : x ∈ Set.Ioo 0 (sonicTemp ω)) :
    1 ≤ subcritInnerConst ω + ∫ t in (sonicTemp ω / 2)..x, sonicGapIntegrand ω t := by
  set a₁ := sonicTemp ω / 2
  set r := 2 * ω + 1 / (ω + 2)
  set K := -4 * (ω + 1) ^ 2 * (2 * ω + 1) *
    |(ω + 1) * a₁ ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2))))
  have hs_pos : 0 < sonicTemp ω := sonicTemp_pos hω_gt
  have ha₁_pos : 0 < a₁ := half_pos hs_pos
  have ha₁_lt : a₁ < sonicTemp ω := half_lt_self hs_pos
  have h1 : 0 < ω + 1 := by linarith
  have h2 : 0 < ω + 2 := by linarith
  have hr1_pos : 0 < r + 1 := by
    have heq : r + 1 = (ω + 1) * (2 * ω + 3) / (ω + 2) := by
      dsimp only [r]; field_simp [h2.ne']; ring
    rw [heq]; exact div_pos (mul_pos h1 (by linarith)) h2
  have hc_nonneg : 0 ≤ -4 * (ω + 1) ^ 2 * (2 * ω + 1) := by
    have hsq : 0 ≤ (ω + 1) ^ 2 := sq_nonneg _; nlinarith
  have ha₁_fac_neg : (ω + 1) * a₁ ^ (ω + 1) - (ω + 2) < 0 := by
    have hpow : a₁ ^ (ω + 1) < (ω + 2) / (ω + 1) :=
      sonicTemp_rpow_add_one hω_gt ▸ Real.rpow_lt_rpow ha₁_pos.le ha₁_lt h1
    linarith [(lt_div_iff₀' h1).mp hpow]
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg hc_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr ha₁_fac_neg.ne) _).le
  have hB₁_nonneg : 0 ≤ (K / (r + 1)) * a₁ ^ (r + 1) :=
    mul_nonneg (div_nonneg hK_nonneg hr1_pos.le) (Real.rpow_pos_of_pos ha₁_pos _).le
  have hf_cont := continuousOn_sonicGapIntegrand_of_disjoint hω_gt Ioo_subset_Ioi_self
    fun _ hz ↦ hz.2.ne
  rcases le_total a₁ x with hle | hle
  · have hint_nn : 0 ≤ ∫ t in a₁..x, sonicGapIntegrand ω t :=
      intervalIntegral.integral_nonneg hle fun t ht ↦
        sonicGapIntegrand_nonneg hω_gt hω_le (ha₁_pos.trans_le ht.1) (ht.2.trans_lt hx.2).ne
    rw [subcritInnerConst_apply]
    change 1 ≤ (K / (r + 1)) * a₁ ^ (r + 1) + 1 + ∫ t in a₁..x, sonicGapIntegrand ω t
    linarith
  · have hIcc_sub : Set.Icc x a₁ ⊆ Set.Ioo 0 (sonicTemp ω) :=
      fun t ht ↦ ⟨hx.1.trans_le ht.1, ht.2.trans_lt ha₁_lt⟩
    have hdom_cont : ContinuousOn (fun t : ℝ ↦ K * t ^ r) (Set.Icc x a₁) :=
      continuousOn_const.mul fun t ht ↦
        (Real.continuousAt_rpow_const t r (Or.inl (hx.1.trans_le ht.1).ne')).continuousWithinAt
    have hbound : ∀ t ∈ Set.Icc x a₁, sonicGapIntegrand ω t ≤ K * t ^ r := by
      intro t ht
      have ht_pos : 0 < t := hx.1.trans_le ht.1
      have ht_mul_le : (ω + 1) * t ^ (ω + 1) ≤ (ω + 1) * a₁ ^ (ω + 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht.2 h1.le) h1.le
      have ht_fac_neg : (ω + 1) * t ^ (ω + 1) - (ω + 2) < 0 := by linarith
      have habs_le : |(ω + 1) * a₁ ^ (ω + 1) - (ω + 2)| ≤ |(ω + 1) * t ^ (ω + 1) - (ω + 2)| := by
        rw [abs_of_neg ha₁_fac_neg, abs_of_neg ht_fac_neg]; linarith
      have habs_pos : 0 < |(ω + 1) * a₁ ^ (ω + 1) - (ω + 2)| := abs_pos.mpr ha₁_fac_neg.ne
      have hq_pos : 0 < 1 / ((ω + 1) * (ω + 2)) := one_div_pos.mpr (mul_pos h1 h2)
      have hrpow_le : |(ω + 1) * t ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2)))) ≤
          |(ω + 1) * a₁ ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2)))) := by
        rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos habs_pos _)
          (Real.rpow_le_rpow habs_pos.le habs_le hq_pos.le)
      have htr : t ^ (2 * ω) * t ^ (1 / (ω + 2)) = t ^ r := (Real.rpow_add ht_pos _ _).symm
      rw [sonicGapIntegrand_apply, hodographIntegratingFactor_apply]
      calc -4 * (ω + 1) ^ 2 * (2 * ω + 1) * t ^ (2 * ω) *
              (t ^ (1 / (ω + 2)) *
                |(ω + 1) * t ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2)))))
          = (-4 * (ω + 1) ^ 2 * (2 * ω + 1) * t ^ r) *
              |(ω + 1) * t ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2)))) := by
              rw [← htr]; ring
        _ ≤ (-4 * (ω + 1) ^ 2 * (2 * ω + 1) * t ^ r) *
              |(ω + 1) * a₁ ^ (ω + 1) - (ω + 2)| ^ (-(1 / ((ω + 1) * (ω + 2)))) :=
              mul_le_mul_of_nonneg_left hrpow_le
                (mul_nonneg hc_nonneg (Real.rpow_pos_of_pos ht_pos r).le)
        _ = K * t ^ r := by dsimp only [K]; ring
    have huIcc_eq : Set.uIcc x a₁ = Set.Icc x a₁ := Set.uIcc_of_le hle
    have hint_f : IntervalIntegrable (sonicGapIntegrand ω) volume x a₁ :=
      (hf_cont.mono (huIcc_eq ▸ hIcc_sub)).intervalIntegrable
    have hint_dom : IntervalIntegrable (fun t : ℝ ↦ K * t ^ r) volume x a₁ :=
      (huIcc_eq.symm ▸ hdom_cont).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hle hint_f hint_dom hbound
    have hftc : ∫ t in x..a₁, K * t ^ r =
        (K / (r + 1)) * a₁ ^ (r + 1) - (K / (r + 1)) * x ^ (r + 1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (K / (r + 1)) * t ^ (r + 1)) (fun t ht ↦ ?_) hint_dom
      rw [huIcc_eq] at ht
      refine ((Real.hasDerivAt_rpow_const (p := r + 1)
        (Or.inl (hx.1.trans_le ht.1).ne')).const_mul (K / (r + 1))).congr_deriv ?_
      rw [add_sub_cancel_right]; field_simp [hr1_pos.ne']
    have hx_term_nn : 0 ≤ (K / (r + 1)) * x ^ (r + 1) :=
      mul_nonneg (div_nonneg hK_nonneg hr1_pos.le) (Real.rpow_pos_of_pos hx.1 _).le
    have hsymm : ∫ t in a₁..x, sonicGapIntegrand ω t = -∫ t in x..a₁, sonicGapIntegrand ω t :=
      intervalIntegral.integral_symm x a₁
    rw [subcritInnerConst_apply]
    change 1 ≤ (K / (r + 1)) * a₁ ^ (r + 1) + 1 + ∫ t in a₁..x, sonicGapIntegrand ω t
    linarith

/-- Strict negativity of `deriv (subcritGlobalY ω x₀)` on the subsonic interval
`(0, sonicTemp ω)` for `-1 < ω ≤ -1 / 2`. -/
theorem deriv_subcritGlobalY_neg_of_lt {ω x₀ x : ℝ} (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ))
    (hx : x ∈ Set.Ioo 0 (sonicTemp ω)) :
    deriv (subcritGlobalY ω x₀) x < 0 := by
  have hode := isHodographODESolOn_subcritGlobalY_inner (x₀ := x₀) hω_gt x hx
  rw [hode.2.2, hodographRHS_eq_sub_sonicCurve_div, subcritGlobalY_of_lt hx.2, add_sub_cancel_left]
  exact div_neg_of_pos_of_neg
    (mul_pos (hodographHomogBasis_pos hω_gt hx.1 hx.2.ne)
      (lt_of_lt_of_le zero_lt_one (one_le_subcritInnerFactor hω_gt hω_le hx)))
    (hodographDenom_neg_of_lt hω_gt hx.1 hx.2)

/-- Zero-temperature divergence `subcritGlobalY ω x₀ x → +∞` as `x → 0⁺` for `-1 < ω ≤ -1 / 2`. -/
theorem tendsto_subcritGlobalY_zero_right {ω x₀ : ℝ} (hω_gt : -1 < ω)
    (hω_le : ω ≤ -(1 / 2 : ℝ)) :
    Filter.Tendsto (subcritGlobalY ω x₀) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_hodographHomogBasis_zero_right hω_gt)
  filter_upwards [Ioo_mem_nhdsGT (sonicTemp_pos hω_gt)] with x hx
  rw [subcritGlobalY_of_lt hx.2]
  nlinarith [sonicCurve_pos hω_gt hx.1, hodographHomogBasis_pos hω_gt hx.1 hx.2.ne,
    one_le_subcritInnerFactor hω_gt hω_le hx]

/-- On the supersonic half-line `(sonicTemp ω, ∞)`, `subcritGlobalY ω x₀` solves
`IsHodographODESolOn` (`-1 < ω`, `sonicTemp ω < x₀`). -/
theorem isHodographODESolOn_subcritGlobalY_outer {ω x₀ : ℝ} (hω : -1 < ω)
    (hx₀ : sonicTemp ω < x₀) :
    IsHodographODESolOn ω (Set.Ioi (sonicTemp ω)) (subcritGlobalY ω x₀) := by
  have hs_pos : 0 < sonicTemp ω := sonicTemp_pos hω
  have hsub_pos : Set.Ioi (sonicTemp ω) ⊆ Set.Ioi 0 := fun _ (hz : sonicTemp ω < _) ↦
    hs_pos.trans hz
  intro x (hx : sonicTemp ω < x)
  have hdenom : hodographDenom ω x ≠ 0 := (hodographDenom_pos_of_gt hω hx).ne'
  have hd_raw := hasDerivAt_sonicParticular
    (c := -hodographIntegratingFactor ω x₀ * sonicCurve ω x₀) hω isOpen_Ioi
    (convex_Ioi (sonicTemp ω)) hsub_pos (fun _ (hz : sonicTemp ω < _) ↦ hz.ne') hx₀ hx
  have hev : subcritGlobalY ω x₀ =ᶠ[𝓝 x] fun z ↦ sonicCurve ω z + hodographHomogBasis ω z *
      (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
        ∫ t in x₀..z, sonicGapIntegrand ω t) := by
    filter_upwards [Ioi_mem_nhds hx] with z (hz : sonicTemp ω < z)
    exact subcritGlobalY_of_gt hz
  have hd := hd_raw.congr_of_eventuallyEq hev
  refine ⟨hdenom, hd.differentiableAt, ?_⟩
  rw [hd.deriv, hodographRHS_eq_sub_sonicCurve_div, subcritGlobalY_of_gt hx]
  ring

/-- Strict negativity of `deriv (subcritGlobalY ω x₀)` on `(sonicTemp ω, x₀]` for
`-1 < ω ≤ -1 / 2` and `sonicTemp ω < x₀`. -/
theorem deriv_subcritGlobalY_neg_of_gt {ω x₀ x : ℝ} (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ))
    (hx₀ : sonicTemp ω < x₀) (hx : x ∈ Set.Ioc (sonicTemp ω) x₀) :
    deriv (subcritGlobalY ω x₀) x < 0 := by
  have hs_pos : 0 < sonicTemp ω := sonicTemp_pos hω_gt
  have hx₀_pos : 0 < x₀ := hs_pos.trans hx₀
  have hode := isHodographODESolOn_subcritGlobalY_outer hω_gt hx₀ x hx.1
  rw [hode.2.2, hodographRHS_eq_sub_sonicCurve_div, subcritGlobalY_of_gt hx.1, add_sub_cancel_left]
  have hint_nn : 0 ≤ ∫ t in x..x₀, sonicGapIntegrand ω t :=
    intervalIntegral.integral_nonneg hx.2 fun t ht ↦
      sonicGapIntegrand_nonneg hω_gt hω_le (hs_pos.trans (hx.1.trans_le ht.1))
        (hx.1.trans_le ht.1).ne'
  have hint_le : ∫ t in x₀..x, sonicGapIntegrand ω t ≤ 0 := by
    rw [intervalIntegral.integral_symm x x₀]; linarith
  have hMS_pos := mul_pos (hodographIntegratingFactor_pos hω_gt hx₀_pos hx₀.ne')
    (sonicCurve_pos hω_gt hx₀_pos)
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (hodographHomogBasis_pos hω_gt (hs_pos.trans hx.1) hx.1.ne')
      (by linarith))
    (hodographDenom_pos_of_gt hω_gt hx.1)

private lemma integral_sonicGapIntegrand_le_mul_sub {ω p q B : ℝ} (hω_gt : -1 < ω)
    (hω_le : ω ≤ -(1 / 2 : ℝ)) (hpq : p ≤ q) (hp_pos : 0 < p)
    (hne : ∀ t ∈ Set.Icc p q, t ≠ sonicTemp ω)
    (hM_le : ∀ t ∈ Set.Icc p q, hodographIntegratingFactor ω t ≤ B) :
    ∫ t in p..q, sonicGapIntegrand ω t ≤ B * (sonicCurve ω p - sonicCurve ω q) := by
  have huIcc : Set.uIcc p q = Set.Icc p q := Set.uIcc_of_le hpq
  have hf_int : IntervalIntegrable (sonicGapIntegrand ω) volume p q := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_sonicGapIntegrand_of_disjoint hω_gt
      (fun t (ht : t ∈ Set.Icc p q) ↦ hp_pos.trans_le ht.1) hne
  let g : ℝ → ℝ := fun t ↦ -4 * (ω + 1) ^ 2 * (2 * ω + 1) * t ^ (2 * ω)
  have hg_int : IntervalIntegrable g volume p q := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_const.mul fun t ht ↦
      (Real.continuousAt_rpow_const t _ (Or.inl (hp_pos.trans_le ht.1).ne')).continuousWithinAt
  have hmono : ∫ t in p..q, sonicGapIntegrand ω t ≤ ∫ t in p..q, B * g t := by
    refine intervalIntegral.integral_mono_on hpq hf_int (hg_int.const_mul B) fun t ht ↦ ?_
    have hg_nn : 0 ≤ g t :=
      mul_nonneg (by have hsq : 0 ≤ (ω + 1) ^ 2 := sq_nonneg _; nlinarith)
        (Real.rpow_pos_of_pos (hp_pos.trans_le ht.1) _).le
    rw [sonicGapIntegrand_apply]
    simpa only [g, mul_comm B] using mul_le_mul_of_nonneg_left (hM_le t ht) hg_nn
  have hftc : ∫ t in p..q, g t = (-sonicCurve ω q) - (-sonicCurve ω p) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -sonicCurve ω t) (fun t ht ↦ ?_) hg_int
    rw [huIcc] at ht
    exact (hasDerivAt_sonicCurve (ω := ω) (hp_pos.trans_le ht.1)).neg.congr_deriv
      (by dsimp [g]; ring)
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  linarith

private lemma tendsto_subcritGlobalY_sonic_left {ω x₀ : ℝ} (hω_gt : -1 < ω)
    (hω_le : ω ≤ -(1 / 2 : ℝ)) :
    Filter.Tendsto (subcritGlobalY ω x₀)
      (nhdsWithin (sonicTemp ω) (Set.Iio (sonicTemp ω)))
      (nhds (sonicCurve ω (sonicTemp ω))) := by
  set xs := sonicTemp ω
  set a₁ := xs / 2
  have hxs_pos : 0 < xs := sonicTemp_pos hω_gt
  have ha₁_pos : 0 < a₁ := half_pos hxs_pos
  have ha₁_lt : a₁ < xs := half_lt_self hxs_pos
  have hS_tend : Filter.Tendsto (sonicCurve ω) (nhdsWithin xs (Set.Iio xs))
      (nhds (sonicCurve ω xs)) :=
    (hasDerivAt_sonicCurve hxs_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hN_tend : Filter.Tendsto (hodographHomogBasis ω) (nhdsWithin xs (Set.Iio xs)) (nhds 0) := by
    rw [← hodographHomogBasis_sonicTemp hω_gt]
    exact ((continuousOn_hodographHomogBasis_Ioi hω_gt xs hxs_pos).continuousAt
      (Ioi_mem_nhds hxs_pos)).tendsto.mono_left nhdsWithin_le_nhds
  have hf_cont := continuousOn_sonicGapIntegrand_of_disjoint hω_gt Ioo_subset_Ioi_self
    fun _ hz ↦ hz.2.ne
  have hrem : Filter.Tendsto
      (fun x ↦ hodographHomogBasis ω x *
        (subcritInnerConst ω + ∫ t in a₁..x, sonicGapIntegrand ω t))
      (nhdsWithin xs (Set.Iio xs)) (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun u hu ↦ ?_, fun ε hε ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hxs_pos] with x hx
      linarith [mul_pos (hodographHomogBasis_pos hω_gt hx.1 hx.2.ne)
        (lt_of_lt_of_le zero_lt_one (one_le_subcritInnerFactor hω_gt hω_le hx))]
    · rcases ((hS_tend.eventually (Iio_mem_nhds (by linarith :
          sonicCurve ω xs < sonicCurve ω xs + ε / 2))).and (Ioo_mem_nhdsLT ha₁_lt)).exists with
        ⟨x₁, hx₁_S, hx₁_gt_a₁, hx₁_lt⟩
      have hx₁_pos : 0 < x₁ := ha₁_pos.trans hx₁_gt_a₁
      let C₁ := subcritInnerConst ω + ∫ t in a₁..x₁, sonicGapIntegrand ω t
      have hNC₁ : Filter.Tendsto (fun x ↦ hodographHomogBasis ω x * C₁)
          (nhdsWithin xs (Set.Iio xs)) (nhds 0) := by simpa using hN_tend.mul_const C₁
      filter_upwards [Ioo_mem_nhdsLT hx₁_lt,
        hNC₁.eventually (Iio_mem_nhds (half_pos hε))] with x hx hNC₁_lt
      have hx_Ioo : x ∈ Set.Ioo 0 xs := ⟨hx₁_pos.trans hx.1, hx.2⟩
      have ha₁x₁_int : IntervalIntegrable (sonicGapIntegrand ω) volume a₁ x₁ :=
        (hf_cont.mono (by
          rw [Set.uIcc_of_le hx₁_gt_a₁.le]
          exact fun z hz ↦ ⟨ha₁_pos.trans_le hz.1, hz.2.trans_lt hx₁_lt⟩)).intervalIntegrable
      have hx₁x_int : IntervalIntegrable (sonicGapIntegrand ω) volume x₁ x :=
        (hf_cont.mono (by
          rw [Set.uIcc_of_le hx.1.le]
          exact fun z hz ↦ ⟨hx₁_pos.trans_le hz.1, hz.2.trans_lt hx.2⟩)).intervalIntegrable
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals ha₁x₁_int hx₁x_int).symm
      have hmono_int := integral_sonicGapIntegrand_le_mul_sub hω_gt hω_le hx.1.le hx₁_pos
        (fun t ht ↦ (ht.2.trans_lt hx.2).ne) fun t ht ↦
          (strictMonoOn_hodographIntegratingFactor_Ioo hω_gt).monotoneOn
            ⟨hx₁_pos.trans_le ht.1, ht.2.trans_lt hx.2⟩ hx_Ioo ht.2
      have hN_pos := hodographHomogBasis_pos hω_gt hx_Ioo.1 hx_Ioo.2.ne
      have hMN := hodographIntegratingFactor_mul_hodographHomogBasis hω_gt hx_Ioo.1 hx_Ioo.2.ne
      have htail_le : hodographHomogBasis ω x * ∫ t in x₁..x, sonicGapIntegrand ω t ≤
          sonicCurve ω x₁ - sonicCurve ω x := by
        calc hodographHomogBasis ω x * ∫ t in x₁..x, sonicGapIntegrand ω t
            ≤ hodographHomogBasis ω x *
                (hodographIntegratingFactor ω x * (sonicCurve ω x₁ - sonicCurve ω x)) :=
                mul_le_mul_of_nonneg_left hmono_int hN_pos.le
          _ = (hodographIntegratingFactor ω x * hodographHomogBasis ω x) *
                (sonicCurve ω x₁ - sonicCurve ω x) := by ring
          _ = sonicCurve ω x₁ - sonicCurve ω x := by rw [hMN, one_mul]
      have hS_ge := antitoneOn_sonicCurve_Ioi_of_le hω_le hx_Ioo.1 hxs_pos hx.2.le
      have hdecomp : hodographHomogBasis ω x *
          (subcritInnerConst ω + ∫ t in a₁..x, sonicGapIntegrand ω t) =
          hodographHomogBasis ω x * C₁ +
            hodographHomogBasis ω x * ∫ t in x₁..x, sonicGapIntegrand ω t := by
        rw [hsplit]; dsimp only [C₁]; ring
      linarith
  refine (add_zero (sonicCurve ω xs) ▸ hS_tend.add hrem).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < xs)
  exact (subcritGlobalY_of_lt hx).symm

private lemma tendsto_subcritGlobalY_sonic_right {ω x₀ : ℝ} (hω_gt : -1 < ω)
    (hω_le : ω ≤ -(1 / 2 : ℝ)) (hx₀ : sonicTemp ω < x₀) :
    Filter.Tendsto (subcritGlobalY ω x₀)
      (nhdsWithin (sonicTemp ω) (Set.Ioi (sonicTemp ω)))
      (nhds (sonicCurve ω (sonicTemp ω))) := by
  set xs := sonicTemp ω
  have hxs_pos : 0 < xs := sonicTemp_pos hω_gt
  have hx₀_pos : 0 < x₀ := hxs_pos.trans hx₀
  have hS_tend : Filter.Tendsto (sonicCurve ω) (nhdsWithin xs (Set.Ioi xs))
      (nhds (sonicCurve ω xs)) :=
    (hasDerivAt_sonicCurve hxs_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hN_tend : Filter.Tendsto (hodographHomogBasis ω) (nhdsWithin xs (Set.Ioi xs)) (nhds 0) := by
    rw [← hodographHomogBasis_sonicTemp hω_gt]
    exact ((continuousOn_hodographHomogBasis_Ioi hω_gt xs hxs_pos).continuousAt
      (Ioi_mem_nhds hxs_pos)).tendsto.mono_left nhdsWithin_le_nhds
  have hf_cont := continuousOn_sonicGapIntegrand_of_disjoint (U := Set.Ioi xs) hω_gt
    (fun _ (hz : xs < _) ↦ hxs_pos.trans hz) fun _ (hz : xs < _) ↦ hz.ne'
  have hrem : Filter.Tendsto
      (fun x ↦ hodographHomogBasis ω x *
        (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
          ∫ t in x₀..x, sonicGapIntegrand ω t))
      (nhdsWithin xs (Set.Ioi xs)) (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · set ε := -u
      have hε : 0 < ε := neg_pos.mpr hu
      rcases ((hS_tend.eventually (Ioi_mem_nhds (by linarith :
          sonicCurve ω xs - ε / 2 < sonicCurve ω xs))).and (Ioo_mem_nhdsGT hx₀)).exists with
        ⟨x₂, hx₂_S, hx₂_gt, hx₂_lt_x₀⟩
      let C₂ := hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
        ∫ t in x₂..x₀, sonicGapIntegrand ω t
      have hNC₂ : Filter.Tendsto (fun x ↦ hodographHomogBasis ω x * C₂)
          (nhdsWithin xs (Set.Ioi xs)) (nhds 0) := by simpa using hN_tend.mul_const C₂
      filter_upwards [Ioo_mem_nhdsGT hx₂_gt,
        hNC₂.eventually (Iio_mem_nhds (half_pos hε))] with x hx hNC₂_lt
      have hx_pos : 0 < x := hxs_pos.trans hx.1
      have hxx₂_int : IntervalIntegrable (sonicGapIntegrand ω) volume x x₂ :=
        (hf_cont.mono (by
          rw [Set.uIcc_of_le hx.2.le]
          exact fun z hz ↦ hx.1.trans_le hz.1)).intervalIntegrable
      have hx₂x₀_int : IntervalIntegrable (sonicGapIntegrand ω) volume x₂ x₀ :=
        (hf_cont.mono (by
          rw [Set.uIcc_of_le hx₂_lt_x₀.le]
          exact fun z hz ↦ hx₂_gt.trans_le hz.1)).intervalIntegrable
      have hsplit : ∫ t in x₀..x, sonicGapIntegrand ω t =
          -(∫ t in x..x₂, sonicGapIntegrand ω t) - ∫ t in x₂..x₀, sonicGapIntegrand ω t := by
        rw [intervalIntegral.integral_symm x x₀,
          ← intervalIntegral.integral_add_adjacent_intervals hxx₂_int hx₂x₀_int]; ring
      have hmono_int := integral_sonicGapIntegrand_le_mul_sub hω_gt hω_le hx.2.le hx_pos
        (fun t ht ↦ (hx.1.trans_le ht.1).ne') fun t ht ↦
          (strictAntiOn_hodographIntegratingFactor_Ioi hω_gt).antitoneOn hx.1
            (hx.1.trans_le ht.1) ht.1
      have hN_pos := hodographHomogBasis_pos hω_gt hx_pos hx.1.ne'
      have hMN := hodographIntegratingFactor_mul_hodographHomogBasis hω_gt hx_pos hx.1.ne'
      have htail_le : hodographHomogBasis ω x * ∫ t in x..x₂, sonicGapIntegrand ω t ≤
          sonicCurve ω x - sonicCurve ω x₂ := by
        calc hodographHomogBasis ω x * ∫ t in x..x₂, sonicGapIntegrand ω t
            ≤ hodographHomogBasis ω x *
                (hodographIntegratingFactor ω x * (sonicCurve ω x - sonicCurve ω x₂)) :=
                mul_le_mul_of_nonneg_left hmono_int hN_pos.le
          _ = (hodographIntegratingFactor ω x * hodographHomogBasis ω x) *
                (sonicCurve ω x - sonicCurve ω x₂) := by ring
          _ = sonicCurve ω x - sonicCurve ω x₂ := by rw [hMN, one_mul]
      have hS_le := antitoneOn_sonicCurve_Ioi_of_le hω_le hxs_pos hx_pos hx.1.le
      have hdecomp : -(hodographHomogBasis ω x *
          (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
            ∫ t in x₀..x, sonicGapIntegrand ω t)) =
          hodographHomogBasis ω x * C₂ +
            hodographHomogBasis ω x * ∫ t in x..x₂, sonicGapIntegrand ω t := by
        rw [hsplit]; dsimp only [C₂]; ring
      have hneg_lt : -(hodographHomogBasis ω x *
          (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
            ∫ t in x₀..x, sonicGapIntegrand ω t)) < ε := by linarith
      dsimp only [ε] at hneg_lt; linarith
    · filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
      have hint_nn : 0 ≤ ∫ t in x..x₀, sonicGapIntegrand ω t :=
        intervalIntegral.integral_nonneg hx.2.le fun t ht ↦
          sonicGapIntegrand_nonneg hω_gt hω_le (hxs_pos.trans (hx.1.trans_le ht.1))
            (hx.1.trans_le ht.1).ne'
      have hint_le : ∫ t in x₀..x, sonicGapIntegrand ω t ≤ 0 := by
        rw [intervalIntegral.integral_symm x x₀]; linarith
      have hMS_pos := mul_pos (hodographIntegratingFactor_pos hω_gt hx₀_pos hx₀.ne')
        (sonicCurve_pos hω_gt hx₀_pos)
      have hneg : hodographHomogBasis ω x *
          (-hodographIntegratingFactor ω x₀ * sonicCurve ω x₀ +
            ∫ t in x₀..x, sonicGapIntegrand ω t) < 0 :=
        mul_neg_of_pos_of_neg
          (hodographHomogBasis_pos hω_gt (hxs_pos.trans hx.1) hx.1.ne') (by linarith)
      linarith
  refine (add_zero (sonicCurve ω xs) ▸ hS_tend.add hrem).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : xs < x)
  exact (subcritGlobalY_of_gt hx).symm

/-- Global continuity of `subcritGlobalY ω x₀` on `(0, x₀]` (including across `sonicTemp ω`) for
`-1 < ω ≤ -1 / 2` and `sonicTemp ω < x₀`. -/
theorem continuousOn_subcritGlobalY_Ioc {ω x₀ : ℝ} (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ))
    (hx₀ : sonicTemp ω < x₀) :
    ContinuousOn (subcritGlobalY ω x₀) (Set.Ioc 0 x₀) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy x (sonicTemp ω) with hlt | rfl | hgt
  · exact (isHodographODESolOn_subcritGlobalY_inner hω_gt x ⟨hx.1, hlt⟩).2.1.continuousAt
  · rw [continuousAt_iff_continuous_left'_right', ContinuousWithinAt, ContinuousWithinAt,
      subcritGlobalY_sonicTemp]
    exact ⟨tendsto_subcritGlobalY_sonic_left hω_gt hω_le,
      tendsto_subcritGlobalY_sonic_right hω_gt hω_le hx₀⟩
  · exact (isHodographODESolOn_subcritGlobalY_outer hω_gt hx₀ x hgt).2.1.continuousAt

/-- Global strict antitonicity of `subcritGlobalY ω x₀` on `(0, x₀]` for `-1 < ω ≤ -1 / 2` and
`sonicTemp ω < x₀`. -/
theorem strictAntiOn_subcritGlobalY_Ioc {ω x₀ : ℝ} (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ))
    (hx₀ : sonicTemp ω < x₀) :
    StrictAntiOn (subcritGlobalY ω x₀) (Set.Ioc 0 x₀) := by
  set xs := sonicTemp ω
  have hxs_pos : 0 < xs := sonicTemp_pos hω_gt
  have hcont := continuousOn_subcritGlobalY_Ioc hω_gt hω_le hx₀
  have hanti_inner : StrictAntiOn (subcritGlobalY ω x₀) (Set.Ioc 0 xs) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 xs)
      (hcont.mono fun z hz ↦ ⟨hz.1, hz.2.trans hx₀.le⟩) fun z hz_int ↦ ?_
    rw [interior_Ioc] at hz_int
    exact deriv_subcritGlobalY_neg_of_lt hω_gt hω_le hz_int
  have hanti_outer : StrictAntiOn (subcritGlobalY ω x₀) (Set.Icc xs x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc xs x₀)
      (hcont.mono fun z hz ↦ ⟨hxs_pos.trans_le hz.1, hz.2⟩) fun z hz_int ↦ ?_
    rw [interior_Icc] at hz_int
    exact deriv_subcritGlobalY_neg_of_gt hω_gt hω_le hx₀ ⟨hz_int.1, hz_int.2.le⟩
  intro a ha b hb hab
  rcases le_or_gt b xs with hb_le | hb_gt
  · exact hanti_inner ⟨ha.1, hab.le.trans hb_le⟩ ⟨hb.1, hb_le⟩ hab
  · rcases le_or_gt xs a with ha_ge | ha_lt
    · exact hanti_outer ⟨ha_ge, ha.2⟩ ⟨hb_gt.le, hb.2⟩ hab
    · exact (hanti_outer ⟨le_rfl, hx₀.le⟩ ⟨hb_gt.le, hb.2⟩ hb_gt).trans
        (hanti_inner ⟨ha.1, ha_lt.le⟩ ⟨hxs_pos, le_rfl⟩ ha_lt)

private lemma continuousOn_snd_rpow (c : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ c) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  fun p hp ↦ ((Real.continuousAt_rpow_const p.2 c (Or.inl hp.2.ne')).comp
    continuousAt_snd).continuousWithinAt

/-- Existence of globally continuous, strictly antitone, strictly positive self-similar solutions
for every exponent `-1 < ω ≤ -1 / 2` and every central temperature `x₀ > sonicTemp ω`: there exists
`F : ℝ → ℝ` continuous and strictly antitone on `[0, ∞)` with `F 0 = x₀`,
`F (sonicCurve ω (sonicTemp ω)) = sonicTemp ω`, `∀ y ≥ 0, 0 < F y`, and `F(y) → 0` as `y → +∞`,
such that the self-similar temperature and heat-flux fields on `(0, ∞) × (0, ∞)` are globally
continuous and strictly positive without shock discontinuities, solving `IsHyperbolicHeatSolOn`
everywhere away from the sonic similarity locus
`simVar (simBeta ω) p = √(sonicCurve ω (sonicTemp ω))`. -/
theorem exists_continuous_positive_selfSim_of_le_neg_half {ω x₀ : ℝ}
    (hω_gt : -1 < ω) (hω_le : ω ≤ -(1 / 2 : ℝ)) (hx₀ : sonicTemp ω < x₀) :
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Ici 0) ∧
      StrictAntiOn F (Set.Ici 0) ∧
      F 0 = x₀ ∧
      F (sonicCurve ω (sonicTemp ω)) = sonicTemp ω ∧
      (∀ y ≥ 0, 0 < F y) ∧
      Filter.Tendsto F Filter.atTop (nhds 0) ∧
      ContinuousOn (selfSimTemp (simAlpha ω) (simBeta ω) (fun η ↦ F (η ^ 2)))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ContinuousOn
        (selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (fun η ↦ F (η ^ 2))))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      (∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
        0 < selfSimTemp (simAlpha ω) (simBeta ω) (fun η ↦ F (η ^ 2)) p ∧
        0 < selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (fun η ↦ F (η ^ 2))) p) ∧
      IsHyperbolicHeatSolOn ω (simEps ω)
        {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 |
          simVar (simBeta ω) p ≠ Real.sqrt (sonicCurve ω (sonicTemp ω))}
        (selfSimTemp (simAlpha ω) (simBeta ω) (fun η ↦ F (η ^ 2)))
        (selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (fun η ↦ F (η ^ 2)))) := by
  set xs := sonicTemp ω
  set ys := sonicCurve ω xs
  have hω_ne : ω ≠ -1 := by linarith
  have hxs_pos : 0 < xs := sonicTemp_pos hω_gt
  have hx₀_pos : 0 < x₀ := hxs_pos.trans hx₀
  have hys_pos : 0 < ys := sonicCurve_pos hω_gt hxs_pos
  rcases exists_strictAntiOn_inverse_Ioc_atTop hx₀_pos
      (continuousOn_subcritGlobalY_Ioc hω_gt hω_le hx₀)
      (strictAntiOn_subcritGlobalY_Ioc hω_gt hω_le hx₀)
      (subcritGlobalY_self_eq_zero hω_gt hx₀)
      (tendsto_subcritGlobalY_zero_right hω_gt hω_le) with
    ⟨F, hF_cont, hF_anti, hF_maps, hF_maps_open, hF_left, hF_right, hF0, hF_tend⟩
  have hFys : F ys = xs := by
    have hval : F (subcritGlobalY ω x₀ xs) = xs := hF_left ⟨hxs_pos, hx₀.le⟩
    rwa [subcritGlobalY_sonicTemp] at hval
  have hF_pos : ∀ y ≥ 0, 0 < F y := fun y hy ↦ (hF_maps hy).1
  have hf_cont : Continuous (fun η : ℝ ↦ F (η ^ 2)) :=
    hF_cont.comp_continuous (continuous_pow 2) sq_nonneg
  have hg_cont : Continuous (coupledFlux ω (fun η : ℝ ↦ F (η ^ 2))) := by
    rw [coupledFlux_def]; exact (continuous_const.mul continuous_id).mul hf_cont
  have hvar_cont : ContinuousOn (simVar (simBeta ω)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    continuousOn_fst.div (continuousOn_snd_rpow (simBeta ω))
      fun _ hp ↦ (Real.rpow_pos_of_pos hp.2 _).ne'
  have hT_cont : ContinuousOn (selfSimTemp (simAlpha ω) (simBeta ω) (fun η ↦ F (η ^ 2)))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (continuousOn_snd_rpow (-simAlpha ω)).mul (hf_cont.comp_continuousOn hvar_cont)
  have hq_cont : ContinuousOn
      (selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (fun η ↦ F (η ^ 2))))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (continuousOn_snd_rpow (-simDelta ω)).mul (hg_cont.comp_continuousOn hvar_cont)
  have hβ_pos : 0 < simBeta ω := by rw [simBeta_apply]; exact inv_pos.mpr (by linarith)
  have hTq_pos : ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
      0 < selfSimTemp (simAlpha ω) (simBeta ω) (fun η ↦ F (η ^ 2)) p ∧
      0 < selfSimFlux (simDelta ω) (simBeta ω) (coupledFlux ω (fun η ↦ F (η ^ 2))) p := by
    intro p ⟨hr, ht⟩
    have hη_pos : 0 < simVar (simBeta ω) p := div_pos hr (Real.rpow_pos_of_pos ht _)
    have hFη_pos : 0 < F (simVar (simBeta ω) p ^ 2) := hF_pos _ (sq_nonneg _)
    refine ⟨mul_pos (Real.rpow_pos_of_pos ht _) hFη_pos, ?_⟩
    rw [selfSimFlux_apply, coupledFlux_apply]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (mul_pos (mul_pos hβ_pos hη_pos) hFη_pos)
  have hF_ode_low : IsDirectYODESolOn ω (Set.Ioo 0 ys) F := by
    have hmaps_low : Set.MapsTo F (Set.Ioo 0 ys) (Set.Ioo xs x₀) :=
      fun y hy ↦ ⟨hFys ▸ hF_anti hy.1.le hys_pos.le hy.2, (hF_maps_open hy.1).2⟩
    exact isDirectYODESolOn_of_isHodographODESolOn_of_inv hω_ne isOpen_Ioo hmaps_low
      (hF_right.mono fun _ hy ↦ hy.1.le) (hF_cont.mono fun _ hy ↦ hy.1.le)
      ((isHodographODESolOn_subcritGlobalY_outer hω_gt hx₀).mono Ioo_subset_Ioi_self)
      fun _ hx ↦ (deriv_subcritGlobalY_neg_of_gt hω_gt hω_le hx₀ ⟨hx.1, hx.2.le⟩).ne
  have hF_ode_high : IsDirectYODESolOn ω (Set.Ioi ys) F := by
    have hmaps_high : Set.MapsTo F (Set.Ioi ys) (Set.Ioo 0 xs) := fun y (hy : ys < y) ↦
      ⟨(hF_maps_open (hys_pos.trans hy)).1, hFys ▸ hF_anti hys_pos.le (hys_pos.trans hy).le hy⟩
    exact isDirectYODESolOn_of_isHodographODESolOn_of_inv hω_ne isOpen_Ioi hmaps_high
      (hF_right.mono fun _ (hy : ys < _) ↦ (hys_pos.trans hy).le)
      (hF_cont.mono fun _ (hy : ys < _) ↦ (hys_pos.trans hy).le)
      (isHodographODESolOn_subcritGlobalY_inner hω_gt)
      fun _ hx ↦ (deriv_subcritGlobalY_neg_of_lt hω_gt hω_le hx).ne
  set I : Set ℝ := {η : ℝ | 0 < η ∧ η ≠ Real.sqrt ys}
  have hF_ode_img : IsDirectYODESolOn ω ((fun η : ℝ ↦ η ^ 2) '' I) F := by
    rintro _ ⟨η, ⟨hη_pos, hη_ne⟩, rfl⟩
    have hsq_ne : η ^ 2 ≠ ys := fun heq ↦ hη_ne (heq ▸ (Real.sqrt_sq hη_pos.le).symm)
    rcases lt_or_gt_of_ne hsq_ne with hlt | hgt
    · exact hF_ode_low (η ^ 2) ⟨sq_pos_of_pos hη_pos, hlt⟩
    · exact hF_ode_high (η ^ 2) hgt
  have hpde := isHyperbolicHeatSolOn_of_isDirectYODESolOn (I := I) hω_ne
    (fun _ hη ↦ hη.1) hF_ode_img
  have hdom_eq : {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | simVar (simBeta ω) p ∈ I} =
      {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | simVar (simBeta ω) p ≠ Real.sqrt ys} := by
    ext p
    exact ⟨fun hp ↦ ⟨hp.1, hp.2.2⟩,
      fun hp ↦ ⟨hp.1, div_pos hp.1.1 (Real.rpow_pos_of_pos hp.1.2 _), hp.2⟩⟩
  rw [hdom_eq] at hpde
  exact ⟨F, hF_cont, hF_anti, hF0, hFys, hF_pos, hF_tend, hT_cont, hq_cont, hTq_pos, hpde⟩

/-- Existence of a shock-free positive self-similar solution in the supercritical range
`ω > -1 / 2`: at `ω = 0 > -1 / 2`, there exist positive self-similar shape profiles `f` and `g`
with `f(η) → 0` as `η → +∞` whose temperature and heat-flux fields are continuous everywhere on
`(0, ∞) × (0, ∞)` and solve `IsHyperbolicHeatSolOn` globally without any shock jump. -/
theorem supercritical_not_always_discontinuous :
    ∃ ω > -(1 / 2 : ℝ), ∃ f g : ℝ → ℝ,
      (∀ η ≥ 0, 0 < f η) ∧
      ContinuousOn (selfSimTemp (simAlpha ω) (simBeta ω) f) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ContinuousOn (selfSimFlux (simDelta ω) (simBeta ω) g) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      Filter.Tendsto f Filter.atTop (nhds 0) ∧
      IsHyperbolicHeatSolOn ω (simEps ω) (Set.Ioi 0 ×ˢ Set.Ioi 0)
        (selfSimTemp (simAlpha ω) (simBeta ω) f)
        (selfSimFlux (simDelta ω) (simBeta ω) g) := by
  rcases exists_smooth_positive_selfSim_zero with
    ⟨F, _, _, hF_pos, _, hF_tend, _, _, hT_cont, hq_cont, _, _, hpde⟩
  refine ⟨0, by norm_num, fun η ↦ F (η ^ 2), coupledFlux 0 (fun η ↦ F (η ^ 2)),
    fun η _ ↦ hF_pos (η ^ 2) (sq_nonneg η), ?_, ?_,
    hF_tend.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)), ?_⟩
  · rwa [simAlpha_zero, simBeta_zero]
  · rwa [simDelta_zero, simBeta_zero]
  · rwa [simEps_zero, simAlpha_zero, simBeta_zero, simDelta_zero]

/-! ### 5. Genuine PDE-Solution Erratum Witnesses -/

private lemma isDimHyperbolicHeatSolOn_equilibrium_zero :
    let f : ℝ → ℝ := fun _ ↦ sonicTemp 0
    let g : ℝ → ℝ := coupledFlux 0 f
    IsDimHyperbolicHeatSolOn 1 1 1 0 (simEps 0) (Set.Ioi 0 ×ˢ Set.Ioi 0)
      (selfSimTemp (simAlpha 0) (simBeta 0) f)
      (selfSimFlux (simDelta 0) (simBeta 0) g) := by
  set f : ℝ → ℝ := fun _ ↦ sonicTemp 0
  set g : ℝ → ℝ := coupledFlux 0 f
  rw [isDimHyperbolicHeatSolOn_one_iff]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [isHyperbolicHeatSolOn_selfSim_iff (by norm_num),
      isSelfSimODESolOn_coupledFlux_iff_isDirectEtaODESolOn (by norm_num)]
    exact isDirectEtaODESolOn_const_sonicTemp (by norm_num) (Set.Ioi 0)
  · rw [selfSimTemp_apply]
    exact mul_pos (Real.rpow_pos_of_pos hp.2 _) (sonicTemp_pos (by norm_num))

/-- For the positive sonic-equilibrium self-similar solution
`(f, g) = (fun _ ↦ sonicTemp 0, coupledFlux 0 (fun _ ↦ sonicTemp 0))` of the dimensional
hyperbolic heat conduction system at `ω = 0`, `κ₀ = τ₀ = c₀ = 1`, and
`p = (1, 2) ∈ (0, ∞) × (0, ∞)`, the true `selfSimFlux` value is strictly smaller than the
unnegated positive-exponent heat-flux expression `p.2 ^ simDelta 0 * g (simVar (simBeta 0) p)`. -/
theorem erratum_line213_solution_witness :
    let f : ℝ → ℝ := fun _ ↦ sonicTemp 0
    let g : ℝ → ℝ := coupledFlux 0 f
    let p : ℝ × ℝ := (1, 2)
    p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
      (∀ η ∈ Set.Ioi 0, 0 < f η ∧ 0 < g η) ∧
      IsDimHyperbolicHeatSolOn 1 1 1 0 (simEps 0) (Set.Ioi 0 ×ˢ Set.Ioi 0)
        (selfSimTemp (simAlpha 0) (simBeta 0) f)
        (selfSimFlux (simDelta 0) (simBeta 0) g) ∧
      selfSimFlux (simDelta 0) (simBeta 0) g p <
        p.2 ^ simDelta 0 * g (simVar (simBeta 0) p) := by
  set f : ℝ → ℝ := fun _ ↦ sonicTemp 0
  set g : ℝ → ℝ := coupledFlux 0 f
  set p : ℝ × ℝ := (1, 2)
  have hg_pos : ∀ η : ℝ, 0 < η → 0 < g η := fun η hη ↦ by
    dsimp only [g, f]; rw [coupledFlux_apply, simBeta_zero, sonicTemp_zero]; linarith
  refine ⟨⟨one_pos, two_pos⟩, fun η hη ↦ ⟨sonicTemp_pos (by norm_num), hg_pos η hη⟩,
    isDimHyperbolicHeatSolOn_equilibrium_zero, ?_⟩
  rw [selfSimFlux_apply, simDelta_zero]
  exact mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num))
    (hg_pos _ (div_pos one_pos (Real.rpow_pos_of_pos two_pos _)))

/-- For the positive sonic-equilibrium self-similar solution
`(f, g) = (fun _ ↦ sonicTemp 0, coupledFlux 0 (fun _ ↦ sonicTemp 0))` of the dimensional
hyperbolic heat conduction system at `ω = 0`, `κ₀ = τ₀ = c₀ = 1`, and
`p = (1, 4) ∈ (0, ∞) × (0, ∞)`, the expression `κ₀ * t⁻¹ * f(η) ^ (ω + 1)` (`= 1 / 2`) is strictly
smaller than the true `relaxationTime` (`= 2`). -/
theorem erratum_line218_solution_witness :
    let κ₀ : ℝ := 1
    let τ₀ : ℝ := 1
    let c₀ : ℝ := 1
    let ω : ℝ := 0
    let f : ℝ → ℝ := fun _ ↦ sonicTemp 0
    let g : ℝ → ℝ := coupledFlux 0 f
    let p : ℝ × ℝ := (1, 4)
    0 < κ₀ ∧ 0 < τ₀ ∧ 0 < c₀ ∧ -1 < ω ∧ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
      (∀ η ∈ Set.Ioi 0, 0 < f η ∧ 0 < g η) ∧
      IsDimHyperbolicHeatSolOn κ₀ τ₀ c₀ ω (simEps ω) (Set.Ioi 0 ×ˢ Set.Ioi 0)
        (selfSimTemp (simAlpha ω) (simBeta ω) f)
        (selfSimFlux (simDelta ω) (simBeta ω) g) ∧
      κ₀ * p.2 ^ (-1 : ℝ) * f (simVar (simBeta ω) p) ^ (ω + 1) <
        relaxationTime τ₀ (simEps ω) (selfSimTemp (simAlpha ω) (simBeta ω) f p) := by
  set f : ℝ → ℝ := fun _ ↦ sonicTemp 0
  set g : ℝ → ℝ := coupledFlux 0 f
  have hg_pos : ∀ η : ℝ, 0 < η → 0 < g η := fun η hη ↦ by
    dsimp only [g, f]; rw [coupledFlux_apply, simBeta_zero, sonicTemp_zero]; linarith
  refine ⟨one_pos, one_pos, one_pos, by norm_num, ⟨one_pos, by norm_num⟩,
    fun η hη ↦ ⟨sonicTemp_pos (by norm_num), hg_pos η hη⟩,
    isDimHyperbolicHeatSolOn_equilibrium_zero, ?_⟩
  rw [relaxationTime_selfSimTemp (by norm_num) (by norm_num : (0 : ℝ) < 4)]
  dsimp only [f]; rw [sonicTemp_zero]; norm_num

end Papers.arxiv_1204_4386

end

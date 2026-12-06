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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1207_1057.ExamplesBasic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarsening Rates: Gaussian Initial Distance Distribution

This module formalizes the continuum coarsening law, exact integration-by-parts expansion,
asymptotic constant bounds, and large-time exponential coarsening asymptotics for the Gaussian
initial distance distribution from Section 4(c) of Georgy Kitavtsev, *Coarsening rates for the
dynamics of slipping droplets* (`arXiv:1207.1057`), under standard Lean axioms.

## Main declarations

- `gaussDensity`, `integral_Ioi_gaussDensity`, `survivalFraction_gaussDensity`: normalized Gaussian
  initial distance probability density on `[0, ∞)` and its survival fraction `TauCeti.Real.erfc`.
- `existsUnique_coarseningTimeCRL_erfc_eq`: existence and uniqueness of the characteristic
  distance `d ≥ 0` solving `coarseningTimeCRL B TauCeti.Real.erfc d = t` for `B > 0`, `t ≥ 0`.
- `gaussianConstant`, `integrableOn_gaussianTailKernel`, `gaussianConstant_bounds`: exact integral
  definition of the constant `C`, integrability of its tail kernel via Komatsu's lower bound, and
  explicit two-sided bounds `1 / 2 < gaussianConstant < 3 / 2`.
- `coarseningTimeCRL_erfc_eq`, `isBigO_coarseningTimeCRL_erfc`: exact integration-by-parts formula
  for `coarseningTimeCRL B TauCeti.Real.erfc d` and its `O(exp (-d ^ 2))` asymptotic expansion as
  `d → +∞`.
- `isEquivalent_coarseningRate_gauss`: large-time exponential coarsening rate asymptotics
  `n(t) ~ exp (-C - B * √π * t)` as `t → +∞`.

## Source correspondence

- Section 4(c) Gaussian density and survival fraction (`n(x) = \mathrm{erfc}(x)`): `gaussDensity`,
  `integral_Ioi_gaussDensity`, `survivalFraction_gaussDensity`.
- Section 4(c) integration-by-parts expansion of `T(d)` and constant `C`: `gaussianConstant`,
  `integrableOn_gaussianTailKernel`, `gaussianConstant_bounds`, `coarseningTimeCRL_erfc_eq`,
  `isBigO_coarseningTimeCRL_erfc`.
- Section 4(c), eq. (4.7): `isEquivalent_coarseningRate_gauss`.

## Formalization Notes

- In Section 4(c), the intermediate integration-by-parts display for `T(d)` omits the minus sign
  in `-(1 / B) \int_0^d [\int_0^x n(y)\,dy] (n'(x)/n(x))\,dx` and writes `-2x \exp(-x^2)` instead
  of `+2x \exp(-x^2)` in the split integrand. Here `coarseningTimeCRL_erfc_eq` formalizes the
  repaired identity, confirming that the resulting `-C - \ln n(d)` expansion, the numerical value
  `C \approx 0.74`, and eq. (4.7) hold as stated.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_1207_1057

/-! ## Section 4(c): Gaussian density and survival fraction -/

/-- Normalized Gaussian initial distance probability density supported on `[0, ∞)`. -/
def gaussDensity (x : ℝ) : ℝ :=
  if 0 ≤ x then (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) else 0

theorem gaussDensity_def (x : ℝ) :
    gaussDensity x = if 0 ≤ x then (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) else 0 := rfl

/-- Total probability integral of `gaussDensity` over `(0, ∞)` equals `1`. -/
theorem integral_Ioi_gaussDensity :
    ∫ x in Ioi (0 : ℝ), gaussDensity x = 1 := by
  have hcongr : ∫ x in Ioi (0 : ℝ), gaussDensity x =
      ∫ x in Ioi (0 : ℝ), (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [gaussDensity_def, ite_eq_left hx.le]
  have hgauss : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hcongr, integral_const_mul, hgauss]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Exact relation `survivalFraction gaussDensity d = TauCeti.Real.erfc d` for `d ≥ 0`. -/
theorem survivalFraction_gaussDensity {d : ℝ} (hd : 0 ≤ d) :
    survivalFraction gaussDensity d = TauCeti.Real.erfc d := by
  rw [survivalFraction_def]
  have hcongr : ∫ x in (0 : ℝ)..d, gaussDensity x =
      ∫ x in (0 : ℝ)..d, (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hd] at hx
    rw [gaussDensity_def, ite_eq_left hx.1]
  rw [hcongr, intervalIntegral.integral_const_mul, ← TauCeti.Real.erf_def,
    ← TauCeti.Real.erfc_def]

private lemma erfc_base : ∀ x ∈ Icc (0 : ℝ) 0, TauCeti.Real.erfc x = 1 := fun x hx ↦ by
  rw [le_antisymm hx.2 hx.1, TauCeti.Real.erfc_zero]

/-- For every `B > 0` and `t ≥ 0`, there is a unique characteristic distance `d ≥ 0` solving
`coarseningTimeCRL B TauCeti.Real.erfc d = t`. -/
theorem existsUnique_coarseningTimeCRL_erfc_eq {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) :
    ∃! d ∈ Ici (0 : ℝ), coarseningTimeCRL B TauCeti.Real.erfc d = t :=
  existsUnique_coarseningTimeCRL_eq hB le_rfl erfc_base (fun x _ ↦ TauCeti.Real.erfc_pos x)
    TauCeti.Real.continuous_erfc.continuousOn (TauCeti.Real.strictAnti_erfc.strictAntiOn (Ici 0))
    TauCeti.Real.tendsto_erfc_atTop ht

/-! ## Integration-by-parts constant `C` and Komatsu bounds -/

/-- Asymptotic integration-by-parts constant `C` for the Gaussian initial distance
distribution. -/
def gaussianConstant : ℝ :=
  (∫ x in Ioi (0 : ℝ),
    2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)) - 1

theorem gaussianConstant_def :
    gaussianConstant =
      (∫ x in Ioi (0 : ℝ),
        2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)) - 1 := rfl

private lemma integrableOn_exp_neg_sq_Ioi (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Ioi a) := by
  simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn

private lemma integral_Ioi_mul_exp_neg_sq {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2)) (Ioi a) ∧
      ∫ x in Ioi a, x * Real.exp (-x ^ 2) = Real.exp (-a ^ 2) / 2 := by
  let F : ℝ → ℝ := fun x ↦ -(1 / 2) * Real.exp (-x ^ 2)
  have hderiv : ∀ x ∈ Ici a, HasDerivAt F (x * Real.exp (-x ^ 2)) x := by
    intro x _
    convert ((hasDerivAt_pow 2 x).fun_neg).exp.const_mul (-(1 / 2)) using 1
    norm_num
    ring
  have hnonneg : ∀ x ∈ Ioi a, 0 ≤ x * Real.exp (-x ^ 2) :=
    fun x hx ↦ mul_nonneg (ha.trans hx.le) (Real.exp_pos _).le
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))
    have hmul : Tendsto (fun t : ℝ ↦ -(1 / 2) * Real.exp (-t ^ 2)) atTop (𝓝 (-(1 / 2) * 0)) :=
      hexp.const_mul (-(1 / 2))
    rw [mul_zero] at hmul
    exact hmul
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  dsimp only [F]
  ring

private lemma gaussianTailKernel_le_komatsu {x : ℝ} (hx : 0 ≤ x) :
    2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x) ≤
      (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs : 0 < x + Real.sqrt (x ^ 2 + 2) := by positivity
  have herfc : 0 < TauCeti.Real.erfc x := TauCeti.Real.erfc_pos x
  have hkom := TauCeti.Real.le_erfc_komatsu hx
  have hexp : Real.exp (-2 * x ^ 2) = Real.exp (-x ^ 2) * Real.exp (-x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, div_le_iff₀ (mul_pos hpi herfc)]
  have hmul :
      Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2) *
          (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) * Real.exp (-x ^ 2)) ≤
        Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2) *
          TauCeti.Real.erfc x :=
    mul_le_mul_of_nonneg_left hkom (by positivity)
  have hL :
      Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2) *
          (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) * Real.exp (-x ^ 2)) =
        2 * (Real.exp (-x ^ 2) * Real.exp (-x ^ 2)) := by
    field_simp [hpi.ne', hs.ne']
  rw [hL] at hmul
  exact hmul.trans_eq (by ring)

private lemma komatsu_le_gaussianTailKernel {x : ℝ} (hx : 0 ≤ x) :
    (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) ≤
      2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs : 0 < x + Real.sqrt (x ^ 2 + 4 / Real.pi) := by positivity
  have herfc : 0 < TauCeti.Real.erfc x := TauCeti.Real.erfc_pos x
  have hkom := TauCeti.Real.erfc_le_komatsu hx
  have hexp : Real.exp (-2 * x ^ 2) = Real.exp (-x ^ 2) * Real.exp (-x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, le_div_iff₀ (mul_pos hpi herfc)]
  have hmul :
      Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) *
          TauCeti.Real.erfc x ≤
        Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) *
          (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) *
            Real.exp (-x ^ 2)) :=
    mul_le_mul_of_nonneg_left hkom (by positivity)
  have hR :
      Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) *
          (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) *
            Real.exp (-x ^ 2)) =
        2 * (Real.exp (-x ^ 2) * Real.exp (-x ^ 2)) := by
    field_simp [hpi.ne', hs.ne']
  rw [hR] at hmul
  exact (by ring :
    (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) *
        (Real.sqrt Real.pi * TauCeti.Real.erfc x) =
      Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) *
        TauCeti.Real.erfc x).trans_le hmul

private lemma continuous_gaussianTailKernel :
    Continuous (fun x : ℝ ↦
      2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)) := by
  refine Continuous.div ?_ ?_ fun x ↦ ?_
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  · exact continuous_const.mul TauCeti.Real.continuous_erfc
  · exact mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' (TauCeti.Real.erfc_pos x).ne'

/-- Integrability of the Gaussian tail kernel on `(0, ∞)`. -/
theorem integrableOn_gaussianTailKernel :
    IntegrableOn (fun x : ℝ ↦
      2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦
      2 * (x * Real.exp (-x ^ 2)) + (3 / 2) * Real.exp (-x ^ 2)) (Ioi 0) :=
    ((integral_Ioi_mul_exp_neg_sq le_rfl).1.const_mul 2).add
      ((integrableOn_exp_neg_sq_Ioi 0).const_mul (3 / 2))
  refine hdom.mono' continuous_gaussianTailKernel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hnn : 0 ≤ 2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have herfc : 0 < TauCeti.Real.erfc x := TauCeti.Real.erfc_pos x
    positivity
  rw [Real.norm_of_nonneg hnn]
  have hsqrt : Real.sqrt (x ^ 2 + 2) ≤ x + 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith [hx.out], by nlinarith [hx.out]⟩
  have hkom := gaussianTailKernel_le_komatsu hx.le
  have hle : (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2) ≤
      2 * (x * Real.exp (-x ^ 2)) + (3 / 2) * Real.exp (-x ^ 2) := by
    have hlin : x + Real.sqrt (x ^ 2 + 2) ≤ 2 * x + 3 / 2 := by linarith
    calc
      (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2)
        ≤ (2 * x + 3 / 2) * Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = 2 * (x * Real.exp (-x ^ 2)) + (3 / 2) * Real.exp (-x ^ 2) := by ring
  exact hkom.trans hle

/-- Two-sided Komatsu bounds on `gaussianConstant`: `1 / 2 < gaussianConstant < 3 / 2`. -/
theorem gaussianConstant_bounds :
    1 / 2 < gaussianConstant ∧ gaussianConstant < 3 / 2 := by
  let g : ℝ → ℝ := fun x ↦
    2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)
  let lo : ℝ → ℝ := fun x ↦ x * Real.exp (-x ^ 2) + (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_gaussianTailKernel
  have hlo_int : IntegrableOn lo (Ioi 0) :=
    (integral_Ioi_mul_exp_neg_sq le_rfl).1.add
      ((integrableOn_exp_neg_sq_Ioi 0).const_mul (2 / Real.sqrt Real.pi))
  have hlo_integral : ∫ x in Ioi (0 : ℝ), lo x = 3 / 2 := by
    have h1 := (integral_Ioi_mul_exp_neg_sq le_rfl).2
    have h2 : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    rw [integral_add (integral_Ioi_mul_exp_neg_sq le_rfl).1
      ((integrableOn_exp_neg_sq_Ioi 0).const_mul _),
      h1, integral_const_mul, h2]
    norm_num
    field_simp [hpi.ne']
    ring
  have hlo_lt : ∀ x : ℝ, 0 < x → lo x < g x := by
    intro x hx
    have hsq_lt : (2 / Real.sqrt Real.pi) ^ 2 < x ^ 2 + 4 / Real.pi := by
      rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
      norm_num
      positivity
    have hsqrt_lt : 2 / Real.sqrt Real.pi < Real.sqrt (x ^ 2 + 4 / Real.pi) :=
      Real.lt_sqrt_of_sq_lt hsq_lt
    have h1 : lo x < (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) := by
      have hsum : x + 2 / Real.sqrt Real.pi < x + Real.sqrt (x ^ 2 + 4 / Real.pi) := by linarith
      calc
        lo x = (x + 2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := by dsimp only [lo]; ring
        _ < (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) * Real.exp (-x ^ 2) :=
          mul_lt_mul_of_pos_right hsum (Real.exp_pos _)
    exact h1.trans_le (komatsu_le_gaussianTailKernel hx.le)
  have hlo_le : ∀ x : ℝ, 0 ≤ x → lo x ≤ g x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have h2 : 2 / Real.sqrt Real.pi ≤ Real.sqrt (0 ^ 2 + 4 / Real.pi) := by
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hkom := komatsu_le_gaussianTailKernel le_rfl
      calc
        lo 0 = (0 + 2 / Real.sqrt Real.pi) * Real.exp (-0 ^ 2) := by dsimp only [lo]; ring
        _ ≤ (0 + Real.sqrt (0 ^ 2 + 4 / Real.pi)) * Real.exp (-0 ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ ≤ g 0 := hkom
    · exact (hlo_lt x hpos).le
  have hdiff_pos : 0 < ∫ x in Ioi (0 : ℝ), (g x - lo x) := by
    have hdiff_int : IntegrableOn (fun x ↦ g x - lo x) (Ioi 0) := hg_int.sub hlo_int
    have hIoc_int : IntegrableOn (fun x ↦ g x - lo x) (Ioc 0 1) :=
      hdiff_int.mono_set Ioc_subset_Ioi_self
    have hIoi1_int : IntegrableOn (fun x ↦ g x - lo x) (Ioi 1) :=
      hdiff_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hlo_cont : Continuous lo :=
      (continuous_id.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_pow 2).neg))
    have hpos_Ioc : 0 < ∫ x in Ioc (0 : ℝ) 1, (g x - lo x) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_pos zero_lt_one
        (continuous_gaussianTailKernel.sub hlo_cont).continuousOn
        (fun x hx ↦ sub_nonneg.mpr (hlo_le x hx.1.le))
        ⟨1, ⟨zero_le_one, le_rfl⟩, sub_pos.mpr (hlo_lt 1 zero_lt_one)⟩
    have hnn_Ioi1 : 0 ≤ ∫ x in Ioi (1 : ℝ), (g x - lo x) :=
      setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        sub_nonneg.mpr (hlo_le x (zero_le_one.trans hx.le))
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc_int hIoi1_int]
    linarith
  have hlower : 1 / 2 < gaussianConstant := by
    rw [integral_sub hg_int hlo_int, hlo_integral] at hdiff_pos
    rw [gaussianConstant_def]
    change 1 / 2 < (∫ x in Ioi (0 : ℝ), g x) - 1
    linarith
  have hupper : gaussianConstant < 3 / 2 := by
    let hi : ℝ → ℝ := fun x ↦ 2 * (x * Real.exp (-x ^ 2)) + (3 / 2) * Real.exp (-x ^ 2)
    have hhi_int : IntegrableOn hi (Ioi 0) :=
      ((integral_Ioi_mul_exp_neg_sq le_rfl).1.const_mul 2).add
        ((integrableOn_exp_neg_sq_Ioi 0).const_mul (3 / 2))
    have hhi_integral : ∫ x in Ioi (0 : ℝ), hi x = 1 + 3 * Real.sqrt Real.pi / 4 := by
      have h1 := (integral_Ioi_mul_exp_neg_sq le_rfl).2
      have h2 : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
        simpa using integral_gaussian_Ioi 1
      rw [integral_add ((integral_Ioi_mul_exp_neg_sq le_rfl).1.const_mul 2)
        ((integrableOn_exp_neg_sq_Ioi 0).const_mul (3 / 2)),
        integral_const_mul, integral_const_mul, h1, h2, zero_pow two_ne_zero, neg_zero,
        Real.exp_zero]
      ring
    have hle_hi : ∀ x ∈ Ioi (0 : ℝ), g x ≤ hi x := fun x hx ↦ by
      have hsqrt : Real.sqrt (x ^ 2 + 2) ≤ x + 3 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by linarith [hx.out], by nlinarith [hx.out]⟩
      have hkom := gaussianTailKernel_le_komatsu hx.le
      have hlin : x + Real.sqrt (x ^ 2 + 2) ≤ 2 * x + 3 / 2 := by linarith
      calc
        g x ≤ (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2) := hkom
        _ ≤ (2 * x + 3 / 2) * Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
        _ = hi x := by dsimp only [hi]; ring
    have hint_le : ∫ x in Ioi (0 : ℝ), g x ≤ 1 + 3 * Real.sqrt Real.pi / 4 := by
      rw [← hhi_integral]
      exact setIntegral_mono_on hg_int hhi_int measurableSet_Ioi hle_hi
    have hsqrt_pi_lt : Real.sqrt Real.pi < 2 := by
      have h := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    rw [gaussianConstant_def]
    change (∫ x in Ioi (0 : ℝ), g x) - 1 < 3 / 2
    linarith
  exact ⟨hlower, hupper⟩

/-! ## Exact integration-by-parts formula and asymptotic expansion of `T(d)` -/

/-- Exact repaired integration-by-parts formula for the continuum coarsening law of
`TauCeti.Real.erfc`. -/
theorem coarseningTimeCRL_erfc_eq (B d : ℝ) :
    coarseningTimeCRL B TauCeti.Real.erfc d =
      (1 / (B * Real.sqrt Real.pi)) *
        ((1 - Real.exp (-d ^ 2)) - Real.log (TauCeti.Real.erfc d) -
          ∫ x in (0 : ℝ)..d,
            2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herfc_d : 0 < TauCeti.Real.erfc d := TauCeti.Real.erfc_pos d
  let N : ℝ → ℝ := fun x ↦
    x * TauCeti.Real.erfc x + (1 - Real.exp (-x ^ 2)) / Real.sqrt Real.pi
  let G : ℝ → ℝ := fun x ↦
    N x * Real.log (TauCeti.Real.erfc x / TauCeti.Real.erfc d) -
      Real.exp (-x ^ 2) / Real.sqrt Real.pi -
      Real.log (TauCeti.Real.erfc x) / Real.sqrt Real.pi
  let f₁ : ℝ → ℝ := fun x ↦
    TauCeti.Real.erfc x * Real.log (TauCeti.Real.erfc x / TauCeti.Real.erfc d)
  let f₂ : ℝ → ℝ := fun x ↦
    2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * (Real.sqrt Real.pi * TauCeti.Real.erfc x))
  have hN_deriv : ∀ x : ℝ, HasDerivAt N (TauCeti.Real.erfc x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * TauCeti.Real.erfc t)
        (1 * TauCeti.Real.erfc x + x * -(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))) x :=
      (hasDerivAt_id x).mul (TauCeti.Real.hasDerivAt_erfc x)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t ^ 2)) / Real.sqrt Real.pi)
        ((0 - -(2 * x) * Real.exp (-x ^ 2)) / Real.sqrt Real.pi) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-(2 * x) * Real.exp (-x ^ 2)) x := by
        simpa [mul_comm] using (hasDerivAt_pow 2 x).fun_neg.exp
      exact ((hasDerivAt_const x 1).sub hexp).div_const (Real.sqrt Real.pi)
    convert h1.add h2 using 1
    ring
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (f₁ x + f₂ x) x := fun x ↦ by
    have herfc_x : 0 < TauCeti.Real.erfc x := TauCeti.Real.erfc_pos x
    have hlog_rat : HasDerivAt (fun t : ℝ ↦ Real.log (TauCeti.Real.erfc t / TauCeti.Real.erfc d))
        ((-(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) / TauCeti.Real.erfc d) /
          (TauCeti.Real.erfc x / TauCeti.Real.erfc d)) x :=
      ((TauCeti.Real.hasDerivAt_erfc x).div_const (TauCeti.Real.erfc d)).log
        (div_pos herfc_x herfc_d).ne'
    have hexp_div : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2) / Real.sqrt Real.pi)
        ((-(2 * x) * Real.exp (-x ^ 2)) / Real.sqrt Real.pi) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-(2 * x) * Real.exp (-x ^ 2)) x := by
        simpa [mul_comm] using (hasDerivAt_pow 2 x).fun_neg.exp
      exact hexp.div_const (Real.sqrt Real.pi)
    have hlog_x : HasDerivAt (fun t : ℝ ↦ Real.log (TauCeti.Real.erfc t) / Real.sqrt Real.pi)
        ((-(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) / TauCeti.Real.erfc x) /
          Real.sqrt Real.pi) x :=
      ((TauCeti.Real.hasDerivAt_erfc x).log herfc_x.ne').div_const (Real.sqrt Real.pi)
    convert (((hN_deriv x).mul hlog_rat).sub hexp_div).sub hlog_x using 1
    dsimp only [N, f₁, f₂]
    have hexp2 : Real.exp (-2 * x ^ 2) = Real.exp (-x ^ 2) * Real.exp (-x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2]
    field_simp [hpi, herfc_x.ne', herfc_d.ne']
    ring
  have hf₁_cont : Continuous f₁ := by
    refine TauCeti.Real.continuous_erfc.mul ?_
    exact (TauCeti.Real.continuous_erfc.div_const _).log fun x ↦
      (div_pos (TauCeti.Real.erfc_pos x) herfc_d).ne'
  have hf₂_cont : Continuous f₂ := by
    refine Continuous.div ?_ ?_ fun x ↦ ?_
    · exact continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    · exact continuous_const.mul (continuous_const.mul TauCeti.Real.continuous_erfc)
    · exact mul_ne_zero hpi (mul_ne_zero hpi (TauCeti.Real.erfc_pos x).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := d)
    (fun x _ ↦ hG_deriv x) ((hf₁_cont.add hf₂_cont).intervalIntegrable 0 d)
  rw [intervalIntegral.integral_add (hf₁_cont.intervalIntegrable 0 d)
    (hf₂_cont.intervalIntegrable 0 d)] at hftc
  have hf₂_eq : ∫ x in (0 : ℝ)..d, f₂ x =
      (1 / Real.sqrt Real.pi) * ∫ x in (0 : ℝ)..d,
        2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [f₂]
    ring
  have hGd : G d = -Real.exp (-d ^ 2) / Real.sqrt Real.pi -
      Real.log (TauCeti.Real.erfc d) / Real.sqrt Real.pi := by
    dsimp only [G]
    rw [div_self herfc_d.ne', Real.log_one, mul_zero, zero_sub]
    ring
  have hG0 : G 0 = -1 / Real.sqrt Real.pi := by
    dsimp only [G, N]
    rw [zero_mul, zero_pow two_ne_zero, neg_zero, Real.exp_zero, sub_self, zero_div, zero_add,
      zero_mul, zero_sub, TauCeti.Real.erfc_zero, Real.log_one, zero_div, sub_zero]
    ring
  rw [hGd, hG0, hf₂_eq] at hftc
  have hint₁ : ∫ x in (0 : ℝ)..d, f₁ x =
      (1 / Real.sqrt Real.pi) *
        ((1 - Real.exp (-d ^ 2)) - Real.log (TauCeti.Real.erfc d) -
          ∫ x in (0 : ℝ)..d,
            2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)) := by
    have hlin : ∫ x in (0 : ℝ)..d, f₁ x =
        -Real.exp (-d ^ 2) / Real.sqrt Real.pi -
          Real.log (TauCeti.Real.erfc d) / Real.sqrt Real.pi - (-1 / Real.sqrt Real.pi) -
          (1 / Real.sqrt Real.pi) * ∫ x in (0 : ℝ)..d,
            2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x) := by
      linarith [hftc]
    rw [hlin]
    ring
  rw [coarseningTimeCRL_def]
  change (1 / B) * ∫ x in (0 : ℝ)..d, f₁ x = _
  rw [hint₁, ← mul_assoc, one_div_mul_one_div]

/-- Asymptotic expansion `T(d) = (1 / (B * √π)) * (-C - log (erfc d)) + O(exp (-d ^ 2))` as
`d → +∞`. -/
theorem isBigO_coarseningTimeCRL_erfc (B : ℝ) :
    (fun d ↦ coarseningTimeCRL B TauCeti.Real.erfc d -
        (1 / (B * Real.sqrt Real.pi)) * (-gaussianConstant - Real.log (TauCeti.Real.erfc d)))
      =O[atTop] fun d ↦ Real.exp (-d ^ 2) := by
  let g : ℝ → ℝ := fun x ↦
    2 * Real.exp (-2 * x ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc x)
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_gaussianTailKernel
  refine Asymptotics.IsBigO.of_bound (‖1 / (B * Real.sqrt Real.pi)‖ * (5 / 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd1
  have hd0 : 0 ≤ d := zero_le_one.trans hd1
  have hg_ioc : IntegrableOn g (Ioc 0 d) := hg_int.mono_set Ioc_subset_Ioi_self
  have hg_iod : IntegrableOn g (Ioi d) := hg_int.mono_set (Ioi_subset_Ioi hd0)
  have hsplit : ∫ x in Ioi (0 : ℝ), g x = (∫ x in (0 : ℝ)..d, g x) + ∫ x in Ioi d, g x := by
    rw [← Ioc_union_Ioi_eq_Ioi hd0,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg_ioc hg_iod,
      intervalIntegral.integral_of_le hd0]
  have hC : 1 - ∫ x in (0 : ℝ)..d, g x = -gaussianConstant + ∫ x in Ioi d, g x := by
    rw [gaussianConstant_def]
    change 1 - ∫ x in (0 : ℝ)..d, g x = -((∫ x in Ioi (0 : ℝ), g x) - 1) + ∫ x in Ioi d, g x
    linarith [hsplit]
  have herr_eq :
      coarseningTimeCRL B TauCeti.Real.erfc d -
          (1 / (B * Real.sqrt Real.pi)) * (-gaussianConstant - Real.log (TauCeti.Real.erfc d)) =
        (1 / (B * Real.sqrt Real.pi)) * ((∫ x in Ioi d, g x) - Real.exp (-d ^ 2)) := by
    rw [coarseningTimeCRL_erfc_eq B d]
    calc
      (1 / (B * Real.sqrt Real.pi)) *
          ((1 - Real.exp (-d ^ 2)) - Real.log (TauCeti.Real.erfc d) - ∫ x in (0 : ℝ)..d, g x) -
          (1 / (B * Real.sqrt Real.pi)) * (-gaussianConstant - Real.log (TauCeti.Real.erfc d))
        = (1 / (B * Real.sqrt Real.pi)) *
            ((1 - ∫ x in (0 : ℝ)..d, g x) - (-gaussianConstant) - Real.exp (-d ^ 2)) := by ring
      _ = (1 / (B * Real.sqrt Real.pi)) * ((∫ x in Ioi d, g x) - Real.exp (-d ^ 2)) := by
        rw [hC]; ring
  have htail_nn : 0 ≤ ∫ x in Ioi d, g x := by
    refine setIntegral_nonneg measurableSet_Ioi fun x _ ↦ ?_
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have herfc : 0 < TauCeti.Real.erfc x := TauCeti.Real.erfc_pos x
    dsimp only [g]
    positivity
  have htail_ub : ∫ x in Ioi d, g x ≤ (3 / 2) * Real.exp (-d ^ 2) := by
    have hmul_int := (integral_Ioi_mul_exp_neg_sq hd0).1.const_mul (3 : ℝ)
    have hmul_val : ∫ x in Ioi d, 3 * (x * Real.exp (-x ^ 2)) = (3 / 2) * Real.exp (-d ^ 2) := by
      rw [integral_const_mul, (integral_Ioi_mul_exp_neg_sq hd0).2]
      ring
    rw [← hmul_val]
    refine setIntegral_mono_on hg_iod hmul_int measurableSet_Ioi fun x hx ↦ ?_
    have hx1 : 1 ≤ x := hd1.trans hx.le
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hsqrt : Real.sqrt (x ^ 2 + 2) ≤ 2 * x :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hkom := gaussianTailKernel_le_komatsu hx0
    calc
      g x ≤ (x + Real.sqrt (x ^ 2 + 2)) * Real.exp (-x ^ 2) := hkom
      _ ≤ (3 * x) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 3 * (x * Real.exp (-x ^ 2)) := by ring
  have htail_norm : ‖(∫ x in Ioi d, g x) - Real.exp (-d ^ 2)‖ ≤ (5 / 2) * Real.exp (-d ^ 2) := by
    calc
      ‖(∫ x in Ioi d, g x) - Real.exp (-d ^ 2)‖
        ≤ ‖∫ x in Ioi d, g x‖ + ‖Real.exp (-d ^ 2)‖ := norm_sub_le _ _
      _ = (∫ x in Ioi d, g x) + Real.exp (-d ^ 2) := by
        rw [Real.norm_of_nonneg htail_nn, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ (3 / 2) * Real.exp (-d ^ 2) + Real.exp (-d ^ 2) := by linarith
      _ = (5 / 2) * Real.exp (-d ^ 2) := by ring
  rw [herr_eq, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    ‖1 / (B * Real.sqrt Real.pi)‖ * ‖(∫ x in Ioi d, g x) - Real.exp (-d ^ 2)‖
      ≤ ‖1 / (B * Real.sqrt Real.pi)‖ * ((5 / 2) * Real.exp (-d ^ 2)) :=
        mul_le_mul_of_nonneg_left htail_norm (norm_nonneg _)
    _ = ‖1 / (B * Real.sqrt Real.pi)‖ * (5 / 2) * Real.exp (-d ^ 2) := by ring

/-! ## Section 4(c): Large-time coarsening rate asymptotics -/

/-- Large-time exponential coarsening rate asymptotics for the Gaussian initial distance
distribution. -/
theorem isEquivalent_coarseningRate_gauss {B : ℝ} (hB : 0 < B) :
    coarseningRate B TauCeti.Real.erfc 0 ~[atTop]
      fun t ↦ Real.exp (-gaussianConstant - B * Real.sqrt Real.pi * t) := by
  let d : ℝ → ℝ := coarseningInverseDist B TauCeti.Real.erfc 0
  let nt : ℝ → ℝ := coarseningRate B TauCeti.Real.erfc 0
  have hd_tend : Tendsto d atTop atTop :=
    tendsto_coarseningInverseDist_atTop hB le_rfl erfc_base (fun x _ ↦ TauCeti.Real.erfc_pos x)
      TauCeti.Real.continuous_erfc.continuousOn (TauCeti.Real.strictAnti_erfc.strictAntiOn (Ici 0))
      TauCeti.Real.tendsto_erfc_atTop
  have hexp_d_tend0 : Tendsto (fun t ↦ Real.exp (-(d t) ^ 2)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))).comp hd_tend
  have herr_tend0 :
      Tendsto (fun t ↦ coarseningTimeCRL B TauCeti.Real.erfc (d t) -
          (1 / (B * Real.sqrt Real.pi)) * (-gaussianConstant - Real.log (nt t)))
        atTop (𝓝 0) :=
    ((isBigO_coarseningTimeCRL_erfc B).comp_tendsto hd_tend).trans_tendsto hexp_d_tend0
  have ht_tend0 :
      Tendsto (fun t ↦ t - (1 / (B * Real.sqrt Real.pi)) * (-gaussianConstant - Real.log (nt t)))
        atTop (𝓝 0) := by
    refine herr_tend0.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
    rw [coarseningTimeCRL_coarseningInverseDist hB le_rfl erfc_base
      (fun x _ ↦ TauCeti.Real.erfc_pos x) TauCeti.Real.continuous_erfc.continuousOn
      (TauCeti.Real.strictAnti_erfc.strictAntiOn (Ici 0)) TauCeti.Real.tendsto_erfc_atTop ht]
  have hlog_tend0 :
      Tendsto (fun t ↦ Real.log (nt t) - (-gaussianConstant - B * Real.sqrt Real.pi * t))
        atTop (𝓝 0) := by
    have hmul := tendsto_const_nhds (x := B * Real.sqrt Real.pi) |>.mul ht_tend0
    rw [mul_zero] at hmul
    refine hmul.congr fun t ↦ ?_
    have hBpi : B * Real.sqrt Real.pi ≠ 0 :=
      mul_ne_zero hB.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hBpi]
    ring
  have hdiv_tend1 :
      Tendsto (fun t ↦ nt t / Real.exp (-gaussianConstant - B * Real.sqrt Real.pi * t))
        atTop (𝓝 1) := by
    have hexp1 :
        Tendsto
          (fun t ↦ Real.exp (Real.log (nt t) - (-gaussianConstant - B * Real.sqrt Real.pi * t)))
          atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog_tend0
    refine hexp1.congr fun t ↦ ?_
    have hnt_pos : 0 < nt t := by
      dsimp only [nt]
      rw [coarseningRate_def]
      exact TauCeti.Real.erfc_pos _
    rw [Real.exp_sub, Real.exp_log hnt_pos]
  exact Asymptotics.isEquivalent_of_tendsto_one hdiv_tend1

end Papers.arxiv_1207_1057

end

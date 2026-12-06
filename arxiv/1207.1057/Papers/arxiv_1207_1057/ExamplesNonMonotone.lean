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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_1207_1057.ExamplesBasic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Coarsening Rates: Non-Monotone Exponential and Power-Law Mixture Distributions

This module formalizes the non-monotone initial distance distributions from Sections 4(d) and 4(e)
of Georgy Kitavtsev, *Coarsening rates for the dynamics of slipping droplets* (`arXiv:1207.1057`),
under standard Lean axioms.

## Main declarations

- `nonMonotoneExpDensity`, `nonMonotoneExpSurvival`, `integral_Ioi_nonMonotoneExpDensity`,
  `survivalFraction_nonMonotoneExpDensity`, `isLocalMax_nonMonotoneExpDensity_three`,
  `nonMonotoneExpConst`, `integrableOn_nonMonotoneExpEntropy`,
  `coarseningTimeCRL_nonMonotoneExpSurvival_eq`, `tendsto_coarseningTimeCRL_nonMonotoneExp_sub`,
  `isLittleO_coarseningTimeCRL_nonMonotoneExp`, `isEquivalent_coarseningRate_nonMonotoneExp`:
  non-monotone exponential distribution `(1 - x)^2 \exp(-x)`, local maximum at `x = 3`, exact
  coarsening law decomposition, linear-order `3 d / B + o(d)` growth, and repaired exponential
  coarsening rate `\exp((C_d - 7) / 3) \exp(-B t / 3)`.
- `nonMonotoneMixtureDensity`, `nonMonotoneMixtureSurvival`,
  `integral_Ioi_nonMonotoneMixtureDensity`, `survivalFraction_nonMonotoneMixtureDensity`,
  `exists_localMax_nonMonotoneMixtureDensity`, `isEquivalent_nonMonotoneMixtureSurvival_atTop`:
  normalized non-monotone exponential-power-law mixture distribution for `\alpha > 0`, interior
  local maximum on `(2, 3)`, and tail asymptotic `(1 + \alpha)^{-1} (1 + d)^{-\alpha}`.
- `isEquivalent_coarseningTimeCRL_nonMonotoneMixture_lt_one`,
  `isEquivalent_coarseningRate_nonMonotoneMixture_lt_one`: algebraic coarsening time and algebraic
  coarsening rate for `0 < \alpha < 1`.
- `nonMonotoneMixtureMean`, `nonMonotoneMixtureEntropy`,
  `integral_Ioi_nonMonotoneMixtureSurvival`, `integrableOn_nonMonotoneMixtureEntropy`,
  `tendsto_coarseningTimeCRL_nonMonotoneMixture_gt_one`,
  `isEquivalent_coarseningTimeCRL_nonMonotoneMixture_gt_one`,
  `isEquivalent_coarseningRate_nonMonotoneMixture_gt_one`: finite survival mean `M`, entropy
  integral `E`, logarithmic growth of `T(d)`, and repaired exponential coarsening rate
  `\exp(E / M) \exp(-B t / M)` for `1 < \alpha`.

## Source correspondence

- Section 4(d), eq. (4.8): `nonMonotoneExpDensity`, `nonMonotoneExpSurvival`,
  `coarseningTimeCRL_nonMonotoneExpSurvival_eq`, `isLittleO_coarseningTimeCRL_nonMonotoneExp`,
  `isEquivalent_coarseningRate_nonMonotoneExp`.
- Section 4(e), eq. (4.9)–(4.10) and unnumbered $I^*$ display: `nonMonotoneMixtureDensity`,
  `nonMonotoneMixtureSurvival`, `exists_localMax_nonMonotoneMixtureDensity`,
  `isEquivalent_nonMonotoneMixtureSurvival_atTop`,
  `isEquivalent_coarseningTimeCRL_nonMonotoneMixture_lt_one`,
  `isEquivalent_coarseningRate_nonMonotoneMixture_lt_one`,
  `isEquivalent_coarseningTimeCRL_nonMonotoneMixture_gt_one`,
  `isEquivalent_coarseningRate_nonMonotoneMixture_gt_one`.

## Formalization Notes

- In Section 4(d), combining `T(d) = 3d / B + o(d)` with `n(d) = (1 + d^2) \exp(-d)` led the
  source to write `n(t) \sim (1 + 9t^2 / B^2) \exp(-Bt)` as `t \to \infty`. Retaining the
  `-3 \ln(1 + d^2)` and constant `C_d - 7` terms in `B T(d) = -3 \ln n(d) + C_d - 7 + o(1)`
  gives the repaired asymptotic `n(t) \sim \exp((C_d - 7)/3) \exp(-Bt / 3)`.
- In Section 4(e) for `\alpha > 1`, the source writes that "the coarsening law
  `T(d) \sim \ln(d)` is the same as for the power-law distribution up to constant terms" and
  states that for `\alpha \ge 1` `n(d)` satisfies `n(t) \sim C \exp(-Bt / (\dots))` as in
  eq. (4.1) and Figure 6, respectively (referring to `n(d)` matching the tail-matched power-law
  `A = (1 + \alpha)^{-1/\alpha}` up to a constant factor in `\alpha`). While `T(d)` does scale
  proportionally to `(\alpha M / B) \ln d` (matching eq. (4.3) up to a multiplicative constant),
  for the mixture survival fraction the full survival mean
  `M = (1 + \alpha)^{-1}((\alpha - 1)^{-1} + 3\alpha)` determines the exponential decay rate
  `B / M`, which differs strictly from the pure power-law rate `B(\alpha - 1)/\alpha` (for any
  `A > 0`, including `A = (1 + \alpha)^{-1/\alpha}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_1207_1057

/-! ## Shared analytic and improper-integral helpers -/

private lemma hasDerivAt_one_sub_sq_exp_neg (x : ℝ) :
    HasDerivAt (fun t ↦ (1 - t) ^ 2 * Real.exp (-t))
      ((1 - x) * (x - 3) * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_pow 2 using 1
    · rfl
    · simp
  convert h1.mul (by simpa using (hasDerivAt_neg x).exp) using 1; ring

private lemma hasDerivAt_neg_one_add_sq_exp_neg (x : ℝ) :
    HasDerivAt (fun t ↦ -(1 + t ^ 2) * Real.exp (-t)) ((1 - x) ^ 2 * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 + t ^ 2)) (-(2 * x)) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2)).fun_neg using 1
    · rfl
    · simp
  convert h1.mul (by simpa using (hasDerivAt_neg x).exp) using 1; ring

private lemma tendsto_one_add_atTop : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
  tendsto_const_nhds.add_atTop tendsto_id

private lemma tendsto_poly_mul_exp_neg_atTop (a b c d : ℝ) :
    Tendsto (fun x : ℝ ↦ (a * x ^ 3 + b * x ^ 2 + c * x + d) * Real.exp (-x)) atTop (𝓝 0) := by
  have hsum := (((tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3)
    (a := a)).add (tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
      (a := b))).add (tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
        (a := c))).add (tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
          (a := d))
  simp only [mul_zero, add_zero] at hsum
  exact hsum.congr fun x ↦ by simp only [pow_zero, pow_one]; ring

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one).congr_fun
    (fun x _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi

private lemma intervalIntegrable_of_continuousOn {f : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hc : ContinuousOn f (Icc 0 d)) : IntervalIntegrable f volume 0 d :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mpr
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private lemma intervalIntegrable_one_add_sq_exp_neg (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x)) volume a b :=
  (by fun_prop : Continuous fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x)).intervalIntegrable a b

private lemma integral_Icc_one_add_sq_exp_neg (d : ℝ) :
    ∫ x in (0 : ℝ)..d, (1 + x ^ 2) * Real.exp (-x) =
      3 - (d ^ 2 + 2 * d + 3) * Real.exp (-d) := by
  let F : ℝ → ℝ := fun t ↦ -(t ^ 2 + 2 * t + 3) * Real.exp (-t)
  have hF : ∀ x, HasDerivAt F ((1 + x ^ 2) * Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * t + 3)) (-(2 * x + 2)) x := by
      convert ((((hasDerivAt_id x).fun_pow 2).fun_add
        ((hasDerivAt_id x).const_mul 2)).add_const 3).fun_neg using 1
      · rfl
      · simp
    convert h1.mul (by simpa using (hasDerivAt_neg x).exp) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    (intervalIntegrable_one_add_sq_exp_neg 0 d)]
  dsimp only [F]; norm_num; ring

private lemma integral_Icc_mul_one_add_sq_exp_neg (d : ℝ) :
    ∫ x in (0 : ℝ)..d, x * (1 + x ^ 2) * Real.exp (-x) =
      7 - (d ^ 3 + 3 * d ^ 2 + 7 * d + 7) * Real.exp (-d) := by
  let F : ℝ → ℝ := fun t ↦ -(t ^ 3 + 3 * t ^ 2 + 7 * t + 7) * Real.exp (-t)
  have hF : ∀ x, HasDerivAt F (x * (1 + x ^ 2) * Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 3 + 3 * t ^ 2 + 7 * t + 7))
        (-(3 * x ^ 2 + 6 * x + 7)) x := by
      convert (((((hasDerivAt_id x).fun_pow 3).fun_add
        (((hasDerivAt_id x).fun_pow 2).const_mul 3)).fun_add
          ((hasDerivAt_id x).const_mul 7)).add_const 7).fun_neg using 1
      · rfl
      · simp; ring
    convert h1.mul (by simpa using (hasDerivAt_neg x).exp) using 1; ring
  have hci : IntervalIntegrable (fun x ↦ x * (1 + x ^ 2) * Real.exp (-x)) volume 0 d :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * (1 + x ^ 2) * Real.exp (-x)).intervalIntegrable 0 d
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) hci]
  dsimp only [F]; norm_num; ring

private lemma integrableOn_one_add_sq_exp_neg :
    IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x)) (Ioi 0) :=
  ((integrableOn_pow_mul_exp_neg 0).add (integrableOn_pow_mul_exp_neg 2)).congr_fun
    (fun x _ ↦ by simp only [Pi.add_apply, pow_zero, one_mul]; ring) measurableSet_Ioi

private lemma integral_Ioi_one_add_sq_exp_neg :
    ∫ x in Ioi (0 : ℝ), (1 + x ^ 2) * Real.exp (-x) = 3 := by
  have htend := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_one_add_sq_exp_neg tendsto_id
  have hp : Tendsto (fun d : ℝ ↦ (d ^ 2 + 2 * d + 3) * Real.exp (-d)) atTop (𝓝 0) :=
    (tendsto_poly_mul_exp_neg_atTop 0 1 2 3).congr fun x ↦ by ring
  exact tendsto_nhds_unique (htend.congr fun d ↦ integral_Icc_one_add_sq_exp_neg d)
    (by simpa using tendsto_const_nhds.sub hp)

private lemma continuousOn_one_add_rpow {p a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p) (Icc a b) :=
  (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn.rpow_const fun x (hx : x ∈ Icc a b) ↦
    Or.inl (by linarith [hx.1])

private lemma hasDerivAt_one_add_rpow_div {p : ℝ} (hp : p ≠ -1) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (p + 1) / (p + 1)) ((1 + x) ^ p) x := by
  have hp1 : p + 1 ≠ 0 := fun h ↦ hp (by linarith)
  convert (((hasDerivAt_id x).const_add 1).rpow_const (p := p + 1)
    (Or.inl (by dsimp; linarith))).div_const (p + 1) using 1
  · rfl
  · dsimp; rw [show p + 1 - 1 = p by ring, one_mul, mul_div_cancel_left₀ _ hp1]

private lemma tendsto_one_add_rpow_div_zero {p : ℝ} (hp : p < -1) :
    Tendsto (fun x : ℝ ↦ (1 + x) ^ (p + 1) / (p + 1)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ (1 + x) ^ (p + 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -(p + 1))).comp tendsto_one_add_atTop).congr
      fun x ↦ by simp only [Function.comp_def, neg_neg]
  simpa using hpow.div_const (p + 1)

private lemma integrableOn_Ioi_one_add_rpow {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ p) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun x (hx : 0 ≤ x) ↦ hasDerivAt_one_add_rpow_div (by linarith) hx)
    (fun x (hx : 0 < x) ↦ Real.rpow_nonneg (by linarith) p) (tendsto_one_add_rpow_div_zero hp)

private lemma integral_Ioi_one_add_rpow {p : ℝ} (hp : p < -1) :
    ∫ x in Ioi (0 : ℝ), (1 + x) ^ p = -(1 / (p + 1)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x (hx : 0 ≤ x) ↦ hasDerivAt_one_add_rpow_div (by linarith) hx)
    (fun x (hx : 0 < x) ↦ Real.rpow_nonneg (by linarith) p)
    (tendsto_one_add_rpow_div_zero hp), add_zero, Real.one_rpow, zero_sub, one_div]

private lemma integral_Icc_one_add_rpow {p d : ℝ} (hp : p ≠ -1) (hd : 0 ≤ d) :
    ∫ x in (0 : ℝ)..d, (1 + x) ^ p = ((1 + d) ^ (p + 1) - 1) / (p + 1) := by
  have hci :=
    intervalIntegrable_of_continuousOn hd (continuousOn_one_add_rpow (p := p) (b := d) le_rfl)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd
    ((continuousOn_one_add_rpow le_rfl).div_const (p + 1))
    (fun x hx ↦ hasDerivAt_one_add_rpow_div hp hx.1.le) hci, add_zero, Real.one_rpow]; ring

private lemma isEquivalent_one_add_rpow_atTop (p : ℝ) :
    (fun d : ℝ ↦ (1 + d) ^ p) ~[atTop] fun d : ℝ ↦ d ^ p := by
  have hbase : Tendsto (fun d : ℝ ↦ 1 + d⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hpow : Tendsto (fun d : ℝ ↦ (1 + d⁻¹) ^ p) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hbase
  refine Asymptotics.isEquivalent_of_tendsto_one
    (hpow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun d (hd : 0 < d) ↦ ?_))
  have h1d : (1 + d) / d = 1 + d⁻¹ := by field_simp [hd.ne']; ring
  change (1 + d⁻¹) ^ p = (1 + d) ^ p / d ^ p; rw [← h1d, Real.div_rpow (by linarith) hd.le]

private lemma tendsto_log_one_add_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun d : ℝ ↦ Real.log (1 + d) / d ^ r) atTop (𝓝 0) := by
  have hl1 : Tendsto (fun d : ℝ ↦ Real.log (1 + d) / (1 + d) ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_one_add_atTop
  have hl2 : Tendsto (fun d : ℝ ↦ (1 + d) ^ r / d ^ r) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ (Real.rpow_pos_of_pos hd r).ne')).mp
      (isEquivalent_one_add_rpow_atTop r)
  have hmul := hl1.mul hl2; rw [zero_mul] at hmul
  refine hmul.congr' ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ ?_)
  dsimp only [Function.comp_def, Pi.div_apply]
  rw [div_mul_div_cancel₀ (Real.rpow_pos_of_pos (by linarith) r).ne']

/-! ## Section 4(d): Non-monotone exponential distribution -/

/-- Non-monotone exponential probability density `(1 - x)^2 \exp(-x)` supported on `[0, ∞)`. -/
def nonMonotoneExpDensity (x : ℝ) : ℝ :=
  if 0 ≤ x then (1 - x) ^ 2 * Real.exp (-x) else 0

theorem nonMonotoneExpDensity_def (x : ℝ) :
    nonMonotoneExpDensity x = if 0 ≤ x then (1 - x) ^ 2 * Real.exp (-x) else 0 := rfl

/-- Survival fraction `n(x)` associated with `nonMonotoneExpDensity`. -/
def nonMonotoneExpSurvival (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else (1 + x ^ 2) * Real.exp (-x)

theorem nonMonotoneExpSurvival_def (x : ℝ) :
    nonMonotoneExpSurvival x = if x ≤ 0 then 1 else (1 + x ^ 2) * Real.exp (-x) := rfl

/-- For `0 ≤ x`, `nonMonotoneExpSurvival x = (1 + x ^ 2) * Real.exp (-x)`. -/
theorem nonMonotoneExpSurvival_eq {x : ℝ} (hx : 0 ≤ x) :
    nonMonotoneExpSurvival x = (1 + x ^ 2) * Real.exp (-x) := by
  rw [nonMonotoneExpSurvival_def]; split_ifs with h
  · rw [le_antisymm h hx]; norm_num
  · rfl

/-- Positivity of `nonMonotoneExpSurvival x` for all `x`. -/
theorem nonMonotoneExpSurvival_pos (x : ℝ) : 0 < nonMonotoneExpSurvival x := by
  rw [nonMonotoneExpSurvival_def]; split_ifs
  · exact zero_lt_one
  · exact mul_pos (by positivity) (Real.exp_pos _)

/-- Continuity of `nonMonotoneExpSurvival` on `ℝ`. -/
theorem nonMonotoneExpSurvival_continuous : Continuous nonMonotoneExpSurvival := by
  refine continuousOn_univ.mp ?_
  have hcov : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total x 0
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact continuousOn_const.congr fun x (hx : x ≤ 0) ↦ by
      rw [nonMonotoneExpSurvival_def, ite_eq_left hx]
  · exact (by fun_prop : Continuous fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x)).continuousOn.congr
      fun x hx ↦ nonMonotoneExpSurvival_eq hx

/-- Total probability integral of `nonMonotoneExpDensity` over `(0, ∞)` equals `1`. -/
theorem integral_Ioi_nonMonotoneExpDensity :
    ∫ x in Ioi (0 : ℝ), nonMonotoneExpDensity x = 1 := by
  have hcongr : ∫ x in Ioi (0 : ℝ), nonMonotoneExpDensity x =
      ∫ x in Ioi (0 : ℝ), (1 - x) ^ 2 * Real.exp (-x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [nonMonotoneExpDensity_def, ite_eq_left hx.le]
  have htend : Tendsto (fun x : ℝ ↦ -(1 + x ^ 2) * Real.exp (-x)) atTop (𝓝 0) :=
    (tendsto_poly_mul_exp_neg_atTop 0 (-1) 0 (-1)).congr fun x ↦ by ring
  rw [hcongr, integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_one_add_sq_exp_neg x)
    (fun x _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) htend]; norm_num

/-- Exact relation `survivalFraction nonMonotoneExpDensity d = nonMonotoneExpSurvival d` for
`d ≥ 0`. -/
theorem survivalFraction_nonMonotoneExpDensity :
    ∀ d ≥ 0, survivalFraction nonMonotoneExpDensity d = nonMonotoneExpSurvival d := by
  intro d hd; rw [survivalFraction_def]
  have hcongr : ∫ x in (0 : ℝ)..d, nonMonotoneExpDensity x =
      ∫ x in (0 : ℝ)..d, (1 - x) ^ 2 * Real.exp (-x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hd] at hx; rw [nonMonotoneExpDensity_def, ite_eq_left hx.1]
  have hci : IntervalIntegrable (fun x ↦ (1 - x) ^ 2 * Real.exp (-x)) volume 0 d :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 2 * Real.exp (-x)).intervalIntegrable 0 d
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_neg_one_add_sq_exp_neg x) hci, nonMonotoneExpSurvival_eq hd]
  norm_num; ring

/-- Strict antitone monotonicity of `nonMonotoneExpSurvival` on `[0, ∞)`. -/
theorem nonMonotoneExpSurvival_strictAntiOn : StrictAntiOn nonMonotoneExpSurvival (Ici 0) := by
  intro x hx y hy hxy
  have hci : IntervalIntegrable (fun t ↦ (1 - t) ^ 2 * Real.exp (-t)) volume x y :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 2 * Real.exp (-x)).intervalIntegrable x y
  have hdiff : nonMonotoneExpSurvival x - nonMonotoneExpSurvival y =
      ∫ t in x..y, (1 - t) ^ 2 * Real.exp (-t) := by
    rw [nonMonotoneExpSurvival_eq hx, nonMonotoneExpSurvival_eq hy,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_neg_one_add_sq_exp_neg t) hci]; ring
  have hpos : 0 < ∫ t in x..y, (1 - t) ^ 2 * Real.exp (-t) := by
    refine intervalIntegral.integral_pos hxy
      (by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 2 * Real.exp (-x)).continuousOn
      (fun t _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    by_cases hm : (x + y) / 2 = 1
    · exact ⟨x, ⟨le_rfl, hxy.le⟩, mul_pos (sq_pos_of_ne_zero (by linarith)) (Real.exp_pos _)⟩
    · exact ⟨(x + y) / 2, ⟨by linarith, by linarith⟩,
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hm))) (Real.exp_pos _)⟩
  linarith

/-- Decay `nonMonotoneExpSurvival x → 0` as `x → +∞`. -/
theorem tendsto_nonMonotoneExpSurvival_atTop : Tendsto nonMonotoneExpSurvival atTop (𝓝 0) :=
  ((tendsto_poly_mul_exp_neg_atTop 0 1 0 1).congr fun x ↦ by ring).congr'
    ((eventually_ge_atTop 0).mono fun x hx ↦ (nonMonotoneExpSurvival_eq hx).symm)

/-- The non-monotone exponential density `nonMonotoneExpDensity` attains a local maximum at
`x = 3`. -/
theorem isLocalMax_nonMonotoneExpDensity_three : IsLocalMax nonMonotoneExpDensity 3 := by
  rw [IsLocalMax, IsMaxFilter]
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)] with x hx
  rw [nonMonotoneExpDensity_def, ite_eq_left (by linarith [hx.1]),
    nonMonotoneExpDensity_def, ite_eq_left (by norm_num)]
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 * Real.exp (-t)
  have hci : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ (1 - t) * (t - 3) * Real.exp (-t)) volume a b := fun a b ↦
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * (t - 3) * Real.exp (-t)).intervalIntegrable a b
  rcases le_or_gt x 3 with hx3 | hx3
  · have hdiff : g 3 - g x = ∫ t in x..3, (1 - t) * (t - 3) * Real.exp (-t) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_one_sub_sq_exp_neg t) (hci x 3)).symm
    have hnn : 0 ≤ ∫ t in x..3, (1 - t) * (t - 3) * Real.exp (-t) :=
      intervalIntegral.integral_nonneg hx3 fun t ht ↦
        mul_nonneg (by nlinarith [hx.1, ht.1, ht.2]) (Real.exp_pos _).le
    change g x ≤ g 3; linarith
  · have hdiff : g 3 - g x = ∫ t in (3 : ℝ)..x, -((1 - t) * (t - 3) * Real.exp (-t)) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_one_sub_sq_exp_neg t) (hci 3 x)]; ring
    have hnn : 0 ≤ ∫ t in (3 : ℝ)..x, -((1 - t) * (t - 3) * Real.exp (-t)) :=
      intervalIntegral.integral_nonneg hx3.le fun t ht ↦ by
        have hle : 0 ≤ -((1 - t) * (t - 3)) * Real.exp (-t) :=
          mul_nonneg (by nlinarith [ht.1]) (Real.exp_pos _).le
        linarith
    change g x ≤ g 3; linarith

/-- Positive entropy-like constant `C_d` in the asymptotic coarsening law for the non-monotone
exponential distribution. -/
def nonMonotoneExpConst : ℝ :=
  ∫ x in Ioi (0 : ℝ), (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2)

theorem nonMonotoneExpConst_def :
    nonMonotoneExpConst =
      ∫ x in Ioi (0 : ℝ), (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2) := rfl

/-- Integrability of `(1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2)` on `(0, ∞)`. -/
theorem integrableOn_nonMonotoneExpEntropy :
    IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2)) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (x ^ 2 + x ^ 4) * Real.exp (-x)) (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg 2).add (integrableOn_pow_mul_exp_neg 4)).congr_fun
      (fun x _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2))
      (Ioi 0) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x)).continuousOn.mul
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn.log
        fun x _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)).ne')
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  have hpos : 0 < 1 + x ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)
  have hlog_le : Real.log (1 + x ^ 2) ≤ x ^ 2 := by linarith [Real.log_le_sub_one_of_pos hpos]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hpos.le (Real.exp_pos _).le)
    (Real.log_nonneg (by linarith [sq_nonneg x])))]
  calc
    (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2)
      ≤ (1 + x ^ 2) * Real.exp (-x) * x ^ 2 := by gcongr
    _ = (x ^ 2 + x ^ 4) * Real.exp (-x) := by ring

/-- Exact identity for `B * coarseningTimeCRL B nonMonotoneExpSurvival d` on `d ≥ 0`. -/
theorem coarseningTimeCRL_nonMonotoneExpSurvival_eq {B d : ℝ} (hB : B ≠ 0) (hd : 0 ≤ d) :
    B * coarseningTimeCRL B nonMonotoneExpSurvival d =
      (∫ x in (0 : ℝ)..d, (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2)) -
        (∫ x in (0 : ℝ)..d, x * (1 + x ^ 2) * Real.exp (-x)) -
        (Real.log (1 + d ^ 2) - d) * (∫ x in (0 : ℝ)..d, (1 + x ^ 2) * Real.exp (-x)) := by
  rw [coarseningTimeCRL_def, ← mul_assoc, mul_one_div_cancel hB, one_mul]
  have h1 : IntervalIntegrable
      (fun x ↦ (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2)) volume 0 d :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-x)).mul
      (Continuous.log (by fun_prop) fun x ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)).ne')).intervalIntegrable 0 d
  have h2 : IntervalIntegrable (fun x ↦ x * (1 + x ^ 2) * Real.exp (-x)) volume 0 d :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * (1 + x ^ 2) * Real.exp (-x)).intervalIntegrable 0 d
  have h3 := (intervalIntegrable_one_add_sq_exp_neg 0 d).const_mul (Real.log (1 + d ^ 2) - d)
  have hcongr : ∫ x in (0 : ℝ)..d,
      nonMonotoneExpSurvival x * Real.log (nonMonotoneExpSurvival x / nonMonotoneExpSurvival d) =
      ∫ x in (0 : ℝ)..d,
        ((1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2) - x * (1 + x ^ 2) * Real.exp (-x) -
          (Real.log (1 + d ^ 2) - d) * ((1 + x ^ 2) * Real.exp (-x))) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hd] at hx
    have hxp : 0 < 1 + x ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)
    have hdp : 0 < 1 + d ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg d)
    rw [nonMonotoneExpSurvival_eq hx.1, nonMonotoneExpSurvival_eq hd,
      Real.log_div (mul_pos hxp (Real.exp_pos _)).ne' (mul_pos hdp (Real.exp_pos _)).ne',
      Real.log_mul hxp.ne' (Real.exp_pos _).ne', Real.log_mul hdp.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]; ring
  rw [hcongr, intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul]

/-- Exact remainder convergence `B * T(d) + 3 * log(n(d)) - (C_d - 7) → 0` as `d → +∞` for the
non-monotone exponential distribution. -/
theorem tendsto_coarseningTimeCRL_nonMonotoneExp_sub {B : ℝ} (hB : B ≠ 0) :
    Tendsto
      (fun d ↦ B * coarseningTimeCRL B nonMonotoneExpSurvival d +
        3 * Real.log (nonMonotoneExpSurvival d) - (nonMonotoneExpConst - 7))
      atTop (𝓝 0) := by
  have hI1 : Tendsto (fun d : ℝ ↦ (∫ x in (0 : ℝ)..d,
      (1 + x ^ 2) * Real.exp (-x) * Real.log (1 + x ^ 2)) - nonMonotoneExpConst) atTop (𝓝 0) := by
    simpa [Function.comp_def, nonMonotoneExpConst_def] using
      (intervalIntegral_tendsto_integral_Ioi 0
        integrableOn_nonMonotoneExpEntropy tendsto_id).sub_const nonMonotoneExpConst
  have hI2 : Tendsto (fun d : ℝ ↦ (d ^ 3 + 3 * d ^ 2 + 7 * d + 7) * Real.exp (-d)) atTop (𝓝 0) :=
    (tendsto_poly_mul_exp_neg_atTop 1 3 7 7).congr fun x ↦ by ring
  have hI3 : Tendsto
      (fun d : ℝ ↦ (Real.log (1 + d ^ 2) - d) * ((d ^ 2 + 2 * d + 3) * Real.exp (-d)))
      atTop (𝓝 0) := by
    have hs := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).add
      (tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3) (a := (3 : ℝ)))).add
      (tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
        (a := (5 : ℝ)))).add
      (tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) (a := (3 : ℝ)))
    simp only [mul_zero, add_zero] at hs
    have hbound : Tendsto
        (fun d : ℝ ↦ (d ^ 2 + d) * (d ^ 2 + 2 * d + 3) * Real.exp (-d)) atTop (𝓝 0) :=
      hs.congr fun d ↦ by simp only [pow_one]; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbound (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun d (hd : 0 ≤ d) ↦ ?_))
    have hdp : 0 < 1 + d ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg d)
    have hlog_nn : 0 ≤ Real.log (1 + d ^ 2) := Real.log_nonneg (by linarith [sq_nonneg d])
    have hlog_le : Real.log (1 + d ^ 2) ≤ d ^ 2 := by linarith [Real.log_le_sub_one_of_pos hdp]
    have habs : |Real.log (1 + d ^ 2) - d| ≤ d ^ 2 + d := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : 0 ≤ d ^ 2 + 2 * d + 3)]
    calc |Real.log (1 + d ^ 2) - d| * ((d ^ 2 + 2 * d + 3) * Real.exp (-d))
        ≤ (d ^ 2 + d) * ((d ^ 2 + 2 * d + 3) * Real.exp (-d)) := by gcongr
      _ = (d ^ 2 + d) * (d ^ 2 + 2 * d + 3) * Real.exp (-d) := by ring
  have hsum := (hI1.add hI2).add hI3; rw [add_zero, add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 0).mono fun d (hd : 0 ≤ d) ↦ ?_)
  have hdp : 0 < 1 + d ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg d); dsimp only
  rw [coarseningTimeCRL_nonMonotoneExpSurvival_eq hB hd, integral_Icc_mul_one_add_sq_exp_neg d,
    integral_Icc_one_add_sq_exp_neg d, nonMonotoneExpSurvival_eq hd,
    Real.log_mul hdp.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Linear-order asymptotic `T(d) = 3 * d / B + o(d)` for the non-monotone exponential
distribution. -/
theorem isLittleO_coarseningTimeCRL_nonMonotoneExp {B : ℝ} (hB : B ≠ 0) :
    (fun d ↦ coarseningTimeCRL B nonMonotoneExpSurvival d - 3 * d / B) =o[atTop] id := by
  refine Asymptotics.isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun d hd hid ↦
    False.elim (hd.ne' hid)) ?_
  have hrem := (tendsto_coarseningTimeCRL_nonMonotoneExp_sub hB).add_const (nonMonotoneExpConst - 7)
  rw [zero_add] at hrem
  have hnorm_top : Tendsto (fun d : ℝ ↦ ‖B * d‖) atTop atTop := by
    simpa [Real.norm_eq_abs, abs_mul] using
      (tendsto_const_nhds.pos_mul_atTop (abs_pos.mpr hB) tendsto_norm_atTop_atTop)
  have hrem_div : Tendsto (fun d ↦ (B * coarseningTimeCRL B nonMonotoneExpSurvival d +
        3 * Real.log (nonMonotoneExpSurvival d) - (nonMonotoneExpConst - 7) +
        (nonMonotoneExpConst - 7)) / (B * d)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [norm_div] using hrem.norm.div_atTop hnorm_top)
  have hlog_div : Tendsto (fun d : ℝ ↦ Real.log (1 + d ^ 2) / d) atTop (𝓝 0) := by
    have hlogd : Tendsto (fun d : ℝ ↦ 2 * (Real.log d / d)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hbound := (tendsto_const_nhds.div_atTop tendsto_id (a := Real.log 2)).add hlogd
    rw [add_zero] at hbound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      ((eventually_ge_atTop 1).mono fun d (hd : 1 ≤ d) ↦
        div_nonneg (Real.log_nonneg (by linarith [sq_nonneg d])) (by linarith))
      ((eventually_ge_atTop 1).mono fun d (hd : 1 ≤ d) ↦ ?_)
    have hdpos : 0 < d := by linarith
    have hle : Real.log (1 + d ^ 2) ≤ Real.log 2 + 2 * Real.log d := by
      calc Real.log (1 + d ^ 2) ≤ Real.log (2 * d ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith)
        _ = Real.log 2 + Real.log (d ^ 2) := Real.log_mul two_ne_zero (sq_pos_of_pos hdpos).ne'
        _ = Real.log 2 + 2 * Real.log d := by rw [Real.log_pow]; ring
    calc Real.log (1 + d ^ 2) / d ≤ (Real.log 2 + 2 * Real.log d) / d :=
          div_le_div_of_nonneg_right hle hdpos.le
      _ = Real.log 2 / d + 2 * (Real.log d / d) := by ring
  have hcomb := hrem_div.sub (tendsto_const_nhds.mul hlog_div (a := 3 / B))
  rw [mul_zero, sub_zero] at hcomb
  refine hcomb.congr' ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ ?_)
  dsimp only [id]; have hdp : 0 < 1 + d ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg d)
  rw [nonMonotoneExpSurvival_eq hd.le, Real.log_mul hdp.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hB, hd.ne']; ring

/-- Repaired large-time exponential coarsening rate for the non-monotone exponential
distribution. -/
theorem isEquivalent_coarseningRate_nonMonotoneExp {B : ℝ} (hB : 0 < B) :
    coarseningRate B nonMonotoneExpSurvival 0 ~[atTop]
      fun t ↦ Real.exp ((nonMonotoneExpConst - 7) / 3) * Real.exp (-B * t / 3) := by
  let n : ℝ → ℝ := nonMonotoneExpSurvival
  let d : ℝ → ℝ := coarseningInverseDist B n 0
  let nt : ℝ → ℝ := coarseningRate B n 0
  have hn_base : ∀ x ∈ Icc (0 : ℝ) 0, n x = 1 := fun x hx ↦ by
    dsimp only [n]; rw [le_antisymm hx.2 hx.1, nonMonotoneExpSurvival_def, ite_eq_left le_rfl]
  have hd_top : Tendsto d atTop atTop :=
    tendsto_coarseningInverseDist_atTop hB le_rfl hn_base (fun x _ ↦ nonMonotoneExpSurvival_pos x)
      nonMonotoneExpSurvival_continuous.continuousOn nonMonotoneExpSurvival_strictAntiOn
      tendsto_nonMonotoneExpSurvival_atTop
  have hdiv3 := ((tendsto_coarseningTimeCRL_nonMonotoneExp_sub hB.ne').comp hd_top).div_const 3
  rw [zero_div] at hdiv3
  have hlog_lim : Tendsto
      (fun t ↦ Real.log (nt t) - ((nonMonotoneExpConst - 7) / 3 - B * t / 3))
      atTop (𝓝 0) :=
    hdiv3.congr' ((eventually_ge_atTop 0).mono fun t (ht : 0 ≤ t) ↦ by
      have hs := coarseningInverseDist_spec hB le_rfl hn_base
        (fun x _ ↦ nonMonotoneExpSurvival_pos x) nonMonotoneExpSurvival_continuous.continuousOn
        nonMonotoneExpSurvival_strictAntiOn tendsto_nonMonotoneExpSurvival_atTop ht
      change (B * coarseningTimeCRL B n (d t) + 3 * Real.log (n (d t)) -
        (nonMonotoneExpConst - 7)) / 3 =
        Real.log (nt t) - ((nonMonotoneExpConst - 7) / 3 - B * t / 3)
      rw [hs.2]; dsimp only [nt]; rw [coarseningRate_def]; ring)
  have hexp_lim : Tendsto
      (fun t ↦ Real.exp (Real.log (nt t) - ((nonMonotoneExpConst - 7) / 3 - B * t / 3)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog_lim
  refine Asymptotics.isEquivalent_of_tendsto_one (hexp_lim.congr fun t ↦ ?_)
  have hnt_pos : 0 < nt t := coarseningRate_pos le_rfl (fun x _ ↦ nonMonotoneExpSurvival_pos x) t
  rw [Real.exp_sub, Real.exp_log hnt_pos, sub_eq_add_neg, Real.exp_add]; congr 1; ring_nf

/-! ## Section 4(e): Non-monotone exponential-power-law mixture distribution -/

/-- Normalized non-monotone exponential-power-law mixture density supported on `[0, ∞)` with
parameter `α > 0`. -/
def nonMonotoneMixtureDensity (α x : ℝ) : ℝ :=
  if 0 ≤ x then (α / (α + 1)) * ((1 - x) ^ 2 * Real.exp (-x) + (1 + x) ^ (-(1 + α))) else 0

theorem nonMonotoneMixtureDensity_def (α x : ℝ) :
    nonMonotoneMixtureDensity α x =
      if 0 ≤ x then (α / (α + 1)) * ((1 - x) ^ 2 * Real.exp (-x) + (1 + x) ^ (-(1 + α)))
      else 0 := rfl

/-- Survival fraction `n(x)` associated with `nonMonotoneMixtureDensity α`. -/
def nonMonotoneMixtureSurvival (α x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else (1 / (1 + α)) * ((1 + x) ^ (-α) + α * (1 + x ^ 2) * Real.exp (-x))

theorem nonMonotoneMixtureSurvival_def (α x : ℝ) :
    nonMonotoneMixtureSurvival α x =
      if x ≤ 0 then 1
      else (1 / (1 + α)) * ((1 + x) ^ (-α) + α * (1 + x ^ 2) * Real.exp (-x)) := rfl

/-- For `0 < α` and `0 ≤ x`, closed-form expression for `nonMonotoneMixtureSurvival α x`. -/
theorem nonMonotoneMixtureSurvival_eq {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    nonMonotoneMixtureSurvival α x =
      (1 / (1 + α)) * ((1 + x) ^ (-α) + α * (1 + x ^ 2) * Real.exp (-x)) := by
  rw [nonMonotoneMixtureSurvival_def]; split_ifs with h
  · rw [le_antisymm h hx]; norm_num; field_simp [(by linarith : 1 + α ≠ 0)]
  · rfl

/-- Positivity of `nonMonotoneMixtureSurvival α x` for all `x` when `0 < α`. -/
theorem nonMonotoneMixtureSurvival_pos {α : ℝ} (hα : 0 < α) (x : ℝ) :
    0 < nonMonotoneMixtureSurvival α x := by
  rw [nonMonotoneMixtureSurvival_def]; split_ifs with hx
  · exact zero_lt_one
  · have h1 : 0 < (1 + x) ^ (-α) := Real.rpow_pos_of_pos (by linarith [lt_of_not_ge hx]) (-α)
    have h2 : 0 ≤ α * (1 + x ^ 2) * Real.exp (-x) := by positivity
    exact mul_pos (one_div_pos.mpr (by linarith)) (by linarith)

/-- Continuity of `nonMonotoneMixtureSurvival α` on `ℝ` when `0 < α`. -/
theorem nonMonotoneMixtureSurvival_continuous {α : ℝ} (hα : 0 < α) :
    Continuous (nonMonotoneMixtureSurvival α) := by
  refine continuousOn_univ.mp ?_
  have hcov : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total x 0
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact continuousOn_const.congr fun x (hx : x ≤ 0) ↦ by
      rw [nonMonotoneMixtureSurvival_def, ite_eq_left hx]
  · have hrpow : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ (-α)) (Ici 0) :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn.rpow_const
        fun x (hx : 0 ≤ x) ↦ Or.inl (by linarith)
    exact (continuousOn_const.mul (hrpow.add
      (by fun_prop : Continuous fun x : ℝ ↦ α * (1 + x ^ 2) * Real.exp (-x)).continuousOn)).congr
      fun x hx ↦ nonMonotoneMixtureSurvival_eq hα hx

/-- Total probability integral of `nonMonotoneMixtureDensity α` over `(0, ∞)` equals `1` for
`0 < α`. -/
theorem integral_Ioi_nonMonotoneMixtureDensity {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioi (0 : ℝ), nonMonotoneMixtureDensity α x = 1 := by
  have htend : Tendsto (fun x : ℝ ↦ -(1 + x ^ 2) * Real.exp (-x)) atTop (𝓝 0) :=
    (tendsto_poly_mul_exp_neg_atTop 0 (-1) 0 (-1)).congr fun x ↦ by ring
  have hint_exp : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ 2 * Real.exp (-x)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_neg_one_add_sq_exp_neg x)
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) htend
  have hcongr : ∫ x in Ioi (0 : ℝ), nonMonotoneMixtureDensity α x =
      (α / (α + 1)) * ∫ x in Ioi (0 : ℝ), ((1 - x) ^ 2 * Real.exp (-x) + (1 + x) ^ (-(1 + α))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [nonMonotoneMixtureDensity_def, ite_eq_left hx.le]
  have hexp_val : ∫ x in Ioi (0 : ℝ), (1 - x) ^ 2 * Real.exp (-x) = 1 := by
    have hcon : ∫ x in Ioi (0 : ℝ), nonMonotoneExpDensity x =
        ∫ x in Ioi (0 : ℝ), (1 - x) ^ 2 * Real.exp (-x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [nonMonotoneExpDensity_def, ite_eq_left hx.le]
    rw [← hcon, integral_Ioi_nonMonotoneExpDensity]
  have hpow_val : ∫ x in Ioi (0 : ℝ), (1 + x) ^ (-(1 + α)) = 1 / α := by
    rw [integral_Ioi_one_add_rpow (by linarith), show -(1 + α) + 1 = -α by ring]
    field_simp [hα.ne']
  rw [hcongr, integral_add hint_exp (integrableOn_Ioi_one_add_rpow (by linarith)),
    hexp_val, hpow_val]
  field_simp [hα.ne', (by linarith : α + 1 ≠ 0)]

/-- Exact relation
`survivalFraction (nonMonotoneMixtureDensity α) d = nonMonotoneMixtureSurvival α d` for `0 < α`
and `d ≥ 0`. -/
theorem survivalFraction_nonMonotoneMixtureDensity {α : ℝ} (hα : 0 < α) :
    ∀ d ≥ 0, survivalFraction (nonMonotoneMixtureDensity α) d =
      nonMonotoneMixtureSurvival α d := by
  intro d hd; rw [survivalFraction_def]
  have h1 : IntervalIntegrable (fun x ↦ (1 - x) ^ 2 * Real.exp (-x)) volume 0 d :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 2 * Real.exp (-x)).intervalIntegrable 0 d
  have h2 := intervalIntegrable_of_continuousOn hd
    (continuousOn_one_add_rpow (p := -(1 + α)) (b := d) le_rfl)
  have hcongr : ∫ x in (0 : ℝ)..d, nonMonotoneMixtureDensity α x =
      (α / (α + 1)) * ∫ x in (0 : ℝ)..d,
        ((1 - x) ^ 2 * Real.exp (-x) + (1 + x) ^ (-(1 + α))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hd] at hx; rw [nonMonotoneMixtureDensity_def, ite_eq_left hx.1]
  have hint1 : ∫ x in (0 : ℝ)..d, (1 - x) ^ 2 * Real.exp (-x) =
      1 - (1 + d ^ 2) * Real.exp (-d) := by
    have hs := survivalFraction_nonMonotoneExpDensity d hd
    rw [survivalFraction_def, nonMonotoneExpSurvival_eq hd] at hs
    have hc : ∫ x in (0 : ℝ)..d, nonMonotoneExpDensity x =
        ∫ x in (0 : ℝ)..d, (1 - x) ^ 2 * Real.exp (-x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hd] at hx; rw [nonMonotoneExpDensity_def, ite_eq_left hx.1]
    linarith
  have hint2 : ∫ x in (0 : ℝ)..d, (1 + x) ^ (-(1 + α)) = (1 - (1 + d) ^ (-α)) / α := by
    rw [integral_Icc_one_add_rpow (by linarith) hd, show -(1 + α) + 1 = -α by ring]
    field_simp [hα.ne']; ring
  rw [hcongr, intervalIntegral.integral_add h1 h2, hint1, hint2,
    nonMonotoneMixtureSurvival_eq hα hd]
  field_simp [hα.ne', (by linarith : 1 + α ≠ 0), (by linarith : α + 1 ≠ 0)]; ring

/-- Strict antitone monotonicity of `nonMonotoneMixtureSurvival α` on `[0, ∞)` when `0 < α`. -/
theorem nonMonotoneMixtureSurvival_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (nonMonotoneMixtureSurvival α) (Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have h1 : (1 + y) ^ (-α) < (1 + x) ^ (-α) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), inv_lt_inv₀
      (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos (by linarith) α)]
    exact Real.rpow_lt_rpow (by linarith) (by linarith) hα
  have h2 : (1 + y ^ 2) * Real.exp (-y) < (1 + x ^ 2) * Real.exp (-x) := by
    simpa only [nonMonotoneExpSurvival_eq hx, nonMonotoneExpSurvival_eq hy] using
      nonMonotoneExpSurvival_strictAntiOn hx hy hxy
  rw [nonMonotoneMixtureSurvival_eq hα hx, nonMonotoneMixtureSurvival_eq hα hy]
  refine mul_lt_mul_of_pos_left (add_lt_add h1 ?_) (one_div_pos.mpr (by linarith))
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left h2 hα

/-- Decay `nonMonotoneMixtureSurvival α x → 0` as `x → +∞` for `0 < α`. -/
theorem tendsto_nonMonotoneMixtureSurvival_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (nonMonotoneMixtureSurvival α) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ (1 + x) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_one_add_atTop
  have hexp : Tendsto (fun x : ℝ ↦ α * ((1 + x ^ 2) * Real.exp (-x))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_poly_mul_exp_neg_atTop 0 1 0 1).congr fun x ↦ by ring) (a := α)
  have hsum := hpow.add hexp; rw [add_zero] at hsum
  have hlim : Tendsto
      (fun x : ℝ ↦ (1 / (1 + α)) * ((1 + x) ^ (-α) + α * (1 + x ^ 2) * Real.exp (-x)))
      atTop (𝓝 0) := by simpa [mul_assoc] using tendsto_const_nhds.mul hsum (a := 1 / (1 + α))
  exact hlim.congr' ((eventually_ge_atTop 0).mono fun x hx ↦
    (nonMonotoneMixtureSurvival_eq hα hx).symm)

/-- For every `α > 0`, `nonMonotoneMixtureDensity α` attains a local maximum in `(2, 3)`. -/
theorem exists_localMax_nonMonotoneMixtureDensity {α : ℝ} (hα : 0 < α) :
    ∃ x ∈ Ioo (2 : ℝ) 3, IsLocalMax (nonMonotoneMixtureDensity α) x := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 * Real.exp (-t) + (1 + t) ^ (-(1 + α))
  let g' : ℝ → ℝ := fun t ↦
    (1 - t) * (t - 3) * Real.exp (-t) - (1 + α) * (1 + t) ^ (-(2 + α))
  have hg_deriv : ∀ x : ℝ, -1 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-(1 + α)))
        (-(1 + α) * (1 + x) ^ (-(2 + α))) x := by
      convert ((hasDerivAt_id x).const_add 1).rpow_const (p := -(1 + α))
        (Or.inl (by dsimp; linarith)) using 1
      · rfl
      · rw [show -(1 + α) - 1 = -(2 + α) by ring, one_mul]; rfl
    convert (hasDerivAt_one_sub_sq_exp_neg x).add hpow using 1; dsimp only [g']; ring
  have hg'2 : 0 < g' 2 := by
    have hexp2 : (1 : ℝ) / 9 < Real.exp (-2) := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      have h9 : Real.exp 2 < 9 := by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
      rw [Real.exp_neg, lt_inv_comm₀ (by positivity) (Real.exp_pos 2)]; linarith
    have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
    have h3pow : 1 + α < (3 : ℝ) ^ α := by
      have h2 := Real.add_one_le_exp (α * Real.log 3)
      rw [← mul_comm (Real.log 3) α, ← Real.rpow_def_of_pos (by norm_num)] at h2; nlinarith
    have hpow_eq : (3 : ℝ) ^ (-(2 + α)) = (1 / 9) * ((3 : ℝ) ^ α)⁻¹ := by
      rw [show -(2 + α) = (-2 : ℝ) + (-α) by ring, Real.rpow_add (by norm_num),
        Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]; norm_num
    have hterm2 : (1 + α) * (3 : ℝ) ^ (-(2 + α)) < 1 / 9 := by
      rw [hpow_eq, show (1 + α) * ((1 / 9) * ((3 : ℝ) ^ α)⁻¹) =
        (1 / 9) * ((1 + α) / (3 : ℝ) ^ α) by ring]
      have hlt : (1 + α) / (3 : ℝ) ^ α < 1 :=
        (div_lt_one (Real.rpow_pos_of_pos (by norm_num) α)).mpr h3pow
      simpa using mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 1 / 9)
    have hval : g' 2 = Real.exp (-2) - (1 + α) * (3 : ℝ) ^ (-(2 + α)) := by
      dsimp only [g']; norm_num
    linarith
  have hg'3 : g' 3 < 0 := by
    dsimp only [g']; norm_num
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hg_cont : ContinuousOn g (Icc 2 3) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2 * Real.exp (-t)).continuousOn.add
      (continuousOn_one_add_rpow (by norm_num))
  obtain ⟨x, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨2, by norm_num⟩ hg_cont
  have hx_gt2 : 2 < x := by
    by_contra! hx2
    have hslope : Tendsto (fun y : ℝ ↦ (y - 2)⁻¹ * (g y - g 2)) (𝓝[>] 2) (𝓝 (g' 2)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hg_deriv 2 (by norm_num))).mono_left
        (nhdsGT_le_nhdsNE 2)).congr fun y ↦ by simp only [slope_def_field, div_eq_inv_mul]
    have hmem : ∀ᶠ y in 𝓝[>] (2 : ℝ), y ∈ Ioo (2 : ℝ) 3 := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨y, hy_mem, hy_pos⟩ := (hmem.and (hslope.eventually (Ioi_mem_nhds hg'2))).exists
    have hmul := mul_pos (sub_pos.mpr hy_mem.1) hy_pos
    rw [mul_inv_cancel_left₀ (sub_pos.mpr hy_mem.1).ne'] at hmul
    have hle := hx_max ⟨hy_mem.1.le, hy_mem.2.le⟩
    change g y ≤ g x at hle; rw [le_antisymm hx2 hx_mem.1] at hle; linarith
  have hx_lt3 : x < 3 := by
    by_contra! hx3
    have hslope : Tendsto (fun y : ℝ ↦ (y - 3)⁻¹ * (g y - g 3)) (𝓝[<] 3) (𝓝 (g' 3)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hg_deriv 3 (by norm_num))).mono_left
        (nhdsLT_le_nhdsNE 3)).congr fun y ↦ by simp only [slope_def_field, div_eq_inv_mul]
    have hmem : ∀ᶠ y in 𝓝[<] (3 : ℝ), y ∈ Ioo (2 : ℝ) 3 := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨y, hy_mem, hy_neg⟩ := (hmem.and (hslope.eventually (Iio_mem_nhds hg'3))).exists
    have hmul := mul_pos_of_neg_of_neg (sub_neg.mpr hy_mem.2) hy_neg
    rw [mul_inv_cancel_left₀ (sub_neg.mpr hy_mem.2).ne] at hmul
    have hle := hx_max ⟨hy_mem.1.le, hy_mem.2.le⟩
    change g y ≤ g x at hle; rw [le_antisymm hx_mem.2 hx3] at hle; linarith
  refine ⟨x, ⟨hx_gt2, hx_lt3⟩, ?_⟩
  rw [IsLocalMax, IsMaxFilter]
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hx_gt2, hx_lt3⟩] with y hy
  rw [nonMonotoneMixtureDensity_def, ite_eq_left (by linarith [hy.1]),
    nonMonotoneMixtureDensity_def, ite_eq_left (by linarith)]
  exact mul_le_mul_of_nonneg_left (hx_max ⟨hy.1.le, hy.2.le⟩) (div_pos hα (by linarith)).le

/-- Power-law tail asymptotic for `nonMonotoneMixtureSurvival α` as `d → +∞`. -/
theorem isEquivalent_nonMonotoneMixtureSurvival_atTop {α : ℝ} (hα : 0 < α) :
    nonMonotoneMixtureSurvival α ~[atTop] fun d ↦ (1 / (1 + α)) * (1 + d) ^ (-α) := by
  obtain ⟨N, hN⟩ := exists_nat_gt α
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 2)).comp tendsto_one_add_atTop
  have hup : Tendsto (fun d : ℝ ↦ (α * Real.exp 1) * ((1 + d) ^ (N + 2) * Real.exp (-(1 + d))))
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hpow (a := α * Real.exp 1)
  have hrem_lim : Tendsto (fun d : ℝ ↦ α * (1 + d ^ 2) * (1 + d) ^ α * Real.exp (-d))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      ((eventually_ge_atTop 1).mono fun d (hd : 1 ≤ d) ↦ by
        have hpos : 0 ≤ (1 + d) ^ α := Real.rpow_nonneg (by linarith) α; positivity)
      ((eventually_ge_atTop 1).mono fun d (hd : 1 ≤ d) ↦ ?_)
    have hpow_le : (1 + d) ^ α ≤ (1 + d) ^ N := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hN.le
    have hsq_le : 1 + d ^ 2 ≤ (1 + d) ^ 2 := by nlinarith
    have hexp_eq : Real.exp 1 * Real.exp (-(1 + d)) = Real.exp (-d) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      α * (1 + d ^ 2) * (1 + d) ^ α * Real.exp (-d)
        ≤ α * (1 + d) ^ 2 * (1 + d) ^ N * Real.exp (-d) := by gcongr
      _ = (α * Real.exp 1) * ((1 + d) ^ (N + 2) * Real.exp (-(1 + d))) := by
          rw [← hexp_eq, pow_add]; ring
  have hlim := tendsto_const_nhds.add hrem_lim (a := (1 : ℝ)); rw [add_zero] at hlim
  refine Asymptotics.isEquivalent_of_tendsto_one
    (hlim.congr' ((eventually_ge_atTop 1).mono fun d (hd : 1 ≤ d) ↦ ?_))
  have h1d_pos : 0 < 1 + d := by linarith
  dsimp only [Pi.div_apply]; rw [nonMonotoneMixtureSurvival_eq hα (by linarith)]
  field_simp [(by linarith : 1 + α ≠ 0), (Real.rpow_pos_of_pos h1d_pos (-α)).ne']
  rw [add_mul, one_mul, mul_assoc _ (Real.exp (-d)), mul_comm (Real.exp (-d)), ← mul_assoc,
    mul_assoc (α * (1 + d ^ 2)), ← Real.rpow_add h1d_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-! ### Shared mixture bounds and `0 < α < 1` helpers -/

private lemma nonMonotoneMixtureSurvival_le_one {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    nonMonotoneMixtureSurvival α x ≤ 1 := by
  rw [show (1 : ℝ) = nonMonotoneMixtureSurvival α 0 from by
    rw [nonMonotoneMixtureSurvival_def, ite_eq_left le_rfl]]
  exact (nonMonotoneMixtureSurvival_strictAntiOn hα).antitoneOn le_rfl hx hx

private lemma neg_log_nonMonotoneMixtureSurvival_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    -Real.log (nonMonotoneMixtureSurvival α x) ≤ Real.log (1 + α) + α * Real.log (1 + x) := by
  have hm_pos : 0 < (1 / (1 + α)) * (1 + x) ^ (-α) :=
    mul_pos (one_div_pos.mpr (by linarith)) (Real.rpow_pos_of_pos (by linarith) (-α))
  have hm_le : (1 / (1 + α)) * (1 + x) ^ (-α) ≤ nonMonotoneMixtureSurvival α x := by
    rw [nonMonotoneMixtureSurvival_eq hα hx, mul_add]
    have hrest : 0 ≤ (1 / (1 + α)) * (α * (1 + x ^ 2) * Real.exp (-x)) := by positivity
    linarith
  have hlog_m : Real.log ((1 / (1 + α)) * (1 + x) ^ (-α)) =
      -Real.log (1 + α) - α * Real.log (1 + x) := by
    rw [Real.log_mul (one_div_pos.mpr (by linarith)).ne'
        (Real.rpow_pos_of_pos (by linarith) (-α)).ne',
      Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub, Real.log_rpow (by linarith)]
    ring
  linarith [Real.log_le_log hm_pos hm_le]

private lemma integral_Icc_mixture_exp_tail_le {α d : ℝ} (hα : 0 < α) (hd : 0 ≤ d) :
    0 ≤ ∫ x in (0 : ℝ)..d, (α / (1 + α)) * (1 + x ^ 2) * Real.exp (-x) ∧
      ∫ x in (0 : ℝ)..d, (α / (1 + α)) * (1 + x ^ 2) * Real.exp (-x) ≤ 3 * α / (1 + α) := by
  refine ⟨intervalIntegral.integral_nonneg hd fun x _ ↦ by positivity, ?_⟩
  have heq : ∫ x in (0 : ℝ)..d, (α / (1 + α)) * (1 + x ^ 2) * Real.exp (-x) =
      (α / (1 + α)) * (3 - (d ^ 2 + 2 * d + 3) * Real.exp (-d)) := by
    rw [← integral_Icc_one_add_sq_exp_neg d, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [heq]; have hrem : 0 ≤ (d ^ 2 + 2 * d + 3) * Real.exp (-d) := by positivity
  calc (α / (1 + α)) * (3 - (d ^ 2 + 2 * d + 3) * Real.exp (-d))
      ≤ (α / (1 + α)) * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 3 * α / (1 + α) := by ring

private lemma tendsto_mixture_survival_div_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun d : ℝ ↦ nonMonotoneMixtureSurvival α d / d ^ (-α)) atTop (𝓝 (1 / (1 + α))) := by
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 0).mono fun x (hx : 0 < x) ↦
      (mul_pos (one_div_pos.mpr (by linarith)) (Real.rpow_pos_of_pos (by linarith) (-α))).ne')).mp
    (isEquivalent_nonMonotoneMixtureSurvival_atTop hα)
  have h2 := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 0).mono fun x (hx : 0 < x) ↦ (Real.rpow_pos_of_pos hx (-α)).ne')).mp
    (isEquivalent_one_add_rpow_atTop (-α))
  have hmul := tendsto_const_nhds.mul (h1.mul h2) (a := 1 / (1 + α)); rw [one_mul, mul_one] at hmul
  refine hmul.congr' ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ ?_)
  have h1d : (1 + d) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) (-α)).ne'
  dsimp only [Pi.mul_apply, Pi.div_apply]; field_simp [h1d, (by linarith : 1 + α ≠ 0)]

private lemma tendsto_coarseningInverseDist_mixture_atTop {α B : ℝ} (hα : 0 < α) (hB : 0 < B) :
    Tendsto (coarseningInverseDist B (nonMonotoneMixtureSurvival α) 0) atTop atTop :=
  tendsto_coarseningInverseDist_atTop hB le_rfl
    (fun x hx ↦ by rw [le_antisymm hx.2 hx.1, nonMonotoneMixtureSurvival_def, ite_eq_left le_rfl])
    (fun x _ ↦ nonMonotoneMixtureSurvival_pos hα x)
    (nonMonotoneMixtureSurvival_continuous hα).continuousOn
    (nonMonotoneMixtureSurvival_strictAntiOn hα) (tendsto_nonMonotoneMixtureSurvival_atTop hα)

private lemma coarseningInverseDist_mixture_spec {α B t : ℝ} (hα : 0 < α) (hB : 0 < B)
    (ht : 0 ≤ t) :
    0 ≤ coarseningInverseDist B (nonMonotoneMixtureSurvival α) 0 t ∧
      coarseningTimeCRL B (nonMonotoneMixtureSurvival α)
        (coarseningInverseDist B (nonMonotoneMixtureSurvival α) 0 t) = t :=
  coarseningInverseDist_spec hB le_rfl
    (fun x hx ↦ by rw [le_antisymm hx.2 hx.1, nonMonotoneMixtureSurvival_def, ite_eq_left le_rfl])
    (fun x _ ↦ nonMonotoneMixtureSurvival_pos hα x)
    (nonMonotoneMixtureSurvival_continuous hα).continuousOn
    (nonMonotoneMixtureSurvival_strictAntiOn hα) (tendsto_nonMonotoneMixtureSurvival_atTop hα) ht

private lemma integral_Icc_nonMonotoneMixtureSurvival {α d : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hd : 0 ≤ d) :
    ∫ x in (0 : ℝ)..d, nonMonotoneMixtureSurvival α x =
      (1 / ((1 + α) * (α - 1))) * (1 - (1 + d) ^ (1 - α)) +
      (α / (1 + α)) * (3 - (d ^ 2 + 2 * d + 3) * Real.exp (-d)) := by
  have h1 :=
    intervalIntegrable_of_continuousOn hd (continuousOn_one_add_rpow (p := -α) (b := d) le_rfl)
  have h2 := (intervalIntegrable_one_add_sq_exp_neg 0 d).const_mul α
  have hc : ∫ x in (0 : ℝ)..d, nonMonotoneMixtureSurvival α x =
      (1 / (1 + α)) * ∫ x in (0 : ℝ)..d,
        ((1 + x) ^ (-α) + α * ((1 + x ^ 2) * Real.exp (-x))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hd] at hx; rw [nonMonotoneMixtureSurvival_eq hα hx.1]; ring
  rw [hc, intervalIntegral.integral_add h1 h2,
    integral_Icc_one_add_rpow (fun h ↦ hα1 (by linarith)) hd,
    intervalIntegral.integral_const_mul, integral_Icc_one_add_sq_exp_neg d,
    show -α + 1 = 1 - α by ring]
  field_simp [(by linarith : 1 + α ≠ 0), sub_ne_zero.mpr hα1]; ring

private lemma mixture_power_part_integral {α d : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 ≤ d) :
    ∫ x in (0 : ℝ)..d, ((1 / (1 + α)) * (1 + x) ^ (-α)) *
        Real.log (((1 / (1 + α)) * (1 + x) ^ (-α)) / ((1 / (1 + α)) * (1 + d) ^ (-α))) =
      (α / ((1 + α) * (1 - α) ^ 2)) * ((1 + d) ^ (1 - α) - 1) -
        (α / ((1 + α) * (1 - α))) * Real.log (1 + d) := by
  have h1d : 0 < 1 + d := by linarith
  let G : ℝ → ℝ := fun x ↦
    (1 + x) ^ (1 - α) / (1 - α) * (Real.log (1 + d) - Real.log (1 + x) + 1 / (1 - α))
  have hG_cont : ContinuousOn G (Icc 0 d) :=
    ((continuousOn_one_add_rpow le_rfl).div_const (1 - α)).mul
      ((continuousOn_const.sub ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn.log
        fun x (hx : x ∈ Icc 0 d) ↦ (by linarith [hx.1] : 1 + x ≠ 0))).add continuousOn_const)
  have hG_deriv : ∀ x ∈ Ioo 0 d,
      HasDerivAt G ((1 + x) ^ (-α) * (Real.log (1 + d) - Real.log (1 + x))) x := fun x hx ↦ by
    have hxpos : 0 < 1 + x := by linarith [hx.1]
    have hr1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (1 - α) / (1 - α)) ((1 + x) ^ (-α)) x := by
      simpa only [show -α + 1 = 1 - α by ring] using
        hasDerivAt_one_add_rpow_div (p := -α) (by linarith) hx.1.le
    have hr2 : HasDerivAt
        (fun t : ℝ ↦ Real.log (1 + d) - Real.log (1 + t) + 1 / (1 - α)) (-(1 + x)⁻¹) x := by
      convert ((hasDerivAt_const x (Real.log (1 + d))).fun_sub
        (((hasDerivAt_id x).const_add 1).log hxpos.ne')).add_const (1 / (1 - α)) using 1
      · rfl
      · simp [zero_sub, one_div]
    have hpow_inv : (1 + x) ^ (1 - α) * (1 + x)⁻¹ = (1 + x) ^ (-α) := by
      rw [← Real.rpow_neg_one (1 + x), ← Real.rpow_add hxpos]; congr 1; ring
    convert hr1.mul hr2 using 1
    calc (1 + x) ^ (-α) * (Real.log (1 + d) - Real.log (1 + x))
        = (1 + x) ^ (-α) * (Real.log (1 + d) - Real.log (1 + x) + 1 / (1 - α)) -
            (1 + x) ^ (-α) / (1 - α) := by ring
      _ = (1 + x) ^ (-α) * (Real.log (1 + d) - Real.log (1 + x) + 1 / (1 - α)) +
            (1 + x) ^ (1 - α) / (1 - α) * -(1 + x)⁻¹ := by rw [← hpow_inv]; ring
  have hci : IntervalIntegrable
      (fun x ↦ (1 + x) ^ (-α) * (Real.log (1 + d) - Real.log (1 + x))) volume 0 d :=
    intervalIntegrable_of_continuousOn hd ((continuousOn_one_add_rpow le_rfl).mul
      (continuousOn_const.sub ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn.log
        fun x (hx : x ∈ Icc 0 d) ↦ (by linarith [hx.1] : 1 + x ≠ 0))))
  have hcongr : ∫ x in (0 : ℝ)..d, ((1 / (1 + α)) * (1 + x) ^ (-α)) *
        Real.log (((1 / (1 + α)) * (1 + x) ^ (-α)) / ((1 / (1 + α)) * (1 + d) ^ (-α))) =
      (α / (1 + α)) * ∫ x in (0 : ℝ)..d,
        (1 + x) ^ (-α) * (Real.log (1 + d) - Real.log (1 + x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hd] at hx; have h1x : 0 < 1 + x := by linarith [hx.1]
    have hrat : ((1 / (1 + α)) * (1 + x) ^ (-α)) / ((1 / (1 + α)) * (1 + d) ^ (-α)) =
        ((1 + d) / (1 + x)) ^ α := by
      rw [mul_div_mul_left _ _ (one_div_pos.mpr (by linarith)).ne', Real.rpow_neg h1x.le,
        Real.rpow_neg h1d.le, inv_div_inv, Real.div_rpow h1d.le h1x.le]
    rw [hrat, Real.log_rpow (div_pos h1d h1x), Real.log_div h1d.ne' h1x.ne']; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd hG_cont hG_deriv hci]
  dsimp only [G]; rw [sub_self, zero_add, add_zero, Real.one_rpow, Real.log_one, sub_zero]
  field_simp [(by linarith : 1 + α ≠ 0), (by linarith : 1 - α ≠ 0)]; ring

private lemma coarseningTimeCRL_nonMonotoneMixture_decomp {α B d : ℝ}
    (hα0 : 0 < α) (hB : B ≠ 0) (hd : 0 ≤ d) :
    let n := nonMonotoneMixtureSurvival α
    let m : ℝ → ℝ := fun x ↦ (1 / (1 + α)) * (1 + x) ^ (-α)
    let r : ℝ → ℝ := fun x ↦ (α / (1 + α)) * (1 + x ^ 2) * Real.exp (-x)
    B * coarseningTimeCRL B n d =
      (∫ x in (0 : ℝ)..d, m x * Real.log (m x / m d)) +
      (∫ x in (0 : ℝ)..d, m x * Real.log (n x / m x)) -
      Real.log (n d / m d) * (∫ x in (0 : ℝ)..d, m x) +
      (∫ x in (0 : ℝ)..d, r x * Real.log (n x / n d)) := by
  intro n m r
  rw [coarseningTimeCRL_def, ← mul_assoc, mul_one_div_cancel hB, one_mul]
  have hm_pos : ∀ x ≥ 0, 0 < m x := fun x hx ↦
    mul_pos (one_div_pos.mpr (by linarith)) (Real.rpow_pos_of_pos (by linarith) (-α))
  have hm_c : ContinuousOn m (Icc 0 d) :=
    continuousOn_const.mul (continuousOn_one_add_rpow (p := -α) (b := d) le_rfl)
  have hr_c : ContinuousOn r (Icc 0 d) := (by fun_prop : Continuous r).continuousOn
  have hn_c : ContinuousOn n (Icc 0 d) := (nonMonotoneMixtureSurvival_continuous hα0).continuousOn
  have i1 : IntervalIntegrable (fun x ↦ m x * Real.log (m x / m d)) volume 0 d :=
    intervalIntegrable_of_continuousOn hd (hm_c.mul ((hm_c.div_const (m d)).log
      fun x hx ↦ (div_pos (hm_pos x hx.1) (hm_pos d hd)).ne'))
  have i2 : IntervalIntegrable (fun x ↦ m x * Real.log (n x / m x)) volume 0 d :=
    intervalIntegrable_of_continuousOn hd (hm_c.mul ((hn_c.div hm_c
      fun x hx ↦ (hm_pos x hx.1).ne').log
      fun x hx ↦ (div_pos (nonMonotoneMixtureSurvival_pos hα0 x) (hm_pos x hx.1)).ne'))
  have i3 : IntervalIntegrable (fun x ↦ Real.log (n d / m d) * m x) volume 0 d :=
    intervalIntegrable_of_continuousOn hd
      ((continuousOn_const (c := Real.log (n d / m d))).mul hm_c)
  have i4 : IntervalIntegrable (fun x ↦ r x * Real.log (n x / n d)) volume 0 d :=
    intervalIntegrable_of_continuousOn hd (hr_c.mul ((hn_c.div_const (n d)).log
      fun x _ ↦ (div_pos (nonMonotoneMixtureSurvival_pos hα0 x)
        (nonMonotoneMixtureSurvival_pos hα0 d)).ne'))
  have hcongr : ∫ x in (0 : ℝ)..d, n x * Real.log (n x / n d) =
      ∫ x in (0 : ℝ)..d, (m x * Real.log (m x / m d) + m x * Real.log (n x / m x) -
        Real.log (n d / m d) * m x + r x * Real.log (n x / n d)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [uIcc_of_le hd] at hx
    have hnm : n x = m x + r x := by
      dsimp only [n, m, r]; rw [nonMonotoneMixtureSurvival_eq hα0 hx.1]; ring
    rw [Real.log_div (nonMonotoneMixtureSurvival_pos hα0 x).ne'
        (nonMonotoneMixtureSurvival_pos hα0 d).ne',
      Real.log_div (hm_pos x hx.1).ne' (hm_pos d hd).ne',
      Real.log_div (nonMonotoneMixtureSurvival_pos hα0 x).ne' (hm_pos x hx.1).ne',
      Real.log_div (nonMonotoneMixtureSurvival_pos hα0 d).ne' (hm_pos d hd).ne']
    nth_rw 1 [hnm]; ring
  rw [hcongr, intervalIntegral.integral_add ((i1.add i2).sub i3) i4,
    intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul]

private lemma tendsto_mixture_tail_remainder_T2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let n := nonMonotoneMixtureSurvival α
    let m : ℝ → ℝ := fun x ↦ (1 / (1 + α)) * (1 + x) ^ (-α)
    Tendsto (fun d : ℝ ↦ (∫ x in (0 : ℝ)..d, m x * Real.log (n x / m x)) / d ^ (1 - α))
      atTop (𝓝 0) := by
  intro n m; let r : ℝ → ℝ := fun x ↦ (α / (1 + α)) * (1 + x ^ 2) * Real.exp (-x)
  have hm_pos : ∀ x ≥ 0, 0 < m x := fun x hx ↦
    mul_pos (one_div_pos.mpr (by linarith)) (Real.rpow_pos_of_pos (by linarith) (-α))
  have htop : Tendsto (fun d : ℝ ↦ (3 * α / (1 + α)) / d ^ (1 - α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hα1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htop (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ ?_))
  have hnn_int : 0 ≤ ∫ x in (0 : ℝ)..d, m x * Real.log (n x / m x) := by
    refine intervalIntegral.integral_nonneg hd.le fun x hx ↦ ?_; have hmx := hm_pos x hx.1
    have hle : 1 ≤ n x / m x := by
      rw [one_le_div hmx]; dsimp only [n, m]; rw [nonMonotoneMixtureSurvival_eq hα0 hx.1]
      have hrest : 0 ≤ (1 / (1 + α)) * (α * (1 + x ^ 2) * Real.exp (-x)) := by positivity
      linarith
    exact mul_nonneg hmx.le (Real.log_nonneg hle)
  have hm_c : ContinuousOn m (Icc 0 d) :=
    continuousOn_const.mul (continuousOn_one_add_rpow (p := -α) (b := d) le_rfl)
  have hci1 := intervalIntegrable_of_continuousOn hd.le (hm_c.mul
    (((nonMonotoneMixtureSurvival_continuous hα0).continuousOn.div hm_c
      fun x hx ↦ (hm_pos x hx.1).ne').log fun x hx ↦
        (div_pos (nonMonotoneMixtureSurvival_pos hα0 x) (hm_pos x hx.1)).ne'))
  have hle_int : ∫ x in (0 : ℝ)..d, m x * Real.log (n x / m x) ≤ ∫ x in (0 : ℝ)..d, r x := by
    refine intervalIntegral.integral_mono_on hd.le hci1
      ((by fun_prop : Continuous r).intervalIntegrable 0 d) fun x hx ↦ ?_
    have hmx := hm_pos x hx.1
    have hlog := Real.log_le_sub_one_of_pos (div_pos (nonMonotoneMixtureSurvival_pos hα0 x) hmx)
    have hnm : n x = m x + r x := by
      dsimp only [n, m, r]; rw [nonMonotoneMixtureSurvival_eq hα0 hx.1]; ring
    calc m x * Real.log (n x / m x) ≤ m x * (n x / m x - 1) := mul_le_mul_of_nonneg_left hlog hmx.le
      _ = r x := by field_simp [hmx.ne']; linarith
  have hpow : 0 < d ^ (1 - α) := Real.rpow_pos_of_pos hd (1 - α)
  rw [Real.norm_of_nonneg (div_nonneg hnn_int hpow.le)]
  exact div_le_div_of_nonneg_right (hle_int.trans (integral_Icc_mixture_exp_tail_le hα0 hd.le).2)
    hpow.le

private lemma tendsto_mixture_tail_remainder_T3 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let n := nonMonotoneMixtureSurvival α
    let m : ℝ → ℝ := fun x ↦ (1 / (1 + α)) * (1 + x) ^ (-α)
    Tendsto (fun d : ℝ ↦ Real.log (n d / m d) * (∫ x in (0 : ℝ)..d, m x) / d ^ (1 - α))
      atTop (𝓝 0) := by
  intro n m; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hm_pos : ∀ x ≥ 0, 0 < m x := fun x hx ↦
    mul_pos (one_div_pos.mpr (by linarith)) (Real.rpow_pos_of_pos (by linarith) (-α))
  have hnum : Tendsto (fun d : ℝ ↦ (1 + d ^ 2) * (1 + d) * Real.exp (-d)) atTop (𝓝 0) :=
    (tendsto_poly_mul_exp_neg_atTop 1 1 1 1).congr fun d ↦ by ring
  have htop : Tendsto (fun d : ℝ ↦ (α / ((1 + α) * (1 - α))) *
      ((1 + d ^ 2) * (1 + d) * Real.exp (-d) / d ^ (1 - α))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hnum.div_atTop (tendsto_rpow_atTop h1α))
      (a := α / ((1 + α) * (1 - α)))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htop (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ ?_))
  have h1d : 0 < 1 + d := by linarith
  have hnd_eq : n d / m d - 1 = α * (1 + d ^ 2) * (1 + d) ^ α * Real.exp (-d) := by
    dsimp only [n, m]; rw [nonMonotoneMixtureSurvival_eq hα0 hd.le]
    field_simp [(by linarith : 1 + α ≠ 0), (Real.rpow_pos_of_pos h1d (-α)).ne']
    rw [sub_eq_iff_eq_add]
    calc (1 + d) ^ (-α) + α * (1 + d ^ 2) * Real.exp (-d)
        = α * (1 + d ^ 2) * Real.exp (-d) * ((1 + d) ^ α * (1 + d) ^ (-α)) +
            (1 + d) ^ (-α) := by
              rw [← Real.rpow_add h1d, add_neg_cancel, Real.rpow_zero, mul_one]; ring
      _ = α * (1 + d) ^ (-α) * (1 + d ^ 2) * Real.exp (-d) * (1 + d) ^ α + (1 + d) ^ (-α) := by ring
  have hlog_nn : 0 ≤ Real.log (n d / m d) :=
    Real.log_nonneg (by rw [← sub_nonneg, hnd_eq]; positivity)
  have hlog_le : Real.log (n d / m d) ≤ α * (1 + d ^ 2) * (1 + d) ^ α * Real.exp (-d) := by
    linarith [Real.log_le_sub_one_of_pos
      (div_pos (nonMonotoneMixtureSurvival_pos hα0 d) (hm_pos d hd.le))]
  have hm_nn : 0 ≤ ∫ x in (0 : ℝ)..d, m x :=
    intervalIntegral.integral_nonneg hd.le fun x hx ↦ (hm_pos x hx.1).le
  have hm_le : ∫ x in (0 : ℝ)..d, m x ≤ (1 + d) ^ (1 - α) / ((1 + α) * (1 - α)) := by
    dsimp only [m]
    rw [intervalIntegral.integral_const_mul, integral_Icc_one_add_rpow (by linarith) hd.le,
      show -α + 1 = 1 - α by ring]
    have hle : ((1 + d) ^ (1 - α) - 1) / (1 - α) ≤ (1 + d) ^ (1 - α) / (1 - α) :=
      div_le_div_of_nonneg_right (by linarith) h1α.le
    calc 1 / (1 + α) * (((1 + d) ^ (1 - α) - 1) / (1 - α))
        ≤ 1 / (1 + α) * ((1 + d) ^ (1 - α) / (1 - α)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 + d) ^ (1 - α) / ((1 + α) * (1 - α)) := by
            field_simp [(by linarith : 1 + α ≠ 0), h1α.ne']
  have hpow_d : 0 < d ^ (1 - α) := Real.rpow_pos_of_pos hd (1 - α)
  have hpow_comb : (1 + d) ^ α * (1 + d) ^ (1 - α) = 1 + d := by rw [← Real.rpow_add h1d]; simp
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hlog_nn hm_nn) hpow_d.le)]
  calc Real.log (n d / m d) * (∫ x in (0 : ℝ)..d, m x) / d ^ (1 - α)
      ≤ (α * (1 + d ^ 2) * (1 + d) ^ α * Real.exp (-d)) *
          ((1 + d) ^ (1 - α) / ((1 + α) * (1 - α))) / d ^ (1 - α) := by gcongr
    _ = (α / ((1 + α) * (1 - α))) *
          ((1 + d ^ 2) * ((1 + d) ^ α * (1 + d) ^ (1 - α)) * Real.exp (-d) / d ^ (1 - α)) := by ring
    _ = (α / ((1 + α) * (1 - α))) * ((1 + d ^ 2) * (1 + d) * Real.exp (-d) / d ^ (1 - α)) := by
          rw [hpow_comb]

private lemma tendsto_mixture_exp_log_remainder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let n := nonMonotoneMixtureSurvival α
    let r : ℝ → ℝ := fun x ↦ (α / (1 + α)) * (1 + x ^ 2) * Real.exp (-x)
    Tendsto (fun d : ℝ ↦ (∫ x in (0 : ℝ)..d, r x * Real.log (n x / n d)) / d ^ (1 - α))
      atTop (𝓝 0) := by
  intro n r; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hs := (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop h1α) (a := Real.log (1 + α))).add
    (tendsto_const_nhds.mul (tendsto_log_one_add_div_rpow h1α) (a := α))
  rw [mul_zero, add_zero] at hs
  have htop : Tendsto (fun d : ℝ ↦ (3 * α / (1 + α)) *
      (Real.log (1 + α) / d ^ (1 - α) + α * (Real.log (1 + d) / d ^ (1 - α)))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hs (a := 3 * α / (1 + α))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htop (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ ?_))
  have hnd_pos := nonMonotoneMixtureSurvival_pos hα0 d
  have hnn_int : 0 ≤ ∫ x in (0 : ℝ)..d, r x * Real.log (n x / n d) :=
    intervalIntegral.integral_nonneg hd.le fun x hx ↦ mul_nonneg (by dsimp only [r]; positivity)
      (Real.log_nonneg ((one_le_div hnd_pos).mpr
        ((nonMonotoneMixtureSurvival_strictAntiOn hα0).antitoneOn hx.1 hd.le hx.2)))
  have hci1 := intervalIntegrable_of_continuousOn hd.le
    ((by fun_prop : Continuous r).continuousOn.mul
      (((nonMonotoneMixtureSurvival_continuous hα0).continuousOn.div_const (n d)).log
        fun x _ ↦ (div_pos (nonMonotoneMixtureSurvival_pos hα0 x) hnd_pos).ne'))
  have hci2 : IntervalIntegrable (fun x ↦ (Real.log (1 + α) + α * Real.log (1 + d)) * r x)
      volume 0 d := ((by fun_prop : Continuous r).intervalIntegrable 0 d).const_mul _
  have hle_int : ∫ x in (0 : ℝ)..d, r x * Real.log (n x / n d) ≤
      (Real.log (1 + α) + α * Real.log (1 + d)) * ∫ x in (0 : ℝ)..d, r x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hd.le hci1 hci2 fun x hx ↦ ?_
    have hnx := nonMonotoneMixtureSurvival_pos hα0 x
    have hlog_np := Real.log_nonpos hnx.le (nonMonotoneMixtureSurvival_le_one hα0 hx.1)
    have hneg := neg_log_nonMonotoneMixtureSurvival_le hα0 hd.le
    have hbd : Real.log (n x / n d) ≤ Real.log (1 + α) + α * Real.log (1 + d) := by
      rw [Real.log_div hnx.ne' hnd_pos.ne']; linarith
    calc r x * Real.log (n x / n d) ≤ r x * (Real.log (1 + α) + α * Real.log (1 + d)) :=
          mul_le_mul_of_nonneg_left hbd (by dsimp only [r]; positivity)
      _ = (Real.log (1 + α) + α * Real.log (1 + d)) * r x := by ring
  have hpow : 0 < d ^ (1 - α) := Real.rpow_pos_of_pos hd (1 - α)
  have hneg_nn : 0 ≤ Real.log (1 + α) + α * Real.log (1 + d) :=
    add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg hα0.le (Real.log_nonneg (by linarith)))
  rw [Real.norm_of_nonneg (div_nonneg hnn_int hpow.le)]
  calc (∫ x in (0 : ℝ)..d, r x * Real.log (n x / n d)) / d ^ (1 - α)
      ≤ ((Real.log (1 + α) + α * Real.log (1 + d)) * ∫ x in (0 : ℝ)..d, r x) / d ^ (1 - α) :=
          div_le_div_of_nonneg_right hle_int hpow.le
    _ ≤ ((Real.log (1 + α) + α * Real.log (1 + d)) * (3 * α / (1 + α))) / d ^ (1 - α) := by
          gcongr; exact (integral_Icc_mixture_exp_tail_le hα0 hd.le).2
    _ = (3 * α / (1 + α)) *
          (Real.log (1 + α) / d ^ (1 - α) + α * (Real.log (1 + d) / d ^ (1 - α))) := by ring

/-! ### Case `0 < α < 1` -/

/-- Algebraic large-time asymptotic of `coarseningTimeCRL B (nonMonotoneMixtureSurvival α)` for
`0 < α < 1`. -/
theorem isEquivalent_coarseningTimeCRL_nonMonotoneMixture_lt_one {α B : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) :
    coarseningTimeCRL B (nonMonotoneMixtureSurvival α) ~[atTop]
      fun d ↦ (α / (B * (1 + α) * (1 - α) ^ 2)) * d ^ (1 - α) := by
  let n := nonMonotoneMixtureSurvival α
  let m : ℝ → ℝ := fun x ↦ (1 / (1 + α)) * (1 + x) ^ (-α)
  let C : ℝ := α / ((1 + α) * (1 - α) ^ 2)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hC_pos : 0 < C := div_pos hα0 (mul_pos (by linarith) (sq_pos_of_ne_zero h1α.ne'))
  have hT1 : Tendsto (fun d : ℝ ↦ (∫ x in (0 : ℝ)..d, m x * Real.log (m x / m d)) / d ^ (1 - α))
      atTop (𝓝 C) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ (Real.rpow_pos_of_pos hd _).ne')).mp
      (isEquivalent_one_add_rpow_atTop (1 - α))
    have hpow_rat : Tendsto (fun d : ℝ ↦ ((1 + d) ^ (1 - α) - 1) / d ^ (1 - α)) atTop (𝓝 1) := by
      simpa [sub_div] using h1.sub (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop h1α) (a := 1))
    have hlim := (tendsto_const_nhds.mul hpow_rat (a := C)).sub
      (tendsto_const_nhds.mul (tendsto_log_one_add_div_rpow h1α) (a := α / ((1 + α) * (1 - α))))
    rw [mul_one, mul_zero, sub_zero] at hlim
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ by
      dsimp only; rw [mixture_power_part_integral hα0 hα1 hd.le]; dsimp only [C]; ring)
  have hcomb := ((hT1.add (tendsto_mixture_tail_remainder_T2 hα0 hα1)).sub
    (tendsto_mixture_tail_remainder_T3 hα0 hα1)).add (tendsto_mixture_exp_log_remainder hα0 hα1)
  rw [add_zero, sub_zero, add_zero] at hcomb
  have hB_div : Tendsto (fun d : ℝ ↦ B * coarseningTimeCRL B n d / d ^ (1 - α)) atTop (𝓝 C) :=
    hcomb.congr' ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ by
      dsimp only; rw [coarseningTimeCRL_nonMonotoneMixture_decomp hα0 hB.ne' hd.le]; ring)
  have hdivC := hB_div.div_const C; rw [div_self hC_pos.ne'] at hdivC
  refine Asymptotics.isEquivalent_of_tendsto_one
    (hdivC.congr' ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ ?_))
  dsimp only [C, Pi.div_apply, n]
  field_simp [hB.ne', hα0.ne', (by linarith : 1 + α ≠ 0), h1α.ne',
    (Real.rpow_pos_of_pos hd (1 - α)).ne']

/-- Algebraic large-time coarsening rate for `nonMonotoneMixtureSurvival α` with `0 < α < 1`. -/
theorem isEquivalent_coarseningRate_nonMonotoneMixture_lt_one {α B : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) :
    coarseningRate B (nonMonotoneMixtureSurvival α) 0 ~[atTop]
      fun t ↦ (1 + α) ^ (1 / (α - 1)) * (t * B * (α - 1) ^ 2 / α) ^ (α / (α - 1)) := by
  let n : ℝ → ℝ := nonMonotoneMixtureSurvival α
  let d : ℝ → ℝ := coarseningInverseDist B n 0
  let K : ℝ := α / (B * (1 + α) * (1 - α) ^ 2)
  have hα_sub : α - 1 ≠ 0 := by linarith
  have hK : 0 < K :=
    div_pos hα0 (mul_pos (mul_pos hB (by linarith)) (sq_pos_of_ne_zero (sub_pos.mpr hα1).ne'))
  have hd_top : Tendsto d atTop atTop := tendsto_coarseningInverseDist_mixture_atTop hα0 hB
  have hT_equiv := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 0).mono fun x hx ↦
      (mul_pos hK (Real.rpow_pos_of_pos hx (1 - α))).ne')).mp
    (isEquivalent_coarseningTimeCRL_nonMonotoneMixture_lt_one hα0 hα1 hB)
  have hT_comp : Tendsto (fun t ↦ t / (K * d t ^ (1 - α))) atTop (𝓝 1) :=
    (hT_equiv.comp hd_top).congr' ((eventually_ge_atTop 0).mono fun t (ht : 0 ≤ t) ↦ by
      dsimp only [Function.comp_def, Pi.div_apply, d, K]
      rw [(coarseningInverseDist_mixture_spec hα0 hB ht).2])
  have hdt_ratio : Tendsto (fun t ↦ d t ^ (1 - α) / (t / K)) atTop (𝓝 1) := by
    have hinv := hT_comp.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr' ((eventually_gt_atTop 0).mono fun t (ht : 0 < t) ↦ by
      field_simp [ht.ne', hK.ne'])
  have hpow_ratio : Tendsto (fun t ↦ d t ^ (-α) / ((t / K) ^ (α / (α - 1)))) atTop (𝓝 1) := by
    have hlim : Tendsto (fun t ↦ (d t ^ (1 - α) / (t / K)) ^ (α / (α - 1))) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (α / (α - 1)) (Or.inl one_ne_zero)).tendsto.comp hdt_ratio
    refine hlim.congr' ((hd_top.eventually_gt_atTop 0).and (eventually_gt_atTop 0) |>.mono
      fun t ⟨hdt, ht⟩ ↦ ?_)
    rw [Real.div_rpow (Real.rpow_pos_of_pos hdt (1 - α)).le (div_pos ht hK).le,
      ← Real.rpow_mul hdt.le]
    congr 2; field_simp [hα_sub]; ring
  have hn_d : Tendsto (fun t ↦ n (d t) / ((1 / (1 + α)) * d t ^ (-α))) atTop (𝓝 1) := by
    have hmul := ((tendsto_mixture_survival_div_rpow hα0).div_const (1 / (1 + α))).comp hd_top
    rw [div_self (one_div_pos.mpr (by linarith)).ne'] at hmul
    exact hmul.congr fun t ↦ by
      dsimp only [Function.comp_def, n]; rw [div_div, mul_comm (d t ^ (-α))]
  have hprod := hn_d.mul hpow_ratio; rw [one_mul] at hprod
  refine Asymptotics.isEquivalent_of_tendsto_one (hprod.congr'
    ((hd_top.eventually_gt_atTop 0).and (eventually_gt_atTop 0) |>.mono fun t ⟨hdt, ht⟩ ↦ ?_))
  have hdt_pow_pos : 0 < d t ^ (-α) := Real.rpow_pos_of_pos hdt (-α)
  have hα1_pos : 0 < 1 + α := by linarith
  have hrhs_eq : (1 / (1 + α)) * (t / K) ^ (α / (α - 1)) =
      (1 + α) ^ (1 / (α - 1)) * (t * B * (α - 1) ^ 2 / α) ^ (α / (α - 1)) := by
    have htK_eq : t / K = (1 + α) * (t * B * (α - 1) ^ 2 / α) := by
      dsimp only [K]; field_simp [hB.ne', hα0.ne', hα1_pos.ne']; ring
    rw [htK_eq, Real.mul_rpow hα1_pos.le (by positivity), ← mul_assoc]
    congr 1; rw [one_div, ← Real.rpow_neg_one (1 + α), ← Real.rpow_add hα1_pos]
    congr 1; field_simp [hα_sub]; ring
  change (n (d t) / ((1 / (1 + α)) * d t ^ (-α))) * (d t ^ (-α) / (t / K) ^ (α / (α - 1))) =
    coarseningRate B n 0 t /
      ((1 + α) ^ (1 / (α - 1)) * (t * B * (α - 1) ^ 2 / α) ^ (α / (α - 1)))
  rw [← hrhs_eq, div_mul_div_comm, coarseningRate_def]; dsimp only [d]
  field_simp [hdt_pow_pos.ne', hα1_pos.ne']; rw [mul_div_cancel_right₀ _ hdt_pow_pos.ne']

/-! ### Case `1 < α` -/

/-- Total survival mean `M = ∫_0^∞ n(x) dx = (1 + α)^{-1} ((α - 1)^{-1} + 3 α)` for
`nonMonotoneMixtureSurvival α` with `1 < α`. -/
def nonMonotoneMixtureMean (α : ℝ) : ℝ := (1 / (1 + α)) * (1 / (α - 1) + 3 * α)

theorem nonMonotoneMixtureMean_def (α : ℝ) :
    nonMonotoneMixtureMean α = (1 / (1 + α)) * (1 / (α - 1) + 3 * α) := rfl

/-- Total entropy-like integral `E = ∫_0^∞ n(x) log n(x) dx` for `nonMonotoneMixtureSurvival α`. -/
def nonMonotoneMixtureEntropy (α : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), nonMonotoneMixtureSurvival α x * Real.log (nonMonotoneMixtureSurvival α x)

theorem nonMonotoneMixtureEntropy_def (α : ℝ) :
    nonMonotoneMixtureEntropy α =
      ∫ x in Ioi (0 : ℝ),
        nonMonotoneMixtureSurvival α x * Real.log (nonMonotoneMixtureSurvival α x) := rfl

/-- Exact integral `∫_{Ioi 0} nonMonotoneMixtureSurvival α x = nonMonotoneMixtureMean α` for
`1 < α`. -/
theorem integral_Ioi_nonMonotoneMixtureSurvival {α : ℝ} (hα : 1 < α) :
    ∫ x in Ioi (0 : ℝ), nonMonotoneMixtureSurvival α x = nonMonotoneMixtureMean α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hcongr : ∫ x in Ioi (0 : ℝ), nonMonotoneMixtureSurvival α x = (1 / (1 + α)) *
      ∫ x in Ioi (0 : ℝ), ((1 + x) ^ (-α) + α * ((1 + x ^ 2) * Real.exp (-x))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [nonMonotoneMixtureSurvival_eq hα0 hx.le]; ring
  have hv1 : ∫ x in Ioi (0 : ℝ), (1 + x) ^ (-α) = 1 / (α - 1) := by
    rw [integral_Ioi_one_add_rpow (by linarith), show -α + 1 = -(α - 1) by ring]
    field_simp [(by linarith : α - 1 ≠ 0)]
  have hv2 : ∫ x in Ioi (0 : ℝ), α * ((1 + x ^ 2) * Real.exp (-x)) = 3 * α := by
    rw [integral_const_mul, integral_Ioi_one_add_sq_exp_neg]; ring
  rw [hcongr, integral_add (integrableOn_Ioi_one_add_rpow (by linarith))
    (integrableOn_one_add_sq_exp_neg.const_mul α), hv1, hv2, nonMonotoneMixtureMean_def]

/-- Integrability of `nonMonotoneMixtureSurvival α x * Real.log (nonMonotoneMixtureSurvival α x)`
on `(0, ∞)` for `1 < α`. -/
theorem integrableOn_nonMonotoneMixtureEntropy {α : ℝ} (hα : 1 < α) :
    IntegrableOn
      (fun x ↦ nonMonotoneMixtureSurvival α x * Real.log (nonMonotoneMixtureSurvival α x))
      (Ioi 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let ε : ℝ := (α - 1) / 2; have hε : 0 < ε := by dsimp only [ε]; linarith
  let D : ℝ → ℝ := fun x ↦
    (Real.log (1 + α) / (1 + α)) * (1 + x) ^ (-α) +
    (α / (ε * (1 + α))) * (1 + x) ^ (-(1 + ε)) +
    (α * Real.log (1 + α) / (1 + α)) * ((1 + x ^ 2) * Real.exp (-x)) +
    (α ^ 2 / (1 + α)) * (x * (1 + x ^ 2) * Real.exp (-x))
  have hD_int : IntegrableOn D (Ioi 0) := by
    have i4 : IntegrableOn
        (fun x : ℝ ↦ (α ^ 2 / (1 + α)) * (x * (1 + x ^ 2) * Real.exp (-x))) (Ioi 0) :=
      (((integrableOn_pow_mul_exp_neg 1).add (integrableOn_pow_mul_exp_neg 3)).congr_fun
        (fun x _ ↦ by dsimp only [Pi.add_apply]; rw [pow_one]; ring)
        measurableSet_Ioi).const_mul _
    exact (((integrableOn_Ioi_one_add_rpow (p := -α) (by linarith)).const_mul _).add
      ((integrableOn_Ioi_one_add_rpow (p := -(1 + ε)) (by linarith)).const_mul _)).add
      (integrableOn_one_add_sq_exp_neg.const_mul _) |>.add i4
  have hcont : ContinuousOn
      (fun x ↦ nonMonotoneMixtureSurvival α x * Real.log (nonMonotoneMixtureSurvival α x))
      (Ioi 0) :=
    ((nonMonotoneMixtureSurvival_continuous hα0).continuousOn.mono Ioi_subset_Ici_self).mul
      (((nonMonotoneMixtureSurvival_continuous hα0).continuousOn.mono Ioi_subset_Ici_self).log
        fun x _ ↦ (nonMonotoneMixtureSurvival_pos hα0 x).ne')
  refine hD_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hnx := nonMonotoneMixtureSurvival_pos hα0 x
  have hlog_np := Real.log_nonpos hnx.le (nonMonotoneMixtureSurvival_le_one hα0 hx.le)
  have hneg := neg_log_nonMonotoneMixtureSurvival_le hα0 hx.le
  have h1x : 0 < 1 + x := by linarith
  have hlog_rpow : Real.log (1 + x) ≤ (1 + x) ^ ε / ε := (le_div_iff₀' hε).mpr (by
    linarith [(Real.log_rpow h1x ε).symm,
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1x ε)])
  have hlog_x : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x]
  have hpow_comb : (1 + x) ^ (-α) * (1 + x) ^ ε = (1 + x) ^ (-(1 + ε)) := by
    rw [← Real.rpow_add h1x]; congr 1; dsimp only [ε]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hnx, abs_of_nonpos hlog_np]
  have hp1_nn : 0 ≤ (1 / (1 + α)) * (1 + x) ^ (-α) := by positivity
  have hp2_nn : 0 ≤ (α / (1 + α)) * ((1 + x ^ 2) * Real.exp (-x)) := by positivity
  calc nonMonotoneMixtureSurvival α x * -Real.log (nonMonotoneMixtureSurvival α x)
      = ((1 / (1 + α)) * (1 + x) ^ (-α) + (α / (1 + α)) * ((1 + x ^ 2) * Real.exp (-x))) *
          -Real.log (nonMonotoneMixtureSurvival α x) := by
            rw [nonMonotoneMixtureSurvival_eq hα0 hx.le]; ring_nf
    _ ≤ (1 / (1 + α)) * (1 + x) ^ (-α) * (Real.log (1 + α) + α * Real.log (1 + x)) +
          (α / (1 + α)) * ((1 + x ^ 2) * Real.exp (-x)) *
            (Real.log (1 + α) + α * Real.log (1 + x)) := by
            linarith [mul_le_mul_of_nonneg_left hneg hp1_nn, mul_le_mul_of_nonneg_left hneg hp2_nn]
    _ ≤ (1 / (1 + α)) * (1 + x) ^ (-α) * (Real.log (1 + α) + α * ((1 + x) ^ ε / ε)) +
          (α / (1 + α)) * ((1 + x ^ 2) * Real.exp (-x)) * (Real.log (1 + α) + α * x) := by gcongr
    _ = D x := by
        dsimp only [D]; rw [← hpow_comb]; field_simp [hε.ne', (by linarith : 1 + α ≠ 0)]; ring

/-- Exact remainder convergence `B * T(d) + M * log(n(d)) - E → 0` as `d → +∞` for
`nonMonotoneMixtureSurvival α` with `1 < α`. -/
theorem tendsto_coarseningTimeCRL_nonMonotoneMixture_gt_one {α B : ℝ} (hα : 1 < α) (hB : B ≠ 0) :
    Tendsto
      (fun d ↦ B * coarseningTimeCRL B (nonMonotoneMixtureSurvival α) d +
        nonMonotoneMixtureMean α * Real.log (nonMonotoneMixtureSurvival α d) -
        nonMonotoneMixtureEntropy α)
      atTop (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let n := nonMonotoneMixtureSurvival α
  let M := nonMonotoneMixtureMean α; let E := nonMonotoneMixtureEntropy α
  have hE_lim : Tendsto (fun d : ℝ ↦ (∫ x in (0 : ℝ)..d, n x * Real.log (n x)) - E)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, n, E, nonMonotoneMixtureEntropy_def] using
      (intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_nonMonotoneMixtureEntropy hα) tendsto_id).sub_const E
  have h1 : Tendsto (fun d : ℝ ↦ (1 + d) ^ (1 - α)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp tendsto_one_add_atTop).congr
      fun d ↦ by simp only [Function.comp_def, neg_sub]
  have h2 : Tendsto (fun d : ℝ ↦ (1 + d) ^ (1 - α) * Real.log (1 + d)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by linarith : 0 < α - 1)).tendsto_div_nhds_zero.comp
      tendsto_one_add_atTop).congr' ((eventually_ge_atTop 0).mono fun d (hd : 0 ≤ d) ↦ by
        dsimp only [Function.comp_def]
        rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg (by linarith), inv_mul_eq_div])
  have h12a := (tendsto_const_nhds.mul h1 (a := Real.log (1 + α))).add
    (tendsto_const_nhds.mul h2 (a := α)); simp only [mul_zero, add_zero] at h12a
  have hpow_log : Tendsto (fun d : ℝ ↦ (1 / ((1 + α) * (α - 1))) *
      ((1 + d) ^ (1 - α) * (Real.log (1 + α) + α * Real.log (1 + d)))) atTop (𝓝 0) := by
    have hmul := tendsto_const_nhds.mul h12a (a := 1 / ((1 + α) * (α - 1)))
    rw [mul_zero] at hmul; exact hmul.congr fun d ↦ by ring
  have hp1 : Tendsto (fun d : ℝ ↦ (d ^ 2 + 2 * d + 3) * Real.exp (-d)) atTop (𝓝 0) :=
    (tendsto_poly_mul_exp_neg_atTop 0 1 2 3).congr fun d ↦ by ring
  have hp2 : Tendsto (fun d : ℝ ↦ (d ^ 3 + 2 * d ^ 2 + 3 * d) * Real.exp (-d)) atTop (𝓝 0) :=
    (tendsto_poly_mul_exp_neg_atTop 1 2 3 0).congr fun d ↦ by ring
  have h12b := (tendsto_const_nhds.mul hp1 (a := Real.log (1 + α))).add
    (tendsto_const_nhds.mul hp2 (a := α)); simp only [mul_zero, add_zero] at h12b
  have hexp_log : Tendsto (fun d : ℝ ↦ (α / (1 + α)) *
      ((d ^ 2 + 2 * d + 3) * Real.exp (-d) * (Real.log (1 + α) + α * d))) atTop (𝓝 0) := by
    have hmul := tendsto_const_nhds.mul h12b (a := α / (1 + α))
    rw [mul_zero] at hmul; exact hmul.congr fun d ↦ by ring
  have hdom := hpow_log.add hexp_log; rw [add_zero] at hdom
  have htail_lim : Tendsto (fun d : ℝ ↦ (M - ∫ x in (0 : ℝ)..d, n x) * Real.log (n d))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hdom (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun d (hd : 0 ≤ d) ↦ ?_))
    have htail_eq : M - ∫ x in (0 : ℝ)..d, n x = (1 / ((1 + α) * (α - 1))) * (1 + d) ^ (1 - α) +
        (α / (1 + α)) * ((d ^ 2 + 2 * d + 3) * Real.exp (-d)) := by
      dsimp only [n, M, nonMonotoneMixtureMean]
      rw [integral_Icc_nonMonotoneMixtureSurvival hα0 hα.ne' hd]
      field_simp [(by linarith : 1 + α ≠ 0), (by linarith : α - 1 ≠ 0)]; ring
    have htail_nn : 0 ≤ M - ∫ x in (0 : ℝ)..d, n x := by rw [htail_eq]; positivity
    have hnd := nonMonotoneMixtureSurvival_pos hα0 d
    have hlog_np := Real.log_nonpos hnd.le (nonMonotoneMixtureSurvival_le_one hα0 hd)
    have hneg := neg_log_nonMonotoneMixtureSurvival_le hα0 hd
    have hlog_d : Real.log (1 + d) ≤ d := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + d)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htail_nn, abs_of_nonpos hlog_np, htail_eq]
    have hp1 : 0 ≤ (1 / ((1 + α) * (α - 1))) * (1 + d) ^ (1 - α) := by positivity
    have hp2 : 0 ≤ (α / (1 + α)) * ((d ^ 2 + 2 * d + 3) * Real.exp (-d)) := by positivity
    have hle1 := mul_le_mul_of_nonneg_left hneg hp1
    have hle2 := mul_le_mul_of_nonneg_left (show -Real.log (n d) ≤
      Real.log (1 + α) + α * d by linarith [mul_le_mul_of_nonneg_left hlog_d hα0.le]) hp2
    linarith
  have hsum := hE_lim.add htail_lim; rw [add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 0).mono fun d (hd : 0 ≤ d) ↦ ?_); dsimp only
  rw [coarseningTimeCRL_eq_sub B hd (fun x _ ↦ nonMonotoneMixtureSurvival_pos hα0 x)
    ((nonMonotoneMixtureSurvival_continuous hα0).continuousOn.mono Icc_subset_Ici_self),
    ← mul_assoc, mul_one_div_cancel hB, one_mul]
  change (∫ x in (0 : ℝ)..d, n x * Real.log (n x)) - E +
      (M - ∫ x in (0 : ℝ)..d, n x) * Real.log (n d) =
    (∫ x in (0 : ℝ)..d, n x * Real.log (n x)) - Real.log (n d) * (∫ x in (0 : ℝ)..d, n x) +
      M * Real.log (n d) - E; ring

/-- Logarithmic large-time asymptotic of `coarseningTimeCRL B (nonMonotoneMixtureSurvival α)` for
`1 < α`. -/
theorem isEquivalent_coarseningTimeCRL_nonMonotoneMixture_gt_one {α B : ℝ}
    (hα : 1 < α) (hB : 0 < B) :
    coarseningTimeCRL B (nonMonotoneMixtureSurvival α) ~[atTop]
      fun d ↦ (α * nonMonotoneMixtureMean α / B) * Real.log d := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let n := nonMonotoneMixtureSurvival α
  let M := nonMonotoneMixtureMean α; let E := nonMonotoneMixtureEntropy α
  have hM_pos : 0 < M := mul_pos (one_div_pos.mpr (by linarith))
    (add_pos (one_div_pos.mpr (by linarith)) (by positivity))
  have hlog_n : Tendsto (fun d : ℝ ↦ Real.log (n d) / (-α * Real.log d)) atTop (𝓝 1) := by
    have hcl := (Real.continuousAt_log (one_div_pos.mpr (by linarith) :
      0 < 1 / (1 + α)).ne').tendsto.comp (tendsto_mixture_survival_div_rpow hα0)
    have hlog_rat : Tendsto (fun d : ℝ ↦ Real.log (n d) + α * Real.log d) atTop
        (𝓝 (Real.log (1 / (1 + α)))) :=
      hcl.congr' ((eventually_gt_atTop 0).mono fun d (hd : 0 < d) ↦ by
        dsimp only [Function.comp_def, n]
        rw [Real.log_div (nonMonotoneMixtureSurvival_pos hα0 d).ne'
          (Real.rpow_pos_of_pos hd (-α)).ne', Real.log_rpow hd]; ring)
    have hdiv := (hlog_rat.div_atBot (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_log_atTop.const_mul_atTop hα0))).congr fun d ↦ by
      dsimp only [Function.comp_def]
    have h1 := tendsto_const_nhds.add hdiv (a := (1 : ℝ)); rw [add_zero] at h1
    exact h1.congr' ((eventually_gt_atTop 1).mono fun d (hd : 1 < d) ↦ by
      field_simp [hα0.ne', (Real.log_pos hd).ne']; ring)
  have hrem := (tendsto_coarseningTimeCRL_nonMonotoneMixture_gt_one hα hB.ne').add_const E
  rw [zero_add] at hrem
  have hrem_div : Tendsto (fun d : ℝ ↦ (B * coarseningTimeCRL B n d + M * Real.log (n d)) /
      (α * M * Real.log d)) atTop (𝓝 0) :=
    (hrem.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (mul_pos hα0 hM_pos))).congr fun d ↦ by
      dsimp only [n, M, E]; ring_nf
  have hcomb := hrem_div.add hlog_n; rw [zero_add] at hcomb
  refine Asymptotics.isEquivalent_of_tendsto_one
    (hcomb.congr' ((eventually_gt_atTop 1).mono fun d (hd : 1 < d) ↦ ?_))
  change (B * coarseningTimeCRL B n d + M * Real.log (n d)) / (α * M * Real.log d) +
      Real.log (n d) / (-α * Real.log d) = coarseningTimeCRL B n d / ((α * M / B) * Real.log d)
  field_simp [hB.ne', hα0.ne', hM_pos.ne', (Real.log_pos hd).ne']; ring

/-- Repaired large-time exponential coarsening rate `n(t) ~ exp(E / M) * exp(-B * t / M)` for
`nonMonotoneMixtureSurvival α` with `1 < α`. -/
theorem isEquivalent_coarseningRate_nonMonotoneMixture_gt_one {α B : ℝ}
    (hα : 1 < α) (hB : 0 < B) :
    coarseningRate B (nonMonotoneMixtureSurvival α) 0 ~[atTop]
      fun t ↦ Real.exp (nonMonotoneMixtureEntropy α / nonMonotoneMixtureMean α) *
        Real.exp (-B * t / nonMonotoneMixtureMean α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let n := nonMonotoneMixtureSurvival α; let d := coarseningInverseDist B n 0
  let nt := coarseningRate B n 0; let M := nonMonotoneMixtureMean α
  let E := nonMonotoneMixtureEntropy α
  have hM_pos : 0 < M := mul_pos (one_div_pos.mpr (by linarith))
    (add_pos (one_div_pos.mpr (by linarith)) (by positivity))
  have hd_top : Tendsto d atTop atTop := tendsto_coarseningInverseDist_mixture_atTop hα0 hB
  have hdivM :=
    ((tendsto_coarseningTimeCRL_nonMonotoneMixture_gt_one hα hB.ne').comp hd_top).div_const M
  rw [zero_div] at hdivM
  have hlog_lim : Tendsto (fun t ↦ Real.log (nt t) - (E / M - B * t / M)) atTop (𝓝 0) :=
    hdivM.congr' ((eventually_ge_atTop 0).mono fun t (ht : 0 ≤ t) ↦ by
      change (B * coarseningTimeCRL B n (d t) + M * Real.log (n (d t)) - E) / M =
        Real.log (nt t) - (E / M - B * t / M)
      rw [(coarseningInverseDist_mixture_spec hα0 hB ht).2]
      dsimp only [nt]; rw [coarseningRate_def]; field_simp [hM_pos.ne']; ring)
  have hexp_lim :
      Tendsto (fun t ↦ Real.exp (Real.log (nt t) - (E / M - B * t / M))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog_lim
  refine Asymptotics.isEquivalent_of_tendsto_one (hexp_lim.congr fun t ↦ ?_)
  have hnt_pos : 0 < nt t :=
    coarseningRate_pos le_rfl (fun x _ ↦ nonMonotoneMixtureSurvival_pos hα0 x) t
  rw [Real.exp_sub, Real.exp_log hnt_pos, sub_eq_add_neg, Real.exp_add]
  change nt t / (Real.exp (E / M) * Real.exp (-(B * t / M))) =
    nt t / (Real.exp (E / M) * Real.exp (-B * t / M))
  congr 2; ring_nf

end Papers.arxiv_1207_1057

end

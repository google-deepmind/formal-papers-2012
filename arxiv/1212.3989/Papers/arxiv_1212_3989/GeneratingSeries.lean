module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany, M. R. Darafsheh, R. Eizadi
   Alikelaye, "Generalizations of Poly-Bernoulli numbers and polynomials", arXiv:1212.3989,
   https://arxiv.org/abs/1212.3989. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1212_3989.GeneratingKernel
public import Papers.arxiv_1212_3989.PolyBernoulliPrelim
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polylogarithm Generating Series and Iterated Integrals for Poly-Bernoulli Numbers

This module connects the holomorphic generating kernel `polyBernoulliAnalyticKernel` from
`GeneratingKernel` with the canonical integer-weight polylogarithm `TauCeti.Polylog.polylog`
and establishes all analytic generating-function identities and iterated-integral representations
from Section 1 of Hassan Jolany, M. R. Darafsheh, and R. Eizadi Alikelaye,
*Generalizations of poly-Bernoulli numbers and polynomials* (`arXiv:1212.3989`):

* Equation `(*)`: $\frac{\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}} =
  \sum_{n=0}^{\infty} B_n^{(k)} \frac{x^n}{n!}$ for $k \in \mathbb{Z}$ and $0 < |x| < 2\pi$;
* Section 1 iterated integral representation for positive orders $k \ge 1$:
  $e^t \frac{1}{e^t - 1} \int_0^t \frac{1}{e^u - 1} \cdots \int_0^v \frac{w}{e^w - 1}
  \, dw \cdots du = \sum_{n=0}^{\infty} B_n^{(k)} \frac{t^n}{n!}$;
* Definition 1, Equation `(4)`: $\frac{\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}} e^{xt} =
  \sum_{n=0}^{\infty} \frac{B_n^{(k)}(t)}{n!} x^n$;
* Definition 2, Equations `(8)`, `(9)`, and `(10)`:
  $\frac{\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}} =
  \sum_{n=0}^{\infty} \frac{B_n^{(k)}(a, b)}{n!} t^n$,
  $\frac{\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}} e^{xt} =
  \sum_{n=0}^{\infty} \frac{B_n^{(k)}(x, a, b)}{n!} t^n$, and
  $\frac{\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}} c^{xt} =
  \sum_{n=0}^{\infty} \frac{B_n^{(k)}(x, a, b, c)}{n!} t^n$ for
  $|t| < \frac{2\pi}{|\ln a + \ln b|}$.

## Main declarations

* `Papers.arxiv_1212_3989.polylog_one_sub_exp_neg_of_abs_lt`: kernel bridge
  $\mathrm{Li}_k(1 - e^{-x}) = (1 - e^{-x}) F_k(x)$ for $k \in \mathbb{Z}$ and $|x| < 2\pi$.
* `Papers.arxiv_1212_3989.hasSum_polyBernoulli_eq_star`,
  `Papers.arxiv_1212_3989.hasSum_re_polyBernoulli_eq_star`: Equation `(*)`.
* `Papers.arxiv_1212_3989.polyBernoulliInnerIntegral`,
  `Papers.arxiv_1212_3989.polyBernoulliIterIntegral`,
  `Papers.arxiv_1212_3989.hasSum_polyBernoulliIterIntegral`,
  `Papers.arxiv_1212_3989.polyBernoulliIterIntegral_eq_polylog`: Section 1 iterated integral
  formula for $k \ge 1$.
* `Papers.arxiv_1212_3989.def1_hasSum_polyBernoulliFun`,
  `Papers.arxiv_1212_3989.def1_hasSum_polyBernoulliFun_complex`: Definition 1, Equation `(4)`.
* `Papers.arxiv_1212_3989.def2_hasSum_genPolyBernoulliNum`,
  `Papers.arxiv_1212_3989.def2_hasSum_genPolyBernoulliFun2`,
  `Papers.arxiv_1212_3989.def2_hasSum_genPolyBernoulliFun`: Definition 2, Equations `(8)`–`(10)`.

## Source correspondence

* `main.tex` (`arXiv:1212.3989`), Section 1:
  * Equation `(*)` (lines 124–125): `hasSum_polyBernoulli_eq_star`,
    `hasSum_re_polyBernoulli_eq_star`.
  * Iterated integral display (lines 142–147): `polyBernoulliInnerIntegral`,
    `polyBernoulliIterIntegral`, `hasSum_polyBernoulliIterIntegral`,
    `polyBernoulliIterIntegral_eq_polylog`.
  * Definition 1, Equation `(4)` (line 155): `def1_hasSum_polyBernoulliFun`,
    `def1_hasSum_polyBernoulliFun_complex`.
  * Definition 2, Equations `(8)`–`(10)` (lines 203–213):
    `def2_hasSum_genPolyBernoulliNum`, `def2_hasSum_genPolyBernoulliFun2`,
    `def2_hasSum_genPolyBernoulliFun` (and `*_complex` variants).

## Formalization Notes

None. (In Definition 2, the convergence disc condition $|t| < \frac{2\pi}{|\ln a + \ln b|}$
tacitly requires $\ln a + \ln b \ne 0$, i.e. $ab \ne 1$, which is stated explicitly here.)
-/

public section

namespace Papers.arxiv_1212_3989

open Complex Filter Finset MeasureTheory Nat Topology
open scoped Real

/-! ### Real Radial Polylogarithm Integrals and Kernel Identification -/

private lemma neg_log_pow_intervalIntegrable (m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (-Real.log t) ^ m) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let p : ℝ := (2 * ((m : ℝ) + 1))⁻¹
  have hp : 0 < p := by positivity
  have hr : -1 < -((m : ℝ) / (2 * ((m : ℝ) + 1))) := by
    rw [neg_lt_neg_iff, div_lt_one (by positivity)]
    linarith
  have hmaj : IntegrableOn
      (fun t : ℝ ↦ (2 * ((m : ℝ) + 1)) ^ m * t ^ (-((m : ℝ) / (2 * ((m : ℝ) + 1)))))
      (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)).const_mul _
  refine hmaj.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact (Real.continuousOn_log.mono fun (t : ℝ) (ht : t ∈ Set.Ioc 0 1) ↦ ne_of_gt ht.1).neg.pow m
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases ht with ⟨ht0, ht1⟩
    have hlog_nonneg : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
    have hlog_le : -Real.log t ≤ (2 * ((m : ℝ) + 1)) * t ^ (-p) := by
      have hm1 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
      have h1 : -Real.log t = (2 * ((m : ℝ) + 1)) * Real.log (t ^ (-p)) := by
        rw [Real.log_rpow ht0]
        dsimp only [p]
        field_simp [hm1]
      have h2 : Real.log (t ^ (-p)) ≤ t ^ (-p) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _)).trans (sub_le_self _ zero_le_one)
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [Real.norm_of_nonneg (pow_nonneg hlog_nonneg m)]
    calc (-Real.log t) ^ m
        ≤ ((2 * ((m : ℝ) + 1)) * t ^ (-p)) ^ m :=
          pow_le_pow_left₀ hlog_nonneg hlog_le m
      _ = (2 * ((m : ℝ) + 1)) ^ m * t ^ (-((m : ℝ) / (2 * ((m : ℝ) + 1)))) := by
          rw [mul_pow, ← Real.rpow_natCast (t ^ (-p)) m, ← Real.rpow_mul ht0.le]
          congr 2
          dsimp only [p]
          ring

private lemma one_sub_mul_one_sub_exp_neg_pos {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min 1 (Real.exp (-s)) ≤ 1 - t * (1 - Real.exp (-s)) ∧ 0 < min 1 (Real.exp (-s)) := by
  refine ⟨?_, lt_min zero_lt_one (Real.exp_pos (-s))⟩
  have h1 : min 1 (Real.exp (-s)) ≤ 1 := min_le_left 1 _
  have h2 : min 1 (Real.exp (-s)) ≤ Real.exp (-s) := min_le_right 1 _
  nlinarith

private noncomputable def polylogRealKernel (m : ℕ) (z : ℝ) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, (-Real.log t) ^ m / (1 - t * z)

private lemma polylogRealKernel_integrableOn {m : ℕ} {z : ℝ} (hz : z < 1) :
    IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ m / (1 - t * z)) (Set.Ioc 0 1) volume := by
  let c : ℝ := min 1 (1 - z)
  have hc : 0 < c := lt_min zero_lt_one (sub_pos.mpr hz)
  have hmaj : IntegrableOn (fun t : ℝ ↦ c⁻¹ * (-Real.log t) ^ m) (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (neg_log_pow_intervalIntegrable m)).const_mul c⁻¹
  refine hmaj.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.div
      ((Real.continuousOn_log.mono fun (t : ℝ) (ht : t ∈ Set.Ioc 0 1) ↦ ne_of_gt ht.1).neg.pow m)
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
      fun t ht ↦ ?_
    rcases ht with ⟨ht0, ht1⟩
    have hge : c ≤ 1 - t * z := by
      nlinarith [min_le_left 1 (1 - z), min_le_right 1 (1 - z)]
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases ht with ⟨ht0, ht1⟩
    have hge : c ≤ 1 - t * z := by nlinarith [min_le_left 1 (1 - z), min_le_right 1 (1 - z)]
    have hpos : 0 < 1 - t * z := lt_of_lt_of_le hc hge
    have hlog_nonneg : 0 ≤ (-Real.log t) ^ m :=
      pow_nonneg (neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)) m
    rw [Real.norm_of_nonneg (div_nonneg hlog_nonneg hpos.le), div_eq_inv_mul,
      mul_comm (1 - t * z)⁻¹, mul_comm c⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hge) hlog_nonneg

private lemma fubini_polylog_integral (m : ℕ) (x : ℝ) :
    ∫ t : ℝ in (0 : ℝ)..1, (-Real.log t) ^ m * (-Real.log (1 - t * (1 - Real.exp (-x)))) / t =
      ∫ s : ℝ in (0 : ℝ)..x, Real.exp (-s) * polylogRealKernel m (1 - Real.exp (-s)) := by
  suffices hgen : ∀ a b : ℝ, a ≤ b →
      (∫ t : ℝ in (0 : ℝ)..1, (-Real.log t) ^ m *
        ((-Real.log (1 - t * (1 - Real.exp (-b)))) -
          (-Real.log (1 - t * (1 - Real.exp (-a))))) / t) =
        ∫ s : ℝ in a..b, Real.exp (-s) * polylogRealKernel m (1 - Real.exp (-s)) by
    rcases le_total 0 x with hx | hx
    · simpa using hgen 0 x hx
    · have h := hgen x 0 hx
      rw [intervalIntegral.integral_symm x 0]
      have hneg : (∫ t : ℝ in (0 : ℝ)..1, (-Real.log t) ^ m *
          (-Real.log (1 - t * (1 - Real.exp (-x)))) / t) =
          -∫ t : ℝ in (0 : ℝ)..1, (-Real.log t) ^ m *
            ((-Real.log (1 - t * (1 - Real.exp (-0)))) -
              (-Real.log (1 - t * (1 - Real.exp (-x))))) / t := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp
        ring
      rw [hneg, h]
  intro a b hab
  have hinner : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (-Real.log t) ^ m *
        ((-Real.log (1 - t * (1 - Real.exp (-b)))) -
          (-Real.log (1 - t * (1 - Real.exp (-a))))) / t =
        ∫ s : ℝ in a..b, Real.exp (-s) * ((-Real.log t) ^ m / (1 - t * (1 - Real.exp (-s)))) := by
    intro t ht
    rcases ht with ⟨ht0, ht1⟩
    have hftc : (∫ s : ℝ in a..b, t * Real.exp (-s) / (1 - t * (1 - Real.exp (-s)))) =
        (-Real.log (1 - t * (1 - Real.exp (-b)))) -
          (-Real.log (1 - t * (1 - Real.exp (-a)))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ -Real.log (1 - t * (1 - Real.exp (-u)))) ?_ ?_
      · intro s _
        have hpos : 0 < 1 - t * (1 - Real.exp (-s)) :=
          lt_of_lt_of_le (one_sub_mul_one_sub_exp_neg_pos ht0.le ht1).2
            (one_sub_mul_one_sub_exp_neg_pos ht0.le ht1).1
        have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - t * (1 - Real.exp (-u))) (-t * Real.exp (-s)) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).sub
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_neg s).exp).const_mul t)
          refine h.congr_deriv ?_
          ring
        have hd2 := (hd1.log hpos.ne').neg
        refine hd2.congr_deriv ?_
        ring
      · refine Continuous.intervalIntegrable ?_ a b
        refine Continuous.div (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
          (continuous_const.sub (continuous_const.mul
            (continuous_const.sub (Real.continuous_exp.comp continuous_neg))))
          fun s ↦ ?_
        have hpos := one_sub_mul_one_sub_exp_neg_pos (s := s) ht0.le ht1
        linarith
    rw [← hftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have ht_ne : t ≠ 0 := ht0.ne'
    field_simp [ht_ne]
  have hleft : (∫ t : ℝ in (0 : ℝ)..1, (-Real.log t) ^ m *
      ((-Real.log (1 - t * (1 - Real.exp (-b)))) -
        (-Real.log (1 - t * (1 - Real.exp (-a))))) / t) =
      ∫ t : ℝ in Set.Ioc 0 1,
        ∫ s : ℝ in Set.Ioc a b,
          Real.exp (-s) * ((-Real.log t) ^ m / (1 - t * (1 - Real.exp (-s)))) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hinner t ht, intervalIntegral.integral_of_le hab]
  have hright : (∫ s : ℝ in a..b, Real.exp (-s) * polylogRealKernel m (1 - Real.exp (-s))) =
      ∫ s : ℝ in Set.Ioc a b,
        ∫ t : ℝ in Set.Ioc 0 1,
          Real.exp (-s) * ((-Real.log t) ^ m / (1 - t * (1 - Real.exp (-s)))) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [polylogRealKernel]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  rw [hleft, hright]
  let c : ℝ := min 1 (Real.exp (-b))
  have hc : 0 < c := lt_min zero_lt_one (Real.exp_pos (-b))
  have hint_prod : Integrable
      (Function.uncurry fun t s : ℝ ↦
        Real.exp (-s) * ((-Real.log t) ^ m / (1 - t * (1 - Real.exp (-s)))))
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a b))) := by
    have hlog_int : Integrable (fun t : ℝ ↦ (-Real.log t) ^ m) (volume.restrict (Set.Ioc 0 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (neg_log_pow_intervalIntegrable m)
    have hconst_int : Integrable (fun _ : ℝ ↦ Real.exp (-a) / c) (volume.restrict (Set.Ioc a b)) :=
      integrableOn_const (by simp)
    have hmul_int : Integrable
        (fun p : ℝ × ℝ ↦ (-Real.log p.1) ^ m * (Real.exp (-a) / c))
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a b))) :=
      hlog_int.mul_prod hconst_int
    refine hmul_int.mono' ?_ ?_
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod measurableSet_Ioc)
      refine ContinuousOn.mul (Real.continuous_exp.comp continuous_snd.neg).continuousOn
        (ContinuousOn.div
          ((Real.continuousOn_log.comp continuousOn_fst
            fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioc 0 1 ×ˢ Set.Ioc a b) ↦ ne_of_gt hp.1.1).neg.pow m)
          (continuous_const.sub (continuous_fst.mul (continuous_const.sub
            (Real.continuous_exp.comp continuous_snd.neg)))).continuousOn fun p hp ↦ ?_)
      have hge := (one_sub_mul_one_sub_exp_neg_pos hp.1.1.le hp.1.2 (s := p.2)).1
      have hpos := (one_sub_mul_one_sub_exp_neg_pos hp.1.1.le hp.1.2 (s := p.2)).2
      linarith
    · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc 0 1)).prod
          (volume.restrict (Set.Ioc a b))),
          p ∈ Set.Ioc 0 1 ×ˢ Set.Ioc a b := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with p hp
      rcases hp with ⟨⟨ht0, ht1⟩, ⟨hsa, hsb⟩⟩
      have hexp_le : Real.exp (-p.2) ≤ Real.exp (-a) :=
        Real.exp_le_exp.mpr (neg_le_neg hsa.le)
      have hc_le : c ≤ 1 - p.1 * (1 - Real.exp (-p.2)) := by
        have hmin : c ≤ min 1 (Real.exp (-p.2)) :=
          min_le_min le_rfl (Real.exp_le_exp.mpr (neg_le_neg hsb))
        exact hmin.trans (one_sub_mul_one_sub_exp_neg_pos ht0.le ht1).1
      have hpos : 0 < 1 - p.1 * (1 - Real.exp (-p.2)) := lt_of_lt_of_le hc hc_le
      have hlog_nn : 0 ≤ (-Real.log p.1) ^ m :=
        pow_nonneg (neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)) m
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hlog_nn hpos.le))]
      calc Real.exp (-p.2) * ((-Real.log p.1) ^ m / (1 - p.1 * (1 - Real.exp (-p.2))))
          ≤ Real.exp (-a) * ((-Real.log p.1) ^ m / c) := by
            refine mul_le_mul hexp_le (div_le_div_of_nonneg_left hlog_nn hc hc_le)
              (div_nonneg hlog_nn hpos.le) (Real.exp_pos (-a)).le
        _ = (-Real.log p.1) ^ m * (Real.exp (-a) / c) := by ring
  exact integral_integral_swap hint_prod

private lemma polylogRealKernel_succ_eq (m : ℕ) {z : ℝ} (hz0 : z ≠ 0) (hz : z < 1) :
    polylogRealKernel (m + 1) z =
      ((m + 1 : ℝ) / z) *
        ∫ t : ℝ in (0 : ℝ)..1, (-Real.log t) ^ m * (-Real.log (1 - t * z)) / t := by
  let f1 : ℝ → ℝ := fun t ↦ (-Real.log t) ^ (m + 1) / (1 - t * z)
  let f2 : ℝ → ℝ := fun t ↦ (-Real.log t) ^ m * (-Real.log (1 - t * z)) / t
  have hf1_int : IntervalIntegrable f1 volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (polylogRealKernel_integrableOn hz)
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    let c : ℝ := min 1 (1 - z)
    have hc : 0 < c := lt_min zero_lt_one (sub_pos.mpr hz)
    have hmaj : IntegrableOn (fun t : ℝ ↦ (|z| / c) * (-Real.log t) ^ m) (Set.Ioc 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (neg_log_pow_intervalIntegrable m)).const_mul (|z| / c)
    refine hmaj.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div (ContinuousOn.mul
        ((Real.continuousOn_log.mono fun (t : ℝ) (ht : t ∈ Set.Ioc 0 1) ↦ ne_of_gt ht.1).neg.pow m)
        (Real.continuousOn_log.comp
          (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
          fun t ht ↦ by
            rcases ht with ⟨ht0, ht1⟩
            have hc1 : c ≤ 1 := min_le_left 1 (1 - z)
            have hc2 : c ≤ 1 - z := min_le_right 1 (1 - z)
            have hpos : 0 < 1 - t * z := by nlinarith
            exact hpos.ne').neg) continuousOn_id
        fun (t : ℝ) (ht : t ∈ Set.Ioc 0 1) ↦ ne_of_gt ht.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rcases ht with ⟨ht0, ht1⟩
      have hc1 : c ≤ 1 := min_le_left 1 (1 - z)
      have hc2 : c ≤ 1 - z := min_le_right 1 (1 - z)
      have hmvt : ‖Real.log (1 - t * z) - Real.log (1 - 0 * z)‖ ≤ (|z| / c) * ‖t - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (f := fun w : ℝ ↦ Real.log (1 - w * z))
          (fun u hu ↦ ?_) (fun u hu ↦ ?_) (convex_Icc 0 t)
          (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le)
        · have hu0 : 0 ≤ u := hu.1
          have hu1 : u ≤ 1 := hu.2.trans ht1
          have hpos : 0 < 1 - u * z := by nlinarith
          exact (((hasDerivAt_const u (1 : ℝ)).sub
            ((hasDerivAt_id u).mul_const z)).log hpos.ne').differentiableAt
        · have hu0 : 0 ≤ u := hu.1
          have hu1 : u ≤ 1 := hu.2.trans ht1
          have hge : c ≤ 1 - u * z := by nlinarith
          have hpos : 0 < 1 - u * z := lt_of_lt_of_le hc hge
          have hd : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w * z)) (-z / (1 - u * z)) u := by
            have h := ((hasDerivAt_const u (1 : ℝ)).sub
              ((hasDerivAt_id u).mul_const z)).log hpos.ne'
            refine h.congr_deriv ?_
            dsimp only [Pi.sub_apply, id_eq]
            ring
          rw [hd.deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
          exact div_le_div_of_nonneg_left (abs_nonneg z) hc hge
      simp only [sub_zero, zero_mul, Real.log_one, Real.norm_eq_abs, abs_of_pos ht0] at hmvt
      have hlog_nn : 0 ≤ (-Real.log t) ^ m :=
        pow_nonneg (neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)) m
      dsimp only [f2]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos ht0, abs_of_nonneg hlog_nn]
      calc (-Real.log t) ^ m * |Real.log (1 - t * z)| / t
          = (-Real.log t) ^ m * (|Real.log (1 - t * z)| / t) := by ring
        _ ≤ (-Real.log t) ^ m * (|z| / c) := by
            refine mul_le_mul_of_nonneg_left ?_ hlog_nn
            exact (div_le_iff₀ ht0).mpr (by simpa [mul_comm] using hmvt)
        _ = (|z| / c) * (-Real.log t) ^ m := by ring
  have hid_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∫ t : ℝ in ε..1, f1 t) =
        -((-Real.log ε) ^ (m + 1) * (-Real.log (1 - ε * z) / z)) +
          ((m + 1 : ℝ) / z) * ∫ t : ℝ in ε..1, f2 t := by
    intro ε hε
    have hibp_ε : (∫ t : ℝ in ε..1, (-Real.log t) ^ (m + 1) * (1 / (1 - t * z))) =
        (-Real.log 1) ^ (m + 1) * (-Real.log (1 - 1 * z) / z) -
          (-Real.log ε) ^ (m + 1) * (-Real.log (1 - ε * z) / z) -
          ∫ t : ℝ in ε..1,
            (-(m + 1 : ℝ) * (-Real.log t) ^ m / t) * (-Real.log (1 - t * z) / z) := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun t : ℝ ↦ (-Real.log t) ^ (m + 1))
        (v := fun t : ℝ ↦ -Real.log (1 - t * z) / z) ?_ ?_ ?_ ?_
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hε.1 (Set.uIcc_of_le hε.2.le ▸ ht).1
        have hd := (Real.hasDerivAt_log ht0.ne').neg.pow (m + 1)
        refine hd.congr_deriv ?_
        dsimp only [Pi.neg_apply]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      · intro t ht
        have ht0 : 0 ≤ t := le_trans hε.1.le (Set.uIcc_of_le hε.2.le ▸ ht).1
        have ht1 : t ≤ 1 := (Set.uIcc_of_le hε.2.le ▸ ht).2
        have h1 : min 1 (1 - z) ≤ 1 := min_le_left 1 (1 - z)
        have h2 : min 1 (1 - z) ≤ 1 - z := min_le_right 1 (1 - z)
        have hpos : 0 < 1 - t * z := by
          have hc : 0 < min 1 (1 - z) := lt_min zero_lt_one (sub_pos.mpr hz)
          nlinarith
        have hd := ((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_id t).mul_const z)).log hpos.ne' |>.neg.div_const z
        refine hd.congr_deriv ?_
        dsimp only [Pi.sub_apply, id_eq]
        field_simp [hz0, hpos.ne']
        ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hε.2.le]
        refine ContinuousOn.div (ContinuousOn.mul continuousOn_const
          ((Real.continuousOn_log.mono fun t ht ↦ by
            rcases ht with ⟨ht0, _⟩
            exact ne_of_gt (lt_of_lt_of_le hε.1 ht0)).neg.pow m))
          continuousOn_id fun t ht ↦ by
            rcases ht with ⟨ht0, _⟩
            exact ne_of_gt (lt_of_lt_of_le hε.1 ht0)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hε.2.le]
        refine ContinuousOn.div continuousOn_const
          (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
          fun t ht ↦ ?_
        rcases ht with ⟨ht0, ht1⟩
        have ht0' : 0 ≤ t := le_trans hε.1.le ht0
        have h1 : min 1 (1 - z) ≤ 1 := min_le_left 1 (1 - z)
        have h2 : min 1 (1 - z) ≤ 1 - z := min_le_right 1 (1 - z)
        have hpos : 0 < 1 - t * z := by
          have hc : 0 < min 1 (1 - z) := lt_min zero_lt_one (sub_pos.mpr hz)
          nlinarith
        linarith
    have h1 : (∫ t : ℝ in ε..1, f1 t) =
        ∫ t : ℝ in ε..1, (-Real.log t) ^ (m + 1) * (1 / (1 - t * z)) :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [f1, div_eq_mul_inv]
    have h2 : (∫ t : ℝ in ε..1,
        (-(m + 1 : ℝ) * (-Real.log t) ^ m / t) * (-Real.log (1 - t * z) / z)) =
        -((m + 1 : ℝ) / z) * ∫ t : ℝ in ε..1, f2 t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [f2]
      ring
    rw [h1, hibp_ε, h2]
    simp [sub_eq_add_neg]
  have htend_left : Tendsto (fun ε : ℝ ↦ ∫ t : ℝ in ε..1, f1 t) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in (0 : ℝ)..1, f1 t)) := by
    have hcont := intervalIntegral.continuousOn_primitive
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf1_int).congr_set_ae
        MeasureTheory.Ioc_ae_eq_Icc.symm)
    have hcont_at : ContinuousWithinAt (fun x ↦ ∫ t : ℝ in Set.Ioc 0 x, f1 t)
        (Set.Icc 0 1) 0 := hcont 0 ⟨le_rfl, zero_le_one⟩
    have heq : (fun ε : ℝ ↦ ∫ t : ℝ in ε..1, f1 t) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ (∫ t : ℝ in (0 : ℝ)..1, f1 t) - ∫ t : ℝ in Set.Ioc 0 ε, f1 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [← intervalIntegral.integral_of_le hε.1.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf1_int.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩))))
          (hf1_int.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩))))]
      ring
    rw [tendsto_congr' heq]
    have h0 : ∫ t : ℝ in Set.Ioc (0 : ℝ) 0, f1 t = 0 := by simp
    simpa [h0] using tendsto_const_nhds.sub
      (hcont_at.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self))
  have htend_right2 : Tendsto (fun ε : ℝ ↦ ∫ t : ℝ in ε..1, f2 t) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in (0 : ℝ)..1, f2 t)) := by
    have hcont := intervalIntegral.continuousOn_primitive
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf2_int).congr_set_ae
        MeasureTheory.Ioc_ae_eq_Icc.symm)
    have hcont_at : ContinuousWithinAt (fun x ↦ ∫ t : ℝ in Set.Ioc 0 x, f2 t)
        (Set.Icc 0 1) 0 := hcont 0 ⟨le_rfl, zero_le_one⟩
    have heq : (fun ε : ℝ ↦ ∫ t : ℝ in ε..1, f2 t) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ (∫ t : ℝ in (0 : ℝ)..1, f2 t) - ∫ t : ℝ in Set.Ioc 0 ε, f2 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [← intervalIntegral.integral_of_le hε.1.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf2_int.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩))))
          (hf2_int.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩))))]
      ring
    rw [tendsto_congr' heq]
    have h0 : ∫ t : ℝ in Set.Ioc (0 : ℝ) 0, f2 t = 0 := by simp
    simpa [h0] using tendsto_const_nhds.sub
      (hcont_at.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self))
  have htend_bdry : Tendsto
      (fun ε : ℝ ↦ -((-Real.log ε) ^ (m + 1) * (-Real.log (1 - ε * z) / z)))
      (𝓝[>] 0) (𝓝 0) := by
    let p : ℝ := (2 * ((m : ℝ) + 1))⁻¹
    have hp : 0 < p := by positivity
    let c : ℝ := min 1 (1 - z)
    have hc : 0 < c := lt_min zero_lt_one (sub_pos.mpr hz)
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖-((-Real.log ε) ^ (m + 1) * (-Real.log (1 - ε * z) / z))‖ ≤
          ((2 * ((m : ℝ) + 1)) ^ (m + 1) / c) * ε ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hε0 : 0 < ε := hε.1
      have hε1 : ε ≤ 1 := hε.2.le
      have hc1 : c ≤ 1 := min_le_left 1 (1 - z)
      have hc2 : c ≤ 1 - z := min_le_right 1 (1 - z)
      have hlog_nn : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
      have hlog_le : -Real.log ε ≤ (2 * ((m : ℝ) + 1)) * ε ^ (-p) := by
        have hm1 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
        have h1 : -Real.log ε = (2 * ((m : ℝ) + 1)) * Real.log (ε ^ (-p)) := by
          rw [Real.log_rpow hε0]
          dsimp only [p]
          field_simp [hm1]
        have h2 : Real.log (ε ^ (-p)) ≤ ε ^ (-p) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hε0 _)).trans
            (sub_le_self _ zero_le_one)
        rw [h1]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hmvt : ‖Real.log (1 - ε * z) - Real.log (1 - 0 * z)‖ ≤ (|z| / c) * ‖ε - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (f := fun w : ℝ ↦ Real.log (1 - w * z))
          (fun u hu ↦ ?_) (fun u hu ↦ ?_) (convex_Icc 0 ε)
          (Set.left_mem_Icc.mpr hε0.le) (Set.right_mem_Icc.mpr hε0.le)
        · have hu0 : 0 ≤ u := hu.1
          have hu1 : u ≤ 1 := hu.2.trans hε1
          have hpos : 0 < 1 - u * z := by nlinarith
          exact (((hasDerivAt_const u (1 : ℝ)).sub
            ((hasDerivAt_id u).mul_const z)).log hpos.ne').differentiableAt
        · have hu0 : 0 ≤ u := hu.1
          have hu1 : u ≤ 1 := hu.2.trans hε1
          have hge : c ≤ 1 - u * z := by nlinarith
          have hpos : 0 < 1 - u * z := lt_of_lt_of_le hc hge
          have hd : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w * z)) (-z / (1 - u * z)) u := by
            have h := ((hasDerivAt_const u (1 : ℝ)).sub
              ((hasDerivAt_id u).mul_const z)).log hpos.ne'
            refine h.congr_deriv ?_
            dsimp only [Pi.sub_apply, id_eq]
            ring
          rw [hd.deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
          exact div_le_div_of_nonneg_left (abs_nonneg z) hc hge
      simp only [sub_zero, zero_mul, Real.log_one, Real.norm_eq_abs, abs_of_pos hε0] at hmvt
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_neg, abs_pow, abs_of_nonneg hlog_nn]
      have hpow1 : (-Real.log ε) ^ (m + 1) ≤
          (2 * ((m : ℝ) + 1)) ^ (m + 1) * ε ^ (-(1 / 2 : ℝ)) := by
        calc (-Real.log ε) ^ (m + 1)
            ≤ ((2 * ((m : ℝ) + 1)) * ε ^ (-p)) ^ (m + 1) :=
              pow_le_pow_left₀ hlog_nn hlog_le (m + 1)
          _ = (2 * ((m : ℝ) + 1)) ^ (m + 1) * ε ^ (-(1 / 2 : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast (ε ^ (-p)) (m + 1), ← Real.rpow_mul hε0.le]
              congr 2
              have hm1 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
              dsimp only [p]
              push_cast
              field_simp [hm1]
      have hpow2 : |Real.log (1 - ε * z)| / |z| ≤ ε / c := by
        rw [div_le_div_iff₀ (abs_pos.mpr hz0) hc]
        have h1 : |Real.log (1 - ε * z)| * c ≤ (|z| / c * ε) * c :=
          mul_le_mul_of_nonneg_right hmvt hc.le
        have h2 : (|z| / c * ε) * c = ε * |z| := by field_simp [hc.ne']
        exact h1.trans_eq h2
      calc (-Real.log ε) ^ (m + 1) * (|Real.log (1 - ε * z)| / |z|)
          ≤ ((2 * ((m : ℝ) + 1)) ^ (m + 1) * ε ^ (-(1 / 2 : ℝ))) * (ε / c) :=
            mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
        _ = ((2 * ((m : ℝ) + 1)) ^ (m + 1) / c) * (ε ^ (-(1 / 2 : ℝ)) * ε) := by ring
        _ = ((2 * ((m : ℝ) + 1)) ^ (m + 1) / c) * ε ^ (1 / 2 : ℝ) := by
            congr 1
            conv_lhs => rhs; rw [← Real.rpow_one ε]
            rw [← Real.rpow_add hε0]
            norm_num
    have hrpow_tend : Tendsto (fun ε : ℝ ↦
        ((2 * ((m : ℝ) + 1)) ^ (m + 1) / c) * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (by right; norm_num)).tendsto
      have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      rw [h0] at h
      simpa using tendsto_const_nhds.mul (h.mono_left nhdsWithin_le_nhds)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_tend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  have htend_rhs : Tendsto
      (fun ε : ℝ ↦ -((-Real.log ε) ^ (m + 1) * (-Real.log (1 - ε * z) / z)) +
        ((m + 1 : ℝ) / z) * ∫ t : ℝ in ε..1, f2 t)
      (𝓝[>] 0) (𝓝 (0 + ((m + 1 : ℝ) / z) * ∫ t : ℝ in (0 : ℝ)..1, f2 t)) :=
    htend_bdry.add (tendsto_const_nhds.mul htend_right2)
  have heq_f : (fun ε : ℝ ↦ ∫ t : ℝ in ε..1, f1 t) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ -((-Real.log ε) ^ (m + 1) * (-Real.log (1 - ε * z) / z)) +
        ((m + 1 : ℝ) / z) * ∫ t : ℝ in ε..1, f2 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hid_eps ε hε
  simpa [polylogRealKernel, f1, f2] using
    tendsto_nhds_unique (htend_left.congr' heq_f) htend_rhs

private lemma integral_exp_neg_mul_kernel_re (m : ℕ) {x : ℝ} (hx : |x| < 2 * Real.pi) :
    (∫ s : ℝ in (0 : ℝ)..x,
        Real.exp (-s) * (polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) (s : ℂ)).re) =
      (1 - Real.exp (-x)) *
        (polyBernoulliAnalyticKernel ((m + 2 : ℕ) : ℤ) (x : ℂ)).re := by
  let k : ℤ := ((m + 1 : ℕ) : ℤ)
  have hk1 : ((m + 2 : ℕ) : ℤ) = k + 1 := by omega
  rw [hk1]
  let G : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) * (polyBernoulliAnalyticKernel (k + 1) (u : ℂ)).re
  have hG0 : G 0 = 0 := by simp [G]
  have hftc : (∫ s : ℝ in (0 : ℝ)..x,
      Real.exp (-s) * (polyBernoulliAnalyticKernel k (s : ℂ)).re) = G x - G 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro u hu
      have hu_abs : |u| < 2 * Real.pi := by
        rcases le_total 0 x with hx0 | hx0
        · rw [Set.uIcc_of_le hx0] at hu
          rw [abs_of_nonneg hu.1]
          exact lt_of_le_of_lt hu.2 (by rwa [abs_of_nonneg hx0] at hx)
        · rw [Set.uIcc_of_ge hx0] at hu
          rw [abs_of_nonpos hu.2]
          have hx' : -x < 2 * Real.pi := by rwa [abs_of_nonpos hx0] at hx
          linarith [hu.1]
      have hu_ball : ‖(u : ℂ)‖ < 2 * Real.pi := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hu_abs
      have hcd := hasDerivAt_one_sub_exp_neg_mul_polyBernoulliAnalyticKernel k hu_ball
      have hre : HasDerivAt G
          (Complex.reCLM (Complex.exp (-(u : ℂ)) * polyBernoulliAnalyticKernel k (u : ℂ))) u := by
        have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcd.comp_ofReal
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w : ℝ ↦ ?_)
        dsimp only [Function.comp_def, G, Complex.reCLM_apply]
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.re_ofReal_mul]
      refine hre.congr_deriv ?_
      dsimp only [Complex.reCLM_apply]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul (Real.continuous_exp.comp continuous_neg).continuousOn ?_
      refine Complex.continuous_re.continuousOn.comp
        ((differentiableOn_polyBernoulliAnalyticKernel k).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun u hu ↦ ?_)
        (Set.mapsTo_univ _ _)
      have hu_abs : |u| < 2 * Real.pi := by
        rcases le_total 0 x with hx0 | hx0
        · rw [Set.uIcc_of_le hx0] at hu
          rw [abs_of_nonneg hu.1]
          exact lt_of_le_of_lt hu.2 (by rwa [abs_of_nonneg hx0] at hx)
        · rw [Set.uIcc_of_ge hx0] at hu
          rw [abs_of_nonpos hu.2]
          have hx' : -x < 2 * Real.pi := by rwa [abs_of_nonpos hx0] at hx
          linarith [hu.1]
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hu_abs
  rw [hftc, hG0, sub_zero]

private lemma intervalIntegral_congr_uIoc_ne_zero {f g : ℝ → ℝ} {x : ℝ}
    (hx : |x| < 2 * Real.pi)
    (h : ∀ u : ℝ, u ≠ 0 → |u| < 2 * Real.pi → f u = g u) :
    (∫ u : ℝ in (0 : ℝ)..x, f u) = ∫ u : ℝ in (0 : ℝ)..x, g u := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with u hu0 hu_mem
  have hu_abs : |u| < 2 * Real.pi := by
    rw [Set.uIoc_eq_union] at hu_mem
    rcases hu_mem with hu_mem | hu_mem
    · have hx_nonneg : 0 ≤ x := hu_mem.1.le.trans hu_mem.2
      rw [abs_of_pos hu_mem.1]
      exact lt_of_le_of_lt hu_mem.2 (by rwa [abs_of_nonneg hx_nonneg] at hx)
    · have hx_nonpos : x ≤ 0 := hu_mem.1.le.trans hu_mem.2
      rw [abs_of_nonpos hu_mem.2]
      have hx' : -x < 2 * Real.pi := by rwa [abs_of_nonpos hx_nonpos] at hx
      linarith [hu_mem.1]
  exact h u hu0 hu_abs

private lemma eval_polylogRealKernel (m : ℕ) {s : ℝ} (hs0 : s ≠ 0) (hs : |s| < 2 * Real.pi) :
    polylogRealKernel m (1 - Real.exp (-s)) =
      (m.factorial : ℝ) * (polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) (s : ℂ)).re := by
  induction m generalizing s with
  | zero =>
    have hs_ball : ‖(s : ℂ)‖ < 2 * Real.pi := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hs
    have hk0 : (1 - Complex.exp (-(s : ℂ))) * polyBernoulliAnalyticKernel 1 (s : ℂ) = (s : ℂ) := by
      rw [polyBernoulliAnalyticKernel_one,
        Bernoulli.bernoulliGenKernel_of_ne_zero 1 (Complex.ofReal_ne_zero.mpr hs0), one_mul]
      have hexp : Complex.exp (s : ℂ) - 1 ≠ 0 :=
        Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi (Complex.ofReal_ne_zero.mpr hs0) hs_ball
      rw [Complex.exp_neg]
      field_simp [hexp, Complex.exp_ne_zero (s : ℂ)]
    have hk0_re := congrArg Complex.re hk0
    have hre1 : ((1 - Complex.exp (-(s : ℂ))) * polyBernoulliAnalyticKernel 1 (s : ℂ)).re =
        (1 - Real.exp (-s)) * (polyBernoulliAnalyticKernel 1 (s : ℂ)).re := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.re_ofReal_mul]
    rw [hre1, Complex.ofReal_re] at hk0_re
    have h1s_ne : 1 - Real.exp (-s) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hs0 (by linarith [(Real.exp_eq_one_iff _).mp h.symm])
    have hker_re : (polyBernoulliAnalyticKernel 1 (s : ℂ)).re = s / (1 - Real.exp (-s)) :=
      eq_div_of_mul_eq h1s_ne (by linarith)
    have h1_eq : ((0 + 1 : ℕ) : ℤ) = 1 := rfl
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, h1_eq, hker_re]
    dsimp only [polylogRealKernel]
    simp only [pow_zero]
    let z : ℝ := 1 - Real.exp (-s)
    have hz_lt : z < 1 := by dsimp only [z]; linarith [Real.exp_pos (-s)]
    have hftc : (∫ t : ℝ in (0 : ℝ)..1, 1 / (1 - t * z)) =
        (-Real.log (1 - 1 * z) / z) - (-Real.log (1 - 0 * z) / z) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun t : ℝ ↦ -Real.log (1 - t * z) / z) ?_ ?_
      · intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        rcases ht with ⟨ht0, ht1⟩
        have hpos : 0 < 1 - t * z := by
          dsimp only [z]
          exact lt_of_lt_of_le (one_sub_mul_one_sub_exp_neg_pos ht0 ht1).2
            (one_sub_mul_one_sub_exp_neg_pos ht0 ht1).1
        have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u * z) (-z) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const z)
          refine h.congr_deriv ?_
          ring
        have hd2 := ((hd1.log hpos.ne').neg).div_const z
        have hz_ne' : z ≠ 0 := h1s_ne
        refine hd2.congr_deriv ?_
        field_simp [hz_ne']
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (by simpa using polylogRealKernel_integrableOn (m := 0) hz_lt)
    rw [hftc, one_mul]
    have h1z : 1 - z = Real.exp (-s) := by dsimp only [z]; ring
    rw [h1z, Real.log_exp]
    simp [z]
  | succ m ih =>
    let z : ℝ := 1 - Real.exp (-s)
    have hz_ne : z ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hs0 (by linarith [(Real.exp_eq_one_iff _).mp h.symm])
    have hz_lt : z < 1 := by dsimp only [z]; linarith [Real.exp_pos (-s)]
    rw [polylogRealKernel_succ_eq m hz_ne hz_lt, fubini_polylog_integral m s]
    have hint_eq :
        (∫ u : ℝ in (0 : ℝ)..s, Real.exp (-u) * polylogRealKernel m (1 - Real.exp (-u))) =
        (m.factorial : ℝ) *
          ∫ u : ℝ in (0 : ℝ)..s,
            Real.exp (-u) * (polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) (u : ℂ)).re := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral_congr_uIoc_ne_zero hs fun u hu0 hu_abs ↦ ?_
      rw [ih hu0 hu_abs]
      ring
    rw [hint_eq, integral_exp_neg_mul_kernel_re m hs]
    have hm2 : ((m + 1 + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := rfl
    rw [hm2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    push_cast
    field_simp [hz_ne]
    dsimp only [z]

private lemma polylog_neg_nat_one_sub_exp_neg (r : ℕ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    TauCeti.Polylog.polylog (-(r : ℤ)) (1 - Complex.exp (-z)) =
      (1 - Complex.exp (-z)) * polyBernoulliAnalyticKernel (-(r : ℤ)) z := by
  induction r generalizing z with
  | zero =>
    have h0 : (-(0 : ℕ) : ℤ) = 0 := rfl
    rw [h0, TauCeti.Polylog.polylog_zero_weight, polyBernoulliAnalyticKernel_zero]
    rw [sub_sub_cancel, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero z]
  | succ r ih =>
    rw [TauCeti.Polylog.polylog_neg_nat_succ r (1 - Complex.exp (-z))]
    have h1exp_ne : 1 - Complex.exp (-z) ≠ 1 := by
      intro h
      have h0 : Complex.exp (-z) = 0 := by linear_combination -h
      exact Complex.exp_ne_zero (-z) h0
    have hd_poly : HasDerivAt (TauCeti.Polylog.polylog (-(r : ℤ)))
        (deriv (TauCeti.Polylog.polylog (-(r : ℤ))) (1 - Complex.exp (-z)))
        (1 - Complex.exp (-z)) :=
      (TauCeti.Polylog.analyticAt_polylog_neg_nat r h1exp_ne).differentiableAt.hasDerivAt
    have hd_arg : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (-w)) (Complex.exp (-z)) z := by
      have h := (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_neg z).cexp
      refine h.congr_deriv ?_
      ring
    have hd_comp := hd_poly.comp z hd_arg
    have hneg_eq : (-((r + 1 : ℕ) : ℤ)) + 1 = -(r : ℤ) := by omega
    have hd_ker := hasDerivAt_one_sub_exp_neg_mul_polyBernoulliAnalyticKernel
      (-((r + 1 : ℕ) : ℤ)) hz
    rw [hneg_eq] at hd_ker
    have hev : (fun w : ℂ ↦ TauCeti.Polylog.polylog (-(r : ℤ)) (1 - Complex.exp (-w))) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (1 - Complex.exp (-w)) * polyBernoulliAnalyticKernel (-(r : ℤ)) w := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := 2 * Real.pi)).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
      exact ih (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hd_comp' := hd_ker.congr_of_eventuallyEq hev
    have hderiv_eq := hd_comp.unique hd_comp'
    have hderiv_val : deriv (TauCeti.Polylog.polylog (-(r : ℤ))) (1 - Complex.exp (-z)) =
        polyBernoulliAnalyticKernel (-((r + 1 : ℕ) : ℤ)) z :=
      mul_right_cancel₀ (Complex.exp_ne_zero (-z))
        (by simpa [mul_comm] using hderiv_eq)
    rw [hderiv_val]

/-- Bridge identity connecting `TauCeti.Polylog.polylog` and `polyBernoulliAnalyticKernel`:
for every $k \in \mathbb{Z}$ and $x \in \mathbb{R}$ with $\lvert x \rvert < 2\pi$,
$\mathrm{Li}_k(1 - e^{-x}) = (1 - e^{-x}) F_k(x)$. -/
theorem polylog_one_sub_exp_neg_of_abs_lt (k : ℤ) {x : ℝ} (hx : |x| < 2 * Real.pi) :
    TauCeti.Polylog.polylog k (1 - Complex.exp (-(x : ℂ))) =
      (1 - Complex.exp (-(x : ℂ))) * polyBernoulliAnalyticKernel k (x : ℂ) := by
  have hx_ball : ‖(x : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  cases k with
  | negSucc r =>
    have hneg : Int.negSucc r = -((r + 1 : ℕ) : ℤ) := rfl
    rw [hneg]
    exact polylog_neg_nat_one_sub_exp_neg (r + 1) hx_ball
  | ofNat m =>
    cases m with
    | zero =>
      have h0 : (Int.ofNat 0 : ℤ) = -(0 : ℕ) := rfl
      rw [h0]
      exact polylog_neg_nat_one_sub_exp_neg 0 hx_ball
    | succ m =>
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · cases m with
        | zero =>
          have h1 : (Int.ofNat 1 : ℤ) = 1 := rfl
          have hlog : -Complex.log (1 - (1 - Complex.exp (-(x : ℂ)))) = (x : ℂ) := by
            rw [sub_sub_cancel, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
              ← Complex.ofReal_log (Real.exp_pos (-x)).le, Real.log_exp, Complex.ofReal_neg,
              neg_neg]
          rw [h1, TauCeti.Polylog.polylog_one, hlog, polyBernoulliAnalyticKernel_one,
            Bernoulli.bernoulliGenKernel_of_ne_zero 1 (Complex.ofReal_ne_zero.mpr hx0), one_mul]
          have hexp : Complex.exp (x : ℂ) - 1 ≠ 0 :=
            Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi
              (Complex.ofReal_ne_zero.mpr hx0) hx_ball
          rw [Complex.exp_neg]
          field_simp [hexp, Complex.exp_ne_zero (x : ℂ)]
        | succ m =>
          have hm2 : (Int.ofNat (m + 2) : ℤ) = ((m + 2 : ℕ) : ℤ) := rfl
          rw [hm2, TauCeti.Polylog.polylog_nat_add_two]
          have hint : (∫ t : ℝ in (0 : ℝ)..1,
              ((-Real.log t : ℝ) : ℂ) ^ m *
                (-Complex.log (1 - (t : ℂ) * (1 - Complex.exp (-(x : ℂ))))) / (t : ℂ)) =
              ((∫ t : ℝ in (0 : ℝ)..1,
                (-Real.log t) ^ m * (-Real.log (1 - t * (1 - Real.exp (-x)))) / t : ℝ) : ℂ) := by
            rw [← intervalIntegral.integral_ofReal]
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_le zero_le_one] at ht
            rcases ht with ⟨ht0, ht1⟩
            have hpos : 0 < 1 - t * (1 - Real.exp (-x)) :=
              lt_of_lt_of_le (one_sub_mul_one_sub_exp_neg_pos ht0 ht1).2
                (one_sub_mul_one_sub_exp_neg_pos ht0 ht1).1
            have harg : (1 : ℂ) - (t : ℂ) * (1 - Complex.exp (-(x : ℂ))) =
                ((1 - t * (1 - Real.exp (-x)) : ℝ) : ℂ) := by
              push_cast
              rfl
            rw [harg, ← Complex.ofReal_log hpos.le]
            push_cast
            rfl
          rw [hint, fubini_polylog_integral m x]
          have hint_eq : (∫ u : ℝ in (0 : ℝ)..x,
              Real.exp (-u) * polylogRealKernel m (1 - Real.exp (-u))) =
              (m.factorial : ℝ) *
                ∫ u : ℝ in (0 : ℝ)..x,
                  Real.exp (-u) * (polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) (u : ℂ)).re := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral_congr_uIoc_ne_zero hx fun u hu0 hu_abs ↦ ?_
            rw [eval_polylogRealKernel m hu0 hu_abs]
            ring
          rw [hint_eq, integral_exp_neg_mul_kernel_re m hx]
          have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hre_ker : (((polyBernoulliAnalyticKernel ((m + 2 : ℕ) : ℤ) (x : ℂ)).re : ℝ) : ℂ) =
              polyBernoulliAnalyticKernel ((m + 2 : ℕ) : ℤ) (x : ℂ) :=
            ofReal_re_polyBernoulliAnalyticKernel ((m + 2 : ℕ) : ℤ) hx
          have hm2' : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := rfl
          rw [hm2'] at hre_ker
          push_cast
          rw [hre_ker]
          field_simp [hmf]

/-! ### Generating Series `(*)` and Iterated Integrals for $B_n^{(k)}$ -/

/-- Equation `(*)` (complex form): for every $k \in \mathbb{Z}$ and nonzero $x \in \mathbb{R}$
with $\lvert x \rvert < 2\pi$,
$\sum_{n=0}^{\infty} B_n^{(k)} \frac{x^n}{n!} = \frac{\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}}$. -/
theorem hasSum_polyBernoulli_eq_star (k : ℤ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ (Bernoulli.intPolyBernoulli k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ))
      (TauCeti.Polylog.polylog k (1 - Complex.exp (-(x : ℂ))) /
        (1 - Complex.exp (-(x : ℂ)))) := by
  have hx_ball : ‖(x : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have h1x : 1 - Complex.exp (-(x : ℂ)) ≠ 0 := by
    intro h
    have hexp1 : Complex.exp (-(x : ℂ)) = 1 := by linear_combination -h
    have hexp_sub : Complex.exp (-(x : ℂ)) - 1 = 0 := sub_eq_zero.mpr hexp1
    exact Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx0)) (by simpa using hx_ball) hexp_sub
  rw [polylog_one_sub_exp_neg_of_abs_lt k hx, mul_div_cancel_left₀ _ h1x]
  exact hasSum_polyBernoulliAnalyticKernel k hx_ball

/-- Equation `(*)` (real form): for every $k \in \mathbb{Z}$ and nonzero $x \in \mathbb{R}$
with $\lvert x \rvert < 2\pi$,
$\sum_{n=0}^{\infty} B_n^{(k)} \frac{x^n}{n!} =
\frac{\mathrm{Re}\,\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}}$. -/
theorem hasSum_re_polyBernoulli_eq_star
    (k : ℤ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ (Bernoulli.intPolyBernoulli k n : ℝ) * x ^ n / (n.factorial : ℝ))
      ((TauCeti.Polylog.polylog k (1 - Complex.exp (-(x : ℂ)))).re /
        (1 - Real.exp (-x))) := by
  have h1x : 1 - Real.exp (-x) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hx0 (by linarith [(Real.exp_eq_one_iff _).mp h.symm])
  have hre : (TauCeti.Polylog.polylog k (1 - Complex.exp (-(x : ℂ)))).re =
      (1 - Real.exp (-x)) * (polyBernoulliAnalyticKernel k (x : ℂ)).re := by
    have hmul : (1 - Complex.exp (-(x : ℂ))) * polyBernoulliAnalyticKernel k (x : ℂ) =
        (((1 - Real.exp (-x) : ℝ) : ℂ)) * polyBernoulliAnalyticKernel k (x : ℂ) := by
      push_cast
      rfl
    rw [polylog_one_sub_exp_neg_of_abs_lt k hx, hmul, Complex.re_ofReal_mul]
  rw [hre, mul_div_cancel_left₀ _ h1x]
  exact hasSum_re_polyBernoulliAnalyticKernel k hx

/-- Recursive inner integral operator for the Section 1 iterated-integral representation of
positive-order poly-Bernoulli numbers: $J_0(t) = \frac{t}{e^t - 1}$ and
$J_{m+1}(t) = \frac{1}{e^t - 1} \int_0^t J_m(u) \, du$. -/
noncomputable def polyBernoulliInnerIntegral : ℕ → ℝ → ℝ
  | 0, t => t / (Real.exp t - 1)
  | m + 1, t => (Real.exp t - 1)⁻¹ * ∫ u : ℝ in (0 : ℝ)..t, polyBernoulliInnerIntegral m u

/-- Iterated integral formula $e^t \frac{1}{e^t - 1} \int_0^t \frac{1}{e^u - 1} \cdots
\int_0^v \frac{w}{e^w - 1} \, dw \cdots du$ for positive integer order $k \ge 1$
(Section 1, lines 142–147). -/
noncomputable def polyBernoulliIterIntegral : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, t => Real.exp t * polyBernoulliInnerIntegral m t

private lemma polyBernoulliInnerIntegral_eq_exp_neg_mul_re
    (m : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    polyBernoulliInnerIntegral m t =
      Real.exp (-t) * (polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) (t : ℂ)).re := by
  induction m generalizing t with
  | zero =>
    have ht_ball : ‖(t : ℂ)‖ < 2 * Real.pi := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using ht
    have hk0 : (1 - Complex.exp (-(t : ℂ))) * polyBernoulliAnalyticKernel 1 (t : ℂ) = (t : ℂ) := by
      rw [polyBernoulliAnalyticKernel_one,
        Bernoulli.bernoulliGenKernel_of_ne_zero 1 (Complex.ofReal_ne_zero.mpr ht0), one_mul]
      have hexp : Complex.exp (t : ℂ) - 1 ≠ 0 :=
        Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi (Complex.ofReal_ne_zero.mpr ht0) ht_ball
      rw [Complex.exp_neg]
      field_simp [hexp, Complex.exp_ne_zero (t : ℂ)]
    have hk0_re := congrArg Complex.re hk0
    have hre1 : ((1 - Complex.exp (-(t : ℂ))) * polyBernoulliAnalyticKernel 1 (t : ℂ)).re =
        (1 - Real.exp (-t)) * (polyBernoulliAnalyticKernel 1 (t : ℂ)).re := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.re_ofReal_mul]
    rw [hre1, Complex.ofReal_re] at hk0_re
    have h1t_ne : 1 - Real.exp (-t) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ ht0 (by linarith [(Real.exp_eq_one_iff _).mp h.symm])
    have het_ne : Real.exp t - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ ht0 ((Real.exp_eq_one_iff _).mp h)
    have hker_re : (polyBernoulliAnalyticKernel 1 (t : ℂ)).re = t / (1 - Real.exp (-t)) :=
      eq_div_of_mul_eq h1t_ne (by linarith)
    have h0_eq : ((0 + 1 : ℕ) : ℤ) = 1 := rfl
    rw [polyBernoulliInnerIntegral, h0_eq, hker_re, Real.exp_neg]
    field_simp [het_ne, Real.exp_ne_zero t]
  | succ m ih =>
    rw [polyBernoulliInnerIntegral]
    have hint : (∫ u : ℝ in (0 : ℝ)..t, polyBernoulliInnerIntegral m u) =
        ∫ u : ℝ in (0 : ℝ)..t,
          Real.exp (-u) * (polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) (u : ℂ)).re :=
      intervalIntegral_congr_uIoc_ne_zero ht fun u hu0 hu_abs ↦ ih hu0 hu_abs
    rw [hint, integral_exp_neg_mul_kernel_re m ht]
    have het_ne : Real.exp t - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ ht0 ((Real.exp_eq_one_iff _).mp h)
    rw [Real.exp_neg]
    field_simp [het_ne, Real.exp_ne_zero t]

/-- Evaluation of `polyBernoulliIterIntegral (m + 1) t` as the real generating kernel
$\mathrm{Re} F_{m+1}(t)$ on $0 < \lvert t \rvert < 2\pi$. -/
theorem polyBernoulliIterIntegral_eq_kernel_re
    (m : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    polyBernoulliIterIntegral (m + 1) t =
      (polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) (t : ℂ)).re := by
  rw [polyBernoulliIterIntegral, polyBernoulliInnerIntegral_eq_exp_neg_mul_re m ht0 ht,
    ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Section 1 iterated-integral identity: for every positive order $k = m + 1 \ge 1$ and
nonzero $t \in (-2\pi, 2\pi)$,
$\sum_{n=0}^{\infty} B_n^{(m+1)} \frac{t^n}{n!} =
e^t \frac{1}{e^t - 1} \int_0^t \frac{1}{e^u - 1} \cdots \int_0^v \frac{w}{e^w - 1}
\, dw \cdots du$. -/
theorem hasSum_polyBernoulliIterIntegral
    (m : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦
        (Bernoulli.intPolyBernoulli ((m + 1 : ℕ) : ℤ) n : ℝ) * t ^ n / (n.factorial : ℝ))
      (polyBernoulliIterIntegral (m + 1) t) := by
  rw [polyBernoulliIterIntegral_eq_kernel_re m ht0 ht]
  exact hasSum_re_polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) ht

/-- Equality between the iterated-integral representation `polyBernoulliIterIntegral (m + 1) t`
and $\frac{\mathrm{Re}\,\mathrm{Li}_{m+1}(1 - e^{-t})}{1 - e^{-t}}$ for
$0 < \lvert t \rvert < 2\pi$. -/
theorem polyBernoulliIterIntegral_eq_polylog
    (m : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    polyBernoulliIterIntegral (m + 1) t =
      (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ) (1 - Complex.exp (-(t : ℂ)))).re /
        (1 - Real.exp (-t)) :=
  (hasSum_polyBernoulliIterIntegral m ht0 ht).unique
    (hasSum_re_polyBernoulli_eq_star ((m + 1 : ℕ) : ℤ) ht0 ht)

/-! ### Definition 1 (Equation `(4)`) and Definition 2 (Equations `(8)`–`(10)`) -/

private lemma hasSum_cauchy_product_div_factorial
    {f g : ℕ → ℝ} {S T : ℝ}
    (hf_norm : Summable (fun n : ℕ ↦ ‖f n / (n.factorial : ℝ)‖))
    (hg_norm : Summable (fun n : ℕ ↦ ‖g n / (n.factorial : ℝ)‖))
    (hf : HasSum (fun n : ℕ ↦ f n / (n.factorial : ℝ)) S)
    (hg : HasSum (fun n : ℕ ↦ g n / (n.factorial : ℝ)) T) :
    HasSum
      (fun n : ℕ ↦
        (∑ m ∈ range (n + 1), (n.choose m : ℝ) * f m * g (n - m)) / (n.factorial : ℝ))
      (S * T) := by
  have hmul := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf.tsum_eq, hg.tsum_eq] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hnat : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmn
  have hq : ((n.choose m : ℕ) : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hnat
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hch0 : ((n.choose m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hmn)
  rw [← hq]
  field_simp [hm0, hnm0, hch0]

private lemma hasSum_cauchy_product_div_factorial_complex
    {f g : ℕ → ℂ} {S T : ℂ}
    (hf_norm : Summable (fun n : ℕ ↦ ‖f n / (n.factorial : ℂ)‖))
    (hg_norm : Summable (fun n : ℕ ↦ ‖g n / (n.factorial : ℂ)‖))
    (hf : HasSum (fun n : ℕ ↦ f n / (n.factorial : ℂ)) S)
    (hg : HasSum (fun n : ℕ ↦ g n / (n.factorial : ℂ)) T) :
    HasSum
      (fun n : ℕ ↦
        (∑ m ∈ range (n + 1), (n.choose m : ℂ) * f m * g (n - m)) / (n.factorial : ℂ))
      (S * T) := by
  have hmul := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf.tsum_eq, hg.tsum_eq] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hnat : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmn
  have hq : ((n.choose m : ℕ) : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast hnat
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : ((n - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hch0 : ((n.choose m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hmn)
  rw [← hq]
  field_simp [hm0, hnm0, hch0]

private lemma summable_norm_div_factorial_real (u : ℝ) :
    Summable (fun n : ℕ ↦ ‖u ^ n / (n.factorial : ℝ)‖) := by
  refine (Real.summable_pow_div_factorial |u|).congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]

private lemma summable_norm_div_factorial_complex (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖z ^ n / (n.factorial : ℂ)‖) := by
  refine (Real.summable_pow_div_factorial ‖z‖).congr fun n ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

private lemma summable_norm_re_polyBernoulliAnalyticKernel
    (k : ℤ) {x : ℝ} (hx : |x| < 2 * Real.pi) :
    Summable (fun n : ℕ ↦
      ‖(Bernoulli.intPolyBernoulli k n : ℝ) * x ^ n / (n.factorial : ℝ)‖) := by
  have hx_ball : ‖(x : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  refine (summable_norm_polyBernoulliAnalyticKernel k hx_ball).congr fun n ↦ ?_
  have hreal : (Bernoulli.intPolyBernoulli k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) =
      (((Bernoulli.intPolyBernoulli k n : ℝ) * x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.norm_real]

/-- Definition 1, Equation `(4)` (real form): for every $k \in \mathbb{Z}$, $t \in \mathbb{R}$,
and nonzero $x \in (-2\pi, 2\pi)$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(t)}{n!} x^n =
\frac{\mathrm{Re}\,\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}} e^{xt}$. -/
theorem def1_hasSum_polyBernoulliFun
    (k : ℤ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦ polyBernoulliFun k n t * x ^ n / (n.factorial : ℝ))
      (((TauCeti.Polylog.polylog k (1 - Complex.exp (-(x : ℂ)))).re /
        (1 - Real.exp (-x))) * Real.exp (x * t)) := by
  have hexp : HasSum (fun n : ℕ ↦ (x * t) ^ n / (n.factorial : ℝ)) (Real.exp (x * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x * t)
  have hprod := hasSum_cauchy_product_div_factorial
    (summable_norm_re_polyBernoulliAnalyticKernel k hx)
    (summable_norm_div_factorial_real (x * t))
    (hasSum_re_polyBernoulli_eq_star k hx0 hx)
    hexp
  refine hprod.congr_fun fun n ↦ ?_
  rw [polyBernoulliFun_eq_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpow_x : x ^ n = x ^ m * x ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [mul_pow, hpow_x]
  ring

/-- Definition 1, Equation `(4)` (complex form): for every $k \in \mathbb{Z}$, $t \in \mathbb{R}$,
and nonzero $x \in (-2\pi, 2\pi)$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(t)}{n!} x^n =
\frac{\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}} e^{xt}$. -/
theorem def1_hasSum_polyBernoulliFun_complex
    (k : ℤ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦ (polyBernoulliFun k n t : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ))
      ((TauCeti.Polylog.polylog k (1 - Complex.exp (-(x : ℂ))) /
        (1 - Complex.exp (-(x : ℂ)))) * Complex.exp ((x : ℂ) * (t : ℂ))) := by
  have hx_ball : ‖(x : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hexp : HasSum (fun n : ℕ ↦ ((x : ℂ) * (t : ℂ)) ^ n / (n.factorial : ℂ))
      (Complex.exp ((x : ℂ) * (t : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((x : ℂ) * (t : ℂ))
  have hprod := hasSum_cauchy_product_div_factorial_complex
    (summable_norm_polyBernoulliAnalyticKernel k hx_ball)
    (summable_norm_div_factorial_complex ((x : ℂ) * (t : ℂ)))
    (hasSum_polyBernoulli_eq_star k hx0 hx)
    hexp
  refine hprod.congr_fun fun n ↦ ?_
  rw [polyBernoulliFun_eq_sum]
  push_cast
  rw [Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpow_x : (x : ℂ) ^ n = (x : ℂ) ^ m * (x : ℂ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [mul_pow, hpow_x]
  ring

private lemma hasSum_genPolyBernoulliFun_kernel
    (k : ℤ) (x a b c : ℝ) {t : ℝ} (ht : |t * (Real.log a + Real.log b)| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ genPolyBernoulliFun k n x a b c * t ^ n / (n.factorial : ℝ))
      ((polyBernoulliAnalyticKernel k ((t * (Real.log a + Real.log b) : ℝ) : ℂ)).re *
        Real.exp ((x * Real.log c - Real.log b) * t)) := by
  have hexp : HasSum (fun n : ℕ ↦ ((x * Real.log c - Real.log b) * t) ^ n / (n.factorial : ℝ))
      (Real.exp ((x * Real.log c - Real.log b) * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hprod := hasSum_cauchy_product_div_factorial
    (summable_norm_re_polyBernoulliAnalyticKernel k ht)
    (summable_norm_div_factorial_real ((x * Real.log c - Real.log b) * t))
    (hasSum_re_polyBernoulliAnalyticKernel k ht)
    hexp
  refine hprod.congr_fun fun n ↦ ?_
  rw [genPolyBernoulliFun_eq_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpow_t : t ^ n = t ^ m * t ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [mul_pow, mul_pow, hpow_t]
  ring

private lemma hasSum_genPolyBernoulliFun_complex_kernel
    (k : ℤ) (x a b c : ℝ) {t : ℝ} (ht : |t * (Real.log a + Real.log b)| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ (genPolyBernoulliFun k n x a b c : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ))
      (polyBernoulliAnalyticKernel k ((t * (Real.log a + Real.log b) : ℝ) : ℂ) *
        Complex.exp ((((x * Real.log c - Real.log b) * t : ℝ) : ℂ))) := by
  have hu_ball : ‖((t * (Real.log a + Real.log b) : ℝ) : ℂ)‖ < 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hexp : HasSum
      (fun n : ℕ ↦ ((((x * Real.log c - Real.log b) * t : ℝ) : ℂ)) ^ n / (n.factorial : ℂ))
      (Complex.exp ((((x * Real.log c - Real.log b) * t : ℝ) : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hprod := hasSum_cauchy_product_div_factorial_complex
    (summable_norm_polyBernoulliAnalyticKernel k hu_ball)
    (summable_norm_div_factorial_complex _)
    (hasSum_polyBernoulliAnalyticKernel k hu_ball)
    hexp
  refine hprod.congr_fun fun n ↦ ?_
  rw [genPolyBernoulliFun_eq_sum]
  push_cast
  rw [Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpow_t : (t : ℂ) ^ n = (t : ℂ) ^ m * (t : ℂ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [mul_pow, mul_pow, hpow_t]
  ring

private lemma log_add_log_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1) :
    Real.log a + Real.log b ≠ 0 := by
  rw [← Real.log_mul ha.ne' hb.ne']
  exact Real.log_ne_zero_of_pos_of_ne_one (mul_pos ha hb) hab1

private lemma abs_mul_log_add_log_lt {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1)
    (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    |t * (Real.log a + Real.log b)| < 2 * Real.pi := by
  have hlog_ne : Real.log a + Real.log b ≠ 0 := log_add_log_ne_zero ha hb hab1
  rw [abs_mul]
  exact (lt_div_iff₀ (abs_pos.mpr hlog_ne)).mp ht

private lemma kernel_eq_polylog_gen {k : ℤ} {x a b c t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab1 : a * b ≠ 1)
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    polyBernoulliAnalyticKernel k ((t * (Real.log a + Real.log b) : ℝ) : ℂ) *
        Complex.exp ((((x * Real.log c - Real.log b) * t : ℝ) : ℂ)) =
      (TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ))) /
        (((b : ℝ) : ℂ) ^ (t : ℂ) - ((a : ℝ) : ℂ) ^ (-(t : ℂ)))) *
        ((c : ℝ) : ℂ) ^ ((x : ℂ) * (t : ℂ)) := by
  let u : ℝ := t * (Real.log a + Real.log b)
  have hu0 : u ≠ 0 := mul_ne_zero ht0 (log_add_log_ne_zero ha hb hab1)
  have hu : |u| < 2 * Real.pi := abs_mul_log_add_log_lt ha hb hab1 ht
  have hu_ball : ‖(u : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hu
  have h1u : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := by
    intro h
    have hexp1 : Complex.exp (-(u : ℂ)) = 1 := by linear_combination -h
    have hexp_sub : Complex.exp (-(u : ℂ)) - 1 = 0 := sub_eq_zero.mpr hexp1
    exact Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu0)) (by simpa using hu_ball) hexp_sub
  have hab_pow : ((a * b : ℝ) : ℂ) ^ (-(t : ℂ)) = Complex.exp (-(u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne'),
      ← Complex.ofReal_log (mul_pos ha hb).le, Real.log_mul ha.ne' hb.ne']
    congr 1
    dsimp only [u]
    push_cast
    ring
  have hb_pow : ((b : ℝ) : ℂ) ^ (t : ℂ) = Complex.exp ((t : ℂ) * (Real.log b : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
      ← Complex.ofReal_log hb.le, mul_comm]
  have ha_pow : ((a : ℝ) : ℂ) ^ (-(t : ℂ)) =
      Complex.exp ((t : ℂ) * (Real.log b : ℂ)) * Complex.exp (-(u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
      ← Complex.ofReal_log ha.le, ← Complex.exp_add]
    congr 1
    dsimp only [u]
    push_cast
    ring
  have hc_pow : ((c : ℝ) : ℂ) ^ ((x : ℂ) * (t : ℂ)) =
      Complex.exp ((x : ℂ) * (t : ℂ) * (Real.log c : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
      ← Complex.ofReal_log hc.le]
    ring_nf
  have hu_eq : (t * (Real.log a + Real.log b) : ℝ) = u := rfl
  rw [hab_pow, hb_pow, ha_pow, hc_pow, hu_eq, polylog_one_sub_exp_neg_of_abs_lt k hu]
  have hsub : Complex.exp ((t : ℂ) * (Real.log b : ℂ)) -
      Complex.exp ((t : ℂ) * (Real.log b : ℂ)) * Complex.exp (-(u : ℂ)) =
      Complex.exp ((t : ℂ) * (Real.log b : ℂ)) * (1 - Complex.exp (-(u : ℂ))) := by
    ring
  rw [hsub]
  have hexp_b : Complex.exp ((t : ℂ) * (Real.log b : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_split : Complex.exp ((((x * Real.log c - Real.log b) * t : ℝ) : ℂ)) =
      Complex.exp ((x : ℂ) * (t : ℂ) * (Real.log c : ℂ)) /
        Complex.exp ((t : ℂ) * (Real.log b : ℂ)) := by
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [hexp_split]
  field_simp [h1u, hexp_b]

/-- Definition 2, Equation `(10)` (complex form): for every $k \in \mathbb{Z}$, $x \in \mathbb{R}$,
positive $a, b, c \in \mathbb{R}$ with $ab \ne 1$, and nonzero $t \in \mathbb{R}$ satisfying
$\lvert t \rvert < \frac{2\pi}{\lvert \ln a + \ln b \rvert}$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(x, a, b, c)}{n!} t^n =
\frac{\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}} c^{xt}$. -/
theorem def2_hasSum_genPolyBernoulliFun_complex
    (k : ℤ) (x : ℝ) {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab1 : a * b ≠ 1)
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    HasSum
      (fun n : ℕ ↦ (genPolyBernoulliFun k n x a b c : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ))
      ((TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ))) /
        (((b : ℝ) : ℂ) ^ (t : ℂ) - ((a : ℝ) : ℂ) ^ (-(t : ℂ)))) *
        ((c : ℝ) : ℂ) ^ ((x : ℂ) * (t : ℂ))) := by
  rw [← kernel_eq_polylog_gen ha hb hc hab1 ht0 ht]
  exact hasSum_genPolyBernoulliFun_complex_kernel k x a b c
    (abs_mul_log_add_log_lt ha hb hab1 ht)

/-- Definition 2, Equation `(10)` (real form): for every $k \in \mathbb{Z}$, $x \in \mathbb{R}$,
positive $a, b, c \in \mathbb{R}$ with $ab \ne 1$, and nonzero $t \in \mathbb{R}$ satisfying
$\lvert t \rvert < \frac{2\pi}{\lvert \ln a + \ln b \rvert}$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(x, a, b, c)}{n!} t^n =
\frac{\mathrm{Re}\,\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}} c^{xt}$. -/
theorem def2_hasSum_genPolyBernoulliFun
    (k : ℤ) (x : ℝ) {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab1 : a * b ≠ 1)
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    HasSum
      (fun n : ℕ ↦ genPolyBernoulliFun k n x a b c * t ^ n / (n.factorial : ℝ))
      (((TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ)))).re /
        (b ^ t - a ^ (-t))) * c ^ (x * t)) := by
  have hcmplx := def2_hasSum_genPolyBernoulliFun_complex k x ha hb hc hab1 ht0 ht
  have hre := Complex.reCLM.hasSum hcmplx
  have hlim : Complex.reCLM
      ((TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ))) /
        (((b : ℝ) : ℂ) ^ (t : ℂ) - ((a : ℝ) : ℂ) ^ (-(t : ℂ)))) *
        ((c : ℝ) : ℂ) ^ ((x : ℂ) * (t : ℂ))) =
      ((TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ)))).re /
        (b ^ t - a ^ (-t))) * c ^ (x * t) := by
    dsimp only [Complex.reCLM_apply]
    have hneg_t : -(t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; rfl
    have hxt_eq : (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) := by push_cast; rfl
    have hden : (((b : ℝ) : ℂ) ^ (t : ℂ) - ((a : ℝ) : ℂ) ^ (-(t : ℂ))) =
        (((b ^ t - a ^ (-t) : ℝ) : ℂ)) := by
      rw [hneg_t, ← Complex.ofReal_cpow hb.le, ← Complex.ofReal_cpow ha.le, ← Complex.ofReal_sub]
    have hc_eq : ((c : ℝ) : ℂ) ^ ((x : ℂ) * (t : ℂ)) = (((c ^ (x * t) : ℝ) : ℂ)) := by
      rw [hxt_eq, ← Complex.ofReal_cpow hc.le]
    have hcomm : (TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ))) /
        (((b : ℝ) : ℂ) ^ (t : ℂ) - ((a : ℝ) : ℂ) ^ (-(t : ℂ)))) *
        ((c : ℝ) : ℂ) ^ ((x : ℂ) * (t : ℂ)) =
        TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ))) *
          ((((b ^ t - a ^ (-t))⁻¹ * c ^ (x * t) : ℝ) : ℂ)) := by
      rw [hden, hc_eq]
      push_cast
      ring
    rw [hcomm, Complex.re_mul_ofReal]
    ring
  rw [hlim] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hreal : (genPolyBernoulliFun k n x a b c : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
      (((genPolyBernoulliFun k n x a b c * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ)) := by
    push_cast
    rfl
  change genPolyBernoulliFun k n x a b c * t ^ n / (n.factorial : ℝ) =
    Complex.reCLM ((genPolyBernoulliFun k n x a b c : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ))
  rw [hreal]
  exact (Complex.ofReal_re _).symm

/-- Definition 2, Equation `(9)` (complex form): for every $k \in \mathbb{Z}$, $x \in \mathbb{R}$,
positive $a, b \in \mathbb{R}$ with $ab \ne 1$, and nonzero $t \in \mathbb{R}$ satisfying
$\lvert t \rvert < \frac{2\pi}{\lvert \ln a + \ln b \rvert}$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(x, a, b)}{n!} t^n =
\frac{\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}} e^{xt}$. -/
theorem def2_hasSum_genPolyBernoulliFun2_complex
    (k : ℤ) (x : ℝ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1)
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    HasSum
      (fun n : ℕ ↦ (genPolyBernoulliFun2 k n x a b : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ))
      ((TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ))) /
        (((b : ℝ) : ℂ) ^ (t : ℂ) - ((a : ℝ) : ℂ) ^ (-(t : ℂ)))) *
        Complex.exp ((x : ℂ) * (t : ℂ))) := by
  have h := def2_hasSum_genPolyBernoulliFun_complex k x ha hb (Real.exp_pos 1) hab1 ht0 ht
  have hexp_eq : ((Real.exp 1 : ℝ) : ℂ) ^ ((x : ℂ) * (t : ℂ)) =
      Complex.exp ((x : ℂ) * (t : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 1)),
      ← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp, Complex.ofReal_one, one_mul]
  rw [hexp_eq] at h
  exact h.congr_fun fun n ↦ by rw [genPolyBernoulliFun2_def]

/-- Definition 2, Equation `(9)` (real form): for every $k \in \mathbb{Z}$, $x \in \mathbb{R}$,
positive $a, b \in \mathbb{R}$ with $ab \ne 1$, and nonzero $t \in \mathbb{R}$ satisfying
$\lvert t \rvert < \frac{2\pi}{\lvert \ln a + \ln b \rvert}$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(x, a, b)}{n!} t^n =
\frac{\mathrm{Re}\,\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}} e^{xt}$. -/
theorem def2_hasSum_genPolyBernoulliFun2
    (k : ℤ) (x : ℝ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1)
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    HasSum
      (fun n : ℕ ↦ genPolyBernoulliFun2 k n x a b * t ^ n / (n.factorial : ℝ))
      (((TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ)))).re /
        (b ^ t - a ^ (-t))) * Real.exp (x * t)) := by
  have h := def2_hasSum_genPolyBernoulliFun k x ha hb (Real.exp_pos 1) hab1 ht0 ht
  rw [Real.exp_one_rpow] at h
  exact h.congr_fun fun n ↦ by rw [genPolyBernoulliFun2_def]

/-- Definition 2, Equation `(8)` (complex form): for every $k \in \mathbb{Z}$, positive
$a, b \in \mathbb{R}$ with $ab \ne 1$, and nonzero $t \in \mathbb{R}$ satisfying
$\lvert t \rvert < \frac{2\pi}{\lvert \ln a + \ln b \rvert}$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(a, b)}{n!} t^n =
\frac{\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}}$. -/
theorem def2_hasSum_genPolyBernoulliNum_complex
    (k : ℤ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1)
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    HasSum
      (fun n : ℕ ↦ (genPolyBernoulliNum k n a b : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ))
      (TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ))) /
        (((b : ℝ) : ℂ) ^ (t : ℂ) - ((a : ℝ) : ℂ) ^ (-(t : ℂ)))) := by
  have h := def2_hasSum_genPolyBernoulliFun_complex k 0 ha hb zero_lt_one hab1 ht0 ht
  simp only [genPolyBernoulliFun_zero_point, Complex.ofReal_zero, zero_mul,
    Complex.cpow_zero, mul_one] at h
  exact h

/-- Definition 2, Equation `(8)` (real form): for every $k \in \mathbb{Z}$, positive
$a, b \in \mathbb{R}$ with $ab \ne 1$, and nonzero $t \in \mathbb{R}$ satisfying
$\lvert t \rvert < \frac{2\pi}{\lvert \ln a + \ln b \rvert}$,
$\sum_{n=0}^{\infty} \frac{B_n^{(k)}(a, b)}{n!} t^n =
\frac{\mathrm{Re}\,\mathrm{Li}_k(1 - (ab)^{-t})}{b^t - a^{-t}}$. -/
theorem def2_hasSum_genPolyBernoulliNum
    (k : ℤ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1)
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / |Real.log a + Real.log b|) :
    HasSum
      (fun n : ℕ ↦ genPolyBernoulliNum k n a b * t ^ n / (n.factorial : ℝ))
      ((TauCeti.Polylog.polylog k (1 - ((a * b : ℝ) : ℂ) ^ (-(t : ℂ)))).re /
        (b ^ t - a ^ (-t))) := by
  have h := def2_hasSum_genPolyBernoulliFun k 0 ha hb zero_lt_one hab1 ht0 ht
  simp only [genPolyBernoulliFun_zero_point, zero_mul, Real.rpow_zero, mul_one] at h
  exact h

end Papers.arxiv_1212_3989

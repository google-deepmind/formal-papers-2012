module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuemei Chen, Yingying Qi, Chunyan Yang,
   "New Existence Theorems about the Solutions of Some Stochastic Integral Equations",
   arXiv:1211.1249, https://arxiv.org/abs/1211.1249. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1211_1249.StochasticSpaces

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Bochner Drift Integral Operator on `[a, b]`

This module formalizes the Bochner drift integral operator `L2Adapted ℱ P a b →L[ℝ]
L2ContinuousAdapted ℱ P a b` on `[a, b]` together with the Cauchy–Schwarz second-moment and
increment bounds used in Sections 3–4 of Xuemei Chen, Yingying Qi, and Chunyan Yang, *New Existence
Theorems about the Solutions of Some Stochastic Integral Equations* (`arXiv:1211.1249`):
1. `driftIntegralOn` and `stronglyMeasurable_driftIntegralOn`.
2. `memLp_and_integral_sq_timeIntervalMeasure` (Cauchy–Schwarz `L²` bound on `(u, v] × Ω`).
3. `driftIntegralCurve`, `driftIntegralCLM`, and `norm_driftIntegralCurve_le`.

## Main declarations

* `Papers.arxiv_1211_1249.driftIntegralOn`,
  `Papers.arxiv_1211_1249.stronglyMeasurable_driftIntegralOn`
* `Papers.arxiv_1211_1249.memLp_and_integral_sq_timeIntervalMeasure`
* `Papers.arxiv_1211_1249.driftIntegralCurve`, `Papers.arxiv_1211_1249.driftIntegralCLM`

## Source correspondence

* `main.tex`: the deterministic drift integral term `∫_a^t f ds`
  in Equation (4), Section 3, and Section 4.

## Formalization Notes

None in the drift integral estimates themselves.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

section DriftIntegral

/-- Bochner drift integral on `(a, t]`: `∫ s, H s ω ∂(timeIntervalMeasure a t)`. -/
@[expose] noncomputable def driftIntegralOn {Ω : Type*} (a : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s, H s ω ∂(timeIntervalMeasure a t)

/-- Definitional unfolding lemma for `driftIntegralOn`. -/
theorem driftIntegralOn_def {Ω : Type*} (a : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftIntegralOn a H t ω = ∫ s, H s ω ∂(timeIntervalMeasure a t) := rfl

private lemma driftIntegralOn_eq_nnvolume {Ω : Type*} {a b t : ℝ≥0} (htb : t ≤ b)
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    driftIntegralOn a H t ω =
      ∫ s in Set.Ioc 0 t, (if a < s ∧ s ≤ b then H s ω else 0) ∂nnvolume := by
  rw [driftIntegralOn_def, timeIntervalMeasure_def, ← nnvolume_def]
  have h1 : nnvolume.restrict (Set.Ioc a t) =
      (nnvolume.restrict (Set.Ioc 0 t)).restrict (Set.Ioc a b) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc,
      max_eq_left (zero_le : (0 : ℝ≥0) ≤ a), min_eq_right htb]
  rw [h1, ← integral_indicator measurableSet_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  by_cases hs : a < s ∧ s ≤ b <;> simp [hs]

/-- Strong `ℱ t`-measurability of `driftIntegralOn a H t` for `t ≤ b`. -/
theorem stronglyMeasurable_driftIntegralOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {a b t : ℝ≥0} (htb : t ≤ b) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) :
    StronglyMeasurable[ℱ t] (driftIntegralOn a H t) := by
  have ht_pred : IsStronglyPredictable ℱ (fun s ω ↦ if a < s ∧ s ≤ b then H s ω else 0) :=
    hH_pred.measurable.isStronglyPredictable_ite_zero measurableSet_Ioc
  rw [show driftIntegralOn a H t =
      fun ω ↦ ∫ s in Set.Ioc 0 t, (if a < s ∧ s ≤ b then H s ω else 0) ∂nnvolume
      from funext fun ω ↦ driftIntegralOn_eq_nnvolume htb H ω]
  exact (isStronglyPredictable_integral_Ioc ht_pred).stronglyAdapted t

private lemma ae_integrable_of_memLp_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {u v : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P u v)) :
    ∀ᵐ ω ∂P, Integrable (fun s ↦ H s ω) (timeIntervalMeasure u v) := by
  filter_upwards [hH_mem.integrable_sq.prod_left_ae] with ω hω
  have hsm : StronglyMeasurable (fun s ↦ H s ω) :=
    ((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable
  exact ((memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hω).integrable one_le_two

/-- Cauchy–Schwarz `L²(P)` bound and `MemLp` property for `∫ s, H s ω ∂(timeIntervalMeasure u v)`.
-/
theorem memLp_and_integral_sq_timeIntervalMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {u v : ℝ≥0} (huv : u ≤ v)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P u v))
    (hmeas : StronglyMeasurable (fun ω ↦ ∫ s, H s ω ∂(timeIntervalMeasure u v))) :
    MemLp (fun ω ↦ ∫ s, H s ω ∂(timeIntervalMeasure u v)) 2 P ∧
      ∫ ω, (∫ s, H s ω ∂(timeIntervalMeasure u v)) ^ 2 ∂P ≤
        ((v : ℝ) - (u : ℝ)) * ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P u v) := by
  have hsq_int_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2)
      ((timeIntervalMeasure u v).prod P) := hH_mem.integrable_sq
  have hpoint : ∀ᵐ ω ∂P,
      (∫ s, H s ω ∂(timeIntervalMeasure u v)) ^ 2 ≤
        ((v : ℝ) - (u : ℝ)) * ∫ s, (H s ω) ^ 2 ∂(timeIntervalMeasure u v) := by
    filter_upwards [hsq_int_prod.prod_left_ae] with ω hω
    have hsm : StronglyMeasurable (fun s ↦ H s ω) :=
      ((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have hmem_s : MemLp (fun s ↦ H s ω) 2 (timeIntervalMeasure u v) :=
      (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hω
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_const (1 : ℝ)) hmem_s
    simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
      timeIntervalMeasure_real_univ huv] using hcs
  have hrhs_int : Integrable (fun ω ↦
      ((v : ℝ) - (u : ℝ)) * ∫ s, (H s ω) ^ 2 ∂(timeIntervalMeasure u v)) P :=
    hsq_int_prod.integral_prod_right.const_mul ((v : ℝ) - (u : ℝ))
  have hsq_int : Integrable (fun ω ↦ (∫ s, H s ω ∂(timeIntervalMeasure u v)) ^ 2) P :=
    Integrable.mono' hrhs_int (hmeas.pow 2).aestronglyMeasurable
      (hpoint.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hsq_int, ?_⟩
  exact (integral_mono_ae hsq_int hrhs_int hpoint).trans_eq
    ((integral_const_mul _ _).trans (congrArg (((v : ℝ) - (u : ℝ)) * ·)
      (integral_prod_symm _ hsq_int_prod).symm))

private lemma drift_sub_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0} (X : L2Adapted ℱ P a b)
    {t₁ t₂ : Set.Icc a b} (hle : t₁ ≤ t₂) {f₁ f₂ : Lp ℝ 2 P}
    (hf₁ : (f₁ : Ω → ℝ) =ᵐ[P] driftIntegralOn a X.rep t₁.1)
    (hf₂ : (f₂ : Ω → ℝ) =ᵐ[P] driftIntegralOn a X.rep t₂.1) :
    (fun ω ↦ (f₂ - f₁ : Lp ℝ 2 P) ω) =ᵐ[P]
      fun ω ↦ ∫ s, X.rep s ω ∂(timeIntervalMeasure t₁.1 t₂.1) := by
  have hae₁ := ae_integrable_of_memLp_prod X.isStronglyPredictable_rep
    (X.memLp_rep.mono_measure (prodIntervalMeasure_mono_right P t₁.2.2))
  have hae₂ := ae_integrable_of_memLp_prod X.isStronglyPredictable_rep
    (X.memLp_rep.mono_measure (prodIntervalMeasure_mono_right P t₂.2.2))
  filter_upwards [Lp.coeFn_sub f₂ f₁, hf₂, hf₁, hae₁, hae₂] with ω hsub h2 h1 hi1 hi2
  rw [hsub, Pi.sub_apply, h2, h1, driftIntegralOn_def, driftIntegralOn_def,
    ← timeIntervalMeasure_add_of_le t₁.2.1 hle, integral_add_measure hi1 (by
      rw [← timeIntervalMeasure_add_of_le t₁.2.1 hle] at hi2
      exact hi2.mono_measure (Measure.le_add_left le_rfl))]
  ring

/-- Packaging the Bochner drift integral of any `X : L2Adapted ℱ P a b` as a continuous adapted
curve in `L2ContinuousAdapted ℱ P a b`. -/
noncomputable def driftIntegralCurve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (a b : ℝ≥0) (X : L2Adapted ℱ P a b) :
    L2ContinuousAdapted ℱ P a b := by
  by_cases hP : SFinite P
  · by_cases hab : a ≤ b
    · have hmem : ∀ t : Set.Icc a b, MemLp (driftIntegralOn a X.rep t.1) 2 P := fun t ↦
        (memLp_and_integral_sq_timeIntervalMeasure t.2.1 X.isStronglyPredictable_rep
          (X.memLp_rep.mono_measure (prodIntervalMeasure_mono_right P t.2.2))
          ((stronglyMeasurable_driftIntegralOn t.2.2 X.isStronglyPredictable_rep).mono
            (ℱ.le t.1))).1
      let curveFun : Set.Icc a b → Lp ℝ 2 P :=
        fun t ↦ (hmem t).toLp (driftIntegralOn a X.rep t.1)
      have hdiff_le : ∀ t₁ t₂ : Set.Icc a b, t₁ ≤ t₂ →
          ‖curveFun t₂ - curveFun t₁‖ ^ 2 ≤
            ((t₂.1 : ℝ) - (t₁.1 : ℝ)) *
              ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₁.1 t₂.1) := by
        intro t₁ t₂ hle
        have hmem₁₂ : MemLp (Function.uncurry X.rep) 2 (prodIntervalMeasure P t₁.1 t₂.1) :=
          X.memLp_rep.mono_measure (prodIntervalMeasure_mono P t₁.2.1 t₂.2.2)
        have hae_sub := drift_sub_ae_eq X hle (hmem t₁).coeFn_toLp (hmem t₂).coeFn_toLp
        have hsm₁₂ :
            StronglyMeasurable (fun ω ↦ ∫ s, X.rep s ω ∂(timeIntervalMeasure t₁.1 t₂.1)) :=
          (stronglyMeasurable_driftIntegralOn (a := t₁.1) (b := t₂.1) (t := t₂.1) le_rfl
            X.isStronglyPredictable_rep).mono (ℱ.le t₂.1)
        have hcs := (memLp_and_integral_sq_timeIntervalMeasure hle X.isStronglyPredictable_rep
          hmem₁₂ hsm₁₂).2
        rw [← Lp.integral_norm_sq_eq_norm_sq (curveFun t₂ - curveFun t₁)]
        calc ∫ ω, ‖(curveFun t₂ - curveFun t₁ : Lp ℝ 2 P) ω‖ ^ 2 ∂P
            = ∫ ω, (∫ s, X.rep s ω ∂(timeIntervalMeasure t₁.1 t₂.1)) ^ 2 ∂P := by
                refine integral_congr_ae (hae_sub.mono fun ω hω ↦ ?_)
                dsimp only at hω ⊢; rw [hω, Real.norm_eq_abs, sq_abs]
          _ ≤ ((t₂.1 : ℝ) - (t₁.1 : ℝ)) *
                ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₁.1 t₂.1) := hcs
      have hcont : Continuous curveFun := by
        rw [continuous_iff_seqContinuous]; intro t t₀ ht
        have hbound : ∀ n, ‖curveFun (t n) - curveFun t₀‖ ≤
            Real.sqrt (|(t n).1 - (t₀.1 : ℝ)|) * ‖X‖ := fun n ↦ by
          have hsq : ‖curveFun (t n) - curveFun t₀‖ ^ 2 ≤ |(t n).1 - (t₀.1 : ℝ)| * ‖X‖ ^ 2 := by
            rcases le_total (t n) t₀ with hle | hle
            · rw [norm_sub_rev]
              calc ‖curveFun t₀ - curveFun (t n)‖ ^ 2
                  ≤ ((t₀.1 : ℝ) - ((t n).1 : ℝ)) *
                      ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P (t n).1 t₀.1) :=
                    hdiff_le (t n) t₀ hle
                _ ≤ |(t n).1 - (t₀.1 : ℝ)| * ‖X‖ ^ 2 := by
                    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)),
                      X.norm_sq_eq_integral]
                    exact mul_le_mul_of_nonneg_left (integral_mono_measure
                      (prodIntervalMeasure_mono P (t n).2.1 t₀.2.2)
                      (Eventually.of_forall fun _ ↦ sq_nonneg _) X.memLp_rep.integrable_sq)
                      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
            · calc ‖curveFun (t n) - curveFun t₀‖ ^ 2
                  ≤ (((t n).1 : ℝ) - (t₀.1 : ℝ)) *
                      ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₀.1 (t n).1) :=
                    hdiff_le t₀ (t n) hle
                _ ≤ |(t n).1 - (t₀.1 : ℝ)| * ‖X‖ ^ 2 := by
                    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)),
                      X.norm_sq_eq_integral]
                    exact mul_le_mul_of_nonneg_left (integral_mono_measure
                      (prodIntervalMeasure_mono P t₀.2.1 (t n).2.2)
                      (Eventually.of_forall fun _ ↦ sq_nonneg _) X.memLp_rep.integrable_sq)
                      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
          rw [← Real.sqrt_sq (norm_nonneg _)]
          calc Real.sqrt (‖curveFun (t n) - curveFun t₀‖ ^ 2)
              ≤ Real.sqrt (|(t n).1 - (t₀.1 : ℝ)| * ‖X‖ ^ 2) := Real.sqrt_le_sqrt hsq
            _ = Real.sqrt (|(t n).1 - (t₀.1 : ℝ)|) * ‖X‖ := by
                rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        have ht_lim : Tendsto (fun n ↦ Real.sqrt (|(t n).1 - (t₀.1 : ℝ)|) * ‖X‖) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ |(t n).1 - (t₀.1 : ℝ)|) atTop (𝓝 0) := by
            simpa [Real.dist_eq] using
              ((NNReal.continuous_coe.continuousAt.tendsto.comp
                (continuous_subtype_val.continuousAt.tendsto.comp ht)).sub
                (tendsto_const_nhds (x := (t₀.1 : ℝ)))).abs
          simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).mul_const ‖X‖
        exact tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ht_lim)
      exact ⟨⟨curveFun, hcont⟩, fun t ↦ ⟨driftIntegralOn a X.rep t.1,
        stronglyMeasurable_driftIntegralOn t.2.2 X.isStronglyPredictable_rep,
        (hmem t).coeFn_toLp⟩⟩
    · exact 0
  · exact 0

/-- Almost-everywhere evaluation of `driftIntegralCurve a b X t`. -/
theorem driftIntegralCurve_apply_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2Adapted ℱ P a b) (t : Set.Icc a b) :
    (driftIntegralCurve a b X t : Ω → ℝ) =ᵐ[P] driftIntegralOn a X.rep t.1 := by
  dsimp [driftIntegralCurve]; split_ifs
  exact MemLp.coeFn_toLp (memLp_and_integral_sq_timeIntervalMeasure t.2.1
    X.isStronglyPredictable_rep (X.memLp_rep.mono_measure (prodIntervalMeasure_mono_right P t.2.2))
    ((stronglyMeasurable_driftIntegralOn t.2.2 X.isStronglyPredictable_rep).mono (ℱ.le t.1))).1

/-- Squared `L²(P)` norm bound for `driftIntegralCurve a b X t` at `t : Set.Icc a b`. -/
theorem norm_driftIntegralCurve_apply_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2Adapted ℱ P a b) (t : Set.Icc a b) :
    ‖driftIntegralCurve a b X t‖ ^ 2 ≤
      ((t.1 : ℝ) - (a : ℝ)) * ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) := by
  rw [← Lp.integral_norm_sq_eq_norm_sq
      ((driftIntegralCurve a b X : C(Set.Icc a b, Lp ℝ 2 P)) t)]
  have h1 : ∫ ω, ‖((driftIntegralCurve a b X : C(Set.Icc a b, Lp ℝ 2 P)) t) ω‖ ^ 2 ∂P =
      ∫ ω, (driftIntegralOn a X.rep t.1 ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [driftIntegralCurve_apply_ae hab X t] with ω hω
    rw [hω, Real.norm_eq_abs, sq_abs]
  rw [h1]
  exact (memLp_and_integral_sq_timeIntervalMeasure t.2.1 X.isStronglyPredictable_rep
    (X.memLp_rep.mono_measure (prodIntervalMeasure_mono_right P t.2.2))
    ((stronglyMeasurable_driftIntegralOn t.2.2 X.isStronglyPredictable_rep).mono (ℱ.le t.1))).2

/-- Increment `L²(P)` bound for `driftIntegralCurve` on `[t₁, t₂] ⊆ [a, b]`. -/
theorem norm_driftIntegralCurve_sub_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2Adapted ℱ P a b) {t₁ t₂ : Set.Icc a b} (ht : t₁ ≤ t₂) :
    ‖driftIntegralCurve a b X t₂ - driftIntegralCurve a b X t₁‖ ^ 2 ≤
      ((t₂.1 : ℝ) - (t₁.1 : ℝ)) * ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₁.1 t₂.1) := by
  have hae_diff := drift_sub_ae_eq X ht (driftIntegralCurve_apply_ae hab X t₁)
    (driftIntegralCurve_apply_ae hab X t₂)
  have hsm₁₂ : StronglyMeasurable (fun ω ↦ ∫ s, X.rep s ω ∂(timeIntervalMeasure t₁.1 t₂.1)) :=
    (stronglyMeasurable_driftIntegralOn (a := t₁.1) (b := t₂.1) (t := t₂.1) le_rfl
      X.isStronglyPredictable_rep).mono (ℱ.le t₂.1)
  rw [← Lp.integral_norm_sq_eq_norm_sq (driftIntegralCurve a b X t₂ - driftIntegralCurve a b X t₁)]
  calc ∫ ω, ‖(driftIntegralCurve a b X t₂ - driftIntegralCurve a b X t₁ : Lp ℝ 2 P) ω‖ ^ 2 ∂P
      = ∫ ω, (∫ s, X.rep s ω ∂(timeIntervalMeasure t₁.1 t₂.1)) ^ 2 ∂P := by
          refine integral_congr_ae (hae_diff.mono fun ω hω ↦ ?_)
          dsimp only at hω ⊢; rw [hω, Real.norm_eq_abs, sq_abs]
    _ ≤ ((t₂.1 : ℝ) - (t₁.1 : ℝ)) *
          ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₁.1 t₂.1) :=
        (memLp_and_integral_sq_timeIntervalMeasure ht X.isStronglyPredictable_rep
          (X.memLp_rep.mono_measure (prodIntervalMeasure_mono P t₁.2.1 t₂.2.2)) hsm₁₂).2

/-- Supremum norm bound `‖driftIntegralCurve a b X‖ ≤ √(b - a) * ‖X‖`. -/
theorem norm_driftIntegralCurve_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (a b : ℝ≥0) (X : L2Adapted ℱ P a b) :
    ‖driftIntegralCurve a b X‖ ≤ Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖X‖ := by
  by_cases hP : SFinite P
  · by_cases hab : a ≤ b
    · refine L2ContinuousAdapted.norm_le_of_forall (by positivity) fun t ↦ ?_
      have hsq : ‖driftIntegralCurve a b X t‖ ^ 2 ≤ ((b : ℝ) - (a : ℝ)) * ‖X‖ ^ 2 := by
        calc ‖driftIntegralCurve a b X t‖ ^ 2
            ≤ ((t.1 : ℝ) - (a : ℝ)) * ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) :=
              norm_driftIntegralCurve_apply_sq_le hab X t
          _ ≤ ((b : ℝ) - (a : ℝ)) * ‖X‖ ^ 2 := by
              rw [X.norm_sq_eq_integral]
              exact mul_le_mul (sub_le_sub_right (NNReal.coe_le_coe.mpr t.2.2) (a : ℝ))
                (integral_mono_measure (prodIntervalMeasure_mono_right P t.2.2)
                  (Eventually.of_forall fun _ ↦ sq_nonneg _) X.memLp_rep.integrable_sq)
                (integral_nonneg fun _ ↦ sq_nonneg _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
      rw [← Real.sqrt_sq (norm_nonneg _)]
      calc Real.sqrt (‖driftIntegralCurve a b X t‖ ^ 2)
          ≤ Real.sqrt (((b : ℝ) - (a : ℝ)) * ‖X‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖X‖ := by
            rw [Real.sqrt_mul (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)),
              Real.sqrt_sq (norm_nonneg _)]
    · have h0 : driftIntegralCurve a b X = 0 := by dsimp [driftIntegralCurve]; split_ifs; rfl
      rw [h0, norm_zero]; positivity
  · have h0 : driftIntegralCurve a b X = 0 := by dsimp [driftIntegralCurve]; split_ifs; rfl
    rw [h0, norm_zero]; positivity

private lemma ae_swap_prod_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b t : ℝ≥0} (htb : t ≤ b)
    {H₁ H₂ : ℝ≥0 → Ω → ℝ} (h1 : IsStronglyPredictable ℱ H₁) (h2 : IsStronglyPredictable ℱ H₂)
    (hae : Function.uncurry H₁ =ᵐ[prodIntervalMeasure P a b] Function.uncurry H₂) :
    ∀ᵐ ω ∂P, (fun s ↦ H₁ s ω) =ᵐ[timeIntervalMeasure a t] fun s ↦ H₂ s ω := by
  have hm1 := h1.measurable.mono ℱ.predictable_le_prod le_rfl
  have hm2 := h2.measurable.mono ℱ.predictable_le_prod le_rfl
  have hprod_t : Function.uncurry H₁ =ᵐ[(timeIntervalMeasure a t).prod P] Function.uncurry H₂ :=
    ae_mono (prodIntervalMeasure_mono_right P htb) hae
  have hp' := (Measure.measurePreserving_swap (μ := P)
    (ν := timeIntervalMeasure a t)).quasiMeasurePreserving.ae_eq_comp hprod_t
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (hm1.comp measurable_swap) (hm2.comp measurable_swap))).mp hp'

/-- Additivity of `driftIntegralCurve`. -/
theorem driftIntegralCurve_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (a b : ℝ≥0) (X Y : L2Adapted ℱ P a b) :
    driftIntegralCurve a b (X + Y) = driftIntegralCurve a b X + driftIntegralCurve a b Y := by
  by_cases hP : SFinite P
  · by_cases hab : a ≤ b
    · apply Subtype.ext; ext1 t; apply Lp.ext
      have hae_rep : Function.uncurry (X + Y).rep =ᵐ[prodIntervalMeasure P a b]
          Function.uncurry (fun s ω ↦ X.rep s ω + Y.rep s ω) := by
        refine (X + Y).ae_eq_rep.trans ?_
        filter_upwards [Lp.coeFn_add (X : Lp ℝ 2 (prodIntervalMeasure P a b))
          (Y : Lp ℝ 2 (prodIntervalMeasure P a b)), X.ae_eq_rep, Y.ae_eq_rep] with p hadd hx hy
        change ((X : Lp ℝ 2 (prodIntervalMeasure P a b)) + Y) p = X.rep p.1 p.2 + Y.rep p.1 p.2
        rw [hadd, Pi.add_apply, ← hx, ← hy]; rfl
      have hae_s := ae_swap_prod_eq t.2.2 (X + Y).isStronglyPredictable_rep
        (X.isStronglyPredictable_rep.add Y.isStronglyPredictable_rep) hae_rep
      have hintX := ae_integrable_of_memLp_prod X.isStronglyPredictable_rep
        (X.memLp_rep.mono_measure (prodIntervalMeasure_mono_right P t.2.2))
      have hintY := ae_integrable_of_memLp_prod Y.isStronglyPredictable_rep
        (Y.memLp_rep.mono_measure (prodIntervalMeasure_mono_right P t.2.2))
      filter_upwards [driftIntegralCurve_apply_ae hab (X + Y) t,
        driftIntegralCurve_apply_ae hab X t, driftIntegralCurve_apply_ae hab Y t,
        Lp.coeFn_add (driftIntegralCurve a b X t) (driftIntegralCurve a b Y t),
        hae_s, hintX, hintY] with ω hxy hx hy hadd hs hix hiy
      have hpt : (driftIntegralCurve a b X + driftIntegralCurve a b Y) t =
          driftIntegralCurve a b X t + driftIntegralCurve a b Y t := rfl
      rw [hxy, hpt, hadd, Pi.add_apply, hx, hy, driftIntegralOn_def, driftIntegralOn_def,
        driftIntegralOn_def, integral_congr_ae hs, integral_add hix hiy]
    · have h0 : ∀ Z : L2Adapted ℱ P a b, driftIntegralCurve a b Z = 0 := fun Z ↦ by
        dsimp [driftIntegralCurve]; split_ifs; rfl
      rw [h0 (X + Y), h0 X, h0 Y, add_zero]
  · have h0 : ∀ Z : L2Adapted ℱ P a b, driftIntegralCurve a b Z = 0 := fun Z ↦ by
      dsimp [driftIntegralCurve]; split_ifs; rfl
    rw [h0 (X + Y), h0 X, h0 Y, add_zero]

/-- Scalar homogeneity of `driftIntegralCurve`. -/
theorem driftIntegralCurve_smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (a b : ℝ≥0) (c : ℝ) (X : L2Adapted ℱ P a b) :
    driftIntegralCurve a b (c • X) = c • driftIntegralCurve a b X := by
  by_cases hP : SFinite P
  · by_cases hab : a ≤ b
    · apply Subtype.ext; ext1 t; apply Lp.ext
      have hae_rep : Function.uncurry (c • X).rep =ᵐ[prodIntervalMeasure P a b]
          Function.uncurry (fun s ω ↦ c * X.rep s ω) := by
        refine (c • X).ae_eq_rep.trans ?_
        filter_upwards [Lp.coeFn_smul c (X : Lp ℝ 2 (prodIntervalMeasure P a b)),
          X.ae_eq_rep] with p hsmul hx
        change (c • (X : Lp ℝ 2 (prodIntervalMeasure P a b))) p = c * X.rep p.1 p.2
        rw [hsmul, Pi.smul_apply, smul_eq_mul, ← hx]; rfl
      have hae_s := ae_swap_prod_eq t.2.2 (c • X).isStronglyPredictable_rep
        (X.isStronglyPredictable_rep.const_mul c) hae_rep
      filter_upwards [driftIntegralCurve_apply_ae hab (c • X) t,
        driftIntegralCurve_apply_ae hab X t,
        Lp.coeFn_smul c (driftIntegralCurve a b X t), hae_s] with ω hcx hx hsmul hs
      have hpt : (c • driftIntegralCurve a b X) t = c • driftIntegralCurve a b X t := rfl
      rw [hcx, hpt, hsmul, Pi.smul_apply, smul_eq_mul, hx, driftIntegralOn_def,
        driftIntegralOn_def, integral_congr_ae hs, integral_const_mul]
    · have h0 : ∀ Z : L2Adapted ℱ P a b, driftIntegralCurve a b Z = 0 := fun Z ↦ by
        dsimp [driftIntegralCurve]; split_ifs; rfl
      rw [h0 (c • X), h0 X, smul_zero]
  · have h0 : ∀ Z : L2Adapted ℱ P a b, driftIntegralCurve a b Z = 0 := fun Z ↦ by
      dsimp [driftIntegralCurve]; split_ifs; rfl
    rw [h0 (c • X), h0 X, smul_zero]

/-- Continuous linear operator `L2Adapted ℱ P a b →L[ℝ] L2ContinuousAdapted ℱ P a b` induced by
the Bochner drift integral on `(a, t]`. -/
noncomputable def driftIntegralCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) :
    L2Adapted ℱ P a b →L[ℝ] L2ContinuousAdapted ℱ P a b :=
  LinearMap.mkContinuous
    ({ toFun := driftIntegralCurve a b
       map_add' := driftIntegralCurve_add a b
       map_smul' := driftIntegralCurve_smul a b } :
      L2Adapted ℱ P a b →ₗ[ℝ] L2ContinuousAdapted ℱ P a b)
    (Real.sqrt ((b : ℝ) - (a : ℝ))) (norm_driftIntegralCurve_le a b)

/-- Evaluation lemma for `driftIntegralCLM`. -/
@[simp] theorem driftIntegralCLM_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (X : L2Adapted ℱ P a b) :
    driftIntegralCLM ℱ P a b X = driftIntegralCurve a b X := by
  rw [driftIntegralCLM, LinearMap.mkContinuous_apply]; rfl

end DriftIntegral

end Papers.arxiv_1211_1249

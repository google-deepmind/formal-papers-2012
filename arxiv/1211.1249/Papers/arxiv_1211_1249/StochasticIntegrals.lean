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

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Papers.arxiv_1211_1249.StochasticSpaces

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Brownian Itô Integral Operator on `[a, b]`

This module formalizes the Brownian Itô isometry on `[a, b]` (Lemma 2.3) together with the
bounded linear Brownian Itô integral operator
`L2Adapted ℱ P a b →L[ℝ] L2ContinuousAdapted ℱ P a b`:
1. `truncateIoc` and `brownianIntegrable_truncateIoc`.
2. `itoIntegralOn`, `ito_isometry`, `integral_sq_itoIntegralOn`, and
   `integral_sq_itoIntegralOn_sub`.
3. `itoIntegralCurve` and `itoIntegralCLM`.

## Main declarations

* `Papers.arxiv_1211_1249.truncateIoc`, `Papers.arxiv_1211_1249.brownianIntegrable_truncateIoc`
* `Papers.arxiv_1211_1249.itoIntegralOn`, `Papers.arxiv_1211_1249.ito_isometry`,
  `Papers.arxiv_1211_1249.integral_sq_itoIntegralOn`,
  `Papers.arxiv_1211_1249.integral_sq_itoIntegralOn_sub`
* `Papers.arxiv_1211_1249.itoIntegralCurve`, `Papers.arxiv_1211_1249.itoIntegralCLM`

## Source correspondence

* `main.tex`: Lemma 2.3 (Itô isometry) and the stochastic integral
  operator in Equation (4), Section 3, and Section 4.

## Formalization Notes

* Lemma 2.3 in `main.tex` introduces dummy quantifiers `X_t, Y_t`
  while integrating `f(t, w)`; the identity holds for any adapted `L²((a, b] × Ω)` integrand.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

/-! ### Truncation and Brownian Itô integral on `[a, b]` -/

section ItoIntegral

/-- Truncation of a process `H : ℝ≥0 → Ω → ℝ` to `(a, b]`, extending by `0` outside. -/
@[expose] noncomputable def truncateIoc {Ω : Type*} (a b : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ := if a < s ∧ s ≤ b then H s ω else 0

/-- Definitional unfolding lemma for `truncateIoc`. -/
theorem truncateIoc_def {Ω : Type*} (a b : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    truncateIoc a b H s ω = if a < s ∧ s ≤ b then H s ω else 0 := rfl

/-- Inside `(a, b]`, `truncateIoc a b H` agrees with `H`. -/
@[simp] theorem truncateIoc_of_mem {Ω : Type*} {a b s : ℝ≥0} (hs : s ∈ Set.Ioc a b)
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : truncateIoc a b H s ω = H s ω := by
  rw [truncateIoc_def, ite_eq_left_iff]; exact fun h ↦ absurd hs h

/-- Outside `(a, b]`, `truncateIoc a b H` vanishes. -/
@[simp] theorem truncateIoc_of_notMem {Ω : Type*} {a b s : ℝ≥0} (hs : s ∉ Set.Ioc a b)
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : truncateIoc a b H s ω = 0 := by
  rw [truncateIoc_def, ite_eq_right_iff]; exact fun h ↦ absurd h hs

/-- Indicator representation of `Function.uncurry (truncateIoc a b H)`. -/
theorem truncateIoc_eq_indicator {Ω : Type*} (a b : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) :
    Function.uncurry (truncateIoc a b H) =
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) := by
  ext ⟨s, ω⟩; by_cases hs : a < s ∧ s ≤ b <;> simp [truncateIoc, hs]

/-- A strongly predictable `L²(prodIntervalMeasure P a b)` integrand, when truncated to `(a, b]`,
belongs to `TauCeti.BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_truncateIoc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) :
    TauCeti.BrownianIntegrable ℱ P (truncateIoc a b H) := by
  refine ⟨hH_pred.measurable.isStronglyPredictable_ite_zero measurableSet_Ioc, fun T ↦ ?_⟩
  by_cases hP : SFinite P
  · rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, truncateIoc_eq_indicator,
      memLp_indicator_iff_restrict (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet,
      ← Measure.restrict_prod_eq_prod_univ]
    refine hH_mem.mono_measure (Measure.prod_mono ?_ le_rfl)
    rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc, timeIntervalMeasure_def]
    exact Measure.restrict_mono_set _ Set.inter_subset_left
  · rw [Measure.prod_eq_zero_of_not_sfinite hP]; exact memLp_measure_zero

/-- Brownian Itô integral on `[a, b]`, defined by integrating `truncateIoc a b H`. -/
@[expose] noncomputable def itoIntegralOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a b : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := hW.itoIntegral (truncateIoc a b H)

/-- Definitional unfolding lemma for `itoIntegralOn`. -/
theorem itoIntegralOn_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (a b : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) :
    itoIntegralOn hW a b H = hW.itoIntegral (truncateIoc a b H) := rfl

private lemma integral_sq_truncateIoc_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b t : ℝ≥0} (htb : t ≤ b) (H : ℝ≥0 → Ω → ℝ) :
    ∫ p, (truncateIoc a b H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t) := by
  have hind : (fun p : ℝ≥0 × Ω ↦ (truncateIoc a b H p.1 p.2) ^ 2) =
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) := by
    ext ⟨s, ω⟩; by_cases hs : a < s ∧ s ≤ b <;> simp [truncateIoc, hs]
  rw [hind, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ, timeMeasure_restrict_Ioc htb, prodIntervalMeasure_def]

/-- **Itô isometry on `[a, t]`**: for `t ∈ [a, b]`, the second moment of `itoIntegralOn hW a b H t`
equals the product integral of `H ^ 2` over `(a, t] × Ω`. -/
theorem integral_sq_itoIntegralOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a b : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b))
    {t : ℝ≥0} (ht : t ∈ Set.Icc a b) :
    ∫ ω, (itoIntegralOn hW a b H t ω) ^ 2 ∂P =
      ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [itoIntegralOn_def,
    hW.integral_sq_itoIntegral hc (brownianIntegrable_truncateIoc hH_pred hH_mem) t,
    integral_sq_truncateIoc_timeMeasure ht.2 H]

/-- **Brownian Itô isometry on `[a, b]`**: for `a ≤ b`, the second moment of the terminal Itô
integral `itoIntegralOn hW a b H b` equals `∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a b)`.
-/
theorem ito_isometry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a b : ℝ≥0} (hab : a ≤ b) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) :
    ∫ ω, (itoIntegralOn hW a b H b ω) ^ 2 ∂P =
      ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a b) :=
  integral_sq_itoIntegralOn hW hc hH_pred hH_mem ⟨hab, le_rfl⟩

/-- **Increment Itô isometry on `[t₁, t₂] ⊆ [a, b]`**: for `a ≤ t₁ ≤ t₂ ≤ b`, the second moment
of `itoIntegralOn hW a b H t₂ - itoIntegralOn hW a b H t₁` equals the product integral of
`H ^ 2` over `(t₁, t₂] × Ω`. -/
theorem integral_sq_itoIntegralOn_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a b : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b))
    {t₁ t₂ : ℝ≥0} (hat₁ : a ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂b : t₂ ≤ b) :
    ∫ ω, (itoIntegralOn hW a b H t₂ ω - itoIntegralOn hW a b H t₁ ω) ^ 2 ∂P =
      ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₁ t₂) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [itoIntegralOn_def, hW.integral_sq_itoIntegral_sub hc
      (brownianIntegrable_truncateIoc hH_pred hH_mem) ht₁₂,
    integral_sq_truncateIoc_timeMeasure (ht₁₂.trans ht₂b) H,
    integral_sq_truncateIoc_timeMeasure ht₂b H]
  have hint1 : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) (prodIntervalMeasure P a t₁) :=
    (hH_mem.mono_measure (prodIntervalMeasure_mono_right P (ht₁₂.trans ht₂b))).integrable_sq
  have hint2 : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) (prodIntervalMeasure P t₁ t₂) :=
    (hH_mem.mono_measure (prodIntervalMeasure_mono P hat₁ ht₂b)).integrable_sq
  have hadd : ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t₂) =
      (∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t₁)) +
        ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₁ t₂) := by
    rw [← prodIntervalMeasure_add_of_le P hat₁ ht₁₂, integral_add_measure hint1 hint2]
  linarith

private lemma integral_uIoc_prod_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b u v : ℝ≥0} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (f : ℝ≥0 × Ω → ℝ) :
    (∫ p, (Set.uIoc u v ×ˢ (Set.univ : Set Ω)).indicator f p ∂(prodIntervalMeasure P a b)) =
      if u ≤ v then ∫ p, f p ∂(prodIntervalMeasure P u v)
      else ∫ p, f p ∂(prodIntervalMeasure P v u) := by
  rw [integral_indicator (measurableSet_uIoc.prod MeasurableSet.univ),
    prodIntervalMeasure_def, ← Measure.restrict_prod_eq_prod_univ]
  split_ifs with huv
  · rw [Set.uIoc_of_le huv, timeIntervalMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
      Set.Ioc_inter_Ioc, max_eq_left hu.1, min_eq_left hv.2, ← timeIntervalMeasure_def,
      ← prodIntervalMeasure_def]
  · rw [Set.uIoc_of_ge (le_of_not_ge huv), timeIntervalMeasure_def,
      Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc, max_eq_left hv.1,
      min_eq_left hu.2, ← timeIntervalMeasure_def, ← prodIntervalMeasure_def]

/-- Packaging the Brownian Itô integral of any `X : L2Adapted ℱ P a b` as a continuous adapted
curve in `L2ContinuousAdapted ℱ P a b`. -/
noncomputable def itoIntegralCurve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (X : L2Adapted ℱ P a b) : L2ContinuousAdapted ℱ P a b := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi := brownianIntegrable_truncateIoc X.isStronglyPredictable_rep X.memLp_rep
  let curveFun : Set.Icc a b → Lp ℝ 2 P :=
    fun t ↦ (hW.memLp_itoIntegral hc hbi t.1).toLp (hW.itoIntegral (truncateIoc a b X.rep) t.1)
  have hcont : Continuous curveFun := by
    rw [continuous_iff_seqContinuous]; intro t t₀ ht
    have hdiff_sq : ∀ n, ‖curveFun (t n) - curveFun t₀‖ ^ 2 =
        ∫ p, (Set.uIoc (t n).1 t₀.1 ×ˢ (Set.univ : Set Ω)).indicator
          (fun p : ℝ≥0 × Ω ↦ (X.rep p.1 p.2) ^ 2) p ∂(prodIntervalMeasure P a b) := fun n ↦ by
      rw [← norm_lp_sub_sq_eq (hW.memLp_itoIntegral hc hbi (t n).1).coeFn_toLp.symm
          (hW.memLp_itoIntegral hc hbi t₀.1).coeFn_toLp.symm, integral_uIoc_prod_eq (t n).2 t₀.2]
      split_ifs with hle
      · rw [show (fun ω ↦ (hW.itoIntegral (truncateIoc a b X.rep) (t n).1 ω -
            hW.itoIntegral (truncateIoc a b X.rep) t₀.1 ω) ^ 2) = fun ω ↦
            (itoIntegralOn hW a b X.rep t₀.1 ω - itoIntegralOn hW a b X.rep (t n).1 ω) ^ 2 by
          ext ω; dsimp [itoIntegralOn]; ring]
        exact integral_sq_itoIntegralOn_sub hW hc X.isStronglyPredictable_rep X.memLp_rep
          (t n).2.1 hle t₀.2.2
      · exact integral_sq_itoIntegralOn_sub hW hc X.isStronglyPredictable_rep X.memLp_rep
          t₀.2.1 (le_of_not_ge hle) (t n).2.2
    let F : ℝ≥0 × Ω → ℝ := fun p ↦ (X.rep p.1 p.2) ^ 2
    have hF_int : Integrable F (prodIntervalMeasure P a b) := X.memLp_rep.integrable_sq
    let f : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ (Set.uIoc (t n).1 t₀.1 ×ˢ (Set.univ : Set Ω)).indicator F
    have hf_meas : ∀ n, AEStronglyMeasurable (f n) (prodIntervalMeasure P a b) :=
      fun n ↦ (hF_int.indicator (measurableSet_uIoc.prod MeasurableSet.univ)).aestronglyMeasurable
    have hf_bound : ∀ n, ∀ᵐ p ∂(prodIntervalMeasure P a b), ‖f n p‖ ≤ F p := fun n ↦
      Eventually.of_forall fun p ↦ by
        change ‖(Set.uIoc (t n).1 t₀.1 ×ˢ (Set.univ : Set Ω)).indicator F p‖ ≤ F p
        by_cases hp : p ∈ Set.uIoc (t n).1 t₀.1 ×ˢ (Set.univ : Set Ω)
        · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact sq_nonneg _
    have hnull : prodIntervalMeasure P a b ({t₀.1} ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [prodIntervalMeasure_def, Measure.prod_prod, timeIntervalMeasure_singleton, zero_mul]
    have hf_lim : ∀ᵐ p ∂(prodIntervalMeasure P a b), Tendsto (fun n ↦ f n p) atTop (𝓝 0) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hp
      have hdist_pos : (0 : ℝ) < |(s : ℝ) - (t₀.1 : ℝ)| :=
        abs_sub_pos.mpr (by exact_mod_cast (fun h ↦ hp ⟨h, trivial⟩))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (NNReal.continuous_coe.continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp ht)) _ hdist_pos
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_); symm
      have hnot : s ∉ Set.uIoc (t n).1 t₀.1 := fun hmem ↦ by
        have hlt_dist : |(s : ℝ) - (t₀.1 : ℝ)| ≤ |((t n).1 : ℝ) - (t₀.1 : ℝ)| := by
          rcases Set.mem_uIoc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h2)),
              abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (h1.le.trans h2)))]
            gcongr
          · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h1.le)),
              abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (h1.le.trans h2)))]
            gcongr
        exact absurd (hlt_dist.trans_lt (by simpa [Real.dist_eq] using hN n hn)) (lt_irrefl _)
      simp [f, hnot]
    have hlim_sq : Tendsto (fun n ↦ ‖curveFun (t n) - curveFun t₀‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hdiff_sq]
      simpa using tendsto_integral_of_dominated_convergence F hf_meas hF_int hf_bound hf_lim
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Continuous.tendsto Real.continuous_sqrt 0).comp hlim_sq)
  refine ⟨⟨curveFun, hcont⟩, fun t ↦ ⟨itoIntegralOn hW a b X.rep t.1,
    (hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted t.1,
    (hW.memLp_itoIntegral hc hbi t.1).coeFn_toLp⟩⟩

/-- Almost-everywhere evaluation of `itoIntegralCurve hW hc a b X t`. -/
theorem itoIntegralCurve_apply_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a b : ℝ≥0) (X : L2Adapted ℱ P a b)
    (t : Set.Icc a b) :
    (itoIntegralCurve hW hc a b X t : Ω → ℝ) =ᵐ[P] itoIntegralOn hW a b X.rep t.1 :=
  (hW.memLp_itoIntegral hc (brownianIntegrable_truncateIoc X.isStronglyPredictable_rep X.memLp_rep)
    t.1).coeFn_toLp

/-- Squared `L²(P)` norm of `itoIntegralCurve hW hc a b X t` at `t : Set.Icc a b`. -/
theorem norm_itoIntegralCurve_apply_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a b : ℝ≥0) (X : L2Adapted ℱ P a b)
    (t : Set.Icc a b) :
    ‖itoIntegralCurve hW hc a b X t‖ ^ 2 =
      ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← Lp.integral_norm_sq_eq_norm_sq
      ((itoIntegralCurve hW hc a b X : C(Set.Icc a b, Lp ℝ 2 P)) t),
    ← integral_sq_itoIntegralOn hW hc X.isStronglyPredictable_rep X.memLp_rep t.2]
  refine integral_congr_ae ?_; filter_upwards [itoIntegralCurve_apply_ae hW hc a b X t] with ω hω
  rw [hω, Real.norm_eq_abs, sq_abs]

/-- Increment Itô isometry for `itoIntegralCurve` on `[t₁, t₂] ⊆ [a, b]`. -/
theorem norm_itoIntegralCurve_sub_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (X : L2Adapted ℱ P a b) {t₁ t₂ : Set.Icc a b} (ht : t₁ ≤ t₂) :
    ‖itoIntegralCurve hW hc a b X t₂ - itoIntegralCurve hW hc a b X t₁‖ ^ 2 =
      ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P t₁.1 t₂.1) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← norm_lp_sub_sq_eq (itoIntegralCurve_apply_ae hW hc a b X t₂).symm
    (itoIntegralCurve_apply_ae hW hc a b X t₁).symm]
  exact integral_sq_itoIntegralOn_sub hW hc X.isStronglyPredictable_rep X.memLp_rep
    t₁.2.1 ht t₂.2.2

/-- Supremum norm bound `‖itoIntegralCurve hW hc a b X‖ ≤ ‖X‖`. -/
theorem norm_itoIntegralCurve_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (X : L2Adapted ℱ P a b) : ‖itoIntegralCurve hW hc a b X‖ ≤ ‖X‖ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine L2ContinuousAdapted.norm_le_of_forall (norm_nonneg _) fun t ↦ ?_
  have hsq : ‖itoIntegralCurve hW hc a b X t‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_itoIntegralCurve_apply_sq, X.norm_sq_eq_integral]
    exact integral_mono_measure (prodIntervalMeasure_mono_right P t.2.2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) X.memLp_rep.integrable_sq
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg X)]
  exact Real.sqrt_le_sqrt hsq

private lemma truncateIoc_ae_eq_of_rep_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0}
    {H₁ H₂ : ℝ≥0 → Ω → ℝ} (h1 : IsStronglyPredictable ℱ H₁) (h2 : IsStronglyPredictable ℱ H₂)
    (hae : Function.uncurry H₁ =ᵐ[prodIntervalMeasure P a b] Function.uncurry H₂) (T : ℝ≥0) :
    Function.uncurry (truncateIoc a b H₁) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (truncateIoc a b H₂) := by
  have hm1 := h1.measurable.mono ℱ.predictable_le_prod le_rfl
  have hm2 := h2.measurable.mono ℱ.predictable_le_prod le_rfl
  have hae' : ∀ᵐ p ∂(timeIntervalMeasure a b).prod P,
      Function.uncurry H₁ p = Function.uncurry H₂ p := hae
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm1 hm2)] at hae'
  have hmt1 : Measurable (Function.uncurry (truncateIoc a b H₁)) := by
    rw [truncateIoc_eq_indicator]; exact hm1.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hmt2 : Measurable (Function.uncurry (truncateIoc a b H₂)) := by
    rw [truncateIoc_eq_indicator]; exact hm2.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  change ∀ᵐ p ∂(timeMeasure T).prod P,
    Function.uncurry (truncateIoc a b H₁) p = Function.uncurry (truncateIoc a b H₂) p
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmt1 hmt2)]
  have hle : (timeMeasure T).restrict (Set.Ioc a b) ≤ timeIntervalMeasure a b := by
    rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc, timeIntervalMeasure_def]
    exact Measure.restrict_mono_set _ Set.inter_subset_left
  have hae_sub : ∀ᵐ s ∂(timeMeasure T).restrict (Set.Ioc a b),
      ∀ᵐ ω ∂P, Function.uncurry H₁ (s, ω) = Function.uncurry H₂ (s, ω) := ae_mono hle hae'
  rw [ae_restrict_iff' measurableSet_Ioc] at hae_sub
  filter_upwards [hae_sub] with s hs
  by_cases hsab : s ∈ Set.Ioc a b
  · filter_upwards [hs hsab] with ω hω
    change truncateIoc a b H₁ s ω = truncateIoc a b H₂ s ω
    rw [truncateIoc_of_mem hsab, truncateIoc_of_mem hsab]; exact hω
  · exact Eventually.of_forall fun ω ↦ by
      change truncateIoc a b H₁ s ω = truncateIoc a b H₂ s ω
      rw [truncateIoc_of_notMem hsab, truncateIoc_of_notMem hsab]

private lemma itoIntegralCurve_eq_of_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (X : L2Adapted ℱ P a b) (Y : L2ContinuousAdapted ℱ P a b)
    (h : ∀ t : Set.Icc a b, hW.itoIntegral (truncateIoc a b X.rep) t.1 =ᵐ[P] (Y t : Ω → ℝ)) :
    itoIntegralCurve hW hc a b X = Y := by
  apply Subtype.ext; ext1 t; apply Lp.ext
  exact (itoIntegralCurve_apply_ae hW hc a b X t).trans (itoIntegralOn_def hW a b X.rep ▸ h t)

/-- Additivity of `itoIntegralCurve`. -/
theorem itoIntegralCurve_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a b : ℝ≥0) (X Y : L2Adapted ℱ P a b) :
    itoIntegralCurve hW hc a b (X + Y) =
      itoIntegralCurve hW hc a b X + itoIntegralCurve hW hc a b Y := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbiX := brownianIntegrable_truncateIoc X.isStronglyPredictable_rep X.memLp_rep
  have hbiY := brownianIntegrable_truncateIoc Y.isStronglyPredictable_rep Y.memLp_rep
  have hbiXY := brownianIntegrable_truncateIoc (X + Y).isStronglyPredictable_rep (X + Y).memLp_rep
  have hae_rep : Function.uncurry (X + Y).rep =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry (fun t ω ↦ X.rep t ω + Y.rep t ω) := by
    refine (X + Y).ae_eq_rep.trans ?_
    filter_upwards [Lp.coeFn_add (X : Lp ℝ 2 (prodIntervalMeasure P a b))
      (Y : Lp ℝ 2 (prodIntervalMeasure P a b)), X.ae_eq_rep, Y.ae_eq_rep] with p hadd hx hy
    change ((X : Lp ℝ 2 (prodIntervalMeasure P a b)) + Y) p = X.rep p.1 p.2 + Y.rep p.1 p.2
    rw [hadd, Pi.add_apply, ← hx, ← hy]; rfl
  have hae_T : ∀ T : ℝ≥0,
      Function.uncurry (truncateIoc a b (X + Y).rep) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦ truncateIoc a b X.rep t ω + truncateIoc a b Y.rep t ω) :=
    fun T ↦ (truncateIoc_ae_eq_of_rep_ae (a := a) (b := b) (X + Y).isStronglyPredictable_rep
      (X.isStronglyPredictable_rep.add Y.isStronglyPredictable_rep) hae_rep T).trans
      (Eventually.of_forall fun ⟨s, ω⟩ ↦ by dsimp [truncateIoc]; split_ifs <;> ring)
  have hind_add := (hW.itoIntegral_congr_indist hc hbiXY (hbiX.add hbiY).isStronglyPredictable
    hae_T).trans (hW.itoIntegral_add_indist hc hbiX hbiY)
  refine itoIntegralCurve_eq_of_indist hW hc a b (X + Y) _ fun t ↦ ?_
  filter_upwards [itoIntegralCurve_apply_ae hW hc a b X t, itoIntegralCurve_apply_ae hW hc a b Y t,
    Lp.coeFn_add (itoIntegralCurve hW hc a b X t) (itoIntegralCurve hW hc a b Y t),
    hind_add.ae_eq_eval t.1] with ω hx hy hadd hind
  have hpt : (itoIntegralCurve hW hc a b X + itoIntegralCurve hW hc a b Y) t =
      itoIntegralCurve hW hc a b X t + itoIntegralCurve hW hc a b Y t := rfl
  dsimp only [itoIntegralOn] at hx hy; rw [hpt, hadd, Pi.add_apply, hx, hy]; exact hind

/-- Scalar homogeneity of `itoIntegralCurve`. -/
theorem itoIntegralCurve_smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a b : ℝ≥0) (c : ℝ) (X : L2Adapted ℱ P a b) :
    itoIntegralCurve hW hc a b (c • X) = c • itoIntegralCurve hW hc a b X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbiX := brownianIntegrable_truncateIoc X.isStronglyPredictable_rep X.memLp_rep
  have hbicX :=
    brownianIntegrable_truncateIoc (c • X).isStronglyPredictable_rep (c • X).memLp_rep
  have hae_rep : Function.uncurry (c • X).rep =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry (fun t ω ↦ c * X.rep t ω) := by
    refine (c • X).ae_eq_rep.trans ?_
    filter_upwards [Lp.coeFn_smul c (X : Lp ℝ 2 (prodIntervalMeasure P a b)),
      X.ae_eq_rep] with p hsmul hx
    change (c • (X : Lp ℝ 2 (prodIntervalMeasure P a b))) p = c * X.rep p.1 p.2
    rw [hsmul, Pi.smul_apply, smul_eq_mul, ← hx]; rfl
  have hae_T : ∀ T : ℝ≥0,
      Function.uncurry (truncateIoc a b (c • X).rep) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦ c * truncateIoc a b X.rep t ω) :=
    fun T ↦ (truncateIoc_ae_eq_of_rep_ae (a := a) (b := b) (c • X).isStronglyPredictable_rep
      (X.isStronglyPredictable_rep.const_mul c) hae_rep T).trans
      (Eventually.of_forall fun ⟨s, ω⟩ ↦ by dsimp [truncateIoc]; split_ifs <;> ring)
  have hind_smul := (hW.itoIntegral_congr_indist hc hbicX (hbiX.const_mul c).isStronglyPredictable
    hae_T).trans (hW.itoIntegral_const_mul_indist hc hbiX c)
  refine itoIntegralCurve_eq_of_indist hW hc a b (c • X) _ fun t ↦ ?_
  filter_upwards [itoIntegralCurve_apply_ae hW hc a b X t,
    Lp.coeFn_smul c (itoIntegralCurve hW hc a b X t), hind_smul.ae_eq_eval t.1]
    with ω hx hsmul hind
  have hpt : (c • itoIntegralCurve hW hc a b X) t = c • itoIntegralCurve hW hc a b X t := rfl
  dsimp only [itoIntegralOn] at hx; rw [hpt, hsmul, Pi.smul_apply, smul_eq_mul, hx]; exact hind

/-- Subtraction of `itoIntegralCurve`. -/
theorem itoIntegralCurve_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a b : ℝ≥0) (X Y : L2Adapted ℱ P a b) :
    itoIntegralCurve hW hc a b (X - Y) =
      itoIntegralCurve hW hc a b X - itoIntegralCurve hW hc a b Y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y, itoIntegralCurve_add, itoIntegralCurve_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Continuous linear operator `L2Adapted ℱ P a b →L[ℝ] L2ContinuousAdapted ℱ P a b` induced by
the Brownian Itô integral. -/
noncomputable def itoIntegralCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a b : ℝ≥0) :
    L2Adapted ℱ P a b →L[ℝ] L2ContinuousAdapted ℱ P a b :=
  LinearMap.mkContinuous
    ({ toFun := itoIntegralCurve hW hc a b
       map_add' := itoIntegralCurve_add hW hc a b
       map_smul' := itoIntegralCurve_smul hW hc a b } :
      L2Adapted ℱ P a b →ₗ[ℝ] L2ContinuousAdapted ℱ P a b)
    1 fun X ↦ by simpa using norm_itoIntegralCurve_le hW hc a b X

/-- Evaluation lemma for `itoIntegralCLM`. -/
@[simp] theorem itoIntegralCLM_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (a b : ℝ≥0) (X : L2Adapted ℱ P a b) :
    itoIntegralCLM hW hc a b X = itoIntegralCurve hW hc a b X := by
  rw [itoIntegralCLM, LinearMap.mkContinuous_apply]; rfl

end ItoIntegral

end Papers.arxiv_1211_1249

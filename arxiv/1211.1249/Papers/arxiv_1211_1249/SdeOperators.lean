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

public import Papers.arxiv_1211_1249.DriftIntegrals
public import Papers.arxiv_1211_1249.NemytskiiOperators
public import Papers.arxiv_1211_1249.StochasticEmbeddings
public import Papers.arxiv_1211_1249.StochasticIntegrals

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Stochastic Integral Equation Operators, Ball Geometry, and Energy/Lipschitz Bounds

This module formalizes the stochastic integral equation operator `sdeOperator` associated with
Equation (4) of Xuemei Chen, Yingying Qi, and Chunyan Yang, *New Existence Theorems about the
Solutions of Some Stochastic Integral Equations* (`arXiv:1211.1249`), together with the geometric
and analytic estimates from Section 3 (Steps 1–3) and Section 4:
1. `sdeOperator`, `IsSDESolution`, `isSDESolution_of_isFixedPt`, `isFixedPt_of_isSDESolution`, and
   `isSDESolution_iff_isFixedPt`.
2. Step 1 (Section 3): `sdeBall`, `isClosed_sdeBall`, `convex_sdeBall`, `isBounded_sdeBall`, and
   `nonempty_sdeBall`.
3. Step 2 & Step 3 (Section 3): `continuous_sdeOperator_of_bound`,
   `norm_sdeOperator_apply_sq_le`, `mapsTo_sdeBall_of_bound`, `norm_sdeOperator_sub_sq_le`, and
   `equicontinuous_sdeOperator_of_bound`.
4. Section 4 Lipschitz estimates: `norm_sdeOperator_apply_sub_sq_lip_le` and
   `norm_sdeOperator_sub_sq_lip_le`.

## Main declarations

* `Papers.arxiv_1211_1249.sdeOperator`, `Papers.arxiv_1211_1249.IsSDESolution`
* `Papers.arxiv_1211_1249.isSDESolution_of_isFixedPt`,
  `Papers.arxiv_1211_1249.isFixedPt_of_isSDESolution`,
  `Papers.arxiv_1211_1249.isSDESolution_iff_isFixedPt`
* `Papers.arxiv_1211_1249.sdeBall`, `Papers.arxiv_1211_1249.isClosed_sdeBall`,
  `Papers.arxiv_1211_1249.convex_sdeBall`, `Papers.arxiv_1211_1249.isBounded_sdeBall`,
  `Papers.arxiv_1211_1249.nonempty_sdeBall`
* `Papers.arxiv_1211_1249.continuous_sdeOperator_of_bound`,
  `Papers.arxiv_1211_1249.norm_sdeOperator_apply_sq_le`,
  `Papers.arxiv_1211_1249.mapsTo_sdeBall_of_bound`,
  `Papers.arxiv_1211_1249.equicontinuous_sdeOperator_of_bound`
* `Papers.arxiv_1211_1249.norm_sdeOperator_apply_sub_sq_lip_le`,
  `Papers.arxiv_1211_1249.norm_sdeOperator_sub_sq_lip_le`

## Source correspondence

* `main.tex`: Equation (4), Section 3 (Steps 1–3), and Section 4.

## Formalization Notes

* Step 2(a) of Section 3 invokes uniform continuity on a non-compact set `Q` and lacks a global
  bound on `ℝ`; here `continuous_sdeOperator_of_bound` proves continuity directly from
  `continuous_nemytskiiL2_of_bound` and boundedness of `itoIntegralCLM` and `driftIntegralCLM`.
* Step 3 of Section 3 establishes the pointwise `L²(P)` bound `‖(A X)_t‖² ≤ r²`, which gives ball
  invariance in `L2ContinuousAdapted` (`mapsTo_sdeBall_of_bound`) rather than in `L²((a, b] × Ω)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

/-! ### SDE integral operator and solution equivalence -/

section SdeOperator

/-- Integral operator associated with the stochastic integral equation (4):
`X ↦ h₀ + ∫_a^· σ(s, X_s) dW_s + ∫_a^· f(s, X_s) ds`. -/
@[expose] noncomputable def sdeOperator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    (f : ℝ≥0 → Ω → ℝ → ℝ)
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (σ : ℝ≥0 → Ω → ℝ → ℝ)
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (X : L2ContinuousAdapted ℱ P a b) : L2ContinuousAdapted ℱ P a b :=
  L2ContinuousAdapted.constCurve a b h₀ hh₀ +
    itoIntegralCLM hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) +
    driftIntegralCLM ℱ P a b (nemytskiiL2 f hf_meas (toL2Adapted X))

/-- Definitional unfolding lemma for `sdeOperator`. -/
theorem sdeOperator_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    (f : ℝ≥0 → Ω → ℝ → ℝ)
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (σ : ℝ≥0 → Ω → ℝ → ℝ)
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (X : L2ContinuousAdapted ℱ P a b) :
    sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X =
      L2ContinuousAdapted.constCurve a b h₀ hh₀ +
        itoIntegralCLM hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) +
        driftIntegralCLM ℱ P a b (nemytskiiL2 f hf_meas (toL2Adapted X)) := rfl

/-- Predicate stating that `X : L2ContinuousAdapted ℱ P a b` solves Equation (4) almost
everywhere at every `t ∈ [a, b]` using a strongly predictable version `H` agreeing `P`-a.e. with
`X t` on `(a, b]`. -/
def IsSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a b : ℝ≥0) (h₀ : Lp ℝ 2 P) (f σ : ℝ≥0 → Ω → ℝ → ℝ)
    (X : L2ContinuousAdapted ℱ P a b) : Prop :=
  ∃ H : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ H ∧
    (∀ t : Set.Icc a b, t.1 ∈ Set.Ioc a b → (X t : Ω → ℝ) =ᵐ[P] H t.1) ∧
    MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) ∧
    MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) ∧
    ∀ t : Set.Icc a b, (X t : Ω → ℝ) =ᵐ[P] fun ω ↦
      (h₀ : Ω → ℝ) ω + itoIntegralOn hW a b (fun s ω' ↦ σ s ω' (H s ω')) t.1 ω +
        driftIntegralOn a (fun s ω' ↦ f s ω' (H s ω')) t.1 ω

/-- Unfolding equivalence for `IsSDESolution`. -/
theorem isSDESolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a b : ℝ≥0) (h₀ : Lp ℝ 2 P) (f σ : ℝ≥0 → Ω → ℝ → ℝ)
    (X : L2ContinuousAdapted ℱ P a b) :
    IsSDESolution hW a b h₀ f σ X ↔
      ∃ H : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ H ∧
        (∀ t : Set.Icc a b, t.1 ∈ Set.Ioc a b → (X t : Ω → ℝ) =ᵐ[P] H t.1) ∧
        MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) ∧
        MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) ∧
        ∀ t : Set.Icc a b, (X t : Ω → ℝ) =ᵐ[P] fun ω ↦
          (h₀ : Ω → ℝ) ω + itoIntegralOn hW a b (fun s ω' ↦ σ s ω' (H s ω')) t.1 ω +
            driftIntegralOn a (fun s ω' ↦ f s ω' (H s ω')) t.1 ω := Iff.rfl

private lemma memLp_uncurry_of_Ioc_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (X : L2ContinuousAdapted ℱ P a b)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_ae : ∀ t : Set.Icc a b, t.1 ∈ Set.Ioc a b → (X t : Ω → ℝ) =ᵐ[P] H t.1) :
    MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b) := by
  by_cases hP : SFinite P
  · by_cases hab : a ≤ b
    · have hmeas : Measurable (Function.uncurry H) :=
        hH_pred.measurable.mono ℱ.predictable_le_prod le_rfl
      have hsm : AEStronglyMeasurable (Function.uncurry H) (prodIntervalMeasure P a b) :=
        hmeas.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hsm).mpr ?_
      rw [prodIntervalMeasure_def]
      refine (integrable_prod_iff (hsm.pow 2)).mpr ?_
      have hint_slice : ∀ t ∈ Set.Ioc a b,
          Integrable (fun ω ↦ (Function.uncurry H (t, ω)) ^ 2) P ∧
            (∫ ω, (Function.uncurry H (t, ω)) ^ 2 ∂P) ≤ ‖X‖ ^ 2 := by
        intro t ht
        let pt : Set.Icc a b := ⟨t, ⟨ht.1.le, ht.2⟩⟩
        have hae_sq : (fun ω ↦ (Function.uncurry H (t, ω)) ^ 2) =ᵐ[P]
            fun ω ↦ ‖(X pt : Lp ℝ 2 P) ω‖ ^ 2 := by
          filter_upwards [hH_ae pt ht] with ω hω
          change (H t ω) ^ 2 = ‖(X pt : Lp ℝ 2 P) ω‖ ^ 2
          rw [← hω, Real.norm_eq_abs, sq_abs]
        have hae_fn : (fun ω ↦ ((X pt : Lp ℝ 2 P) ω) ^ 2) =ᵐ[P]
            fun ω ↦ (Function.uncurry H (t, ω)) ^ 2 :=
          (hH_ae pt ht).mono fun ω hω ↦ by
            change ((X pt : Ω → ℝ) ω) ^ 2 = (H t ω) ^ 2
            rw [hω]
        refine ⟨(Lp.memLp (X pt)).integrable_sq.congr hae_fn, ?_⟩
        rw [integral_congr_ae hae_sq, Lp.integral_norm_sq_eq_norm_sq (X pt)]
        exact pow_le_pow_left₀ (norm_nonneg _) (X.norm_apply_le pt) 2
      refine ⟨?_, ?_⟩
      · rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun t ht ↦ (hint_slice t ht).1
      · refine (integrable_const (‖X‖ ^ 2)).mono'
          (((hmeas.pow_const 2).norm.stronglyMeasurable.integral_prod_right' (ν := P))
            |>.aestronglyMeasurable) ?_
        rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc (∫ ω, ‖(Function.uncurry H (t, ω)) ^ 2‖ ∂P)
            = ∫ ω, (Function.uncurry H (t, ω)) ^ 2 ∂P :=
              integral_congr_ae (Eventually.of_forall fun ω ↦ by
                dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
          _ ≤ ‖X‖ ^ 2 := (hint_slice t ht).2
    · rw [prodIntervalMeasure_of_le P (not_le.mp hab).le]; exact memLp_measure_zero
  · rw [prodIntervalMeasure_def, Measure.prod_eq_zero_of_not_sfinite hP]; exact memLp_measure_zero

private lemma itoIntegralOn_congr_rep_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a b : ℝ≥0}
    {H₁ H₂ : ℝ≥0 → Ω → ℝ} (hp1 : IsStronglyPredictable ℱ H₁)
    (hm1 : MemLp (Function.uncurry H₁) 2 (prodIntervalMeasure P a b))
    (hp2 : IsStronglyPredictable ℱ H₂)
    (hm2 : MemLp (Function.uncurry H₂) 2 (prodIntervalMeasure P a b))
    (hae : Function.uncurry H₁ =ᵐ[prodIntervalMeasure P a b] Function.uncurry H₂) (t : ℝ≥0) :
    itoIntegralOn hW a b H₁ t =ᵐ[P] itoIntegralOn hW a b H₂ t := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hae_T : ∀ T : ℝ≥0,
      Function.uncurry (truncateIoc a b H₁) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (truncateIoc a b H₂) := fun T ↦ by
    have hm1' := hp1.measurable.mono ℱ.predictable_le_prod le_rfl
    have hm2' := hp2.measurable.mono ℱ.predictable_le_prod le_rfl
    have hae' : ∀ᵐ p ∂(timeIntervalMeasure a b).prod P,
        Function.uncurry H₁ p = Function.uncurry H₂ p := hae
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm1' hm2')] at hae'
    have hmt1 : Measurable (Function.uncurry (truncateIoc a b H₁)) := by
      rw [truncateIoc_eq_indicator]
      exact hm1'.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    have hmt2 : Measurable (Function.uncurry (truncateIoc a b H₂)) := by
      rw [truncateIoc_eq_indicator]
      exact hm2'.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    change ∀ᵐ p ∂(timeMeasure T).prod P,
      Function.uncurry (truncateIoc a b H₁) p = Function.uncurry (truncateIoc a b H₂) p
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmt1 hmt2)]
    have hle : (timeMeasure T).restrict (Set.Ioc a b) ≤ timeIntervalMeasure a b := by
      rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc, timeIntervalMeasure_def]
      exact Measure.restrict_mono_set _ Set.inter_subset_left
    have hae_sub := (ae_restrict_iff' measurableSet_Ioc).mp (ae_mono hle hae')
    filter_upwards [hae_sub] with s hs
    by_cases hsab : s ∈ Set.Ioc a b
    · filter_upwards [hs hsab] with ω hω
      change truncateIoc a b H₁ s ω = truncateIoc a b H₂ s ω
      rw [truncateIoc_of_mem hsab, truncateIoc_of_mem hsab]; exact hω
    · exact Eventually.of_forall fun ω ↦ by
        change truncateIoc a b H₁ s ω = truncateIoc a b H₂ s ω
        rw [truncateIoc_of_notMem hsab, truncateIoc_of_notMem hsab]
  exact (hW.itoIntegral_congr_indist hc (brownianIntegrable_truncateIoc hp1 hm1)
    (brownianIntegrable_truncateIoc hp2 hm2).isStronglyPredictable hae_T).ae_eq_eval t

private lemma driftIntegralOn_congr_rep_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b t : ℝ≥0} (htb : t ≤ b)
    {H₁ H₂ : ℝ≥0 → Ω → ℝ} (hp1 : IsStronglyPredictable ℱ H₁) (hp2 : IsStronglyPredictable ℱ H₂)
    (hae : Function.uncurry H₁ =ᵐ[prodIntervalMeasure P a b] Function.uncurry H₂) :
    driftIntegralOn a H₁ t =ᵐ[P] driftIntegralOn a H₂ t := by
  have hae_t : Function.uncurry H₁ =ᵐ[(timeIntervalMeasure a t).prod P] Function.uncurry H₂ :=
    ae_mono (prodIntervalMeasure_mono_right P htb) hae
  have hm1' := hp1.measurable.mono ℱ.predictable_le_prod le_rfl
  have hm2' := hp2.measurable.mono ℱ.predictable_le_prod le_rfl
  have hp' := (Measure.measurePreserving_swap (μ := P)
    (ν := timeIntervalMeasure a t)).quasiMeasurePreserving.ae_eq_comp hae_t
  have hae_s : ∀ᵐ ω ∂P,
      (fun s ↦ H₁ s ω) =ᵐ[timeIntervalMeasure a t] fun s ↦ H₂ s ω :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm1'.comp measurable_swap)
      (hm2'.comp measurable_swap))).mp hp'
  filter_upwards [hae_s] with ω hs
  rw [driftIntegralOn_def, driftIntegralOn_def, integral_congr_ae hs]

private lemma isStronglyPredictable_indicator_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u v : ℝ≥0} {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ u] g) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Set.Ioc u v then g ω else 0) := by
  let F : ℝ≥0 × Ω → ℝ := fun p ↦ if p.1 ∈ Set.Ioc u v then g p.2 else 0
  change StronglyMeasurable[ℱ.predictable] F
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨fun B hB ↦ ?_, ?_⟩
  · by_cases h0 : (0 : ℝ) ∈ B
    · have hpre : F ⁻¹' B =
          (Set.Ioc u v ×ˢ (g ⁻¹' B)) ∪ (Set.Ioc u v ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext ⟨s, ω⟩
        simp only [F, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
          Set.mem_univ, and_true]
        by_cases hs : s ∈ Set.Ioc u v <;> simp [hs, h0]
      rw [hpre]; exact (measurableSet_predictable_Ioc_prod u v (hg.measurable hB)).union
        (measurableSet_predictable_Ioc_prod u v MeasurableSet.univ).compl
    · have hpre : F ⁻¹' B = Set.Ioc u v ×ˢ (g ⁻¹' B) := by
        ext ⟨s, ω⟩; simp only [F, Set.mem_preimage, Set.mem_prod]
        by_cases hs : s ∈ Set.Ioc u v <;> simp [hs, h0]
      rw [hpre]; exact measurableSet_predictable_Ioc_prod u v (hg.measurable hB)
  · obtain ⟨c, hc_cnt, hc_sub⟩ := hg.isSeparable_range
    refine ⟨insert 0 c, hc_cnt.insert 0, ?_⟩; rintro _ ⟨⟨s, ω⟩, rfl⟩
    by_cases hs : s ∈ Set.Ioc u v
    · simp only [F, hs, ↓reduceIte]
      exact closure_mono (Set.subset_insert 0 c) (hc_sub ⟨ω, rfl⟩)
    · simp only [F, hs, ↓reduceIte]; exact subset_closure (Set.mem_insert 0 c)

/-- Any fixed point of `sdeOperator` whose Nemytskii compositions are square-integrable solves
Equation (4) in the sense of `IsSDESolution`. -/
theorem isSDESolution_of_isFixedPt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) {h₀ : Lp ℝ 2 P}
    {hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g}
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    {X : L2ContinuousAdapted ℱ P a b}
    (hfix : Function.IsFixedPt (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas) X)
    (hf_mem : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P a b))
    (hσ_mem : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P a b)) :
    IsSDESolution hW a b h₀ f σ X := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  let g₀ : Ω → ℝ := Classical.choose hh₀
  have hg₀_meas : StronglyMeasurable[ℱ a] g₀ := (Classical.choose_spec hh₀).1
  have hg₀_ae : (h₀ : Ω → ℝ) =ᵐ[P] g₀ := (Classical.choose_spec hh₀).2
  let H_sig := (nemytskiiL2 σ hσ_meas (toL2Adapted X)).rep
  let H_dri := (nemytskiiL2 f hf_meas (toL2Adapted X)).rep
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (if t ∈ Set.Ioc a b then g₀ ω else 0) + itoIntegralOn hW a b H_sig t ω +
      driftIntegralOn a (truncateIoc a b H_dri) t ω
  have hH_pred : IsStronglyPredictable ℱ H := by
    have h1 : IsStronglyPredictable ℱ (fun t ω ↦ if t ∈ Set.Ioc a b then g₀ ω else 0) :=
      isStronglyPredictable_indicator_Ioc hg₀_meas
    have h2 : IsStronglyPredictable ℱ (itoIntegralOn hW a b H_sig) :=
      hW.isStronglyPredictable_itoIntegral hc (brownianIntegrable_truncateIoc
        (nemytskiiL2 σ hσ_meas (toL2Adapted X)).isStronglyPredictable_rep
        (nemytskiiL2 σ hσ_meas (toL2Adapted X)).memLp_rep)
    have h3 : IsStronglyPredictable ℱ (driftIntegralOn a (truncateIoc a b H_dri)) := by
      have hdri_eq : driftIntegralOn a (truncateIoc a b H_dri) =
          fun t ω ↦ ∫ s in Set.Ioc 0 t, truncateIoc a b H_dri s ω ∂nnvolume := by
        ext t ω; rw [driftIntegralOn_def, timeIntervalMeasure_def, ← nnvolume_def,
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hsab : s ∈ Set.Ioc a b
        · have hs0 : s ∈ Set.Ioc a t ↔ s ∈ Set.Ioc 0 t :=
            ⟨fun h ↦ ⟨(zero_le : (0 : ℝ≥0) ≤ a).trans_lt h.1, h.2⟩, fun h ↦ ⟨hsab.1, h.2⟩⟩
          by_cases hst : s ∈ Set.Ioc a t
          · rw [Set.indicator_of_mem hst, Set.indicator_of_mem (hs0.mp hst)]
          · rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem (mt hs0.mpr hst)]
        · simp [Set.indicator_apply, truncateIoc_of_notMem hsab]
      rw [hdri_eq]
      exact isStronglyPredictable_integral_Ioc
        ((nemytskiiL2 f hf_meas (toL2Adapted X)).isStronglyPredictable_rep.measurable
          |>.isStronglyPredictable_ite_zero measurableSet_Ioc)
    exact (h1.add h2).add h3
  have hae_rhs : ∀ t : Set.Icc a b,
      (X t : Ω → ℝ) =ᵐ[P] fun ω ↦
        (h₀ : Ω → ℝ) ω + itoIntegralOn hW a b H_sig t.1 ω + driftIntegralOn a H_dri t.1 ω :=
    fun t ↦ by
      have hfix_t : (X t : Lp ℝ 2 P) =
          h₀ + itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t +
            driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t := by
        simpa [sdeOperator_def] using
          congrArg (fun Y : L2ContinuousAdapted ℱ P a b ↦ Y t) hfix.symm
      filter_upwards [Lp.coeFn_add (h₀ + itoIntegralCurve hW hc a b
          (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t)
          (driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t),
        Lp.coeFn_add h₀ (itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t),
        itoIntegralCurve_apply_ae hW hc a b _ t, driftIntegralCurve_apply_ae hab _ t]
        with ω hadd1 hadd2 hi hd
      rw [hfix_t, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hi, hd]
  have hH_ae_Ioc : ∀ t : Set.Icc a b, t.1 ∈ Set.Ioc a b → (X t : Ω → ℝ) =ᵐ[P] H t.1 :=
    fun t ht ↦ by
      have hdri_t :
          driftIntegralOn a (truncateIoc a b H_dri) t.1 = driftIntegralOn a H_dri t.1 := by
        ext ω; rw [driftIntegralOn_def, driftIntegralOn_def, timeIntervalMeasure_def]
        refine integral_congr_ae ?_
        change ∀ᵐ s ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Ioc a t.1),
          truncateIoc a b H_dri s ω = H_dri s ω
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs ↦ truncateIoc_of_mem ⟨hs.1, hs.2.trans t.2.2⟩ _ ω
      filter_upwards [hae_rhs t, hg₀_ae] with ω hr hg0
      change (X t : Ω → ℝ) ω = (if t.1 ∈ Set.Ioc a b then g₀ ω else 0) +
        itoIntegralOn hW a b H_sig t.1 ω + driftIntegralOn a (truncateIoc a b H_dri) t.1 ω
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, hdri_t, ← hg0]; exact hr
  have hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b) :=
    memLp_uncurry_of_Ioc_ae X hH_pred hH_ae_Ioc
  have hrep_eq : Function.uncurry H =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry (toL2Adapted X).rep := by
    rw [toL2Adapted_eq_mkOfPredictable_Ioc X hH_pred hH_mem hH_ae_Ioc]
    exact (L2Adapted.rep_mkOfPredictable_ae H hH_pred hH_mem).symm
  have hf_H_mem : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) :=
    hf_mem.ae_eq (hrep_eq.symm.mono fun p hp ↦ by
      change (toL2Adapted X).rep p.1 p.2 = H p.1 p.2 at hp
      change f p.1 p.2 ((toL2Adapted X).rep p.1 p.2) = f p.1 p.2 (H p.1 p.2)
      rw [hp])
  have hσ_H_mem : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) :=
    hσ_mem.ae_eq (hrep_eq.symm.mono fun p hp ↦ by
      change (toL2Adapted X).rep p.1 p.2 = H p.1 p.2 at hp
      change σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2) = σ p.1 p.2 (H p.1 p.2)
      rw [hp])
  have hσ_rep_ae : Function.uncurry H_sig =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry (fun s ω' ↦ σ s ω' (H s ω')) := by
    refine (nemytskiiL2_rep_ae hσ_meas (toL2Adapted X) hσ_mem).trans ?_
    exact hrep_eq.symm.mono fun p hp ↦ by
      change (toL2Adapted X).rep p.1 p.2 = H p.1 p.2 at hp
      change σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2) = σ p.1 p.2 (H p.1 p.2)
      rw [hp]
  have hf_rep_ae : Function.uncurry H_dri =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry (fun s ω' ↦ f s ω' (H s ω')) := by
    refine (nemytskiiL2_rep_ae hf_meas (toL2Adapted X) hf_mem).trans ?_
    exact hrep_eq.symm.mono fun p hp ↦ by
      change (toL2Adapted X).rep p.1 p.2 = H p.1 p.2 at hp
      change f p.1 p.2 ((toL2Adapted X).rep p.1 p.2) = f p.1 p.2 (H p.1 p.2)
      rw [hp]
  refine ⟨H, hH_pred, hH_ae_Ioc, hf_H_mem, hσ_H_mem, fun t ↦ ?_⟩
  have hito_eq := itoIntegralOn_congr_rep_ae hW hc
    (nemytskiiL2 σ hσ_meas (toL2Adapted X)).isStronglyPredictable_rep
    (nemytskiiL2 σ hσ_meas (toL2Adapted X)).memLp_rep
    (isStronglyPredictable_nemytskii hσ_meas hH_pred) hσ_H_mem hσ_rep_ae t.1
  have hdrift_eq := driftIntegralOn_congr_rep_ae t.2.2
    (nemytskiiL2 f hf_meas (toL2Adapted X)).isStronglyPredictable_rep
    (isStronglyPredictable_nemytskii hf_meas hH_pred) hf_rep_ae
  filter_upwards [hae_rhs t, hito_eq, hdrift_eq] with ω hr hi hd
  rw [hr, hi, hd]

/-- Any `IsSDESolution` with initial condition `hh₀` is a fixed point of `sdeOperator`. -/
theorem isFixedPt_of_isSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) {h₀ : Lp ℝ 2 P}
    {hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g}
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    {X : L2ContinuousAdapted ℱ P a b}
    (hsol : IsSDESolution hW a b h₀ f σ X) :
    Function.IsFixedPt (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas) X := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨H, hH_pred, hH_ae, hf_mem, hσ_mem, heq⟩ := hsol
  have hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b) :=
    memLp_uncurry_of_Ioc_ae X hH_pred hH_ae
  have htoL2 : toL2Adapted X = L2Adapted.mkOfPredictable H hH_pred hH_mem :=
    toL2Adapted_eq_mkOfPredictable_Ioc X hH_pred hH_mem hH_ae
  have hrep_eq : Function.uncurry H =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry (toL2Adapted X).rep := by
    rw [htoL2]; exact (L2Adapted.rep_mkOfPredictable_ae H hH_pred hH_mem).symm
  have hf_mem_rep : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P a b) :=
    hf_mem.ae_eq (hrep_eq.mono fun p hp ↦ by
      change H p.1 p.2 = (toL2Adapted X).rep p.1 p.2 at hp
      change f p.1 p.2 (H p.1 p.2) = f p.1 p.2 ((toL2Adapted X).rep p.1 p.2)
      rw [hp])
  have hσ_mem_rep : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P a b) :=
    hσ_mem.ae_eq (hrep_eq.mono fun p hp ↦ by
      change H p.1 p.2 = (toL2Adapted X).rep p.1 p.2 at hp
      change σ p.1 p.2 (H p.1 p.2) = σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2)
      rw [hp])
  have hσ_rep_ae : Function.uncurry (nemytskiiL2 σ hσ_meas (toL2Adapted X)).rep =ᵐ[
      prodIntervalMeasure P a b] Function.uncurry (fun s ω ↦ σ s ω (H s ω)) :=
    (nemytskiiL2_rep_ae hσ_meas (toL2Adapted X) hσ_mem_rep).trans
      (hrep_eq.symm.mono fun p hp ↦ by
        change (toL2Adapted X).rep p.1 p.2 = H p.1 p.2 at hp
        change σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2) = σ p.1 p.2 (H p.1 p.2)
        rw [hp])
  have hf_rep_ae : Function.uncurry (nemytskiiL2 f hf_meas (toL2Adapted X)).rep =ᵐ[
      prodIntervalMeasure P a b] Function.uncurry (fun s ω ↦ f s ω (H s ω)) :=
    (nemytskiiL2_rep_ae hf_meas (toL2Adapted X) hf_mem_rep).trans
      (hrep_eq.symm.mono fun p hp ↦ by
        change (toL2Adapted X).rep p.1 p.2 = H p.1 p.2 at hp
        change f p.1 p.2 ((toL2Adapted X).rep p.1 p.2) = f p.1 p.2 (H p.1 p.2)
        rw [hp])
  apply Subtype.ext; ext1 t; apply Lp.ext
  have hito_eq := itoIntegralOn_congr_rep_ae hW hc
    (nemytskiiL2 σ hσ_meas (toL2Adapted X)).isStronglyPredictable_rep
    (nemytskiiL2 σ hσ_meas (toL2Adapted X)).memLp_rep
    (isStronglyPredictable_nemytskii hσ_meas hH_pred) hσ_mem hσ_rep_ae t.1
  have hdrift_eq := driftIntegralOn_congr_rep_ae t.2.2
    (nemytskiiL2 f hf_meas (toL2Adapted X)).isStronglyPredictable_rep
    (isStronglyPredictable_nemytskii hf_meas hH_pred) hf_rep_ae
  filter_upwards [Lp.coeFn_add (h₀ + itoIntegralCurve hW hc a b
      (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t)
      (driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t),
    Lp.coeFn_add h₀ (itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t),
    itoIntegralCurve_apply_ae hW hc a b _ t, driftIntegralCurve_apply_ae hab _ t,
    hito_eq, hdrift_eq, heq t] with ω hadd1 hadd2 hi hd hi' hd' hxt
  have hpt : (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t : Lp ℝ 2 P) =
      h₀ + itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t +
        driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t := by
    simp [sdeOperator_def]
  rw [hpt, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hi, hd, hi', hd', ← hxt]

end SdeOperator

/-! ### Closed convex ball in `L2ContinuousAdapted` (Section 3, Step 1) -/

section BallGeometry

/-- Closed ball `{X : L2ContinuousAdapted ℱ P a b | ‖X‖ ≤ r}` of radius `r`. -/
noncomputable def sdeBall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (r : ℝ) :
    Set (L2ContinuousAdapted ℱ P a b) :=
  Metric.closedBall 0 r

/-- Unfolding characterization of `sdeBall`. -/
@[simp] theorem mem_sdeBall_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {r : ℝ}
    {X : L2ContinuousAdapted ℱ P a b} :
    X ∈ sdeBall ℱ P a b r ↔ ‖X‖ ≤ r :=
  Metric.mem_closedBall.trans (by simp [dist_zero_right])

/-- Step 1(A): `sdeBall ℱ P a b r` is closed in `L2ContinuousAdapted ℱ P a b`. -/
theorem isClosed_sdeBall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (r : ℝ) :
    IsClosed (sdeBall ℱ P a b r) :=
  Metric.isClosed_closedBall

/-- Step 1(B): `sdeBall ℱ P a b r` is convex in `L2ContinuousAdapted ℱ P a b`. -/
theorem convex_sdeBall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (r : ℝ) :
    Convex ℝ (sdeBall ℱ P a b r) :=
  convex_closedBall 0 r

/-- `sdeBall ℱ P a b r` is bornologically bounded. -/
theorem isBounded_sdeBall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (r : ℝ) :
    Bornology.IsBounded (sdeBall ℱ P a b r) :=
  Metric.isBounded_closedBall

/-- `sdeBall ℱ P a b r` is nonempty whenever `0 ≤ r`. -/
theorem nonempty_sdeBall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    (sdeBall ℱ P a b r).Nonempty :=
  Metric.nonempty_closedBall.mpr hr

end BallGeometry

/-! ### Continuity, moment bounds, equicontinuity, and Lipschitz estimates -/

section OperatorEstimates

private lemma sq_add_three_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma sq_add_two_le (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- Step 2(a): continuity of `sdeOperator` on `L2ContinuousAdapted ℱ P a b` when `f, σ` are
predictable, continuous in the state variable, and uniformly bounded on `(a, b] × Ω × ℝ`. -/
theorem continuous_sdeOperator_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hf_cont : ∀ s ∈ Set.Ioc a b, ∀ ω, Continuous (f s ω))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (hσ_cont : ∀ s ∈ Set.Ioc a b, ∀ ω, Continuous (σ s ω))
    {d : ℝ} (hd : ∀ s ∈ Set.Ioc a b, ∀ ω x, |f s ω x| ≤ d ∧ |σ s ω x| ≤ d) :
    Continuous (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas) := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hσ_nem : Continuous (nemytskiiL2 σ hσ_meas (P := P) (a := a) (b := b)) :=
    continuous_nemytskiiL2_of_bound hσ_meas hσ_cont fun s hs ω x ↦ (hd s hs ω x).2
  have hf_nem : Continuous (nemytskiiL2 f hf_meas (P := P) (a := a) (b := b)) :=
    continuous_nemytskiiL2_of_bound hf_meas hf_cont fun s hs ω x ↦ (hd s hs ω x).1
  unfold sdeOperator
  exact (continuous_const.add ((itoIntegralCLM hW hc a b).continuous.comp
    (hσ_nem.comp toL2Adapted.continuous))).add
    ((driftIntegralCLM ℱ P a b).continuous.comp (hf_nem.comp toL2Adapted.continuous))

/-- Step 2(b) / Step 3: pointwise second-moment bound
`‖sdeOperator ... X t‖² ≤ 3 ‖h₀‖² + 3 (1 + b - a) (b - a) d²` at every `t ∈ [a, b]`. -/
theorem norm_sdeOperator_apply_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ s ∈ Set.Ioc a b, ∀ ω x, |f s ω x| ≤ d ∧ |σ s ω x| ≤ d)
    (X : L2ContinuousAdapted ℱ P a b) (t : Set.Icc a b) :
    ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t‖ ^ 2 ≤
      3 * ‖h₀‖ ^ 2 + 3 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * d ^ 2 := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have htri : ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t‖ ≤
      ‖h₀‖ + ‖itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t‖ +
        ‖driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t‖ := by
    have hpt : (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t : Lp ℝ 2 P) =
        h₀ + itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t +
          driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t := by
      simp [sdeOperator_def]
    rw [hpt]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hito_sq : ‖itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t‖ ^ 2 ≤
      ((b : ℝ) - (a : ℝ)) * d ^ 2 := by
    calc ‖itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t‖ ^ 2
        ≤ ‖itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X))‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (L2ContinuousAdapted.norm_apply_le _ t) 2
      _ ≤ ‖nemytskiiL2 σ hσ_meas (toL2Adapted X)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_itoIntegralCurve_le hW hc a b _) 2
      _ ≤ ((b : ℝ) - (a : ℝ)) * d ^ 2 :=
          norm_nemytskiiL2_sq_le hab hσ_meas _ hd0 fun s hs ω x ↦ (hd s hs ω x).2
  have hdrift_sq : ‖driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t‖ ^ 2 ≤
      ((b : ℝ) - (a : ℝ)) * (((b : ℝ) - (a : ℝ)) * d ^ 2) := by
    have h1 : ‖driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X))‖ ≤
        Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖nemytskiiL2 f hf_meas (toL2Adapted X)‖ :=
      norm_driftIntegralCurve_le a b _
    have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
    calc ‖driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t‖ ^ 2
        ≤ ‖driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X))‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (L2ContinuousAdapted.norm_apply_le _ t) 2
      _ ≤ (Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖nemytskiiL2 f hf_meas (toL2Adapted X)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ((b : ℝ) - (a : ℝ)) * ‖nemytskiiL2 f hf_meas (toL2Adapted X)‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hba]
      _ ≤ ((b : ℝ) - (a : ℝ)) * (((b : ℝ) - (a : ℝ)) * d ^ 2) :=
          mul_le_mul_of_nonneg_left
            (norm_nemytskiiL2_sq_le hab hf_meas _ hd0 fun s hs ω x ↦ (hd s hs ω x).1) hba
  calc ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t‖ ^ 2
      ≤ (‖h₀‖ + ‖itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t‖ +
          ‖driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 3 * ‖h₀‖ ^ 2 +
          3 * ‖itoIntegralCurve hW hc a b (nemytskiiL2 σ hσ_meas (toL2Adapted X)) t‖ ^ 2 +
          3 * ‖driftIntegralCurve a b (nemytskiiL2 f hf_meas (toL2Adapted X)) t‖ ^ 2 :=
        sq_add_three_le _ _ _
    _ ≤ 3 * ‖h₀‖ ^ 2 + 3 * (((b : ℝ) - (a : ℝ)) * d ^ 2) +
          3 * (((b : ℝ) - (a : ℝ)) * (((b : ℝ) - (a : ℝ)) * d ^ 2)) := by
        linarith
    _ = 3 * ‖h₀‖ ^ 2 + 3 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * d ^ 2 := by ring

/-- Step 2(b) & Step 3: under `3 ‖h₀‖² + 3 (1 + b - a) (b - a) d² ≤ r²` with `0 ≤ r`,
`sdeOperator` maps `sdeBall ℱ P a b r` into itself. -/
theorem mapsTo_sdeBall_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    {d r : ℝ} (hd0 : 0 ≤ d) (hr : 0 ≤ r)
    (hd : ∀ s ∈ Set.Ioc a b, ∀ ω x, |f s ω x| ≤ d ∧ |σ s ω x| ≤ d)
    (hball : 3 * ‖h₀‖ ^ 2 + 3 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * d ^ 2 ≤ r ^ 2) :
    Set.MapsTo (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas)
      (sdeBall ℱ P a b r) (sdeBall ℱ P a b r) := by
  intro X _
  rw [mem_sdeBall_iff]
  refine L2ContinuousAdapted.norm_le_of_forall hr fun t ↦ ?_
  have hsq : ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t‖ ^ 2 ≤ r ^ 2 :=
    (norm_sdeOperator_apply_sq_le hW hc hab h₀ hh₀ hf_meas hσ_meas hd0 hd X t).trans hball
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hr]
  exact Real.sqrt_le_sqrt hsq

/-- Step 2(c) increment bound: for all `X : L2ContinuousAdapted ℱ P a b` and `t₁, t₂ ∈ [a, b]`,
`‖(A X) t₂ - (A X) t₁‖² ≤ 2 (1 + b - a) |t₂ - t₁| d²`. -/
theorem norm_sdeOperator_sub_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    {d : ℝ} (_hd0 : 0 ≤ d)
    (hd : ∀ s ∈ Set.Ioc a b, ∀ ω x, |f s ω x| ≤ d ∧ |σ s ω x| ≤ d)
    (X : L2ContinuousAdapted ℱ P a b) (t₁ t₂ : Set.Icc a b) :
    ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t₂ -
        sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t₁‖ ^ 2 ≤
      2 * (1 + ((b : ℝ) - (a : ℝ))) * |(t₂.1 : ℝ) - (t₁.1 : ℝ)| * d ^ 2 := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Yσ := nemytskiiL2 σ hσ_meas (toL2Adapted X)
  let Yf := nemytskiiL2 f hf_meas (toL2Adapted X)
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hdiff_eq : sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t₂ -
      sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t₁ =
      (itoIntegralCurve hW hc a b Yσ t₂ - itoIntegralCurve hW hc a b Yσ t₁) +
        (driftIntegralCurve a b Yf t₂ - driftIntegralCurve a b Yf t₁) := by
    have hpt1 : (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t₁ : Lp ℝ 2 P) =
        h₀ + itoIntegralCurve hW hc a b Yσ t₁ + driftIntegralCurve a b Yf t₁ := by
      simp [sdeOperator_def, Yσ, Yf]
    have hpt2 : (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t₂ : Lp ℝ 2 P) =
        h₀ + itoIntegralCurve hW hc a b Yσ t₂ + driftIntegralCurve a b Yf t₂ := by
      simp [sdeOperator_def, Yσ, Yf]
    rw [hpt1, hpt2]; abel
  have hslice_bound : ∀ (G : ℝ≥0 → Ω → ℝ → ℝ)
      (hG_meas : Measurable[ℱ.predictable.prod inferInstance]
        (fun q : (ℝ≥0 × Ω) × ℝ ↦ G q.1.1 q.1.2 q.2))
      (hG_bdd : ∀ s ∈ Set.Ioc a b, ∀ ω x, |G s ω x| ≤ d)
      {u v : Set.Icc a b} (huv : u ≤ v),
      (∫ p, ((nemytskiiL2 G hG_meas (toL2Adapted X)).rep p.1 p.2) ^ 2
        ∂(prodIntervalMeasure P u.1 v.1)) ≤ ((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2 := by
    intro G hG_meas hG_bdd u v huv
    have hmem := memLp_nemytskii_of_bound (P := P) hG_meas
      (toL2Adapted X).isStronglyPredictable_rep hG_bdd
    have hae := ae_mono (prodIntervalMeasure_mono P u.2.1 v.2.2)
      (nemytskiiL2_rep_ae hG_meas (toL2Adapted X) hmem)
    rw [integral_congr_ae (by
      filter_upwards [hae] with p hp
      change (nemytskiiL2 G hG_meas (toL2Adapted X)).rep p.1 p.2 =
        G p.1 p.2 ((toL2Adapted X).rep p.1 p.2) at hp
      rw [hp])]
    have hae_le : ∀ᵐ p ∂(prodIntervalMeasure P u.1 v.1),
        (G p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) ^ 2 ≤ d ^ 2 := by
      refine (Measure.ae_prod_iff_ae_ae
        (p := fun p : ℝ≥0 × Ω ↦ (G p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) ^ 2 ≤ d ^ 2)
        (measurableSet_le
          (((isStronglyPredictable_nemytskii hG_meas
            (toL2Adapted X).isStronglyPredictable_rep).measurable.mono
            ℱ.predictable_le_prod le_rfl).pow_const 2) measurable_const)).mpr ?_
      rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ Eventually.of_forall fun ω ↦ ?_
      have hsab : s ∈ Set.Ioc a b := ⟨u.2.1.trans_lt hs.1, hs.2.trans v.2.2⟩
      exact sq_le_sq' (by linarith [abs_le.mp (hG_bdd s hsab ω ((toL2Adapted X).rep s ω))])
        (abs_le.mp (hG_bdd s hsab ω ((toL2Adapted X).rep s ω))).2
    refine (integral_mono_ae ((hmem.mono_measure
        (prodIntervalMeasure_mono P u.2.1 v.2.2)).integrable_sq)
      (integrable_const _) hae_le).trans_eq ?_
    rw [integral_const, smul_eq_mul, prodIntervalMeasure_def, Measure.real_def,
      ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := P), mul_one, ← Measure.real_def, timeIntervalMeasure_real_univ huv,
      mul_comm]
  have hordered : ∀ u v : Set.Icc a b, u ≤ v →
      ‖(itoIntegralCurve hW hc a b Yσ v - itoIntegralCurve hW hc a b Yσ u) +
        (driftIntegralCurve a b Yf v - driftIntegralCurve a b Yf u)‖ ^ 2 ≤
      2 * (1 + ((b : ℝ) - (a : ℝ))) * ((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2 := by
    intro u v huv
    have hvu : 0 ≤ (v.1 : ℝ) - (u.1 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)
    have hvub : (v.1 : ℝ) - (u.1 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
      sub_le_sub (NNReal.coe_le_coe.mpr v.2.2) (NNReal.coe_le_coe.mpr u.2.1)
    have hito := norm_itoIntegralCurve_sub_sq hW hc a b Yσ huv
    have hdrift := norm_driftIntegralCurve_sub_sq_le hab Yf huv
    have hs1 := hslice_bound σ hσ_meas (fun s hs ω x ↦ (hd s hs ω x).2) huv
    have hs2 := hslice_bound f hf_meas (fun s hs ω x ↦ (hd s hs ω x).1) huv
    calc ‖(itoIntegralCurve hW hc a b Yσ v - itoIntegralCurve hW hc a b Yσ u) +
            (driftIntegralCurve a b Yf v - driftIntegralCurve a b Yf u)‖ ^ 2
        ≤ (‖itoIntegralCurve hW hc a b Yσ v - itoIntegralCurve hW hc a b Yσ u‖ +
            ‖driftIntegralCurve a b Yf v - driftIntegralCurve a b Yf u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * ‖itoIntegralCurve hW hc a b Yσ v - itoIntegralCurve hW hc a b Yσ u‖ ^ 2 +
            2 * ‖driftIntegralCurve a b Yf v - driftIntegralCurve a b Yf u‖ ^ 2 :=
          sq_add_two_le _ _
      _ ≤ 2 * (((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2) +
            2 * (((v.1 : ℝ) - (u.1 : ℝ)) * (((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2)) := by
          rw [hito]; linarith [mul_le_mul_of_nonneg_left hs2 hvu]
      _ ≤ 2 * (((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2) +
            2 * (((b : ℝ) - (a : ℝ)) * (((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2)) := by
          have hmul : ((v.1 : ℝ) - (u.1 : ℝ)) * (((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2) ≤
              ((b : ℝ) - (a : ℝ)) * (((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2) :=
            mul_le_mul_of_nonneg_right hvub (mul_nonneg hvu (sq_nonneg d))
          linarith
      _ = 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((v.1 : ℝ) - (u.1 : ℝ)) * d ^ 2 := by ring
  rw [hdiff_eq]
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
    exact hordered t₁ t₂ hle
  · rw [← norm_neg, neg_add, neg_sub, neg_sub, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
    exact hordered t₂ t₁ hle

/-- Step 2(c): equicontinuity of `{sdeOperator ... X | X ∈ S}` in `C([a, b], Lp ℝ 2 P)` for any
set `S : Set (L2ContinuousAdapted ℱ P a b)`. -/
theorem equicontinuous_sdeOperator_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ s ∈ Set.Ioc a b, ∀ ω x, |f s ω x| ≤ d ∧ |σ s ω x| ≤ d)
    (S : Set (L2ContinuousAdapted ℱ P a b)) :
    Equicontinuous (fun X : S ↦ ⇑((sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.1 :
      L2ContinuousAdapted ℱ P a b) : C(Set.Icc a b, Lp ℝ 2 P))) := by
  let C : ℝ := 2 * (1 + ((b : ℝ) - (a : ℝ))) * d ^ 2
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine Metric.equicontinuous_of_continuity_modulus
    (fun r : ℝ ↦ Real.sqrt (C * r)) ?_ _ fun t₁ t₂ X ↦ ?_
  · simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := C)).mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))))
  · have hsq : dist ((sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.1) t₁)
        ((sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.1) t₂) ^ 2 ≤
        C * dist t₁ t₂ := by
      rw [dist_eq_norm, norm_sub_rev, Subtype.dist_eq, NNReal.dist_eq, abs_sub_comm]
      calc ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.1 t₂ -
              sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.1 t₁‖ ^ 2
          ≤ 2 * (1 + ((b : ℝ) - (a : ℝ))) * |(t₂.1 : ℝ) - (t₁.1 : ℝ)| * d ^ 2 :=
            norm_sdeOperator_sub_sq_le hW hc hab h₀ hh₀ hf_meas hσ_meas hd0 hd X.1 t₁ t₂
        _ = C * |(t₂.1 : ℝ) - (t₁.1 : ℝ)| := by dsimp [C]; ring
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hsq

/-- Section 4 slice Lipschitz bound at `t ∈ [a, b]`:
`‖(A X) t - (A Y) t‖² ≤
  2 c² (1 + b - a) ∫_{(a, t] × Ω} ((toL2Adapted X).rep - (toL2Adapted Y).rep)²`. -/
theorem norm_sdeOperator_apply_sub_sq_lip_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hf0 : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (hσ0 : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {k₁ k₂ c : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₁c : k₁ ≤ c) (hk₂c : k₂ ≤ c)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|)
    (X Y : L2ContinuousAdapted ℱ P a b) (t : Set.Icc a b) :
    ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t -
        sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y t‖ ^ 2 ≤
      2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) *
        ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
          ∂(prodIntervalMeasure P a t.1) := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  let YσX := nemytskiiL2 σ hσ_meas (toL2Adapted X)
  let YσY := nemytskiiL2 σ hσ_meas (toL2Adapted Y)
  let YfX := nemytskiiL2 f hf_meas (toL2Adapted X)
  let YfY := nemytskiiL2 f hf_meas (toL2Adapted Y)
  have hc0 : 0 ≤ c := hk₁.trans hk₁c
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hdiff_eq : sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t -
      sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y t =
      itoIntegralCurve hW hc a b (YσX - YσY) t + driftIntegralCurve a b (YfX - YfY) t := by
    have hptX : (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t : Lp ℝ 2 P) =
        h₀ + itoIntegralCurve hW hc a b YσX t + driftIntegralCurve a b YfX t := by
      simp [sdeOperator_def, YσX, YfX]
    have hptY : (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y t : Lp ℝ 2 P) =
        h₀ + itoIntegralCurve hW hc a b YσY t + driftIntegralCurve a b YfY t := by
      simp [sdeOperator_def, YσY, YfY]
    have h1 : sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t -
        sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y t =
        (itoIntegralCurve hW hc a b YσX t - itoIntegralCurve hW hc a b YσY t) +
          (driftIntegralCurve a b YfX t - driftIntegralCurve a b YfY t) := by
      rw [hptX, hptY]; abel
    have hdri_sub : driftIntegralCurve a b YfX - driftIntegralCurve a b YfY =
        driftIntegralCurve a b (YfX - YfY) := by
      simpa [driftIntegralCLM_apply] using (map_sub (driftIntegralCLM ℱ P a b) YfX YfY).symm
    have hdri_sub_t : (driftIntegralCurve a b YfX t : Lp ℝ 2 P) - driftIntegralCurve a b YfY t =
        driftIntegralCurve a b (YfX - YfY) t :=
      congrArg (fun Z : L2ContinuousAdapted ℱ P a b ↦ (Z t : Lp ℝ 2 P)) hdri_sub
    rw [h1, itoIntegralCurve_sub hW hc a b YσX YσY, hdri_sub_t]; rfl
  have hito_rep : ∫ p, ((YσX - YσY).rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) =
      ∫ p, (YσX.rep p.1 p.2 - YσY.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) := by
    refine integral_congr_ae ?_
    have hae := ae_mono (prodIntervalMeasure_mono_right P t.2.2) (YσX - YσY).ae_eq_rep
    have haeX := ae_mono (prodIntervalMeasure_mono_right P t.2.2) YσX.ae_eq_rep
    have haeY := ae_mono (prodIntervalMeasure_mono_right P t.2.2) YσY.ae_eq_rep
    have hae_sub := ae_mono (prodIntervalMeasure_mono_right P t.2.2)
      (Lp.coeFn_sub (YσX : Lp ℝ 2 (prodIntervalMeasure P a b))
        (YσY : Lp ℝ 2 (prodIntervalMeasure P a b)))
    filter_upwards [hae, haeX, haeY, hae_sub] with p h1 hx hy hsub
    have h1' : (YσX - YσY).rep p.1 p.2 =
        ((YσX : Lp ℝ 2 (prodIntervalMeasure P a b)) - YσY) p := h1
    rw [h1', hsub, Pi.sub_apply, ← hx, ← hy]; rfl
  have hdrift_rep : ∫ p, ((YfX - YfY).rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) =
      ∫ p, (YfX.rep p.1 p.2 - YfY.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) := by
    refine integral_congr_ae ?_
    have hae := ae_mono (prodIntervalMeasure_mono_right P t.2.2) (YfX - YfY).ae_eq_rep
    have haeX := ae_mono (prodIntervalMeasure_mono_right P t.2.2) YfX.ae_eq_rep
    have haeY := ae_mono (prodIntervalMeasure_mono_right P t.2.2) YfY.ae_eq_rep
    have hae_sub := ae_mono (prodIntervalMeasure_mono_right P t.2.2)
      (Lp.coeFn_sub (YfX : Lp ℝ 2 (prodIntervalMeasure P a b))
        (YfY : Lp ℝ 2 (prodIntervalMeasure P a b)))
    filter_upwards [hae, haeX, haeY, hae_sub] with p h1 hx hy hsub
    have h1' : (YfX - YfY).rep p.1 p.2 =
        ((YfX : Lp ℝ 2 (prodIntervalMeasure P a b)) - YfY) p := h1
    rw [h1', hsub, Pi.sub_apply, ← hx, ← hy]; rfl
  have hito_bound : ‖itoIntegralCurve hW hc a b (YσX - YσY) t‖ ^ 2 ≤
      c ^ 2 * ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
        ∂(prodIntervalMeasure P a t.1) := by
    rw [norm_itoIntegralCurve_apply_sq, hito_rep]
    refine (norm_nemytskiiL2_sub_sq_Ioc_le t.2.2 hσ_meas hσ0 hσ_lip
      (toL2Adapted X) (toL2Adapted Y)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk₂ hk₂c 2)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hdrift_bound : ‖driftIntegralCurve a b (YfX - YfY) t‖ ^ 2 ≤
      c ^ 2 * ((b : ℝ) - (a : ℝ)) *
        ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
          ∂(prodIntervalMeasure P a t.1) := by
    have hta : 0 ≤ (t.1 : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr t.2.1)
    have htab : (t.1 : ℝ) - (a : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
      sub_le_sub_right (NNReal.coe_le_coe.mpr t.2.2) (a : ℝ)
    have h1 := norm_driftIntegralCurve_apply_sq_le hab (YfX - YfY) t
    rw [hdrift_rep] at h1
    have h2 := (norm_nemytskiiL2_sub_sq_Ioc_le t.2.2 hf_meas hf0 hf_lip
      (toL2Adapted X) (toL2Adapted Y)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk₁ hk₁c 2)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    calc ‖driftIntegralCurve a b (YfX - YfY) t‖ ^ 2
        ≤ ((t.1 : ℝ) - (a : ℝ)) *
            ∫ p, (YfX.rep p.1 p.2 - YfY.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1) := h1
      _ ≤ ((b : ℝ) - (a : ℝ)) *
            (c ^ 2 * ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
              ∂(prodIntervalMeasure P a t.1)) :=
          mul_le_mul htab h2 (integral_nonneg fun _ ↦ sq_nonneg _) hba
      _ = c ^ 2 * ((b : ℝ) - (a : ℝ)) *
            ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
              ∂(prodIntervalMeasure P a t.1) := by ring
  rw [hdiff_eq]
  calc ‖itoIntegralCurve hW hc a b (YσX - YσY) t + driftIntegralCurve a b (YfX - YfY) t‖ ^ 2
      ≤ (‖itoIntegralCurve hW hc a b (YσX - YσY) t‖ +
          ‖driftIntegralCurve a b (YfX - YfY) t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * ‖itoIntegralCurve hW hc a b (YσX - YσY) t‖ ^ 2 +
          2 * ‖driftIntegralCurve a b (YfX - YfY) t‖ ^ 2 := sq_add_two_le _ _
    _ ≤ 2 * (c ^ 2 * ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
            ∂(prodIntervalMeasure P a t.1)) +
          2 * (c ^ 2 * ((b : ℝ) - (a : ℝ)) *
            ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
              ∂(prodIntervalMeasure P a t.1)) := by linarith
    _ = 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) *
          ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
            ∂(prodIntervalMeasure P a t.1) := by ring

/-- Section 4 full-interval Lipschitz bound in `L2ContinuousAdapted`:
`‖sdeOperator ... X - sdeOperator ... Y‖² ≤ 2 c² (1 + b - a) (b - a) ‖X - Y‖²`. -/
theorem norm_sdeOperator_sub_sq_lip_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hf0 : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (hσ0 : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {k₁ k₂ c : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₁c : k₁ ≤ c) (hk₂c : k₂ ≤ c)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|)
    (X Y : L2ContinuousAdapted ℱ P a b) :
    ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X -
        sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y‖ ^ 2 ≤
      2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2 := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc0 : 0 ≤ c := hk₁.trans hk₁c
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hconst_nonneg : 0 ≤ 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) := by
    positivity
  have hnorm_le : ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X -
      sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y‖ ≤
      Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2) := by
    refine L2ContinuousAdapted.norm_le_of_forall (Real.sqrt_nonneg _) fun t ↦ ?_
    have hslice : ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
        ∂(prodIntervalMeasure P a t.1) ≤ ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2 := by
      have hae_sub : (fun p : ℝ≥0 × Ω ↦ ((toL2Adapted (X - Y)).rep p.1 p.2) ^ 2) =ᵐ[
          prodIntervalMeasure P a t.1]
          fun p : ℝ≥0 × Ω ↦ ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2 := by
        refine ae_mono (prodIntervalMeasure_mono_right P t.2.2) ?_
        have hlin : (toL2Adapted (X - Y) : Lp ℝ 2 (prodIntervalMeasure P a b)) =
            (toL2Adapted X : Lp ℝ 2 (prodIntervalMeasure P a b)) -
              (toL2Adapted Y : Lp ℝ 2 (prodIntervalMeasure P a b)) :=
          congrArg Subtype.val (map_sub toL2Adapted X Y)
        filter_upwards [(toL2Adapted (X - Y)).ae_eq_rep,
          Lp.coeFn_sub (toL2Adapted X : Lp ℝ 2 (prodIntervalMeasure P a b))
            (toL2Adapted Y : Lp ℝ 2 (prodIntervalMeasure P a b)),
          (toL2Adapted X).ae_eq_rep, (toL2Adapted Y).ae_eq_rep] with p h1 hsub hx hy
        have h1' : (toL2Adapted (X - Y)).rep p.1 p.2 =
            ((toL2Adapted (X - Y) : Lp ℝ 2 (prodIntervalMeasure P a b))) p := h1
        change ((toL2Adapted (X - Y)).rep p.1 p.2) ^ 2 =
          ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
        rw [h1', hlin, hsub, Pi.sub_apply, ← hx, ← hy]; rfl
      rw [← integral_congr_ae hae_sub]
      calc ∫ p, ((toL2Adapted (X - Y)).rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1)
          ≤ ∫ p, ((toL2Adapted (X - Y)).rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a b) :=
            integral_mono_measure (prodIntervalMeasure_mono_right P t.2.2)
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (toL2Adapted (X - Y)).memLp_rep.integrable_sq
        _ = ‖toL2Adapted (X - Y)‖ ^ 2 := (toL2Adapted (X - Y)).norm_sq_eq_integral.symm
        _ ≤ (Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖X - Y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_toL2Adapted_le hab (X - Y)) 2
        _ = ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hba]
    have hpt_sq : ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t -
        sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y t‖ ^ 2 ≤
        2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2 := by
      calc ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t -
              sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y t‖ ^ 2
          ≤ 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) *
              ∫ p, ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
                ∂(prodIntervalMeasure P a t.1) :=
            norm_sdeOperator_apply_sub_sq_lip_le hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
              hk₁ hk₂ hk₁c hk₂c hf_lip hσ_lip X Y t
        _ ≤ 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * (((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hslice (by positivity)
        _ = 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hpt_sq
  calc ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X -
          sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y‖ ^ 2
      ≤ (Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) *
          ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * ‖X - Y‖ ^ 2 :=
        Real.sq_sqrt (mul_nonneg hconst_nonneg (sq_nonneg _))

end OperatorEstimates

end Papers.arxiv_1211_1249

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brahim Brahimi, "Involving copula functions
   in Conditional Tail Expectation", arXiv:1205.4345v4, https://arxiv.org/abs/1205.4345v4.
   Original paper copyright (c) 2012-2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1205_4345.MainFormula

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Archimedean, Gumbel–Hougaard, and Clayton CCTE Examples (`arXiv:1205.4345v4`)

This module formalizes Sections 4.2, 4.2.1, 4.2.2, and 5 of Brahim Brahimi's paper *Involving
copula functions in Conditional Tail Expectation* (`arXiv:1205.4345v4`, `CCTE-rev2014.tex`, revised
April 2, 2014):

1. **Non-PQD of finite Archimedean copulas** (Section 4.2, lines `604–607`): every copula generated
   by a finite Archimedean generator fails positive quadrant dependence (`Copula.indep ≤ C`) on
   its canonical interior zero divisor `archimedeanZeroDivisor`.
2. **Gumbel–Hougaard CCTE example** (Section 4.2.1, Eq. (4.9), lines `663–728`):
   re-exports and specializations of `Copula.gumbelHougaard` (`θ = 1` independence, PQD, strict
   upper separation, `θ → ∞` Fréchet upper limit, extremal tail dependence, and Kendall's tau),
   closed-form CCTE integral formulas for Pareto Type I and Lomax marginals, and the slice-concavity
   dominance `CTE ≤ CCTE` for all `θ ≥ 1` and `(s, t) ∈ (0, 1)²`.
3. **Clayton CCTE example (non-strict and strict)** (Section 4.2.2, Eqs. (4.10)–(4.13),
   lines `811–894`):
   the non-strict finite Archimedean Clayton family for `θ ∈ [-1, 0)` attaining
   `Copula.frechetLower` at `θ = -1`; the strict Clayton family (`θ > 0`) with its tail
   dependence, Kendall's tau `θ / (θ + 2)`, `θ → 0⁺` independence limit and `θ → +∞`
   comonotonicity limit, partial derivative and slice-concavity on `[0, 1]`, Pareto Type I and
   Lomax CCTE formulas, and `CTE ≤ CCTE`.
4. **Gumbel Kendall's tau inversion** (Section 5, Table 5.2, lines `975–980`, `1024–1050`):
   exact inversion `θ = 1 / (1 - τ)` for `(θ - 1) / θ = τ` on `θ ∈ [1, ∞)` and `τ ∈ [0, 1)`.

## Main declarations

* `Papers.arxiv_1205_4345.not_indep_le_ofFiniteArchimedean`,
  `Papers.arxiv_1205_4345.not_isPosQuadrantDep_ofFiniteArchimedean`: finite Archimedean
  non-PQD theorem.
* `Papers.arxiv_1205_4345.copulaCondTailExpFun_gumbelHougaard_pareto`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_gumbelHougaard_lomax`,
  `Papers.arxiv_1205_4345.rvCte_le_copulaCondTailExpFun_gumbelHougaard`: Gumbel–Hougaard CCTE
  formulas and dominance.
* `Papers.arxiv_1205_4345.claytonGenNonStrict`, `Papers.arxiv_1205_4345.claytonNonStrict`,
  `Papers.arxiv_1205_4345.claytonNonStrict_neg_one`: non-strict Clayton copulas for `θ ∈ [-1, 0)`.
* `Papers.arxiv_1205_4345.tendsto_clayton_nhdsGT_zero`,
  `Papers.arxiv_1205_4345.tendsto_clayton_atTop`,
  `Papers.arxiv_1205_4345.hasDerivAt_clayton_cdf_left`,
  `Papers.arxiv_1205_4345.concaveOn_clayton_cdf_left`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_clayton_pareto`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_clayton_lomax`,
  `Papers.arxiv_1205_4345.rvCte_le_copulaCondTailExpFun_clayton`: strict Clayton limits, slice
  concavity, CCTE formulas, and dominance.
* `Papers.arxiv_1205_4345.gumbelKendallTauInv`,
  `Papers.arxiv_1205_4345.gumbelKendallTau_eq_iff`,
  `Papers.arxiv_1205_4345.gumbelParam_eq_inv_one_sub_kendallTau`: Gumbel parameter inversion.

## Source correspondence

* Section 4.2 (`604–607`) in `CCTE-rev2014.tex`:
  `not_indep_le_ofFiniteArchimedean`, `not_isPosQuadrantDep_ofFiniteArchimedean`.
* Section 4.2.1 (Eq. (4.9), `663–728`): `gumbelHougaard_one`, `indep_le_gumbelHougaard`,
  `gumbelHougaard_lt_frechetUpper`, `tendsto_gumbelHougaard_atTop`,
  `hasUpperTailDep_gumbelHougaard`, `hasLowerTailDep_gumbelHougaard`, `kendallTau_gumbelHougaard`,
  `kendallTau_survival_gumbelHougaard`, `copulaCondTailExpFun_gumbelHougaard_pareto`,
  `copulaCondTailExpFun_gumbelHougaard_lomax`, `rvCte_le_copulaCondTailExpFun_gumbelHougaard`.
* Section 4.2.2 (Eqs. (4.10)–(4.13), `811–894`): `claytonGenNonStrict`,
  `isFiniteArchimedeanGenerator_claytonGenNonStrict`,
  `claytonNonStrict`, `claytonNonStrict_apply`, `claytonNonStrict_neg_one`,
  `hasLowerTailDep_clayton`, `hasUpperTailDep_clayton`, `kendallTau_clayton`,
  `kendallTau_survival_clayton`, `tendsto_clayton_nhdsGT_zero`, `tendsto_clayton_atTop`,
  `hasDerivAt_clayton_cdf_left`, `concaveOn_clayton_cdf_left`,
  `copulaCondTailExpFun_clayton_pareto`, `copulaCondTailExpFun_clayton_lomax`,
  `rvCte_le_copulaCondTailExpFun_clayton`.
* Section 5 (`975–980`, `1024–1050`): `gumbelKendallTauInv`, `gumbelKendallTau_eq_iff`,
  `gumbelParam_eq_inv_one_sub_kendallTau`.

## Notes

The Table 3 numerical violation of `CTE ≤ CCTE` (`line 775`) and the Lomax vs. Pareto Type I
marginal shift (`lines 438–469`) are recorded in `Papers.arxiv_1205_4345.Errata`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_1205_4345

/-! ### Private Marginal and Survival Helpers -/

private lemma integrable_of_map_pareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {α : ℝ} (hα : 1 < α)
    (hmar : P.map X = paretoMeasure 1 α) : Integrable X P := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hid : Integrable id (P.map X) := by
    rw [hmar]
    exact (TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos hα0).mpr hα
  exact (integrable_map_measure aestronglyMeasurable_id hX).mp hid

private lemma integrable_of_map_lomax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {α : ℝ} (hα : 1 < α)
    (hmar : P.map X = lomaxMeasure α) : Integrable X P := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hid : Integrable id (P.map X) := by
    rw [hmar]
    exact (integrable_id_lomaxMeasure_iff hα0).mpr hα
  exact (integrable_map_measure aestronglyMeasurable_id hX).mp hid

private lemma survival_cdf_pos_of_indep_le {C : Copula} (hPQD : Copula.indep ≤ C)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < C.survival.cdf (1 - s) (1 - t) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hle : s * t ≤ C.cdf s t := by
    simpa [Copula.cdf_of_mem_Icc _ (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht),
      Copula.indep_apply] using
      hPQD ⟨s, Set.Ioo_subset_Icc_self hs⟩ ⟨t, Set.Ioo_subset_Icc_self ht⟩
  rw [copula_survival_cdf_one_sub C (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht)]
  nlinarith [mul_pos h1s h1t]

private lemma intervalIntegrable_condCdf_aux (C : Copula) (t : ℝ) :
    IntervalIntegrable (fun u ↦ C.condCdf u t) volume 0 1 := by
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    (C.measurable_condCdf_left t).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hm := (C.isUnitCdf_condCdf u).mem_Icc t
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

private lemma setIntegral_one_sub_condCdf_aux (C : Copula) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ u in Set.Ioo s 1, (1 - C.condCdf u t)) = C.survival.cdf (1 - s) (1 - t) := by
  have hint := intervalIntegrable_condCdf_aux C t
  have h01 : (∫ u in (0 : ℝ)..1, C.condCdf u t) = t := by
    rw [(C.isCopulaKernel_condCdf).integral_eq ⟨zero_le_one, le_rfl⟩ ht,
      C.cdf_of_one_le_left le_rfl, Set.projIcc_of_mem zero_le_one ht]
  have h0s : (∫ u in (0 : ℝ)..s, C.condCdf u t) = C.cdf s t :=
    (C.isCopulaKernel_condCdf).integral_eq hs ht
  have hs1 : (∫ u in s..1, C.condCdf u t) = t - C.cdf s t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))
      (hint.mono_set (Set.uIcc_subset_uIcc (mem_uIcc_of_le hs.1 hs.2) Set.right_mem_uIcc))
    linarith [hsplit, h01, h0s]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2,
    intervalIntegral.integral_sub intervalIntegrable_const
      (hint.mono_set (Set.uIcc_subset_uIcc (mem_uIcc_of_le hs.1 hs.2) Set.right_mem_uIcc)),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, hs1,
    copula_survival_cdf_one_sub C hs ht]
  ring

private lemma copulaCondTailExpFun_lomax_eq_pareto_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₂ : NullSingletonClass (P.map X₂))
    {α s t : ℝ} (hα : 1 < α) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hmar₁ : P.map X₁ = lomaxMeasure α) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t)) {Cu : ℝ → ℝ}
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ C.cdf x t) (Cu u) u) :
    copulaCondTailExpFun P s t X₁ X₂ =
      (C.survival.cdf (1 - s) (1 - t))⁻¹ *
        (α * (1 - s) ^ (1 - 1 / α) / (α - 1) -
          ∫ u in Set.Ioo s 1, (1 - u) ^ (-1 / α) * Cu u) - 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure one_pos hα0
  have hX₁_int : Integrable X₁ P := integrable_of_map_lomax hX₁ hα hmar₁
  have hno₁ : NullSingletonClass (P.map X₁) := hmar₁ ▸ nullSingletonClass_lomaxMeasure α
  have hmain := copulaCondTailExpFun_eq_integral_deriv_of_forall hX₁_int hX₂ hno₁ hno₂ hs ht hC
    hsurv hderiv
  let Q : ℝ → ℝ := fun u ↦ (1 - u) ^ (-1 / α)
  have hQ_meas : Measurable Q := (measurable_const.sub measurable_id).pow_const _
  have hQ_int0 : IntegrableOn (paretoMeasure 1 α).quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff (paretoMeasure 1 α)).mpr
      ((TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos hα0).mpr hα)
  have hQ_eq0 : EqOn (paretoMeasure 1 α).quantile Q (Set.Ioo 0 1) := fun u hu ↦ by
    rw [TauCeti.Probability.quantile_paretoMeasure one_pos hα0 hu, one_mul]
  have hQ_int : IntegrableOn Q (Set.Ioo s 1) :=
    (hQ_int0.mono_set (Set.Ioo_subset_Ioo_left hs.1.le)).congr_fun
      (fun u hu ↦ hQ_eq0 ⟨hs.1.trans hu.1, hu.2⟩) measurableSet_Ioo
  have hae_Cu : Cu =ᵐ[volume.restrict (Set.Ioo s 1)] fun u ↦ C.condCdf u t :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hs.1.le)
      (ae_eq_condCdf_of_ae_hasDerivAt C t (ae_restrict_of_forall_mem measurableSet_Ioo hderiv))
  have hC_int : IntegrableOn (fun u ↦ C.condCdf u t) (Set.Ioo s 1) := by
    refine MeasureTheory.Integrable.mono'
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))
      (C.measurable_condCdf_left t).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    have hm := (C.isUnitCdf_condCdf u).mem_Icc t
    rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact hm.2
  have h1Cu_int : IntegrableOn (fun u ↦ 1 - Cu u) (Set.Ioo s 1) :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).sub hC_int).congr_fun_ae
      (hae_Cu.mono fun _ hu ↦ by simp only [Pi.sub_apply, hu])
  have hQC_int : IntegrableOn (fun u ↦ Q u * C.condCdf u t) (Set.Ioo s 1) := by
    refine MeasureTheory.Integrable.mono hQ_int
      (hQ_meas.mul (C.measurable_condCdf_left t)).aestronglyMeasurable ?_
    filter_upwards with u
    have hm := (C.isUnitCdf_condCdf u).mem_Icc t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hm.2
  have hQCu_int : IntegrableOn (fun u ↦ Q u * Cu u) (Set.Ioo s 1) :=
    hQC_int.congr_fun_ae (hae_Cu.mono fun _ hu ↦ by dsimp only; rw [hu])
  have hQ1Cu_int : IntegrableOn (fun u ↦ Q u * (1 - Cu u)) (Set.Ioo s 1) := by
    have heq : (fun u ↦ Q u - Q u * Cu u) = fun u ↦ Q u * (1 - Cu u) := funext fun _ ↦ by ring
    exact heq ▸ (hQ_int.sub hQCu_int)
  have hcongr_num : (∫ u in Set.Ioo s 1, (P.map X₁).quantile u * (1 - Cu u)) =
      ∫ u in Set.Ioo s 1, (Q u * (1 - Cu u) - (1 - Cu u)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hmar₁, quantile_lomaxMeasure hα0 ⟨hs.1.trans hu.1, hu.2⟩]
    dsimp only [Q]
    ring
  have hQ_val : (∫ u in Set.Ioo s 1, Q u) = α * (1 - s) ^ (1 - 1 / α) / (α - 1) := by
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hq_int : (∫ u in Set.Ioo s 1, Q u) =
        ∫ u in Set.Ioo s 1, (paretoMeasure 1 α).quantile u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        (hQ_eq0 ⟨hs.1.trans hu.1, hu.2⟩).symm
    have hES := expectedShortfall_paretoMeasure hα hs
    rw [expectedShortfall_apply] at hES
    have hmul : (1 - s) * ((1 - s)⁻¹ * ∫ u in Set.Ioo s 1, (paretoMeasure 1 α).quantile u) =
        (1 - s) * (α * (1 - s) ^ (-1 / α) / (α - 1)) := congrArg ((1 - s) * ·) hES
    rw [← mul_assoc, mul_inv_cancel₀ h1s.ne', one_mul] at hmul
    rw [hq_int, hmul]
    calc (1 - s) * (α * (1 - s) ^ (-1 / α) / (α - 1))
        = α * ((1 - s) ^ (1 : ℝ) * (1 - s) ^ (-1 / α)) / (α - 1) := by
          rw [Real.rpow_one]; ring
      _ = α * (1 - s) ^ (1 - 1 / α) / (α - 1) := by
          rw [← Real.rpow_add h1s, show (1 : ℝ) + -1 / α = 1 - 1 / α by ring]
  have h1Cu_val : (∫ u in Set.Ioo s 1, (1 - Cu u)) = C.survival.cdf (1 - s) (1 - t) := by
    have hce : (∫ u in Set.Ioo s 1, (1 - Cu u)) = ∫ u in Set.Ioo s 1, (1 - C.condCdf u t) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_Cu] with u hu hu_mem
      rw [hu hu_mem]
    rw [hce, setIntegral_one_sub_condCdf_aux C (Set.Ioo_subset_Icc_self hs)
      (Set.Ioo_subset_Icc_self ht)]
  have hsplit1 : (∫ u in Set.Ioo s 1, (Q u * (1 - Cu u) - (1 - Cu u))) =
      (∫ u in Set.Ioo s 1, Q u * (1 - Cu u)) - ∫ u in Set.Ioo s 1, (1 - Cu u) :=
    integral_sub hQ1Cu_int h1Cu_int
  have hsplit2 : (∫ u in Set.Ioo s 1, Q u * (1 - Cu u)) =
      (∫ u in Set.Ioo s 1, Q u) - ∫ u in Set.Ioo s 1, Q u * Cu u := by
    rw [show (fun u ↦ Q u * (1 - Cu u)) = fun u ↦ Q u - Q u * Cu u from funext fun _ ↦ by ring]
    exact integral_sub hQ_int hQCu_int
  rw [hmain, hcongr_num, hsplit1, hsplit2, hQ_val, h1Cu_val, sub_div, div_self hsurv.ne',
    div_eq_inv_mul]

/-! ### 1. Finite Archimedean Copulas Cannot Be PQD (`Section 4.2`, lines `604–607`) -/

/-- **Non-PQD of finite Archimedean copulas** (Section 4.2, lines `604–607`): no copula generated
by a finite Archimedean generator satisfies `Copula.indep ≤ Copula.ofFiniteArchimedean φ hφ`,
because evaluating at the interior zero divisor `u_⋆ ∈ (0, 1)` gives `0 < u_⋆² ≤ C_φ(u_⋆, u_⋆) = 0`.
-/
theorem not_indep_le_ofFiniteArchimedean (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanGenerator φ) :
    ¬ (Copula.indep ≤ Copula.ofFiniteArchimedean φ hφ) := by
  intro hle
  let hpre := hφ.isFiniteArchimedeanPreGenerator
  let u₀ := archimedeanZeroDivisor φ hpre
  have hu₀_mem := archimedeanZeroDivisor_mem_Ioo hpre
  have hval := hle u₀ u₀
  rw [Copula.indep_apply, Copula.ofFiniteArchimedean_apply,
    archimedeanOp_archimedeanZeroDivisor hpre] at hval
  exact (mul_pos hu₀_mem.1 hu₀_mem.1).not_ge hval

/-- Canonical-measure form of `not_indep_le_ofFiniteArchimedean`:
`¬ IsPosQuadrantDep (Copula.ofFiniteArchimedean φ hφ).measure`. -/
theorem not_isPosQuadrantDep_ofFiniteArchimedean (φ : ℝ → ℝ)
    (hφ : IsFiniteArchimedeanGenerator φ) :
    ¬ IsPosQuadrantDep (Copula.ofFiniteArchimedean φ hφ).measure := by
  intro hPQD
  rw [isPosQuadrantDep_iff_indep_le_sklarCopula, Copula.sklarCopula_measure] at hPQD
  exact not_indep_le_ofFiniteArchimedean φ hφ hPQD

/-- Random-variable form of `not_indep_le_ofFiniteArchimedean`: no atomless pair `(X₁, X₂)` with
finite Archimedean copula `Copula.ofFiniteArchimedean φ hφ` is positively quadrant dependent. -/
theorem not_isPosQuadrantDepFun_of_sklarCopula_ofFiniteArchimedean {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanGenerator φ)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.ofFiniteArchimedean φ hφ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    ¬ IsPosQuadrantDepFun X₁ X₂ P := by
  intro hPQD
  let π := P.map fun ω ↦ (X₁ ω, X₂ ω)
  have hpair : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := hX₁.prodMk hX₂
  have _ : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hpair).mpr inferInstance
  have hfst : π.fst = P.map X₁ := by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]; rfl
  have hsnd : π.snd = P.map X₂ := by
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]; rfl
  have _ : NullSingletonClass π.fst := hfst ▸ hno₁
  have _ : NullSingletonClass π.snd := hsnd ▸ hno₂
  have hC_eq : Copula.ofFiniteArchimedean φ hφ = sklarCopula π :=
    eq_sklarCopula_of_jointCdf_eq π fun x y ↦ by
      rw [hC x y, hfst, hsnd, Copula.cdf_def, projIcc_cdf, projIcc_cdf]
  have hPQD_π : IsPosQuadrantDep π := (isPosQuadrantDepFun_iff_map hX₁ hX₂).mp hPQD
  rw [isPosQuadrantDep_iff_indep_le_sklarCopula, ← hC_eq] at hPQD_π
  exact not_indep_le_ofFiniteArchimedean φ hφ hPQD_π

/-! ### 2. Gumbel–Hougaard Example (Section 4.2.1, Eq. (4.9), lines `663–728`) -/

/-- At `θ = 1`, the Gumbel–Hougaard copula reduces to `Copula.indep` (Section 4.2.1,
lines `678–681`). -/
theorem gumbelHougaard_one : Copula.gumbelHougaard 1 le_rfl = Copula.indep :=
  Copula.gumbelHougaard_one

/-- For every `θ ≥ 1`, `Copula.gumbelHougaard θ hθ` is positively quadrant dominant
(`Copula.indep ≤ Copula.gumbelHougaard θ hθ`). -/
theorem indep_le_gumbelHougaard {θ : ℝ} (hθ : 1 ≤ θ) :
    Copula.indep ≤ Copula.gumbelHougaard θ hθ :=
  Copula.indep_le_gumbelHougaard hθ

/-- Every Gumbel–Hougaard copula is strictly below `Copula.frechetUpper`. -/
theorem gumbelHougaard_lt_frechetUpper {θ : ℝ} (hθ : 1 ≤ θ) :
    Copula.gumbelHougaard θ hθ < Copula.frechetUpper :=
  Copula.gumbelHougaard_lt_frechetUpper hθ

/-- For `θ ≥ 1` and `s, t ∈ (0, 1)`, the Gumbel–Hougaard survival probability
`(Copula.gumbelHougaard θ hθ).survival.cdf (1 - s) (1 - t)` is strictly positive. -/
theorem gumbelHougaard_survival_cdf_pos {θ : ℝ} (hθ : 1 ≤ θ) {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (Copula.gumbelHougaard θ hθ).survival.cdf (1 - s) (1 - t) :=
  survival_cdf_pos_of_indep_le (Copula.indep_le_gumbelHougaard hθ) hs ht

/-- **Upper Fréchet limit of Gumbel–Hougaard** (lines `679–681`): as `θ → +∞`,
`Copula.gumbelHougaard θ hθ u v → Copula.frechetUpper u v = min u v` for all `u, v ∈ [0, 1]`. -/
theorem tendsto_gumbelHougaard_atTop (u v : unitInterval) :
    Tendsto (fun θ : ℝ ↦ if hθ : 1 ≤ θ then Copula.gumbelHougaard θ hθ u v else 0)
      atTop (𝓝 (Copula.frechetUpper u v)) := by
  rw [Copula.frechetUpper_apply]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu_eq : u = 0 := Subtype.ext hu0.symm
    subst hu_eq
    simp only [Icc.coe_zero, Copula.zero_left, min_eq_left (unitInterval.nonneg v)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with θ _
    split_ifs <;> simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv_eq : v = 0 := Subtype.ext hv0.symm
    subst hv_eq
    simp only [Icc.coe_zero, Copula.zero_right, min_eq_right (unitInterval.nonneg u)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with θ _
    split_ifs <;> simp
  let m : ℝ := min (u : ℝ) v
  let a : ℝ := -Real.log u
  let b : ℝ := -Real.log v
  let M : ℝ := max a b
  have hm_pos : 0 < m := lt_min hu hv
  have ha_nn : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hu.le u.2.2)
  have hb_nn : 0 ≤ b := neg_nonneg.mpr (Real.log_nonpos hv.le v.2.2)
  have hM_nn : 0 ≤ M := le_max_of_le_left ha_nn
  have hM_eq : M = -Real.log m := by
    dsimp only [M, a, b, m]
    rcases le_total (u : ℝ) v with huv | hvu
    · rw [min_eq_left huv, max_eq_left (neg_le_neg (Real.log_le_log hu huv))]
    · rw [min_eq_right hvu, max_eq_right (neg_le_neg (Real.log_le_log hv hvu))]
  have hlo : Tendsto (fun θ : ℝ ↦ Real.exp (-((2 : ℝ) ^ (1 / θ) * M)))
      atTop (𝓝 (min (u : ℝ) v)) := by
    have hinv : Tendsto (fun θ : ℝ ↦ 1 / θ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun θ : ℝ ↦ (2 : ℝ) ^ (1 / θ)) atTop (𝓝 1) := by
      have hexp : Tendsto (fun θ : ℝ ↦ Real.exp (Real.log 2 * (1 / θ))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          Real.continuous_exp.continuousAt.tendsto.comp (hinv.const_mul (Real.log 2))
      exact hexp.congr fun θ ↦ (Real.rpow_def_of_pos two_pos (1 / θ)).symm
    simpa [Function.comp_def, hM_eq, Real.exp_log hm_pos] using
      Real.continuous_exp.continuousAt.tendsto.comp (h2.mul_const M).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with θ (hθ : 1 ≤ θ)
    have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
    split_ifs
    rw [Copula.gumbelHougaard_apply_of_pos hθ hu hv]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have hsum_le : a ^ θ + b ^ θ ≤ 2 * M ^ θ := by
      have haM : a ^ θ ≤ M ^ θ := Real.rpow_le_rpow ha_nn (le_max_left a b) hθ₀.le
      have hbM : b ^ θ ≤ M ^ θ := Real.rpow_le_rpow hb_nn (le_max_right a b) hθ₀.le
      linarith
    have hsum_nn : 0 ≤ a ^ θ + b ^ θ :=
      add_nonneg (Real.rpow_nonneg ha_nn _) (Real.rpow_nonneg hb_nn _)
    have hpow := Real.rpow_le_rpow hsum_nn hsum_le (one_div_nonneg.mpr hθ₀.le)
    rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_nn,
      mul_one_div_cancel hθ₀.ne', Real.rpow_one] at hpow
    exact hpow
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with θ (hθ : 1 ≤ θ)
    split_ifs
    exact (Copula.gumbelHougaard θ hθ).le_frechetUpper u v

/-- **Gumbel–Hougaard upper tail dependence** (`λ_U = 2 - 2^{1/θ}`, line `683`). -/
theorem hasUpperTailDep_gumbelHougaard {θ : ℝ} (hθ : 1 ≤ θ) :
    (Copula.gumbelHougaard θ hθ).HasUpperTailDep (2 - (2 : ℝ) ^ (1 / θ)) :=
  Copula.hasUpperTailDep_gumbelHougaard hθ

/-- **Gumbel–Hougaard lower tail independence** (`λ_L = 0`, line `684`). -/
theorem hasLowerTailDep_gumbelHougaard {θ : ℝ} (hθ : 1 ≤ θ) :
    (Copula.gumbelHougaard θ hθ).HasLowerTailDep 0 :=
  Copula.hasLowerTailDep_gumbelHougaard hθ

/-- **Gumbel–Hougaard Kendall's tau (Sklar copula)** (`τ = (θ - 1) / θ`, line `708`). -/
theorem kendallTau_gumbelHougaard {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ} (hθ : 1 ≤ θ)
    (hcop : sklarCopula π = Copula.gumbelHougaard θ hθ) :
    kendallTau π = (θ - 1) / θ :=
  kendallTau_of_sklarCopula_gumbelHougaard hθ hcop

/-- **Gumbel–Hougaard Kendall's tau (survival copula)** (`τ = (θ - 1) / θ`, line `708`). -/
theorem kendallTau_survival_gumbelHougaard {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ} (hθ : 1 ≤ θ)
    (hcop : (sklarCopula π).survival = Copula.gumbelHougaard θ hθ) :
    kendallTau π = (θ - 1) / θ :=
  kendallTau_of_sklarCopula_survival_gumbelHougaard hθ hcop

/-- **Gumbel–Hougaard CCTE formula for Pareto Type I marginals** (Eq. (4.9), lines `690–698`):
for `α > 1`, `θ ≥ 1`, `s, t ∈ (0, 1)`, and `P.map X₁ = paretoMeasure 1 α`,
`copulaCondTailExpFun P s t X₁ X₂` equals the exact Gumbel–Hougaard CCTE integral formula. -/
theorem copulaCondTailExpFun_gumbelHougaard_pareto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₂ : NullSingletonClass (P.map X₂))
    {α θ s t : ℝ} (hα : 1 < α) (hθ : 1 ≤ θ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hmar₁ : P.map X₁ = paretoMeasure 1 α)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.gumbelHougaard θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ((Copula.gumbelHougaard θ hθ).survival.cdf (1 - s) (1 - t))⁻¹ *
        (α * (1 - s) ^ (1 - 1 / α) / (α - 1) -
          ∫ u in Set.Ioo s 1, u⁻¹ * (1 - u) ^ (-1 / α) * (-Real.log u) ^ (θ - 1) *
            (Copula.gumbelHougaard θ hθ).cdf u t *
            (-Real.log ((Copula.gumbelHougaard θ hθ).cdf u t)) ^ (1 - θ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hX₁_int : Integrable X₁ P := integrable_of_map_pareto hX₁ hα hmar₁
  have hno₁ : NullSingletonClass (P.map X₁) := hmar₁ ▸ nullSingletonClass_paretoMeasure 1 α
  have hsurv : 0 < (Copula.gumbelHougaard θ hθ).survival.cdf (1 - s) (1 - t) :=
    gumbelHougaard_survival_cdf_pos hθ hs ht
  let ψ := gumbelHougaardGen θ
  let hψ := isStrictLaplaceGenerator_gumbelHougaardGen hθ
  let φ' : ℝ → ℝ := fun u ↦ -(θ * (-Real.log u) ^ (θ - 1) * u⁻¹)
  have hφ' : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (strictLaplaceInv ψ) (φ' u) u ∧ φ' u ≠ 0 := by
    intro u hu
    have hlu : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    have hd_log : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-u⁻¹) u :=
      (Real.hasDerivAt_log hu.1.ne').neg
    have hd_pow : HasDerivAt (fun x : ℝ ↦ (-Real.log x) ^ θ) (φ' u) u := by
      have h1 := hd_log.rpow_const (p := θ) (Or.inl hlu.ne')
      exact h1.congr_deriv (by dsimp only [φ']; ring)
    have hev : strictLaplaceInv ψ =ᶠ[𝓝 u] fun x : ℝ ↦ (-Real.log x) ^ θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      exact strictLaplaceInv_gumbelHougaardGen hθ ⟨hx.1, hx.2.le⟩
    refine ⟨hd_pow.congr_of_eventuallyEq hev, ?_⟩
    dsimp only [φ']
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hθ0.ne' (Real.rpow_pos_of_pos hlu _).ne')
      (inv_ne_zero hu.1.ne'))
  have hC' : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.ofStrictLaplace ψ hψ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y) := by
    simpa only [Copula.gumbelHougaard_def θ hθ] using hC
  have hsurv' : 0 < (Copula.ofStrictLaplace ψ hψ).survival.cdf (1 - s) (1 - t) := by
    simpa only [Copula.gumbelHougaard_def θ hθ] using hsurv
  have hmain := copulaCondTailExpFun_ofStrictLaplace_of_forall hX₁_int hX₂ hno₁ hno₂ hs ht hψ hC'
    hsurv' hφ'
  rw [← Copula.gumbelHougaard_def θ hθ] at hmain
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hcte : (1 - s) * rvCte P s X₁ = α * (1 - s) ^ (1 - 1 / α) / (α - 1) := by
    have _ : IsProbabilityMeasure (P.map X₁) :=
      hmar₁ ▸ isProbabilityMeasure_paretoMeasure one_pos hα0
    rw [rvCte_eq_rvExpectedShortfall hX₁_int hno₁ hs, rvExpectedShortfall_apply, hmar₁,
      expectedShortfall_paretoMeasure hα hs]
    calc (1 - s) * (α * (1 - s) ^ (-1 / α) / (α - 1))
        = α * ((1 - s) ^ (1 : ℝ) * (1 - s) ^ (-1 / α)) / (α - 1) := by
          rw [Real.rpow_one]; ring
      _ = α * (1 - s) ^ (1 - 1 / α) / (α - 1) := by
          rw [← Real.rpow_add h1s, show (1 : ℝ) + -1 / α = 1 - 1 / α by ring]
  have hint_eq : (∫ u in Set.Ioo s 1, (P.map X₁).quantile u *
      (φ' u / φ' ((Copula.gumbelHougaard θ hθ).cdf u t))) =
      ∫ u in Set.Ioo s 1, u⁻¹ * (1 - u) ^ (-1 / α) * (-Real.log u) ^ (θ - 1) *
        (Copula.gumbelHougaard θ hθ).cdf u t *
        (-Real.log ((Copula.gumbelHougaard θ hθ).cdf u t)) ^ (1 - θ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    let C := Copula.gumbelHougaard θ hθ
    have hc_pos : 0 < C.cdf u t := by
      rw [C.cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hu0) (Set.Ioo_subset_Icc_self ht)]
      dsimp only [C]
      rw [Copula.gumbelHougaard_def]
      exact Copula.ofStrictLaplace_pos hψ hu0.1 ht.1
    have hc_lt1 : C.cdf u t < 1 := by
      rw [C.cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hu0) (Set.Ioo_subset_Icc_self ht)]
      exact (C.le_left ⟨u, Set.Ioo_subset_Icc_self hu0⟩
        ⟨t, Set.Ioo_subset_Icc_self ht⟩).trans_lt hu0.2
    have hlc_pos : 0 < -Real.log (C.cdf u t) := neg_pos.mpr (Real.log_neg hc_pos hc_lt1)
    have hpow_inv : ((-Real.log (C.cdf u t)) ^ (θ - 1))⁻¹ =
        (-Real.log (C.cdf u t)) ^ (1 - θ) := by
      rw [← Real.rpow_neg hlc_pos.le]
      congr 1
      ring
    rw [hmar₁, TauCeti.Probability.quantile_paretoMeasure one_pos hα0 hu0, one_mul]
    dsimp only [φ', C]
    rw [neg_div_neg_eq, mul_assoc θ, mul_assoc θ, mul_div_mul_left _ _ hθ0.ne',
      div_eq_mul_inv ((-Real.log u) ^ (θ - 1) * u⁻¹), mul_inv, inv_inv, hpow_inv]
    ring
  rw [hmain, hcte, hint_eq]

/-- **Gumbel–Hougaard CCTE formula for Lomax marginals** (Eq. (4.9) with the `- 1`
Pareto Type I vs. Lomax marginal shift). -/
theorem copulaCondTailExpFun_gumbelHougaard_lomax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₂ : NullSingletonClass (P.map X₂))
    {α θ s t : ℝ} (hα : 1 < α) (hθ : 1 ≤ θ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hmar₁ : P.map X₁ = lomaxMeasure α)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.gumbelHougaard θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ((Copula.gumbelHougaard θ hθ).survival.cdf (1 - s) (1 - t))⁻¹ *
        (α * (1 - s) ^ (1 - 1 / α) / (α - 1) -
          ∫ u in Set.Ioo s 1, u⁻¹ * (1 - u) ^ (-1 / α) * (-Real.log u) ^ (θ - 1) *
            (Copula.gumbelHougaard θ hθ).cdf u t *
            (-Real.log ((Copula.gumbelHougaard θ hθ).cdf u t)) ^ (1 - θ)) - 1 := by
  have hsurv : 0 < (Copula.gumbelHougaard θ hθ).survival.cdf (1 - s) (1 - t) :=
    gumbelHougaard_survival_cdf_pos hθ hs ht
  rw [copulaCondTailExpFun_lomax_eq_pareto_sub_one hX₁ hX₂ hno₂ hα hs ht hmar₁ hC hsurv
    (fun u hu ↦ Copula.hasDerivAt_gumbelHougaard_cdf_left hθ hu ht)]
  congr 2
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  ring

/-- **Gumbel–Hougaard CCTE dominance (`CTE ≤ CCTE`)**: for all `θ ≥ 1`, `s, t ∈ (0, 1)`, and
integrable atomless risks `(X₁, X₂)` with Gumbel–Hougaard copula, `rvCte P s X₁ ≤
copulaCondTailExpFun P s t X₁ X₂`. -/
theorem rvCte_le_copulaCondTailExpFun_gumbelHougaard {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {θ s t : ℝ} (hθ : 1 ≤ θ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.gumbelHougaard θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂ :=
  rvCte_le_copulaCondTailExpFun_of_concaveOn hX₁ hX₂ hno₁ hno₂ hs ht hC
    (gumbelHougaard_survival_cdf_pos hθ hs ht)
    ((Copula.concaveOn_gumbelHougaard_cdf_left hθ (Set.Ioo_subset_Icc_self ht)).subset
      (Set.Icc_subset_Icc_left hs.1.le) (convex_Icc s 1))

/-! ### 3. Clayton Example: Non-Strict and Strict (`Section 4.2.2`, lines `811–894`) -/

/-- The **non-strict finite Archimedean Clayton generator** `φ_{Cl,θ}(u) = (1 - u ^ (-θ)) / (-θ)`
for `θ ∈ [-1, 0)`. -/
def claytonGenNonStrict (θ u : ℝ) : ℝ := (1 - u ^ (-θ)) / (-θ)

/-- Definitional unfolding of `claytonGenNonStrict`. -/
theorem claytonGenNonStrict_def (θ : ℝ) :
    claytonGenNonStrict θ = fun u ↦ (1 - u ^ (-θ)) / (-θ) := (rfl)

/-- Pointwise evaluation of `claytonGenNonStrict`. -/
@[simp, grind =] theorem claytonGenNonStrict_apply (θ u : ℝ) :
    claytonGenNonStrict θ u = (1 - u ^ (-θ)) / (-θ) := (rfl)

/-- For every `θ ∈ [-1, 0)`, `claytonGenNonStrict θ` is a finite Archimedean generator on `[0, 1]`.
-/
theorem isFiniteArchimedeanGenerator_claytonGenNonStrict {θ : ℝ}
    (hθ : θ ∈ Set.Ico (-1 : ℝ) 0) :
    IsFiniteArchimedeanGenerator (claytonGenNonStrict θ) := by
  have hγ_pos : 0 < -θ := neg_pos.mpr hθ.2
  have hγ_le : -θ ≤ 1 := neg_le.mpr hθ.1
  rw [isFiniteArchimedeanGenerator_iff, isFiniteArchimedeanPreGenerator_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [claytonGenNonStrict_apply]
  · rw [claytonGenNonStrict_def]
    exact ((continuous_const.sub (Real.continuous_rpow_const hγ_pos.le)).div_const _).continuousOn
  · intro u₁ hu₁ u₂ _ hu12
    simp only [claytonGenNonStrict_apply]
    exact div_lt_div_of_pos_right (sub_lt_sub_left (Real.rpow_lt_rpow hu₁.1 hu12 hγ_pos) 1) hγ_pos
  · have hconc : ConcaveOn ℝ (Set.Ici 0) (fun u : ℝ ↦ u ^ (-θ)) :=
      Real.concaveOn_rpow hγ_pos.le hγ_le
    have hconv : ConvexOn ℝ (Set.Ici 0) (fun u : ℝ ↦ (1 - u ^ (-θ)) / (-θ)) := by
      refine ⟨convex_Ici 0, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
      have h := hconc.2 hu₁ hu₂ ha hb hab
      simp only [smul_eq_mul] at h ⊢
      have hsub : 1 - (a * u₁ ^ (-θ) + b * u₂ ^ (-θ)) =
          a * (1 - u₁ ^ (-θ)) + b * (1 - u₂ ^ (-θ)) := by
        rw [show a = 1 - b by linarith]; ring
      have hnum : 1 - (a * u₁ + b * u₂) ^ (-θ) ≤
          a * (1 - u₁ ^ (-θ)) + b * (1 - u₂ ^ (-θ)) := by linarith
      calc (1 - (a * u₁ + b * u₂) ^ (-θ)) / (-θ)
          ≤ (a * (1 - u₁ ^ (-θ)) + b * (1 - u₂ ^ (-θ))) / (-θ) :=
            div_le_div_of_nonneg_right hnum hγ_pos.le
        _ = a * ((1 - u₁ ^ (-θ)) / (-θ)) + b * ((1 - u₂ ^ (-θ)) / (-θ)) := by ring
    exact hconv.subset Icc_subset_Ici_self (convex_Icc 0 1)

/-- The **non-strict Clayton copula** `C_{Cl,θ}` for `θ ∈ [-1, 0)` (Section 4.2.2,
Eq. (4.10), lines `822–825`). -/
def claytonNonStrict (θ : ℝ) (hθ : θ ∈ Set.Ico (-1 : ℝ) 0) : Copula :=
  Copula.ofFiniteArchimedean (claytonGenNonStrict θ)
    (isFiniteArchimedeanGenerator_claytonGenNonStrict hθ)

/-- Closed-form evaluation of `claytonNonStrict θ hθ` on `[0, 1]²`:
`claytonNonStrict θ hθ u v = max (u ^ (-θ) + v ^ (-θ) - 1) 0 ^ (-1 / θ)`. -/
@[simp, grind =] theorem claytonNonStrict_apply {θ : ℝ} (hθ : θ ∈ Set.Ico (-1 : ℝ) 0)
    (u v : unitInterval) :
    claytonNonStrict θ hθ u v =
      (max ((u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1) 0) ^ (-1 / θ) := by
  have hγ_pos : 0 < -θ := neg_pos.mpr hθ.2
  have hinv_pos : 0 < -1 / θ :=
    div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hθ.2
  let φ := claytonGenNonStrict θ
  let hpre := (isFiniteArchimedeanGenerator_claytonGenNonStrict hθ).isFiniteArchimedeanPreGenerator
  rw [claytonNonStrict, Copula.ofFiniteArchimedean_apply, archimedeanOp_def]
  have hφ0 : φ 0 = 1 / (-θ) := by
    simp [φ, claytonGenNonStrict_apply, Real.zero_rpow hγ_pos.ne']
  have hsum_eq : φ u + φ v = (2 - (u : ℝ) ^ (-θ) - (v : ℝ) ^ (-θ)) / (-θ) := by
    simp only [φ, claytonGenNonStrict_apply]; ring
  rcases le_or_gt ((u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1) 0 with hle | hgt
  · have hge : φ 0 ≤ φ u + φ v := by
      rw [hφ0, hsum_eq]
      exact div_le_div_of_nonneg_right (by linarith) hγ_pos.le
    rw [archimedeanPseudoInv_eq_zero_of_ge hpre hge, max_eq_right hle, Real.zero_rpow hinv_pos.ne']
  · let z : ℝ := (u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1
    let w : ℝ := z ^ (-1 / θ)
    have hu_pow : (u : ℝ) ^ (-θ) ≤ 1 := Real.rpow_le_one (unitInterval.nonneg u) u.2.2 hγ_pos.le
    have hv_pow : (v : ℝ) ^ (-θ) ≤ 1 := Real.rpow_le_one (unitInterval.nonneg v) v.2.2 hγ_pos.le
    have hz_le : z ≤ 1 := by dsimp [z]; linarith
    have hw_mem : w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg hgt.le _, Real.rpow_le_one hgt.le hz_le hinv_pos.le⟩
    have hw_pow : w ^ (-θ) = z := by
      dsimp only [w]
      rw [← Real.rpow_mul hgt.le, show (-1 / θ) * (-θ) = 1 by field_simp [hθ.2.ne],
        Real.rpow_one]
    have hφw : φ w = φ u + φ v := by
      rw [hsum_eq]
      simp only [φ, claytonGenNonStrict_apply, hw_pow]
      dsimp only [z]
      ring
    rw [← hφw, archimedeanPseudoInv_apply_self hpre hw_mem, max_eq_left hgt.le]

/-- At `θ = -1`, the non-strict Clayton copula equals `Copula.frechetLower` (lines `841–842`). -/
@[simp] theorem claytonNonStrict_neg_one :
    claytonNonStrict (-1) ⟨le_rfl, by norm_num⟩ = Copula.frechetLower := by
  ext u v
  rw [claytonNonStrict_apply ⟨le_rfl, by norm_num⟩ u v, Copula.frechetLower_apply]
  norm_num

/-- Every non-strict Clayton copula (`θ ∈ [-1, 0)`) fails PQD. -/
theorem not_indep_le_claytonNonStrict {θ : ℝ} (hθ : θ ∈ Set.Ico (-1 : ℝ) 0) :
    ¬ (Copula.indep ≤ claytonNonStrict θ hθ) :=
  not_indep_le_ofFiniteArchimedean (claytonGenNonStrict θ)
    (isFiniteArchimedeanGenerator_claytonGenNonStrict hθ)

/-- **Clayton lower tail dependence** (`λ_L = 2^{-1/θ}`, line `837`). -/
theorem hasLowerTailDep_clayton {θ : ℝ} (hθ : 0 < θ) :
    (Copula.clayton θ hθ).HasLowerTailDep ((2 : ℝ) ^ (-1 / θ)) :=
  Copula.hasLowerTailDep_clayton hθ

/-- **Clayton upper tail independence** (`λ_U = 0`, line `838`). -/
theorem hasUpperTailDep_clayton {θ : ℝ} (hθ : 0 < θ) :
    (Copula.clayton θ hθ).HasUpperTailDep 0 :=
  Copula.hasUpperTailDep_clayton hθ

/-- **Clayton Kendall's tau (Sklar copula)** (Eq. (4.12), `τ = θ / (θ + 2)`, line `859`). -/
theorem kendallTau_clayton {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ} (hθ : 0 < θ)
    (hcop : sklarCopula π = Copula.clayton θ hθ) :
    kendallTau π = θ / (θ + 2) := by
  rw [kendallTau_of_sklarCopula_clayton hθ hcop, add_comm]

/-- **Clayton Kendall's tau (survival copula)** (`τ = θ / (θ + 2)`, line `859`). -/
theorem kendallTau_survival_clayton {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ} (hθ : 0 < θ)
    (hcop : (sklarCopula π).survival = Copula.clayton θ hθ) :
    kendallTau π = θ / (θ + 2) := by
  rw [kendallTau_of_sklarCopula_survival_clayton hθ hcop, add_comm]

/-- For `θ > 0` and `s, t ∈ (0, 1)`, the Clayton survival probability
`(Copula.clayton θ hθ).survival.cdf (1 - s) (1 - t)` is strictly positive. -/
theorem clayton_survival_cdf_pos {θ : ℝ} (hθ : 0 < θ) {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (Copula.clayton θ hθ).survival.cdf (1 - s) (1 - t) :=
  survival_cdf_pos_of_indep_le (Copula.indep_lt_clayton hθ).le hs ht

/-- **Independence limit of Clayton** (lines `839–840`): as `θ → 0⁺`,
`Copula.clayton θ hθ u v → Copula.indep u v = u * v` for all `u, v ∈ [0, 1]`. -/
theorem tendsto_clayton_nhdsGT_zero (u v : unitInterval) :
    Tendsto (fun θ : ℝ ↦ if hθ : 0 < θ then Copula.clayton θ hθ u v else Copula.indep u v)
      (𝓝[>] 0) (𝓝 (Copula.indep u v)) := by
  rw [Copula.indep_apply]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu_eq : u = 0 := Subtype.ext hu0.symm
    subst hu_eq
    simp only [Icc.coe_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ _
    split_ifs <;> simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv_eq : v = 0 := Subtype.ext hv0.symm
    subst hv_eq
    simp only [Icc.coe_zero, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ _
    split_ifs <;> simp
  let g : ℝ → ℝ := fun θ ↦ (u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1
  have hgu : HasDerivAt (fun θ : ℝ ↦ (u : ℝ) ^ (-θ)) (-Real.log u) 0 := by
    have heq : (fun θ : ℝ ↦ (u : ℝ) ^ (-θ)) = fun θ ↦ Real.exp (Real.log u * (-θ)) := by
      ext θ; rw [Real.rpow_def_of_pos hu]
    have hd : HasDerivAt (fun θ : ℝ ↦ Real.log u * (-θ)) (-Real.log u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.const_mul (Real.log u))
    rw [heq]
    simpa [mul_zero, Real.exp_zero] using hd.exp
  have hgv : HasDerivAt (fun θ : ℝ ↦ (v : ℝ) ^ (-θ)) (-Real.log v) 0 := by
    have heq : (fun θ : ℝ ↦ (v : ℝ) ^ (-θ)) = fun θ ↦ Real.exp (Real.log v * (-θ)) := by
      ext θ; rw [Real.rpow_def_of_pos hv]
    have hd : HasDerivAt (fun θ : ℝ ↦ Real.log v * (-θ)) (-Real.log v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.const_mul (Real.log v))
    rw [heq]
    simpa [mul_zero, Real.exp_zero] using hd.exp
  have hg0 : g 0 = 1 := by simp [g]
  have hdg : HasDerivAt g (-(Real.log u + Real.log v)) 0 := by
    simpa [g, sub_eq_add_neg] using ((hgu.add hgv).sub_const 1).congr_deriv (by ring)
  have hdlog : HasDerivAt (fun θ ↦ Real.log (g θ)) (-(Real.log u + Real.log v)) 0 := by
    have hlog := (Real.hasDerivAt_log (by rw [hg0]; exact one_ne_zero)).comp 0 hdg
    rw [hg0, inv_one, one_mul] at hlog
    exact hlog
  have hslope : Tendsto (fun θ : ℝ ↦ Real.log (g θ) / θ) (𝓝[>] 0)
      (𝓝 (-(Real.log u + Real.log v))) := by
    have h1 := hdlog.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (s := Set.Ioi (0 : ℝ)) 0 fun _ ht ↦ ne_of_gt ht)
    refine h1.congr' (Eventually.of_forall fun θ ↦ ?_)
    simp [hg0, Real.log_one, div_eq_inv_mul]
  have hexp : Tendsto (fun θ : ℝ ↦ Real.exp (-(Real.log (g θ) / θ)))
      (𝓝[>] 0) (𝓝 ((u : ℝ) * v)) := by
    have ht := Real.continuous_exp.continuousAt.tendsto.comp hslope.neg
    rwa [neg_neg, Real.exp_add, Real.exp_log hu, Real.exp_log hv] at ht
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hu1 : 1 ≤ (u : ℝ) ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu u.2.2 (neg_nonpos.mpr hθ.le)
  have hv1 : 1 ≤ (v : ℝ) ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv v.2.2 (neg_nonpos.mpr hθ.le)
  have hg_pos : 0 < g θ := by dsimp [g]; linarith
  split_ifs
  rw [Copula.clayton_apply_of_pos hθ hu hv]
  change Real.exp (-(Real.log (g θ) / θ)) = (g θ) ^ (-1 / θ)
  rw [Real.rpow_def_of_pos hg_pos]
  congr 1
  ring

/-- **Upper Fréchet limit of Clayton** (lines `840–844`): as `θ → +∞`,
`Copula.clayton θ hθ u v → Copula.frechetUpper u v = min u v` for all `u, v ∈ [0, 1]`. -/
theorem tendsto_clayton_atTop (u v : unitInterval) :
    Tendsto (fun θ : ℝ ↦ if hθ : 0 < θ then Copula.clayton θ hθ u v else 0)
      atTop (𝓝 (Copula.frechetUpper u v)) := by
  rw [Copula.frechetUpper_apply]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu_eq : u = 0 := Subtype.ext hu0.symm
    subst hu_eq
    simp only [Icc.coe_zero, Copula.zero_left, min_eq_left (unitInterval.nonneg v)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with θ _
    split_ifs <;> simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv_eq : v = 0 := Subtype.ext hv0.symm
    subst hv_eq
    simp only [Icc.coe_zero, Copula.zero_right, min_eq_right (unitInterval.nonneg u)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with θ _
    split_ifs <;> simp
  let m : ℝ := min (u : ℝ) v
  have hm_pos : 0 < m := lt_min hu hv
  have hlo : Tendsto (fun θ : ℝ ↦ (2 : ℝ) ^ (-1 / θ) * m) atTop (𝓝 (min (u : ℝ) v)) := by
    have hinv : Tendsto (fun θ : ℝ ↦ -1 / θ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun θ : ℝ ↦ (2 : ℝ) ^ (-1 / θ)) atTop (𝓝 1) := by
      have hexp : Tendsto (fun θ : ℝ ↦ Real.exp (Real.log 2 * (-1 / θ))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          Real.continuous_exp.continuousAt.tendsto.comp (hinv.const_mul (Real.log 2))
      exact hexp.congr fun θ ↦ (Real.rpow_def_of_pos two_pos (-1 / θ)).symm
    simpa only [one_mul] using h2.mul_const m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with θ (hθ : 0 < θ)
    have hinv_neg : -1 / θ ≤ 0 := by
      rw [neg_div, neg_nonpos]; exact one_div_nonneg.mpr hθ.le
    have hu1 : 1 ≤ (u : ℝ) ^ (-θ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu u.2.2 (neg_nonpos.mpr hθ.le)
    have hv1 : 1 ≤ (v : ℝ) ^ (-θ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv v.2.2 (neg_nonpos.mpr hθ.le)
    have hbase_pos : 0 < (u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1 := by linarith
    have hum : (u : ℝ) ^ (-θ) ≤ m ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos hm_pos (min_le_left _ _) (neg_nonpos.mpr hθ.le)
    have hvm : (v : ℝ) ^ (-θ) ≤ m ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos hm_pos (min_le_right _ _) (neg_nonpos.mpr hθ.le)
    have hle : (u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1 ≤ 2 * m ^ (-θ) := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hbase_pos hle hinv_neg
    rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg hm_pos.le _), ← Real.rpow_mul hm_pos.le,
      show (-θ) * (-1 / θ) = 1 by field_simp [hθ.ne'], Real.rpow_one] at hpow
    split_ifs
    rw [Copula.clayton_apply_of_pos hθ hu hv]
    exact hpow
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with θ (hθ : 0 < θ)
    split_ifs
    exact (Copula.clayton θ hθ).le_frechetUpper u v

/-- Explicit first-coordinate partial derivative of `(Copula.clayton θ hθ).cdf` on `(0, 1)²`:
`∂_u C_{Cl,θ}(u, v₀) = (v₀^{-θ} + u^{-θ} - 1)^{-1 - 1/θ} u^{-(θ + 1)}`. -/
theorem hasDerivAt_clayton_cdf_left {θ : ℝ} (hθ : 0 < θ) {u₀ v₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ (Copula.clayton θ hθ).cdf u v₀)
      ((v₀ ^ (-θ) + u₀ ^ (-θ) - 1) ^ (-1 - 1 / θ) * u₀ ^ (-(θ + 1))) u₀ := by
  have hvu_pos : 0 < v₀ ^ (-θ) + u₀ ^ (-θ) - 1 := by
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₀.1 hu₀.2.le (neg_nonpos.mpr hθ.le)
    have h2 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv₀.1 hv₀.2.le (neg_nonpos.mpr hθ.le)
    linarith
  have hd_u : HasDerivAt (fun u : ℝ ↦ u ^ (-θ)) (-θ * u₀ ^ (-(θ + 1))) u₀ := by
    have h1 := Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hu₀.1.ne')
    refine h1.congr_deriv ?_
    congr 2
    ring
  have hd_base : HasDerivAt (fun u : ℝ ↦ v₀ ^ (-θ) + u ^ (-θ) - 1)
      (-θ * u₀ ^ (-(θ + 1))) u₀ :=
    (hd_u.const_add (v₀ ^ (-θ))).sub_const 1
  have hd_pow : HasDerivAt (fun u : ℝ ↦ (v₀ ^ (-θ) + u ^ (-θ) - 1) ^ (-1 / θ))
      ((v₀ ^ (-θ) + u₀ ^ (-θ) - 1) ^ (-1 - 1 / θ) * u₀ ^ (-(θ + 1))) u₀ := by
    have h1 := hd_base.rpow_const (p := -1 / θ) (Or.inl hvu_pos.ne')
    refine h1.congr_deriv ?_
    rw [show -1 / θ - 1 = -1 - 1 / θ by ring]
    field_simp [hθ.ne']
  refine hd_pow.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu₀.1 hu₀.2] with u hu
  rw [Copula.cdf_of_mem_Icc _ (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hv₀),
    Copula.clayton_apply_of_pos hθ hu.1 hv₀.1]
  congr 1
  ring

/-- **First-coordinate concavity of Clayton copulas**: for every `θ > 0` and fixed `v₀ ∈ [0, 1]`,
the slice `u ↦ (Copula.clayton θ hθ).cdf u v₀` is concave on `[0, 1]`. -/
theorem concaveOn_clayton_cdf_left {θ : ℝ} (hθ : 0 < θ) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u ↦ (Copula.clayton θ hθ).cdf u v₀) := by
  rcases eq_or_lt_of_le hv₀.1 with rfl | hv₀_pos
  · have hfun : (fun u ↦ (Copula.clayton θ hθ).cdf u 0) = fun _ ↦ (0 : ℝ) :=
      funext fun u ↦ (Copula.clayton θ hθ).cdf_of_nonpos_right u le_rfl
    rw [hfun]
    exact concaveOn_const 0 (convex_Icc 0 1)
  rcases eq_or_lt_of_le hv₀.2 with rfl | hv₀_lt1
  · refine (concaveOn_id (convex_Icc 0 1)).congr fun u hu ↦ ?_
    rw [id_eq, (Copula.clayton θ hθ).cdf_of_one_le_right u le_rfl,
      Set.projIcc_of_mem zero_le_one hu]
  have hv₀_Ioo : v₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv₀_pos, hv₀_lt1⟩
  have hcont : ContinuousOn (fun u ↦ (Copula.clayton θ hθ).cdf u v₀) (Set.Icc 0 1) :=
    ((Copula.clayton θ hθ).continuous_uncurry_cdf.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hdiff : DifferentiableOn ℝ (fun u ↦ (Copula.clayton θ hθ).cdf u v₀)
      (interior (Set.Icc 0 1)) := by
    intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_clayton_cdf_left hθ hu hv₀_Ioo).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv (fun u ↦ (Copula.clayton θ hθ).cdf u v₀))
      (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    let c : ℝ := v₀ ^ (-θ) - 1
    have hc_pos : 0 < c := by
      have hv1 : (1 : ℝ) < v₀ ^ (-θ) := by
        simpa using Real.rpow_lt_rpow_of_neg hv₀_Ioo.1 hv₀_Ioo.2 (neg_lt_zero.mpr hθ)
      dsimp [c]; linarith
    have hderiv_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun x ↦ (Copula.clayton θ hθ).cdf x v₀) u =
          (1 + c * u ^ θ) ^ (-1 - 1 / θ) := fun u hu ↦ by
      rw [(hasDerivAt_clayton_cdf_left hθ hu hv₀_Ioo).deriv]
      have hmul1 : u ^ θ * u ^ (-θ) = 1 := by
        rw [← Real.rpow_add hu.1, add_neg_cancel, Real.rpow_zero]
      have hbase_eq : 1 + c * u ^ θ = u ^ θ * (v₀ ^ (-θ) + u ^ (-θ) - 1) := by
        dsimp [c]
        calc 1 + (v₀ ^ (-θ) - 1) * u ^ θ
            = u ^ θ * v₀ ^ (-θ) + u ^ θ * u ^ (-θ) - u ^ θ := by rw [hmul1]; ring
          _ = u ^ θ * (v₀ ^ (-θ) + u ^ (-θ) - 1) := by ring
      have hvu_nn : 0 ≤ v₀ ^ (-θ) + u ^ (-θ) - 1 := by
        have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu.1 hu.2.le (neg_nonpos.mpr hθ.le)
        have h2 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv₀_Ioo.1 hv₀_Ioo.2.le
          (neg_nonpos.mpr hθ.le)
        linarith
      rw [hbase_eq, Real.mul_rpow (Real.rpow_nonneg hu.1.le _) hvu_nn, ← Real.rpow_mul hu.1.le,
        show θ * (-1 - 1 / θ) = -(θ + 1) by field_simp [hθ.ne']; ring, mul_comm]
    intro u₁ hu₁ u₂ hu₂ h12
    rw [hderiv_eq u₁ hu₁, hderiv_eq u₂ hu₂]
    have hp1 : 0 < 1 + c * u₁ ^ θ := by
      have := mul_nonneg hc_pos.le (Real.rpow_nonneg hu₁.1.le θ)
      linarith
    have hpow_le : u₁ ^ θ ≤ u₂ ^ θ := Real.rpow_le_rpow hu₁.1.le h12 hθ.le
    have hle : 1 + c * u₁ ^ θ ≤ 1 + c * u₂ ^ θ := by nlinarith
    have hexp : -1 - 1 / θ ≤ 0 := by linarith [one_div_pos.mpr hθ]
    exact Real.rpow_le_rpow_of_nonpos hp1 hle hexp
  exact hanti.concaveOn_of_deriv (convex_Icc 0 1) hcont hdiff

private lemma clayton_eq_ofStrictLaplace {θ : ℝ} (hθ : 0 < θ) :
    Copula.clayton θ hθ =
      Copula.ofStrictLaplace (claytonGen θ) (isStrictLaplaceGenerator_claytonGen hθ) := by
  ext u v
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu_eq : u = 0 := Subtype.ext hu0.symm; subst hu_eq; simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv_eq : v = 0 := Subtype.ext hv0.symm; subst hv_eq; simp
  rw [Copula.clayton_apply_of_pos hθ hu hv,
    Copula.ofStrictLaplace_apply_of_pos (isStrictLaplaceGenerator_claytonGen hθ) hu hv,
    strictLaplaceInv_claytonGen hθ ⟨hu, u.2.2⟩, strictLaplaceInv_claytonGen hθ ⟨hv, v.2.2⟩,
    claytonGen_apply]
  congr 1; field_simp [hθ.ne']; ring

/-- **Clayton CCTE formula for Pareto Type I marginals** (Eq. (4.13), lines `881–887`):
for `α > 1`, `θ > 0`, `s, t ∈ (0, 1)`, and `P.map X₁ = paretoMeasure 1 α`,
`copulaCondTailExpFun P s t X₁ X₂` equals the exact Clayton CCTE integral formula. -/
theorem copulaCondTailExpFun_clayton_pareto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₂ : NullSingletonClass (P.map X₂))
    {α θ s t : ℝ} (hα : 1 < α) (hθ : 0 < θ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hmar₁ : P.map X₁ = paretoMeasure 1 α)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.clayton θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ((Copula.clayton θ hθ).survival.cdf (1 - s) (1 - t))⁻¹ *
        (α * (1 - s) ^ (-1 / α + 1) / (α - 1) -
          ∫ u in Set.Ioo s 1, (t ^ (-θ) + u ^ (-θ) - 1) ^ (-1 - 1 / θ) /
            ((1 - u) ^ (1 / α) * u ^ (θ + 1))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hX₁_int : Integrable X₁ P := integrable_of_map_pareto hX₁ hα hmar₁
  have hno₁ : NullSingletonClass (P.map X₁) := hmar₁ ▸ nullSingletonClass_paretoMeasure 1 α
  have hsurv : 0 < (Copula.clayton θ hθ).survival.cdf (1 - s) (1 - t) :=
    clayton_survival_cdf_pos hθ hs ht
  let ψ := claytonGen θ
  let hψ := isStrictLaplaceGenerator_claytonGen hθ
  let φ' : ℝ → ℝ := fun u ↦ -(u ^ (-(θ + 1)))
  have hφ' : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (strictLaplaceInv ψ) (φ' u) u ∧ φ' u ≠ 0 := by
    intro u hu
    have hd_pow : HasDerivAt (fun x : ℝ ↦ (x ^ (-θ) - 1) / θ) (φ' u) u := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hu.1.ne')).sub_const 1).div_const θ
      refine h1.congr_deriv ?_
      dsimp only [φ']
      rw [show -θ - 1 = -(θ + 1) by ring]
      field_simp [hθ.ne']
    have hev : strictLaplaceInv ψ =ᶠ[𝓝 u] fun x : ℝ ↦ (x ^ (-θ) - 1) / θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      exact strictLaplaceInv_claytonGen hθ ⟨hx.1, hx.2.le⟩
    refine ⟨hd_pow.congr_of_eventuallyEq hev, ?_⟩
    exact neg_ne_zero.mpr (Real.rpow_pos_of_pos hu.1 _).ne'
  have hclay_def : Copula.clayton θ hθ = Copula.ofStrictLaplace ψ hψ :=
    clayton_eq_ofStrictLaplace hθ
  have hC' : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.ofStrictLaplace ψ hψ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y) := by
    simpa only [← hclay_def] using hC
  have hsurv' : 0 < (Copula.ofStrictLaplace ψ hψ).survival.cdf (1 - s) (1 - t) := by
    simpa only [← hclay_def] using hsurv
  have hmain := copulaCondTailExpFun_ofStrictLaplace_of_forall hX₁_int hX₂ hno₁ hno₂ hs ht hψ hC'
    hsurv' hφ'
  rw [← hclay_def] at hmain
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hcte : (1 - s) * rvCte P s X₁ = α * (1 - s) ^ (-1 / α + 1) / (α - 1) := by
    have _ : IsProbabilityMeasure (P.map X₁) :=
      hmar₁ ▸ isProbabilityMeasure_paretoMeasure one_pos hα0
    rw [rvCte_eq_rvExpectedShortfall hX₁_int hno₁ hs, rvExpectedShortfall_apply, hmar₁,
      expectedShortfall_paretoMeasure hα hs]
    calc (1 - s) * (α * (1 - s) ^ (-1 / α) / (α - 1))
        = α * ((1 - s) ^ (-1 / α) * (1 - s) ^ (1 : ℝ)) / (α - 1) := by
          rw [Real.rpow_one]; ring
      _ = α * (1 - s) ^ (-1 / α + 1) / (α - 1) := by rw [← Real.rpow_add h1s]
  have hint_eq : (∫ u in Set.Ioo s 1, (P.map X₁).quantile u *
      (φ' u / φ' ((Copula.clayton θ hθ).cdf u t))) =
      ∫ u in Set.Ioo s 1, (t ^ (-θ) + u ^ (-θ) - 1) ^ (-1 - 1 / θ) /
        ((1 - u) ^ (1 / α) * u ^ (θ + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    let B : ℝ := t ^ (-θ) + u ^ (-θ) - 1
    have hB_pos : 0 < B := by
      have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0.1 hu0.2.le (neg_nonpos.mpr hθ.le)
      have h2 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (neg_nonpos.mpr hθ.le)
      dsimp [B]; linarith
    have hc_eq : (Copula.clayton θ hθ).cdf u t = B ^ (-1 / θ) := by
      rw [Copula.cdf_of_mem_Icc _ (Set.Ioo_subset_Icc_self hu0) (Set.Ioo_subset_Icc_self ht),
        Copula.clayton_apply_of_pos hθ hu0.1 ht.1]
      congr 1; dsimp [B]; ring
    have hc_pow : ((Copula.clayton θ hθ).cdf u t ^ (-(θ + 1)))⁻¹ = B ^ (-1 - 1 / θ) := by
      rw [hc_eq, ← Real.rpow_neg (Real.rpow_nonneg hB_pos.le _), neg_neg, ← Real.rpow_mul hB_pos.le]
      congr 1
      field_simp [hθ.ne']
      ring
    have h1u_pow : (1 - u) ^ (-1 / α) = ((1 - u) ^ (1 / α))⁻¹ := by
      rw [← Real.rpow_neg (sub_pos.mpr hu0.2).le, neg_div]
    have hu_pow : u ^ (-(θ + 1)) = (u ^ (θ + 1))⁻¹ := Real.rpow_neg hu0.1.le _
    rw [hmar₁, TauCeti.Probability.quantile_paretoMeasure one_pos hα0 hu0, one_mul]
    dsimp only [φ']
    rw [neg_div_neg_eq, div_eq_mul_inv (u ^ (-(θ + 1))), hc_pow, h1u_pow, hu_pow,
      div_eq_mul_inv _ ((1 - u) ^ (1 / α) * u ^ (θ + 1)), mul_inv]
    ring
  rw [hmain, hcte, hint_eq]

/-- **Clayton CCTE formula for Lomax marginals** (Eq. (4.13) with the `- 1` Pareto Type I
vs. Lomax marginal shift). -/
theorem copulaCondTailExpFun_clayton_lomax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₂ : NullSingletonClass (P.map X₂))
    {α θ s t : ℝ} (hα : 1 < α) (hθ : 0 < θ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hmar₁ : P.map X₁ = lomaxMeasure α)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.clayton θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ((Copula.clayton θ hθ).survival.cdf (1 - s) (1 - t))⁻¹ *
        (α * (1 - s) ^ (-1 / α + 1) / (α - 1) -
          ∫ u in Set.Ioo s 1, (t ^ (-θ) + u ^ (-θ) - 1) ^ (-1 - 1 / θ) /
            ((1 - u) ^ (1 / α) * u ^ (θ + 1))) - 1 := by
  have hsurv : 0 < (Copula.clayton θ hθ).survival.cdf (1 - s) (1 - t) :=
    clayton_survival_cdf_pos hθ hs ht
  rw [copulaCondTailExpFun_lomax_eq_pareto_sub_one hX₁ hX₂ hno₂ hα hs ht hmar₁ hC hsurv
    (fun u hu ↦ hasDerivAt_clayton_cdf_left hθ hu ht)]
  rw [show 1 - 1 / α = -1 / α + 1 by ring]
  congr 2
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
  have h1u_pow : (1 - u) ^ (-1 / α) = ((1 - u) ^ (1 / α))⁻¹ := by
    rw [← Real.rpow_neg (sub_pos.mpr hu0.2).le, neg_div]
  have hu_pow : u ^ (-(θ + 1)) = (u ^ (θ + 1))⁻¹ := Real.rpow_neg hu0.1.le _
  rw [h1u_pow, hu_pow, div_eq_mul_inv _ ((1 - u) ^ (1 / α) * u ^ (θ + 1)), mul_inv]
  ring

/-- **Clayton CCTE dominance (`CTE ≤ CCTE`)**: for all `θ > 0`, `s, t ∈ (0, 1)`, and integrable
atomless risks `(X₁, X₂)` with Clayton copula, `rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂`. -/
theorem rvCte_le_copulaCondTailExpFun_clayton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {θ s t : ℝ} (hθ : 0 < θ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.clayton θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂ :=
  rvCte_le_copulaCondTailExpFun_of_concaveOn hX₁ hX₂ hno₁ hno₂ hs ht hC
    (clayton_survival_cdf_pos hθ hs ht)
    ((concaveOn_clayton_cdf_left hθ (Set.Ioo_subset_Icc_self ht)).subset
      (Set.Icc_subset_Icc_left hs.1.le) (convex_Icc s 1))

/-! ### 4. Gumbel Kendall's Tau Inversion (`Section 5`, `TABS2`, lines `975–980`, `1024–1050`) -/

/-- Inverse Kendall's tau parameter map `τ ↦ 1 / (1 - τ)` for the Gumbel–Hougaard copula family. -/
def gumbelKendallTauInv (τ : ℝ) : ℝ := 1 / (1 - τ)

/-- Definitional unfolding of `gumbelKendallTauInv`. -/
theorem gumbelKendallTauInv_def (τ : ℝ) : gumbelKendallTauInv τ = 1 / (1 - τ) := (rfl)

/-- Pointwise evaluation of `gumbelKendallTauInv`. -/
@[simp, grind =] theorem gumbelKendallTauInv_apply (τ : ℝ) :
    gumbelKendallTauInv τ = 1 / (1 - τ) := (rfl)

/-- For every `τ ∈ [0, 1)`, the inverted Gumbel parameter satisfies `1 ≤ gumbelKendallTauInv τ`. -/
theorem one_le_gumbelKendallTauInv {τ : ℝ} (hτ : τ ∈ Set.Ico (0 : ℝ) 1) :
    1 ≤ gumbelKendallTauInv τ := by
  rw [gumbelKendallTauInv_apply, one_le_div (sub_pos.mpr hτ.2)]
  linarith [hτ.1]

/-- **Gumbel Kendall's tau inversion equivalence** (Section 5, lines `975–980`, `1024–1050`):
for `θ ≥ 1` and `τ ∈ [0, 1)`, `(θ - 1) / θ = τ ↔ θ = gumbelKendallTauInv τ`. -/
theorem gumbelKendallTau_eq_iff {θ τ : ℝ} (hθ : 1 ≤ θ) (hτ : τ ∈ Set.Ico (0 : ℝ) 1) :
    (θ - 1) / θ = τ ↔ θ = gumbelKendallTauInv τ := by
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le hθ).ne'
  have h1τ : 1 - τ ≠ 0 := (sub_pos.mpr hτ.2).ne'
  rw [gumbelKendallTauInv_apply, div_eq_iff hθ0, eq_div_iff h1τ]
  constructor <;> intro h <;> linarith

/-- **Fitted Gumbel parameter recovery from population Kendall's tau** (`TABS2`, lines `1024–1050`):
for any atomless planar probability law `π` with `sklarCopula π = Copula.gumbelHougaard θ hθ`,
`1 / (1 - kendallTau π) = θ`. -/
theorem gumbelParam_eq_inv_one_sub_kendallTau {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {θ : ℝ} (hθ : 1 ≤ θ) (hcop : sklarCopula π = Copula.gumbelHougaard θ hθ) :
    1 / (1 - kendallTau π) = θ := by
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le hθ).ne'
  rw [kendallTau_of_sklarCopula_gumbelHougaard hθ hcop]
  field_simp [hθ0]
  ring

/-- Survival-copula counterpart of `gumbelParam_eq_inv_one_sub_kendallTau`. -/
theorem gumbelParam_eq_inv_one_sub_kendallTau_survival {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {θ : ℝ} (hθ : 1 ≤ θ) (hcop : (sklarCopula π).survival = Copula.gumbelHougaard θ hθ) :
    1 / (1 - kendallTau π) = θ := by
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le hθ).ne'
  rw [kendallTau_of_sklarCopula_survival_gumbelHougaard hθ hcop]
  field_simp [hθ0]
  ring

end Papers.arxiv_1205_4345

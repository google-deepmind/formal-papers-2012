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

public import Papers.arxiv_1205_4345.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Density

/-!
# Main CCTE Formulas, RTI Stochastic Dominance, and Archimedean Identities (`arXiv:1205.4345v4`)

This module formalizes the core theoretical results of Brahim Brahimi's paper *Involving copula
functions in Conditional Tail Expectation* (`arXiv:1205.4345v4`, `CCTE-rev2014.tex`, revised
April 2, 2014, Sections 1–3, Section 4.2, and Appendix):

1. Quantile and interval-integral formulas for Conditional Tail Expectation (Eq. (2.1)) and the
   independence collapse `CCTE = CTE` (Eq. (1.2) and Section 1).
2. Survival copula inclusion–exclusion (Eq. (2.3)) and the canonical copula-quantile law
   representation `π = (sklarCopula π).measure.map (Prod.map π.fst.quantile π.snd.quantile)`.
3. Kernel and derivative CCTE integral representations (Proposition 2.1, Eq. (2.4)) together with
   the exact conditional tail CDF formula.
4. PQD upper bound `CCTE ≤ CTE / (1 - t)`, right-tail increasingness (`RTI`) and slice-concavity
   / slice-convexity ordering `CTE ≤ CCTE` and `CCTE ≤ CTE`, survival-copula duality for negated
   losses (Remark 3.1), finite-horizon tail-quotient rewriting and limit, Nelsen's
   partial-derivative bound (Theorem 2.2.7), and absolute CCTE bounds.
5. General strict Archimedean partial-derivative and CCTE identities (Proposition 4.1, Eq. (4.8),
   Appendix Eq. (7.1)), the Genest–MacKay Kendall's tau inverse-generator formula (Eq. (4.7)), and
   Joe's generator-derivative tail-dependence limits.

## Main declarations

* Quantile/independence: `rvCte_eq_inv_one_sub_mul_integral_quantile`,
  `rvCte_eq_inv_one_sub_mul_intervalIntegral_var`, `copulaCondTailExp_prod`,
  `copulaCondTailExpFun_of_indepFun`.
* Survival & Sklar pushforward: `survivalCopula_eq_add_sub_one`, `eq_map_quantile_copulaMeasure`.
* Kernel & derivative CCTE: `copulaCondTailExp_eq_integral_condCdf`,
  `copulaCondTailExpFun_eq_integral_condCdf`, `ae_eq_condCdf_of_ae_hasDerivAt`,
  `copulaCondTailExpFun_eq_integral_deriv`, `condTailCdf_eq_sub_div_survival`.
* PQD, RTI/concavity, negation & tail bounds: `copulaCondTailExpFun_le_cte_div_one_sub`,
  `rvCte_le_copulaCondTailExpFun_of_rti`, `rvCte_le_copulaCondTailExpFun_of_concaveOn`,
  `copulaCondTailExpFun_le_rvCte_of_antitone`, `copulaCondTailExpFun_le_rvCte_of_convexOn`,
  `survivalCopula_neg_prod`, `copulaCondTailExpFun_eq_div_tildeLambdaU`,
  `tendsto_one_sub_mul_tildeLambdaU`, `hasDerivAt_copula_cdf_left_mem_Icc`,
  `abs_copulaCondTailExpFun_le_abs_integral_quantile_le_abs_mean`.
* Archimedean, Kendall's tau & tail limits: `hasDerivAt_strictArchimedean_left`,
  `copulaCondTailExpFun_ofStrictLaplace`, `kendallTau_of_strictLaplaceInv`,
  `hasUpperTailDep_of_strictLaplaceInv_deriv_ratio`,
  `hasLowerTailDep_of_strictLaplaceInv_deriv_ratio`.

## Source correspondence

* Section 2, Eq. (2.1) and Section 1 (`117–119`, `210–215`) in `CCTE-rev2014.tex`:
  `rvCte_eq_inv_one_sub_mul_integral_quantile`, `rvCte_eq_inv_one_sub_mul_intervalIntegral_var`,
  `copulaCondTailExp_prod`, `copulaCondTailExpFun_of_indepFun`.
* Section 2, Eq. (2.3) (`268–270`): `survivalCopula_eq_add_sub_one`.
* Proposition 2.1, Eq. (2.4) (`277–290`, Appendix `1152–1211`):
  `copulaCondTailExp_eq_integral_condCdf`, `copulaCondTailExpFun_eq_integral_condCdf`,
  `copulaCondTailExpFun_eq_integral_deriv`, `condTailCdf_eq_sub_div_survival`.
* Section 2 (`295–311`) and Section 3 (Remark 3.1, `342–381`):
  `copulaCondTailExpFun_le_cte_div_one_sub`, `rvCte_le_copulaCondTailExpFun_of_rti`,
  `rvCte_le_copulaCondTailExpFun_of_concaveOn`, `survivalCopula_neg_prod`,
  `copulaCondTailExpFun_eq_div_tildeLambdaU`, `tendsto_one_sub_mul_tildeLambdaU`,
  `hasDerivAt_copula_cdf_left_mem_Icc`,
  `abs_copulaCondTailExpFun_le_abs_integral_quantile_le_abs_mean`.
* Section 4.2, Eq. (4.7), Proposition 4.1, Eq. (4.8), and Appendix Eq. (7.1) (`618–652`,
  `1213–1235`): `kendallTau_of_strictLaplaceInv`,
  `hasUpperTailDep_of_strictLaplaceInv_deriv_ratio`,
  `hasLowerTailDep_of_strictLaplaceInv_deriv_ratio`, `hasDerivAt_strictArchimedean_left`,
  `copulaCondTailExpFun_ofStrictLaplace`.

## Notes

The Appendix conditional tail CDF discrepancy (lines `1189–1195`) and the unrestricted PQD/NQD
inequality claims (Eq. (2.5), lines `301–311`) are analyzed in `Papers.arxiv_1205_4345.Errata`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_1205_4345

/-! ### 1. Quantile Representation of CTE and Independence Collapse -/

/-- **Quantile integral formula for CTE** (Eq. (2.1)): for an integrable random variable `X`
with atom-free law `P.map X` and `s ∈ (0, 1)`,
`CTE_X(s) = (1 - s)⁻¹ * ∫ u in (s, 1), F_X⁻¹(u) du`. -/
theorem rvCte_eq_inv_one_sub_mul_integral_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hno : NullSingletonClass (P.map X)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rvCte P s X = (1 - s)⁻¹ * ∫ u in Set.Ioo s 1, (P.map X).quantile u := by
  rw [rvCte_eq_rvExpectedShortfall hX hno hs, rvExpectedShortfall_apply, expectedShortfall_apply]

/-- **Interval-integral VaR formula for CTE** (Eq. (2.1)):
`CTE_X(s) = (1 - s)⁻¹ * ∫ u in s..1, VaR_X(u) du`. -/
theorem rvCte_eq_inv_one_sub_mul_intervalIntegral_var {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hno : NullSingletonClass (P.map X)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rvCte P s X = (1 - s)⁻¹ * ∫ u in s..1, rvValueAtRisk P u X := by
  rw [rvCte_eq_inv_one_sub_mul_integral_quantile hX hno hs,
    intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  simp only [rvValueAtRisk_apply, valueAtRisk_apply]

/-- Under a product probability measure `μ.prod ν` with atom-free second marginal `ν` and
`t ∈ (0, 1)`, `copulaCondTailExp (μ.prod ν) s t = rvCte μ s id`. -/
theorem copulaCondTailExp_prod {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (s : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    copulaCondTailExp (μ.prod ν) s t = rvCte μ s id := by
  let A : Set ℝ := Set.Ioi (valueAtRisk μ s)
  let B : Set ℝ := Set.Ioi (valueAtRisk ν t)
  have hset : {p : ℝ × ℝ | valueAtRisk (μ.prod ν).fst s < p.1 ∧
      valueAtRisk (μ.prod ν).snd t < p.2} = A ×ˢ B := by
    ext p
    simp [A, B, Measure.fst_prod, Measure.snd_prod]
  have hνB_real : ν.real B = 1 - t := by
    simp only [B, Measure.measureReal_Ioi_eq_one_sub_cdf, valueAtRisk_apply]
    rw [Measure.cdf_quantile_of_noAtoms ν ht.1 ht.2]
  have hνB_pos : 0 < ν B := by
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top ν B), hνB_real, ENNReal.ofReal_pos]
    linarith [ht.2]
  rw [copulaCondTailExp_apply, hset, rvCte_apply]
  have hrv : {ω : ℝ | rvValueAtRisk μ s id < id ω} = A := by
    ext x
    simp [A, rvValueAtRisk_apply]
  rw [hrv]
  by_cases hμA : μ A = 0
  · have hprod0 : (μ.prod ν) (A ×ˢ B) = 0 := by rw [Measure.prod_prod, hμA, zero_mul]
    rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hprod0, smul_zero,
      integral_zero_measure]
    rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hμA, smul_zero,
      integral_zero_measure]
  · have hcond_prod : (μ.prod ν)[|A ×ˢ B] = (μ[|A]).prod (ν[|B]) := by
      have hμA_top : μ A ≠ ⊤ := measure_ne_top μ A
      rw [ProbabilityTheory.cond, ProbabilityTheory.cond, ProbabilityTheory.cond,
        Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, Measure.prod_prod,
        ENNReal.mul_inv (Or.inl hμA) (Or.inl hμA_top), smul_smul]
    have _ : IsProbabilityMeasure (ν[|B]) := cond_isProbabilityMeasure hνB_pos.ne'
    rw [hcond_prod]
    calc ∫ p : ℝ × ℝ, p.1 ∂((μ[|A]).prod (ν[|B]))
        = ∫ p : ℝ × ℝ, id p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 ∂((μ[|A]).prod (ν[|B])) := by simp
      _ = (∫ x : ℝ, id x ∂(μ[|A])) * ∫ _ : ℝ, (1 : ℝ) ∂(ν[|B]) :=
          integral_prod_mul (μ := μ[|A]) (ν := ν[|B]) id (fun _ ↦ (1 : ℝ))
      _ = ∫ x : ℝ, id x ∂(μ[|A]) := by simp

private lemma rvCte_map_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (s : ℝ) :
    rvCte (P.map X) s id = rvCte P s X := by
  let Y := hX.mk X
  have hYm : Measurable Y := hX.measurable_mk
  have hae : X =ᵐ[P] Y := hX.ae_eq_mk
  let A : Set ℝ := Set.Ioi (rvValueAtRisk P s X)
  have hA : MeasurableSet A := measurableSet_Ioi
  have hP_eq : P.map X = P.map Y := Measure.map_congr hae
  have hcond_eq : (P[|Y ⁻¹' A]).map Y = (P.map X)[|A] := by
    rw [hP_eq]
    refine map_cond_preimage hYm one_ne_zero ENNReal.one_ne_top (fun B hB ↦ ?_) hA
    rw [one_mul, Measure.map_apply hYm hB]
  have hae_set : ({ω | rvValueAtRisk P s X < X ω} : Set Ω) =ᵐ[P] Y ⁻¹' A :=
    hae.mono fun ω hω ↦ by simp [A, hω]
  have hae_cond : X =ᵐ[P[|Y ⁻¹' A]] Y := by
    change ∀ᵐ ω ∂P[|Y ⁻¹' A], X ω = Y ω
    rw [ae_iff, ProbabilityTheory.cond_apply (hYm hA)]
    have hnull : P (Y ⁻¹' A ∩ {a | ¬ X a = Y a}) = 0 :=
      measure_mono_null Set.inter_subset_right (ae_iff.mp hae)
    rw [hnull, mul_zero]
  have hset_id : {ω : ℝ | rvValueAtRisk (P.map X) s id < id ω} = A := by
    ext x
    simp [A, rvValueAtRisk_apply]
  rw [rvCte_apply, rvCte_apply, hset_id, cond_congr_ae hae_set, integral_congr_ae hae_cond]
  change ∫ x : ℝ, id x ∂((P.map X)[|A]) = ∫ ω, Y ω ∂(P[|Y ⁻¹' A])
  rw [← hcond_eq, integral_map hYm.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

/-- **Independence collapse of CCTE** (Section 1): if `X₁ ⟂ᵢ[P] X₂` with atom-free `P.map X₂`
and `t ∈ (0, 1)`, then `copulaCondTailExpFun P s t X₁ X₂ = rvCte P s X₁`. (The hypothesis
`0 < t` guards the quantile totalization `(P.map X₂).quantile t = 0` at `t ≤ 0`.) -/
theorem copulaCondTailExpFun_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₂ : NullSingletonClass (P.map X₂))
    (hind : X₁ ⟂ᵢ[P] X₂) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    copulaCondTailExpFun P s t X₁ X₂ = rvCte P s X₁ := by
  rw [copulaCondTailExpFun_eq_copulaCondTailExp hX₁ hX₂ s t,
    (indepFun_iff_map_prod_eq_prod_map_map hX₁ hX₂).mp hind,
    copulaCondTailExp_prod s ht, rvCte_map_id hX₁ s]

private lemma fst_map_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) :
    (P.map fun ω ↦ (X₁ ω, X₂ ω)).fst = P.map X₁ := by
  rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (hX₁.prodMk hX₂)]
  rfl

private lemma snd_map_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) :
    (P.map fun ω ↦ (X₁ ω, X₂ ω)).snd = P.map X₂ := by
  rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    (hX₁.prodMk hX₂)]
  rfl

/-! ### 2. Survival Copula Identity and Canonical Copula-Quantile Law -/

/-- **Survival copula identity** (Eq. (2.3)):
`survivalCopula π u₁ u₂ = u₁ + u₂ - 1 + sklarCopula π (1 - u₁) (1 - u₂)`. -/
theorem survivalCopula_eq_add_sub_one (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (u₁ u₂ : unitInterval) :
    survivalCopula π u₁ u₂ =
      (u₁ : ℝ) + u₂ - 1 + sklarCopula π (unitInterval.symm u₁) (unitInterval.symm u₂) :=
  survivalCopula_apply π u₁ u₂

private lemma ae_mem_Ioo_copulaMeasure_fst (C : Copula) :
    ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
  refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
  change ∀ᵐ u ∂C.measure.fst, u ∈ Set.Ioo (0 : ℝ) 1
  rw [C.fst_measure]
  exact ae_mem_Ioo_unitUniformMeasure

private lemma ae_mem_Ioo_copulaMeasure_snd (C : Copula) :
    ∀ᵐ p ∂C.measure, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
  change ∀ᵐ v ∂C.measure.snd, v ∈ Set.Ioo (0 : ℝ) 1
  rw [C.snd_measure]
  exact ae_mem_Ioo_unitUniformMeasure

/-- **Copula-quantile law representation**: any bivariate probability measure `π` on `ℝ × ℝ` with
atom-free marginals is the pushforward of `(sklarCopula π).measure` under the marginal quantile map
`Prod.map π.fst.quantile π.snd.quantile`. -/
theorem eq_map_quantile_copulaMeasure (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    π = (sklarCopula π).measure.map (Prod.map π.fst.quantile π.snd.quantile) := by
  let C := sklarCopula π
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map π.fst.quantile π.snd.quantile
  have hf : Measurable f :=
    (Measure.measurable_quantile π.fst).prodMap (Measure.measurable_quantile π.snd)
  have _ : IsProbabilityMeasure (C.measure.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine eq_of_jointCdf_eq fun x y ↦ ?_
  have hae : (f ⁻¹' (Set.Iic x ×ˢ Set.Iic y) : Set (ℝ × ℝ)) =ᵐ[C.measure]
      Set.Iic (cdf π.fst x) ×ˢ Set.Iic (cdf π.snd y) := by
    filter_upwards [ae_mem_Ioo_copulaMeasure_fst C, ae_mem_Ioo_copulaMeasure_snd C] with
        p hp1 hp2
    simp only [f, mem_preimage, mem_prod, mem_Iic, Prod.map_fst, Prod.map_snd]
    rw [Measure.quantile_le_iff π.fst hp1.1 hp1.2,
      Measure.quantile_le_iff π.snd hp2.1 hp2.2]
  rw [jointCdf_def (π := C.measure.map f),
    map_measureReal_apply hf (measurableSet_Iic.prod measurableSet_Iic),
    measureReal_congr hae, ← jointCdf_def (π := C.measure), C.jointCdf_measure,
    ← jointCdf_eq_sklarCopula_cdf]

/-! ### 3. Kernel and Derivative CCTE Formulas (Proposition 2.1) -/

/-- Clamped survival copula formula for `u, v ∈ [0, 1]`:
`C.survival.cdf (1 - u) (1 - v) = 1 - u - v + C.cdf u v`. -/
theorem copula_survival_cdf_one_sub (C : Copula) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    C.survival.cdf (1 - u) (1 - v) = 1 - u - v + C.cdf u v := by
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [Copula.cdf_of_mem_Icc C.survival hu' hv', Copula.survival_apply,
    Copula.cdf_of_mem_Icc C hu hv]
  have hsu : unitInterval.symm ⟨1 - u, hu'⟩ = ⟨u, hu⟩ := by
    ext; simp [unitInterval.coe_symm_eq]
  have hsv : unitInterval.symm ⟨1 - v, hv'⟩ = ⟨v, hv⟩ := by
    ext; simp [unitInterval.coe_symm_eq]
  rw [hsu, hsv]
  ring

/-- Bridge between clamped survival evaluation `C.survival.cdf (1 - u) (1 - v)` and
`C.survival (unitInterval.symm u) (unitInterval.symm v)` on `unitInterval`. -/
theorem copula_survival_cdf_one_sub_eq_coe (C : Copula) (u v : unitInterval) :
    C.survival.cdf (1 - (u : ℝ)) (1 - (v : ℝ)) =
      C.survival (unitInterval.symm u) (unitInterval.symm v) := by
  rw [copula_survival_cdf_one_sub C u.2 v.2, Copula.survival_apply, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq, unitInterval.symm_symm, unitInterval.symm_symm, Copula.cdf_coe]
  ring

private lemma intervalIntegrable_condCdf (C : Copula) (t : ℝ) :
    IntervalIntegrable (fun u ↦ C.condCdf u t) volume 0 1 := by
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    (C.measurable_condCdf_left t).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hm := (C.isUnitCdf_condCdf u).mem_Icc t
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

private lemma intervalIntegral_one_sub_condCdf (C : Copula) {a t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ u in Set.Ioo a 1, (1 - C.condCdf u t)) = C.survival.cdf (1 - a) (1 - t) := by
  have hint := intervalIntegrable_condCdf C t
  have h01 : (∫ u in (0 : ℝ)..1, C.condCdf u t) = t := by
    rw [(C.isCopulaKernel_condCdf).integral_eq ⟨zero_le_one, le_rfl⟩ ht,
      C.cdf_of_one_le_left le_rfl, Set.projIcc_of_mem zero_le_one ht]
  have h0a : (∫ u in (0 : ℝ)..a, C.condCdf u t) = C.cdf a t :=
    (C.isCopulaKernel_condCdf).integral_eq ha ht
  have ha1 : (∫ u in a..1, C.condCdf u t) = t - C.cdf a t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (mem_uIcc_of_le ha.1 ha.2)))
      (hint.mono_set (Set.uIcc_subset_uIcc (mem_uIcc_of_le ha.1 ha.2) Set.right_mem_uIcc))
    linarith [hsplit, h01, h0a]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.2,
    intervalIntegral.integral_sub intervalIntegrable_const
      (hint.mono_set (Set.uIcc_subset_uIcc (mem_uIcc_of_le ha.1 ha.2) Set.right_mem_uIcc)),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, ha1,
    copula_survival_cdf_one_sub C ha ht]
  ring

private lemma setIntegral_quantile_prod_eq (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (hX₁ : Integrable Prod.fst π) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ p in Set.Ioi (π.fst.quantile s) ×ˢ Set.Ioi (π.snd.quantile t), p.1 ∂π) =
      ∫ u in Set.Ioo s 1, π.fst.quantile u * (1 - (sklarCopula π).condCdf u t) := by
  let C := sklarCopula π
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map π.fst.quantile π.snd.quantile
  have hf : Measurable f :=
    (Measure.measurable_quantile π.fst).prodMap (Measure.measurable_quantile π.snd)
  let S : Set (ℝ × ℝ) := Set.Ioi (π.fst.quantile s) ×ˢ Set.Ioi (π.snd.quantile t)
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  have hpre_ae : (f ⁻¹' S : Set (ℝ × ℝ)) =ᵐ[C.measure] Set.Ioo s 1 ×ˢ Set.Ioi t := by
    filter_upwards [ae_mem_Ioo_copulaMeasure_fst C, ae_mem_Ioo_copulaMeasure_snd C] with
        p hp1 hp2
    have h1 : π.fst.quantile s < π.fst.quantile p.1 ↔ s < p.1 := by
      rw [← not_le, Measure.quantile_le_iff π.fst hp1.1 hp1.2,
        Measure.cdf_quantile_of_noAtoms π.fst hs.1 hs.2, not_le]
    have h2 : π.snd.quantile t < π.snd.quantile p.2 ↔ t < p.2 := by
      rw [← not_le, Measure.quantile_le_iff π.snd hp2.1 hp2.2,
        Measure.cdf_quantile_of_noAtoms π.snd ht.1 ht.2, not_le]
    simp only [f, S, mem_preimage, mem_prod, mem_Ioi, mem_Ioo, Prod.map_fst, Prod.map_snd,
      h1, h2]
    exact ⟨fun ⟨hsu, htu⟩ ↦ ⟨⟨hsu, hp1.2⟩, htu⟩, fun ⟨⟨hsu, _⟩, htu⟩ ↦ ⟨hsu, htu⟩⟩
  have hstep1 : (∫ p in S, p.1 ∂π) =
      ∫ q in Set.Ioo s 1 ×ˢ Set.Ioi t, π.fst.quantile q.1 ∂C.measure := by
    conv_lhs => rw [eq_map_quantile_copulaMeasure π]
    rw [setIntegral_map hS measurable_fst.aestronglyMeasurable hf.aemeasurable]
    exact setIntegral_congr_set hpre_ae
  let U : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, C.condQuantile p.1 p.2)
  have hg : Measurable g := measurable_fst.prodMk C.measurable_condQuantile
  let T : Set (ℝ × ℝ) := Set.Ioo s 1 ×ˢ Set.Ioi t
  have hT : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioi
  have hint_U : Integrable (fun p : ℝ × ℝ ↦ π.fst.quantile p.1) U := by
    have hint_fst : Integrable id π.fst :=
      (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX₁
    have hint_q : Integrable π.fst.quantile unitUniformMeasure := by
      rw [unitUniformMeasure_eq_Ioo]
      exact (Measure.integrableOn_quantile_iff π.fst).mpr hint_fst
    have hU_fst : U.map Prod.fst = unitUniformMeasure := Measure.fst_prod
    exact (hU_fst.symm ▸ hint_q).comp_measurable measurable_fst
  let k : ℝ × ℝ → ℝ := (g ⁻¹' T).indicator fun p ↦ π.fst.quantile p.1
  have hk_int : Integrable k U := hint_U.indicator (hg hT)
  have hstep2 : (∫ q in T, π.fst.quantile q.1 ∂C.measure) = ∫ p, k p ∂U := by
    rw [C.measure_def]
    change (∫ q in T, (π.fst.quantile ∘ Prod.fst) q ∂U.map g) = _
    rw [setIntegral_map hT
      ((Measure.measurable_quantile π.fst).comp measurable_fst).aestronglyMeasurable
      hg.aemeasurable]
    exact (integral_indicator (hg hT)).symm
  have hstep3 : ∫ p, k p ∂U =
      ∫ u, (∫ w, k (u, w) ∂unitUniformMeasure) ∂unitUniformMeasure :=
    integral_prod k hk_int
  have hslice : (fun u : ℝ ↦ ∫ w, k (u, w) ∂unitUniformMeasure) =
      (Set.Ioo s 1).indicator fun u ↦ π.fst.quantile u * (1 - C.condCdf u t) := by
    ext u
    by_cases hu : u ∈ Set.Ioo s 1
    · rw [indicator_of_mem hu]
      have hae_k : (fun w ↦ k (u, w)) =ᵐ[unitUniformMeasure]
          (Set.Ioi (C.condCdf u t)).indicator (fun _ ↦ π.fst.quantile u) := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure] with w hw
        have hlt : t < C.condQuantile u w ↔ C.condCdf u t < w := by
          rw [← not_le, ← not_le, C.condQuantile_def,
            unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) hw.1 hw.2.le t]
        by_cases hgt : t < C.condQuantile u w
        · have hgt' : C.condCdf u t < w := hlt.mp hgt
          simp [k, g, T, hu, hgt, hgt']
        · have hgt' : ¬ C.condCdf u t < w := by rwa [← hlt]
          simp [k, g, T, hu, hgt, hgt']
      rw [integral_congr_ae hae_k, integral_indicator measurableSet_Ioi,
        setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
        cdf_unitUniformMeasure]
      have hcd := (C.isUnitCdf_condCdf u).mem_Icc t
      rw [min_eq_left hcd.2, max_eq_right hcd.1, mul_comm]
    · have hk0 : (fun w ↦ k (u, w)) = 0 := by
        ext w; simp [k, g, T, hu]
      rw [indicator_of_notMem hu, hk0]
      simp
  have hstep4 : (∫ u, (Set.Ioo s 1).indicator
      (fun u ↦ π.fst.quantile u * (1 - C.condCdf u t)) u ∂unitUniformMeasure) =
      ∫ u in Set.Ioo s 1, π.fst.quantile u * (1 - C.condCdf u t) := by
    rw [integral_indicator measurableSet_Ioo, unitUniformMeasure_eq_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Set.Ioo_subset_Ioo_left hs.1.le)]
  rw [hstep1, hstep2, hstep3, hslice, hstep4]

/-- **Kernel formula for CCTE at the bivariate-law level** (Proposition 2.1 without smoothness):
for a bivariate probability measure `π` with atom-free marginals, `Prod.fst` integrable under `π`,
`s, t ∈ (0, 1)`, and `0 < (sklarCopula π).survival.cdf (1 - s) (1 - t)`,
`copulaCondTailExp π s t = (∫ u in (s, 1), π.fst.quantile u * (1 - (sklarCopula π).condCdf u t)) /
  (sklarCopula π).survival.cdf (1 - s) (1 - t)`. -/
theorem copulaCondTailExp_eq_integral_condCdf {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (hX₁ : Integrable Prod.fst π)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hsurv : 0 < (sklarCopula π).survival.cdf (1 - s) (1 - t)) :
    copulaCondTailExp π s t =
      (∫ u in Set.Ioo s 1, π.fst.quantile u * (1 - (sklarCopula π).condCdf u t)) /
        (sklarCopula π).survival.cdf (1 - s) (1 - t) := by
  let S : Set (ℝ × ℝ) := Set.Ioi (valueAtRisk π.fst s) ×ˢ Set.Ioi (valueAtRisk π.snd t)
  have hS_set : {p : ℝ × ℝ | valueAtRisk π.fst s < p.1 ∧ valueAtRisk π.snd t < p.2} = S := by
    ext p; rfl
  have hmass : π.real S = (sklarCopula π).survival.cdf (1 - s) (1 - t) := by
    simp only [S, valueAtRisk_apply]
    rw [← jointSurvival_def, jointSurvival_eq, Measure.cdf_quantile_of_noAtoms π.fst hs.1 hs.2,
      Measure.cdf_quantile_of_noAtoms π.snd ht.1 ht.2, jointCdf_eq_sklarCopula_cdf,
      Measure.cdf_quantile_of_noAtoms π.fst hs.1 hs.2,
      Measure.cdf_quantile_of_noAtoms π.snd ht.1 ht.2,
      copula_survival_cdf_one_sub (sklarCopula π) ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩]
  have hsmul := Measure.toNNReal_smul_integral_cond_eq_setIntegral π S Prod.fst (measure_ne_top π S)
  have hcoeff : ((π S).toNNReal : ℝ) = (sklarCopula π).survival.cdf (1 - s) (1 - t) := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, hmass]
  rw [copulaCondTailExp_apply, hS_set]
  change (∫ p : ℝ × ℝ, p.1 ∂(π[|S])) = _
  rw [eq_div_iff hsurv.ne', mul_comm, ← hcoeff, ← smul_eq_mul, ← NNReal.smul_def, hsmul]
  simpa only [S, valueAtRisk_apply] using setIntegral_quantile_prod_eq π hX₁ hs ht

/-- **Kernel formula for CCTE** (Proposition 2.1 without differentiability assumptions):
`copulaCondTailExpFun P s t X₁ X₂ = (∫ u in (s, 1), F_{X₁}⁻¹(u) * (1 - C.condCdf u t)) /
  C.survival.cdf (1 - s) (1 - t)`. -/
theorem copulaCondTailExpFun_eq_integral_condCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t)) :
    copulaCondTailExpFun P s t X₁ X₂ =
      (∫ u in Set.Ioo s 1, (P.map X₁).quantile u * (1 - C.condCdf u t)) /
        C.survival.cdf (1 - s) (1 - t) := by
  let π := P.map fun ω ↦ (X₁ ω, X₂ ω)
  have hpair : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := hX₁.aemeasurable.prodMk hX₂
  have _ : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hpair).mpr inferInstance
  have hfst : π.fst = P.map X₁ := fst_map_pair hX₁.aemeasurable hX₂
  have hsnd : π.snd = P.map X₂ := snd_map_pair hX₁.aemeasurable hX₂
  have _ : NullSingletonClass π.fst := hfst ▸ hno₁
  have _ : NullSingletonClass π.snd := hsnd ▸ hno₂
  have hC_eq : C = sklarCopula π := eq_sklarCopula_of_jointCdf_eq π fun x y ↦ by
    rw [hC x y, hfst, hsnd, Copula.cdf_def, projIcc_cdf, projIcc_cdf]
  have hint_π : Integrable Prod.fst π :=
    (integrable_map_measure measurable_fst.aestronglyMeasurable hpair).mpr hX₁
  subst hC_eq
  rw [copulaCondTailExpFun_eq_copulaCondTailExp hX₁.aemeasurable hX₂ s t,
    copulaCondTailExp_eq_integral_condCdf hint_π hs ht hsurv, hfst]

/-- Any function `Cu` satisfying `HasDerivAt (fun x ↦ C.cdf x t) (Cu u) u` for Lebesgue-a.e.
`u ∈ (0, 1)` agrees Lebesgue-a.e. on `(0, 1)` with `u ↦ C.condCdf u t`. -/
theorem ae_eq_condCdf_of_ae_hasDerivAt (C : Copula) (t : ℝ) {Cu : ℝ → ℝ}
    (hderiv : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (fun x ↦ C.cdf x t) (Cu u) u) :
    Cu =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u ↦ C.condCdf u t := by
  have hlebesgue := (intervalIntegrable_condCdf C t).ae_hasDerivAt_integral
  have hae_int_deriv : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, C.condCdf r t) (C.condCdf u t) u := by
    filter_upwards [ae_restrict_of_ae hlebesgue, ae_restrict_mem measurableSet_Ioo] with
        u hu hu_mem
    exact hu (mem_uIcc_of_le hu_mem.1.le hu_mem.2.le) 0 Set.left_mem_uIcc
  filter_upwards [hderiv, hae_int_deriv, ae_restrict_mem measurableSet_Ioo] with u hdu hdi hu_mem
  have heq : (fun x ↦ ∫ r in (0 : ℝ)..x, C.condCdf r t) =ᶠ[𝓝 u] fun x ↦ C.cdf x t := by
    filter_upwards [isOpen_Ioo.mem_nhds hu_mem] with x hx
    exact (C.isCopulaKernel_condCdf).integral_eq_of_real ⟨hx.1.le, hx.2.le⟩ t
  exact hdu.unique (hdi.congr_of_eventuallyEq heq.symm)

/-- **Proposition 2.1 (Eq. (2.4))** under a.e. partial differentiability:
if `u ↦ C.cdf u t` has derivative `Cu u` for a.e. `u ∈ (0, 1)`, then
`copulaCondTailExpFun P s t X₁ X₂ = (∫ u in (s, 1), F_{X₁}⁻¹(u) * (1 - Cu u)) /
  C.survival.cdf (1 - s) (1 - t)`. -/
theorem copulaCondTailExpFun_eq_integral_deriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t)) {Cu : ℝ → ℝ}
    (hderiv : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (fun x ↦ C.cdf x t) (Cu u) u) :
    copulaCondTailExpFun P s t X₁ X₂ =
      (∫ u in Set.Ioo s 1, (P.map X₁).quantile u * (1 - Cu u)) /
        C.survival.cdf (1 - s) (1 - t) := by
  rw [copulaCondTailExpFun_eq_integral_condCdf hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv]
  congr 1
  have hae_s : Cu =ᵐ[volume.restrict (Set.Ioo s 1)] fun u ↦ C.condCdf u t :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hs.1.le)
      (ae_eq_condCdf_of_ae_hasDerivAt C t hderiv)
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_s] with u hu hu_mem
  rw [hu hu_mem]

/-- **Proposition 2.1 (Eq. (2.4))** under pointwise partial differentiability on `(0, 1)`. -/
theorem copulaCondTailExpFun_eq_integral_deriv_of_forall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₁ : NullSingletonClass (P.map X₁))
    (hno₂ : NullSingletonClass (P.map X₂)) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t)) {Cu : ℝ → ℝ}
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ C.cdf x t) (Cu u) u) :
    copulaCondTailExpFun P s t X₁ X₂ =
      (∫ u in Set.Ioo s 1, (P.map X₁).quantile u * (1 - Cu u)) /
        C.survival.cdf (1 - s) (1 - t) :=
  copulaCondTailExpFun_eq_integral_deriv hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv
    (ae_restrict_of_forall_mem measurableSet_Ioo hderiv)

/-- **Exact conditional tail CDF** (correcting Appendix lines `1191–1195` of `CCTE-rev2014.tex`):
for `x > VaR_{X₁}(s)`,
`P(X₁ ≤ x ∣ X₁ > VaR_{X₁}(s), X₂ > VaR_{X₂}(t)) =
  ((F₁(x) - C(F₁(x), t)) - (s - C(s, t))) / C̄(1 - s, 1 - t)`. -/
theorem condTailCdf_eq_sub_div_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₁ : NullSingletonClass (P.map X₁))
    (hno₂ : NullSingletonClass (P.map X₂)) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t)) {x : ℝ} (hx : rvValueAtRisk P s X₁ < x) :
    (P[|{ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω}]).real
        {ω | X₁ ω ≤ x} =
      ((cdf (P.map X₁) x - C.cdf (cdf (P.map X₁) x) t) - (s - C.cdf s t)) /
        C.survival.cdf (1 - s) (1 - t) := by
  let v₁ := rvValueAtRisk P s X₁
  let v₂ := rvValueAtRisk P t X₂
  let Y₁ := hX₁.mk X₁
  let Y₂ := hX₂.mk X₂
  have hY₁m : Measurable Y₁ := hX₁.measurable_mk
  have hY₂m : Measurable Y₂ := hX₂.measurable_mk
  have hae₁ : X₁ =ᵐ[P] Y₁ := hX₁.ae_eq_mk
  have hae₂ : X₂ =ᵐ[P] Y₂ := hX₂.ae_eq_mk
  let π := P.map fun ω ↦ (X₁ ω, X₂ ω)
  have _ : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (hX₁.prodMk hX₂)).mpr inferInstance
  have hfst : π.fst = P.map X₁ := fst_map_pair hX₁ hX₂
  have hsnd : π.snd = P.map X₂ := snd_map_pair hX₁ hX₂
  have _ : NullSingletonClass π.fst := hfst ▸ hno₁
  have _ : NullSingletonClass π.snd := hsnd ▸ hno₂
  have hcdf_v₁ : cdf (P.map X₁) v₁ = s := by
    simp only [v₁, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.cdf_quantile_of_noAtoms (P.map X₁) hs.1 hs.2]
  have hcdf_v₂ : cdf (P.map X₂) v₂ = t := by
    simp only [v₂, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.cdf_quantile_of_noAtoms (P.map X₂) ht.1 ht.2]
  let A : Set Ω := {ω | v₁ < X₁ ω ∧ v₂ < X₂ ω}
  let A' : Set Ω := {ω | v₁ < Y₁ ω ∧ v₂ < Y₂ ω}
  let B : Set Ω := {ω | X₁ ω ≤ x}
  let B' : Set Ω := {ω | Y₁ ω ≤ x}
  have hA' : MeasurableSet A' :=
    (measurableSet_lt measurable_const hY₁m).inter (measurableSet_lt measurable_const hY₂m)
  have hAA' : A =ᵐ[P] A' :=
    (hae₁.and hae₂).mono fun ω hω ↦ by simp [A, A', hω.1, hω.2]
  have hBB' : B =ᵐ[P] B' := hae₁.mono fun ω hω ↦ by simp [B, B', hω]
  have hπ_eq : π = P.map fun ω ↦ (Y₁ ω, Y₂ ω) := Measure.map_congr (hae₁.prodMk hae₂)
  have hPA'_real : P.real A' = C.survival.cdf (1 - s) (1 - t) := by
    have hpre : A' = (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' (Set.Ioi v₁ ×ˢ Set.Ioi v₂) := rfl
    rw [hpre, ← map_measureReal_apply (hY₁m.prodMk hY₂m) (measurableSet_Ioi.prod measurableSet_Ioi),
      ← hπ_eq, ← jointSurvival_def, jointSurvival_eq, hfst, hsnd, hcdf_v₁, hcdf_v₂,
      jointCdf_eq_sklarCopula_cdf, hfst, hsnd, hcdf_v₁, hcdf_v₂]
    have hC_eq : C = sklarCopula π := eq_sklarCopula_of_jointCdf_eq π fun a b ↦ by
      rw [hC a b, hfst, hsnd, Copula.cdf_def, projIcc_cdf, projIcc_cdf]
    rw [← hC_eq, copula_survival_cdf_one_sub C ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩]
  have hstrip (u : ℝ) :
      P.real {ω | Y₁ ω ≤ u ∧ v₂ < Y₂ ω} =
        cdf (P.map X₁) u - C.cdf (cdf (P.map X₁) u) t := by
    let E₁ := {ω | Y₁ ω ≤ u ∧ Y₂ ω ≤ v₂}
    let E₂ := {ω | Y₁ ω ≤ u ∧ v₂ < Y₂ ω}
    have hE₂ : MeasurableSet E₂ :=
      (measurableSet_le hY₁m measurable_const).inter (measurableSet_lt measurable_const hY₂m)
    have hunion : {ω | Y₁ ω ≤ u} = E₁ ∪ E₂ := by
      ext ω; simp only [E₁, E₂, mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (le_or_gt (Y₂ ω) v₂).imp (fun h2 ↦ ⟨h, h2⟩) (fun h2 ↦ ⟨h, h2⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint E₁ E₂ := disjoint_left.mpr fun ω h1 h2 ↦ h2.2.not_ge h1.2
    have hsum := measureReal_union (μ := P) hdisj hE₂
    rw [← hunion] at hsum
    have hP_le : P.real {ω | Y₁ ω ≤ u} = cdf (P.map X₁) u := by
      rw [cdf_eq_real, Measure.map_congr hae₁, map_measureReal_apply hY₁m measurableSet_Iic]; rfl
    have hP_E₁ : P.real E₁ = C.cdf (cdf (P.map X₁) u) t := by
      have hpre : E₁ = (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' (Set.Iic u ×ˢ Set.Iic v₂) := rfl
      rw [hpre, ← map_measureReal_apply (hY₁m.prodMk hY₂m)
        (measurableSet_Iic.prod measurableSet_Iic), ← hπ_eq, ← jointCdf_def, hC u v₂, hcdf_v₂]
    linarith
  have hAB' : P.real (A' ∩ B') =
      (cdf (P.map X₁) x - C.cdf (cdf (P.map X₁) x) t) - (s - C.cdf s t) := by
    let S₁ := {ω | Y₁ ω ≤ v₁ ∧ v₂ < Y₂ ω}
    let S₂ := {ω | Y₁ ω ≤ x ∧ v₂ < Y₂ ω}
    have hS₁ : MeasurableSet S₁ :=
      (measurableSet_le hY₁m measurable_const).inter (measurableSet_lt measurable_const hY₂m)
    have hsub : S₁ ⊆ S₂ := fun _ hω ↦ ⟨hω.1.trans hx.le, hω.2⟩
    have hsdiff : S₂ \ S₁ = A' ∩ B' := by
      ext ω
      simp only [S₁, S₂, A', B', Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hYx, hYv⟩, hnot⟩ ↦ ⟨⟨lt_of_not_ge fun h ↦ hnot ⟨h, hYv⟩, hYv⟩, hYx⟩,
        fun ⟨⟨hYv₁, hYv₂⟩, hYx⟩ ↦ ⟨⟨hYx, hYv₂⟩, fun h ↦ hYv₁.not_ge h.1⟩⟩
    rw [← hsdiff, measureReal_sdiff hsub hS₁, hstrip x, hstrip v₁, hcdf_v₁]
  have hB_ae : (B : Set Ω) =ᵐ[P[|A']] B' := by
    change ∀ᵐ ω ∂P[|A'], (ω ∈ B) ↔ (ω ∈ B')
    rw [ae_iff, ProbabilityTheory.cond_apply hA']
    rw [measure_mono_null Set.inter_subset_right (ae_iff.mp hBB'), mul_zero]
  rw [cond_congr_ae hAA', measureReal_congr hB_ae, measureReal_def,
    ProbabilityTheory.cond_apply hA', ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hPA'_real, eq_div_iff hsurv.ne', mul_comm,
    ← mul_assoc, mul_inv_cancel₀ hsurv.ne', one_mul, hAB']

/-! ### 4. PQD Bound, RTI / Concavity Comparison, Negation, and Tail-Quotient Bounds -/

/-- **PQD upper bound** (Section 2): for positively quadrant dependent risks `(X₁, X₂)` with
`0 ≤ᵐ[P] X₁`, integrable `X₁`, atom-free marginals, and `s, t ∈ (0, 1)`,
`copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁ / (1 - t)`. -/
theorem copulaCondTailExpFun_le_cte_div_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hPQD : IsPosQuadrantDepFun X₁ X₂ P)
    (hnn : 0 ≤ᵐ[P] X₁) (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁ / (1 - t) := by
  let v₁ := rvValueAtRisk P s X₁
  let v₂ := rvValueAtRisk P t X₂
  let Y₁ := hX₁.aemeasurable.mk X₁
  let Y₂ := hX₂.mk X₂
  have hY₁m : Measurable Y₁ := hX₁.aemeasurable.measurable_mk
  have hY₂m : Measurable Y₂ := hX₂.measurable_mk
  have hae₁ : X₁ =ᵐ[P] Y₁ := hX₁.aemeasurable.ae_eq_mk
  have hae₂ : X₂ =ᵐ[P] Y₂ := hX₂.ae_eq_mk
  let π := P.map fun ω ↦ (X₁ ω, X₂ ω)
  have _ : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (hX₁.aemeasurable.prodMk hX₂)).mpr inferInstance
  have hfst : π.fst = P.map X₁ := fst_map_pair hX₁.aemeasurable hX₂
  have hsnd : π.snd = P.map X₂ := snd_map_pair hX₁.aemeasurable hX₂
  have _ : NullSingletonClass π.fst := hfst ▸ hno₁
  have _ : NullSingletonClass π.snd := hsnd ▸ hno₂
  have hPQD_π : IsPosQuadrantDep π := (isPosQuadrantDepFun_iff_map hX₁.aemeasurable hX₂).mp hPQD
  have hsurv_ineq := isPosQuadrantDep_iff_jointSurvival.mp hPQD_π v₁ v₂
  have hcdf_v₁ : cdf (P.map X₁) v₁ = s := by
    simp only [v₁, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.cdf_quantile_of_noAtoms (P.map X₁) hs.1 hs.2]
  have hcdf_v₂ : cdf (P.map X₂) v₂ = t := by
    simp only [v₂, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.cdf_quantile_of_noAtoms (P.map X₂) ht.1 ht.2]
  rw [hfst, hsnd, hcdf_v₁, hcdf_v₂] at hsurv_ineq
  let S₁' : Set Ω := {ω | v₁ < Y₁ ω}
  let S₁₂' : Set Ω := {ω | v₁ < Y₁ ω ∧ v₂ < Y₂ ω}
  have hae_S₁ : ({ω | v₁ < X₁ ω} : Set Ω) =ᵐ[P] S₁' :=
    hae₁.mono fun ω hω ↦ by simp [S₁', hω]
  have hae_S₁₂ : ({ω | v₁ < X₁ ω ∧ v₂ < X₂ ω} : Set Ω) =ᵐ[P] S₁₂' :=
    (hae₁.and hae₂).mono fun ω hω ↦ by simp [S₁₂', hω.1, hω.2]
  have hP_S₁₂ : P.real S₁₂' = jointSurvival π v₁ v₂ := by
    have hpre : S₁₂' = (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' (Set.Ioi v₁ ×ˢ Set.Ioi v₂) := rfl
    have hπ_eq : π = P.map fun ω ↦ (Y₁ ω, Y₂ ω) := Measure.map_congr (hae₁.prodMk hae₂)
    rw [hpre, ← map_measureReal_apply (hY₁m.prodMk hY₂m) (measurableSet_Ioi.prod measurableSet_Ioi),
      ← hπ_eq, ← jointSurvival_def]
  have hprod_pos : 0 < (1 - s) * (1 - t) := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)
  have hmass_ge : (1 - s) * (1 - t) ≤ P.real S₁₂' := hP_S₁₂ ▸ hsurv_ineq
  have hmass_pos : 0 < P.real S₁₂' := hprod_pos.trans_le hmass_ge
  have hCCTE_eq : copulaCondTailExpFun P s t X₁ X₂ = (P.real S₁₂')⁻¹ * ∫ ω in S₁₂', X₁ ω ∂P := by
    have hsmul := Measure.toNNReal_smul_integral_cond_eq_setIntegral P S₁₂' X₁
      (measure_ne_top P S₁₂')
    have hcoeff : ((P S₁₂').toNNReal : ℝ) = P.real S₁₂' := by
      rw [ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def]
    rw [copulaCondTailExpFun_apply, cond_congr_ae hae_S₁₂]
    change (∫ ω, X₁ ω ∂(P[|S₁₂'])) = (P.real S₁₂')⁻¹ * ∫ ω in S₁₂', X₁ ω ∂P
    rw [← hsmul, NNReal.smul_def, smul_eq_mul, hcoeff, inv_mul_cancel_left₀ hmass_pos.ne']
  have hCTE_eq : rvCte P s X₁ = (1 - s)⁻¹ * ∫ ω in S₁', X₁ ω ∂P := by
    rw [rvCte_eq_setIntegral hX₁.aemeasurable s, hcdf_v₁]
    congr 1; exact setIntegral_congr_set hae_S₁
  have hint_mono : ∫ ω in S₁₂', X₁ ω ∂P ≤ ∫ ω in S₁', X₁ ω ∂P :=
    setIntegral_mono_set hX₁.integrableOn (ae_restrict_of_ae hnn)
      (Eventually.of_forall fun _ h ↦ h.1)
  have hint_nn : 0 ≤ ∫ ω in S₁₂', X₁ ω ∂P := setIntegral_nonneg_of_ae hnn
  rw [hCCTE_eq, hCTE_eq, div_eq_mul_inv, mul_assoc, mul_comm (∫ ω in S₁', X₁ ω ∂P) (1 - t)⁻¹,
    ← mul_assoc]
  calc (P.real S₁₂')⁻¹ * ∫ ω in S₁₂', X₁ ω ∂P
      ≤ ((1 - s) * (1 - t))⁻¹ * ∫ ω in S₁₂', X₁ ω ∂P :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hprod_pos hmass_ge) hint_nn
    _ ≤ ((1 - s) * (1 - t))⁻¹ * ∫ ω in S₁', X₁ ω ∂P :=
        mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hprod_pos.le)
    _ = ((1 - s)⁻¹ * (1 - t)⁻¹) * ∫ ω in S₁', X₁ ω ∂P := by rw [mul_inv]

private lemma integrableOn_mul_condCdf (C : Copula) {f : ℝ → ℝ} {s : ℝ} (t : ℝ)
    (hf : IntegrableOn f (Set.Ioo s 1)) (hfm : Measurable f) :
    IntegrableOn (fun u ↦ f u * C.condCdf u t) (Set.Ioo s 1) := by
  refine MeasureTheory.Integrable.mono hf
    (hfm.mul (C.measurable_condCdf_left t)).aestronglyMeasurable ?_
  filter_upwards with u
  have hm := (C.isUnitCdf_condCdf u).mem_Icc t
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hm.2

private lemma integrableOn_mul_one_sub_condCdf (C : Copula) {f : ℝ → ℝ} {s : ℝ} (t : ℝ)
    (hf : IntegrableOn f (Set.Ioo s 1)) (hfm : Measurable f) :
    IntegrableOn (fun u ↦ f u * (1 - C.condCdf u t)) (Set.Ioo s 1) := by
  rw [show (fun u ↦ f u * (1 - C.condCdf u t)) = fun u ↦ f u - f u * C.condCdf u t from
    funext fun _ ↦ by ring]
  exact hf.sub (integrableOn_mul_condCdf C t hf hfm)

private lemma integrableOn_quantile_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    IntegrableOn (P.map X).quantile (Set.Ioo 0 1) :=
  (Measure.integrableOn_quantile_iff (P.map X)).mpr
    ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX)

private lemma condCdf_withDensity_Ioo (C : Copula) {s t a : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Icc s 1) (hHs : 0 < C.survival.cdf (1 - s) (1 - t)) :
    let V := volume.restrict (Set.Ioo s 1)
    let μ₁ := V.withDensity fun u ↦
      ENNReal.ofReal ((1 - C.condCdf u t) / C.survival.cdf (1 - s) (1 - t))
    μ₁ (Set.Ioo a 1) =
      ENNReal.ofReal (C.survival.cdf (1 - a) (1 - t) / C.survival.cdf (1 - s) (1 - t)) := by
  intro V μ₁
  have hdens_nn : ∀ u, 0 ≤ (1 - C.condCdf u t) / C.survival.cdf (1 - s) (1 - t) := fun u ↦
    div_nonneg (sub_nonneg.mpr ((C.isUnitCdf_condCdf u).mem_Icc t).2) hHs.le
  have hint_sub : IntegrableOn (fun u ↦ (1 - C.condCdf u t) / C.survival.cdf (1 - s) (1 - t))
      (Set.Ioo a 1) :=
    Integrable.congr ((integrableOn_mul_one_sub_condCdf C t
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))
      measurable_const).div_const (C.survival.cdf (1 - s) (1 - t)))
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [one_mul])
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Set.Ioo_subset_Ioo_left ha.1),
    ← ofReal_integral_eq_lintegral_ofReal hint_sub (Eventually.of_forall hdens_nn),
    integral_div,
    intervalIntegral_one_sub_condCdf C ⟨hs.1.le.trans ha.1, ha.2⟩ ⟨ht.1.le, ht.2.le⟩]

private lemma unif_withDensity_Ioo {s a : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Icc s 1) :
    let V := volume.restrict (Set.Ioo s 1)
    let μ₂ := V.withDensity fun _ ↦ ENNReal.ofReal (1 - s)⁻¹
    μ₂ (Set.Ioo a 1) = ENNReal.ofReal ((1 - a) / (1 - s)) := by
  intro V μ₂
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Set.Ioo_subset_Ioo_left ha.1), setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h1s_pos.le), mul_comm, ← div_eq_mul_inv]

private lemma layercake_quantile_comparison_aux (C : Copula) {Q : ℝ → ℝ}
    (hQ_mono : MonotoneOn Q (Set.Ioo 0 1)) (hQ_meas : Measurable Q)
    (hQ_int : IntegrableOn Q (Set.Ioo 0 1)) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hHs : 0 < C.survival.cdf (1 - s) (1 - t)) :
    let Hs := C.survival.cdf (1 - s) (1 - t)
    ((∀ u ∈ Set.Ico s 1, Hs / (1 - s) ≤ C.survival.cdf (1 - u) (1 - t) / (1 - u)) →
      (1 - s)⁻¹ * ∫ u in Set.Ioo s 1, Q u ≤
        (∫ u in Set.Ioo s 1, Q u * (1 - C.condCdf u t)) / Hs) ∧
    ((∀ u ∈ Set.Ico s 1, C.survival.cdf (1 - u) (1 - t) / (1 - u) ≤ Hs / (1 - s)) →
      (∫ u in Set.Ioo s 1, Q u * (1 - C.condCdf u t)) / Hs ≤
        (1 - s)⁻¹ * ∫ u in Set.Ioo s 1, Q u) := by
  intro Hs
  let V : Measure ℝ := volume.restrict (Set.Ioo s 1)
  let d₁ : ℝ → ℝ := fun u ↦ (1 - C.condCdf u t) / Hs
  let d₂ : ℝ → ℝ := fun _ ↦ (1 - s)⁻¹
  let μ₁ : Measure ℝ := V.withDensity fun u ↦ ENNReal.ofReal (d₁ u)
  let μ₂ : Measure ℝ := V.withDensity fun u ↦ ENNReal.ofReal (d₂ u)
  have hd₁_meas : Measurable d₁ :=
    (measurable_const.sub (C.measurable_condCdf_left t)).div_const Hs
  have hd₁_nn : ∀ u, 0 ≤ d₁ u := fun u ↦
    div_nonneg (sub_nonneg.mpr ((C.isUnitCdf_condCdf u).mem_Icc t).2) hHs.le
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hd₂_nn : 0 ≤ (1 - s)⁻¹ := inv_nonneg.mpr h1s_pos.le
  have hV_Ioo : V (Set.Ioo s 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  have hμ₁_compl : μ₁ (Set.Ioo s 1)ᶜ = 0 := withDensity_absolutelyContinuous V _ hV_Ioo
  have hμ₂_compl : μ₂ (Set.Ioo s 1)ᶜ = 0 := withDensity_absolutelyContinuous V _ hV_Ioo
  let f : ℝ → ℝ := fun u ↦ Q u - Q s
  have hf_meas : Measurable f := hQ_meas.sub_const (Q s)
  have hf_nn_V : 0 ≤ᵐ[V] f :=
    Eventually.mono (ae_restrict_mem measurableSet_Ioo) fun u hu ↦
      sub_nonneg.mpr (hQ_mono hs ⟨hs.1.trans hu.1, hu.2⟩ hu.1.le)
  have hf_nn₁ : 0 ≤ᵐ[μ₁] f := (withDensity_absolutelyContinuous V _).ae_le hf_nn_V
  have hf_nn₂ : 0 ≤ᵐ[μ₂] f := (withDensity_absolutelyContinuous V _).ae_le hf_nn_V
  have hQ_int_s : IntegrableOn Q (Set.Ioo s 1) :=
    hQ_int.mono_set (Set.Ioo_subset_Ioo_left hs.1.le)
  have hf_int_V : Integrable f V :=
    hQ_int_s.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hf_int_μ₁ : Integrable f μ₁ :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff hd₁_meas.aemeasurable
      (Eventually.of_forall hd₁_nn)).mpr
      (Integrable.congr ((integrableOn_mul_one_sub_condCdf C t hf_int_V hf_meas).div_const Hs)
        (Eventually.of_forall fun _ ↦ by dsimp [d₁]; ring))
  have hf_int_μ₂ : Integrable f μ₂ :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff measurable_const.aemeasurable
      (Eventually.of_forall fun _ ↦ hd₂_nn)).mpr
      (by simpa [d₂, smul_eq_mul] using hf_int_V.const_mul (1 - s)⁻¹)
  have hint_μ₁_eq : (∫ u, f u ∂μ₁) =
      (∫ u in Set.Ioo s 1, Q u * (1 - C.condCdf u t)) / Hs - Q s := by
    dsimp only [μ₁]
    rw [integral_withDensity_eq_integral_toReal_smul hd₁_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun u ↦ (ENNReal.ofReal (d₁ u)).toReal • f u) =
        fun u ↦ Q u * (1 - C.condCdf u t) / Hs - Q s * d₁ u := by
      ext u; rw [ENNReal.toReal_ofReal (hd₁_nn u), smul_eq_mul]; dsimp [d₁, f]; ring
    have hconst_d₁ : Integrable (fun u ↦ Q s * d₁ u) V :=
      Integrable.congr ((integrableOn_mul_one_sub_condCdf C t
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Q s))
        measurable_const).div_const Hs) (Eventually.of_forall fun _ ↦ by dsimp [d₁]; ring)
    have hd₁_mass : (∫ u in Set.Ioo s 1, d₁ u) = 1 := by
      change (∫ u in Set.Ioo s 1, (1 - C.condCdf u t) / Hs) = 1
      rw [integral_div, intervalIntegral_one_sub_condCdf C ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩,
        div_self hHs.ne']
    rw [hcongr, integral_sub ((integrableOn_mul_one_sub_condCdf C t hQ_int_s hQ_meas).div_const Hs)
      hconst_d₁]
    change (∫ u in Set.Ioo s 1, Q u * (1 - C.condCdf u t) / Hs) -
        (∫ u in Set.Ioo s 1, Q s * d₁ u) = _
    rw [integral_div, integral_const_mul, hd₁_mass, mul_one]
  have hint_μ₂_eq : (∫ u, f u ∂μ₂) = (1 - s)⁻¹ * (∫ u in Set.Ioo s 1, Q u) - Q s := by
    dsimp only [μ₂]
    rw [integral_withDensity_eq_integral_toReal_smul measurable_const
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun u ↦ (ENNReal.ofReal (d₂ u)).toReal • f u) =
        fun u ↦ (1 - s)⁻¹ * Q u - (1 - s)⁻¹ * Q s := by
      ext u; rw [ENNReal.toReal_ofReal hd₂_nn, smul_eq_mul]; dsimp [d₂, f]; ring
    rw [hcongr, integral_sub (hQ_int_s.const_mul _)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))]
    change (∫ u in Set.Ioo s 1, (1 - s)⁻¹ * Q u) - (∫ u in Set.Ioo s 1, (1 - s)⁻¹ * Q s) = _
    rw [integral_const_mul, integral_const, measureReal_restrict_apply_univ, measureReal_def,
      Real.volume_Ioo, smul_eq_mul, ENNReal.toReal_ofReal h1s_pos.le, ← mul_assoc,
      mul_inv_cancel₀ h1s_pos.ne', one_mul]
  have hsuper_decomp : ∀ y : ℝ,
      (μ₁ {u | y < f u} = 0 ∧ μ₂ {u | y < f u} = 0) ∨
      ∃ a ∈ Set.Ico s 1,
        μ₁ {u | y < f u} = ENNReal.ofReal (C.survival.cdf (1 - a) (1 - t) / Hs) ∧
        μ₂ {u | y < f u} = ENNReal.ofReal ((1 - a) / (1 - s)) := by
    intro y
    let E : Set ℝ := {u ∈ Set.Ioo s 1 | y < f u}
    have hE_eq : ∀ {μ : Measure ℝ}, μ (Set.Ioo s 1)ᶜ = 0 → μ {u | y < f u} = μ E := fun {μ} hμ ↦
      measure_congr (by
        change ∀ᵐ u ∂μ, (y < f u) ↔ (u ∈ E)
        rw [ae_iff]
        exact measure_mono_null (t := (Set.Ioo s 1)ᶜ)
          (fun u (hu : ¬ ((y < f u) ↔ (u ∈ E))) (huI : u ∈ Set.Ioo s 1) ↦
            hu ⟨fun h ↦ ⟨huI, h⟩, fun h ↦ h.2⟩) hμ)
    rw [hE_eq hμ₁_compl, hE_eq hμ₂_compl]
    rcases Set.eq_empty_or_nonempty E with hEmp | hNe
    · exact Or.inl ⟨by simp [hEmp], by simp [hEmp]⟩
    · refine Or.inr ?_
      let a : ℝ := sInf E
      have hbdd : BddBelow E := ⟨s, fun _ hu ↦ hu.1.1.le⟩
      have hsa : s ≤ a := le_csInf hNe fun _ hu ↦ hu.1.1.le
      have ha1 : a < 1 := by obtain ⟨u, hu⟩ := hNe; exact (csInf_le hbdd hu).trans_lt hu.1.2
      have ha_Icc : a ∈ Set.Icc s 1 := ⟨hsa, ha1.le⟩
      have hIoo_sub : Set.Ioo a 1 ⊆ E := fun u hu ↦ by
        obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hNe hu.1
        have hfv : f v ≤ f u := sub_le_sub_right
          (hQ_mono ⟨hs.1.trans hv.1.1, hv.1.2⟩ ⟨hs.1.trans (hsa.trans_lt hu.1), hu.2⟩ hvu.le) _
        exact ⟨⟨hsa.trans_lt hu.1, hu.2⟩, hv.2.trans_le hfv⟩
      have hE_sub : E ⊆ Set.Ioo a 1 ∪ {a} := fun u hu ↦
        (eq_or_lt_of_le (csInf_le hbdd hu)).elim (fun h ↦ Or.inr h.symm) fun h ↦ Or.inl ⟨h, hu.1.2⟩
      have hsingV : V {a} = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_singleton a).le)
      have hE_m : ∀ {μ : Measure ℝ}, μ {a} = 0 → μ E = μ (Set.Ioo a 1) := fun ha0 ↦
        le_antisymm ((measure_mono hE_sub).trans ((measure_union_le _ _).trans
          (by rw [ha0, add_zero]))) (measure_mono hIoo_sub)
      exact ⟨a, ⟨hsa, ha1⟩,
        (hE_m (withDensity_absolutelyContinuous V _ hsingV)).trans
          (condCdf_withDensity_Ioo C hs ht ha_Icc hHs),
        (hE_m (withDensity_absolutelyContinuous V _ hsingV)).trans (unif_withDensity_Ioo hs ha_Icc)⟩
  have hlint_mono : ∀ {ν₁ ν₂ : Measure ℝ}, (0 ≤ᵐ[ν₁] f) → (0 ≤ᵐ[ν₂] f) →
      (∀ y : ℝ, ν₁ {u | y < f u} ≤ ν₂ {u | y < f u}) →
      Integrable f ν₁ → Integrable f ν₂ → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂ := by
    intro ν₁ ν₂ hnn₁ hnn₂ hmeas hi₁ hi₂
    have h := setLIntegral_mono' (μ := volume) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      fun y _ ↦ hmeas y
    rw [← lintegral_eq_lintegral_meas_lt ν₁ hnn₁ hf_meas.aemeasurable,
      ← lintegral_eq_lintegral_meas_lt ν₂ hnn₂ hf_meas.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hi₁ hnn₁,
      ← ofReal_integral_eq_lintegral_ofReal hi₂ hnn₂,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn₂)] at h
    exact h
  constructor
  · intro hcmp
    have hle := hlint_mono hf_nn₂ hf_nn₁ (fun y ↦ by
      rcases hsuper_decomp y with ⟨h0₁, h0₂⟩ | ⟨a, ha, hm₁, hm₂⟩
      · rw [h0₁, h0₂]
      · rw [hm₁, hm₂, ENNReal.ofReal_le_ofReal_iff
          (div_nonneg (by rw [Copula.cdf_def]; exact Copula.nonneg _ _ _) hHs.le)]
        have h_ineq := hcmp a ha
        rw [div_le_div_iff₀ h1s_pos (sub_pos.mpr ha.2)] at h_ineq
        rw [div_le_div_iff₀ h1s_pos hHs]; linarith) hf_int_μ₂ hf_int_μ₁
    linarith [hint_μ₁_eq, hint_μ₂_eq]
  · intro hcmp
    have hle := hlint_mono hf_nn₁ hf_nn₂ (fun y ↦ by
      rcases hsuper_decomp y with ⟨h0₁, h0₂⟩ | ⟨a, ha, hm₁, hm₂⟩
      · rw [h0₁, h0₂]
      · rw [hm₁, hm₂, ENNReal.ofReal_le_ofReal_iff (div_nonneg (sub_nonneg.mpr ha.2.le) h1s_pos.le)]
        have h_ineq := hcmp a ha
        rw [div_le_div_iff₀ (sub_pos.mpr ha.2) h1s_pos] at h_ineq
        rw [div_le_div_iff₀ hHs h1s_pos]; linarith) hf_int_μ₁ hf_int_μ₂
    linarith [hint_μ₁_eq, hint_μ₂_eq]

/-- **Right-tail increasingness (RTI) implies `CTE ≤ CCTE`**: if the conditional survival ratio
`u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)` is monotone nondecreasing on `[s, 1)`, then
`rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂`. -/
theorem rvCte_le_copulaCondTailExpFun_of_rti {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t))
    (hrti : MonotoneOn (fun u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)) (Set.Ico s 1)) :
    rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂ := by
  have hcmp : ∀ u ∈ Set.Ico s 1,
      C.survival.cdf (1 - s) (1 - t) / (1 - s) ≤ C.survival.cdf (1 - u) (1 - t) / (1 - u) :=
    fun u hu ↦ hrti ⟨le_rfl, hs.2⟩ hu hu.1
  rw [rvCte_eq_inv_one_sub_mul_integral_quantile hX₁ hno₁ hs,
    copulaCondTailExpFun_eq_integral_condCdf hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv]
  exact (layercake_quantile_comparison_aux C (Measure.monotoneOn_quantile _)
    (Measure.measurable_quantile _) (integrableOn_quantile_Ioo hX₁) hs ht hsurv).1 hcmp

private lemma convexOn_linear_sub (s t : ℝ) :
    ConvexOn ℝ (Set.Icc s 1) (fun u : ℝ ↦ 1 - u - t) := by
  refine ⟨convex_Icc s 1, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [smul_eq_mul]
  calc 1 - (a * x + b * y) - t
      = (a + b) - (a * x + b * y) - (a + b) * t := by rw [hab, one_mul]
    _ = a * (1 - x - t) + b * (1 - y - t) := by ring

private lemma convexOn_neg_of_concaveOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) :
    ConvexOn ℝ s (fun x ↦ -f x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have h := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith⟩

/-- **Slice-concavity implies `CTE ≤ CCTE`**: if `u ↦ C.cdf u t` is concave on `[s, 1]`, then
`u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)` is monotone on `[s, 1)`, hence
`rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂`. -/
theorem rvCte_le_copulaCondTailExpFun_of_concaveOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t))
    (hconc : ConcaveOn ℝ (Set.Icc s 1) (fun u ↦ C.cdf u t)) :
    rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂ := by
  let H : ℝ → ℝ := fun u ↦ 1 - u - t + C.cdf u t
  have hnegH : ConvexOn ℝ (Set.Icc s 1) (fun u ↦ -H u) := by
    have heq : (fun u ↦ -H u) = (fun u ↦ -(1 - u - t)) + fun u ↦ -C.cdf u t := by
      ext u; dsimp [H]; ring
    have hlin : ConvexOn ℝ (Set.Icc s 1) (fun u : ℝ ↦ -(1 - u - t)) := by
      refine ⟨convex_Icc s 1, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [smul_eq_mul]
      calc -(1 - (a * x + b * y) - t)
          = -((a + b) - (a * x + b * y) - (a + b) * t) := by rw [hab, one_mul]
        _ = a * -(1 - x - t) + b * -(1 - y - t) := by ring
    rw [heq]
    exact hlin.add (convexOn_neg_of_concaveOn hconc)
  have hH1 : H 1 = 0 := by
    dsimp [H]
    rw [C.cdf_of_one_le_left le_rfl, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]
    ring
  have hrti : MonotoneOn (fun u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)) (Set.Ico s 1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hsec := hnegH.secant_mono_aux3 ⟨hu₁.1, hu₁.2.le⟩ ⟨hs.2.le, le_rfl⟩ hlt hu₂.2
      simp only [hH1, neg_zero, zero_sub, neg_neg] at hsec
      dsimp only
      rwa [copula_survival_cdf_one_sub C ⟨hs.1.le.trans hu₁.1, hu₁.2.le⟩ ⟨ht.1.le, ht.2.le⟩,
        copula_survival_cdf_one_sub C ⟨hs.1.le.trans hu₂.1, hu₂.2.le⟩ ⟨ht.1.le, ht.2.le⟩]
  exact rvCte_le_copulaCondTailExpFun_of_rti hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv hrti

/-- **Antitone survival ratio implies `CCTE ≤ CTE`**: if
`u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)` is antitone on `[s, 1)`, then
`copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁`. -/
theorem copulaCondTailExpFun_le_rvCte_of_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t))
    (hanti : AntitoneOn (fun u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)) (Set.Ico s 1)) :
    copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁ := by
  have hcmp : ∀ u ∈ Set.Ico s 1,
      C.survival.cdf (1 - u) (1 - t) / (1 - u) ≤ C.survival.cdf (1 - s) (1 - t) / (1 - s) :=
    fun u hu ↦ hanti ⟨le_rfl, hs.2⟩ hu hu.1
  rw [rvCte_eq_inv_one_sub_mul_integral_quantile hX₁ hno₁ hs,
    copulaCondTailExpFun_eq_integral_condCdf hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv]
  exact (layercake_quantile_comparison_aux C (Measure.monotoneOn_quantile _)
    (Measure.measurable_quantile _) (integrableOn_quantile_Ioo hX₁) hs ht hsurv).2 hcmp

/-- **Slice-convexity implies `CCTE ≤ CTE`**: if `u ↦ C.cdf u t` is convex on `[s, 1]`, then
`u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)` is antitone on `[s, 1)`, hence
`copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁`. -/
theorem copulaCondTailExpFun_le_rvCte_of_convexOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t))
    (hconv : ConvexOn ℝ (Set.Icc s 1) (fun u ↦ C.cdf u t)) :
    copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁ := by
  let H : ℝ → ℝ := fun u ↦ 1 - u - t + C.cdf u t
  have hH : ConvexOn ℝ (Set.Icc s 1) H := (convexOn_linear_sub s t).add hconv
  have hH1 : H 1 = 0 := by
    dsimp [H]
    rw [C.cdf_of_one_le_left le_rfl, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]
    ring
  have hanti : AntitoneOn (fun u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)) (Set.Ico s 1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hsec := hH.secant_mono_aux3 ⟨hu₁.1, hu₁.2.le⟩ ⟨hs.2.le, le_rfl⟩ hlt hu₂.2
      simp only [hH1, zero_sub, neg_div] at hsec
      have hsec' : H u₂ / (1 - u₂) ≤ H u₁ / (1 - u₁) := by linarith
      dsimp only
      rwa [copula_survival_cdf_one_sub C ⟨hs.1.le.trans hu₁.1, hu₁.2.le⟩ ⟨ht.1.le, ht.2.le⟩,
        copula_survival_cdf_one_sub C ⟨hs.1.le.trans hu₂.1, hu₂.2.le⟩ ⟨ht.1.le, ht.2.le⟩]
  exact copulaCondTailExpFun_le_rvCte_of_antitone hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv hanti

/-- **Negated-loss survival duality** (Section 3 Remark, lines `342–345`): the Sklar copula of
the negated pair `(-X₁, -X₂)` equals the survival copula of `(X₁, X₂)`. -/
theorem survivalCopula_neg_prod (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    @sklarCopula (π.map (Prod.map (-·) (-·))) inferInstance
      (nullSingletonClass_fst_map_prodMap π measurable_neg neg_injective measurable_neg)
      (nullSingletonClass_snd_map_prodMap π measurable_neg measurable_neg neg_injective) =
      survivalCopula π :=
  sklarCopula_map_prodMap_of_strictAnti π (fun _ _ h ↦ neg_lt_neg h) (fun _ _ h ↦ neg_lt_neg h)

/-- **Finite-horizon tail-quotient rewriting of CCTE** (Section 3, lines `364–366`):
`copulaCondTailExpFun P s t X₁ X₂ = (∫ u in (s, 1), F_{X₁}⁻¹(u) * (1 - C.condCdf u t)) /
  ((1 - t) * tildeLambdaU C s t)`. -/
theorem copulaCondTailExpFun_eq_div_tildeLambdaU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : unitInterval} (hs : (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hpos : 0 < (1 - (t : ℝ)) * tildeLambdaU C s t) :
    copulaCondTailExpFun P s t X₁ X₂ =
      (∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u * (1 - C.condCdf u t)) /
        ((1 - (t : ℝ)) * tildeLambdaU C s t) := by
  have heq : (1 - (t : ℝ)) * tildeLambdaU C s t = C.survival.cdf (1 - (s : ℝ)) (1 - (t : ℝ)) := by
    rw [one_sub_mul_tildeLambdaU_eq_survival C s t ht.2, copula_survival_cdf_one_sub_eq_coe]
  rw [heq] at hpos ⊢
  exact copulaCondTailExpFun_eq_integral_condCdf hX₁ hX₂ hno₁ hno₂ hs ht hC hpos

/-- **Upper-tail vanishing of the normalizing denominator** (Section 3, lines `370–371`):
`(1 - t) * tildeLambdaU C s t → 0` as `(s, t) → (1, 1)` within `(0, 1) × (0, 1)`. -/
theorem tendsto_one_sub_mul_tildeLambdaU (C : Copula) :
    Tendsto (fun p : ℝ × ℝ ↦ (1 - p.2) *
        tildeLambdaU C (Set.projIcc 0 1 zero_le_one p.1) (Set.projIcc 0 1 zero_le_one p.2))
      (𝓝[Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1] (1, 1)) (𝓝 0) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ 1 - p.1 - p.2 + C.cdf p.1 p.2
  have hg_cont : Continuous g :=
    ((continuous_const.sub continuous_fst).sub continuous_snd).add C.continuous_uncurry_cdf
  have hg11 : g (1, 1) = 0 := by
    simp only [g, C.cdf_of_one_le_left le_rfl, Set.projIcc_of_mem zero_le_one
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)]
    ring
  have hlim : Tendsto g (𝓝[Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1] (1, 1)) (𝓝 0) := by
    rw [← hg11]
    exact hg_cont.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have h1t_ne : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hp.2.2.ne'
  dsimp only [g]
  simp only [tildeLambdaU_apply,
    Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hp.1),
    Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hp.2), C.cdf_def]
  field_simp [h1t_ne]

/-- **Nelsen Theorem 2.2.7** (Section 3, line `373`): whenever `u ↦ C.cdf u t` is differentiable
at `u` with derivative `d`, we have `d ∈ [0, 1]`. -/
theorem hasDerivAt_copula_cdf_left_mem_Icc (C : Copula) {t u d : ℝ}
    (hd : HasDerivAt (fun x ↦ C.cdf x t) d u) : d ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono : Monotone (fun x ↦ C.cdf x t) := fun x₁ x₂ h12 ↦ by
    dsimp only
    rw [C.cdf_def, C.cdf_def]
    exact C.mono_left (Set.monotone_projIcc zero_le_one h12) _
  have hslope := hd.tendsto_slope_zero_right
  refine ⟨ge_of_tendsto hslope ?_, le_of_tendsto hslope ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hmono (by linarith)))
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [smul_eq_mul, inv_mul_le_one₀ hh]
    have habs := C.abs_sub_cdf_le u (u + h) t t
    simp only [sub_self, abs_zero, add_zero, add_sub_cancel_left] at habs
    exact (le_abs_self _).trans (habs.trans_eq (abs_of_pos hh))

/-- **Absolute CCTE tail-integral and mean bounds** (Section 3, lines `376–380`): for a nonnegative
integrable target risk `X₁ ≥ 0` a.e. and `0 < (1 - t) * tildeLambdaU C s t`,
`|CCTE_{X₁}(s; t)| ≤ |∫_s^1 F_{X₁}⁻¹(u) du / ((1 - t) * tildeLambdaU C s t)| ≤
  |E[X₁] / ((1 - t) * tildeLambdaU C s t)|`. -/
theorem abs_copulaCondTailExpFun_le_abs_integral_quantile_le_abs_mean {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hnn : 0 ≤ᵐ[P] X₁) (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : unitInterval} (hs : (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hpos : 0 < (1 - (t : ℝ)) * tildeLambdaU C s t) :
    |copulaCondTailExpFun P s t X₁ X₂| ≤
        |(∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u) /
          ((1 - (t : ℝ)) * tildeLambdaU C s t)| ∧
      |(∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u) /
          ((1 - (t : ℝ)) * tildeLambdaU C s t)| ≤
        |(∫ ω, X₁ ω ∂P) / ((1 - (t : ℝ)) * tildeLambdaU C s t)| := by
  have _ : IsProbabilityMeasure (P.map X₁) :=
    (Measure.isProbabilityMeasure_map_iff hX₁.aemeasurable).mpr inferInstance
  have hmap_nn : ∀ᵐ x : ℝ ∂(P.map X₁), x ∈ Set.Ici (0 : ℝ) :=
    (ae_map_iff hX₁.aemeasurable measurableSet_Ici).mpr hnn
  have hQ_nn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (P.map X₁).quantile u := fun u hu ↦
    ordConnected_Ici.quantile_mem hmap_nn hu.1 hu.2
  have hQ_int := integrableOn_quantile_Ioo hX₁
  have hQ_int_s : IntegrableOn (P.map X₁).quantile (Set.Ioo (s : ℝ) 1) :=
    hQ_int.mono_set (Set.Ioo_subset_Ioo_left hs.1.le)
  have hQC_int_s := integrableOn_mul_one_sub_condCdf C t hQ_int_s (Measure.measurable_quantile _)
  have hnum_nn : 0 ≤ ∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u * (1 - C.condCdf u t) :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg
      (hQ_nn u ⟨hs.1.trans hu.1, hu.2⟩) (sub_nonneg.mpr ((C.isUnitCdf_condCdf u).mem_Icc t).2)
  have hnum_le_q : (∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u * (1 - C.condCdf u t)) ≤
      ∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u :=
    setIntegral_mono_on hQC_int_s hQ_int_s measurableSet_Ioo fun u hu ↦
      mul_le_of_le_one_right (hQ_nn u ⟨hs.1.trans hu.1, hu.2⟩)
        (by linarith [((C.isUnitCdf_condCdf u).mem_Icc t).1])
  have hq_nn : 0 ≤ ∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦ hQ_nn u ⟨hs.1.trans hu.1, hu.2⟩
  have hq_le_mean : (∫ u in Set.Ioo (s : ℝ) 1, (P.map X₁).quantile u) ≤ ∫ ω, X₁ ω ∂P := by
    have hmean_eq : (∫ u in Set.Ioo (0 : ℝ) 1, (P.map X₁).quantile u) = ∫ ω, X₁ ω ∂P := by
      rw [Measure.setIntegral_quantile_eq_integral (P.map X₁)]
      exact integral_map hX₁.aemeasurable aestronglyMeasurable_id
    rw [← hmean_eq]
    refine setIntegral_mono_set hQ_int ?_ (Eventually.of_forall (Set.Ioo_subset_Ioo_left hs.1.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hQ_nn u hu
  have heq_ccte := copulaCondTailExpFun_eq_div_tildeLambdaU hX₁ hX₂ hno₁ hno₂ hs ht hC hpos
  rw [abs_of_nonneg (heq_ccte ▸ div_nonneg hnum_nn hpos.le),
    abs_of_nonneg (div_nonneg hq_nn hpos.le),
    abs_of_nonneg (div_nonneg (hq_nn.trans hq_le_mean) hpos.le)]
  exact ⟨heq_ccte ▸ div_le_div_of_nonneg_right hnum_le_q hpos.le,
    div_le_div_of_nonneg_right hq_le_mean hpos.le⟩

/-! ### 5. General Archimedean Identities, Kendall's Tau, and Tail Limits (Section 4.2) -/

/-- **Partial derivative of a strict Archimedean copula** (Appendix Eq. (7.1)): for
`C = Copula.ofStrictLaplace ψ hψ` with inverse `φ = strictLaplaceInv ψ`, at any `(u, t) ∈ (0, 1)²`
where `φ` is differentiable at `u` and at `C(u, t)` with `φ'(C(u, t)) ≠ 0`,
`HasDerivAt (fun x ↦ C.cdf x t) (φ' u / φ'(C.cdf u t)) u`. -/
theorem hasDerivAt_strictArchimedean_left {ψ φ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u t : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hφu : HasDerivAt (strictLaplaceInv ψ) (φ' u) u)
    (hφC : HasDerivAt (strictLaplaceInv ψ)
      (φ' ((Copula.ofStrictLaplace ψ hψ).cdf u t)) ((Copula.ofStrictLaplace ψ hψ).cdf u t))
    (hne : φ' ((Copula.ofStrictLaplace ψ hψ).cdf u t) ≠ 0) :
    HasDerivAt (fun x ↦ (Copula.ofStrictLaplace ψ hψ).cdf x t)
      (φ' u / φ' ((Copula.ofStrictLaplace ψ hψ).cdf u t)) u := by
  let C := Copula.ofStrictLaplace ψ hψ
  let φ := strictLaplaceInv ψ
  let s₀ : ℝ := φ u + φ t
  have hs₀ : 0 < s₀ := add_pos (strictLaplaceInv_pos hψ hu) (strictLaplaceInv_pos hψ ht)
  have hval : C.cdf u t = ψ s₀ := by
    rw [C.cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self ht),
      Copula.ofStrictLaplace_apply_of_pos hψ hu.1 ht.1]
  have hfg : ∀ᶠ s in 𝓝 s₀, φ (ψ s) = s := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs
    exact strictLaplaceInv_apply_self hψ hs.le
  have hψ_deriv : HasDerivAt ψ (φ' (C.cdf u t))⁻¹ s₀ :=
    HasDerivAt.of_local_left_inverse (hψ.continuousOn.continuousAt (Ici_mem_nhds hs₀))
      (hval ▸ hφC) hne hfg
  have hcomp : HasDerivAt (fun x ↦ ψ (φ x + φ t)) ((φ' (C.cdf u t))⁻¹ * φ' u) u :=
    hψ_deriv.comp u (hφu.add_const (φ t))
  have hev : (fun x ↦ ψ (φ x + φ t)) =ᶠ[𝓝 u] fun x ↦ C.cdf x t := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    rw [C.cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self ht),
      Copula.ofStrictLaplace_apply_of_pos hψ hx.1 ht.1]
  rw [div_eq_inv_mul]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- **General strict Archimedean CCTE formula** (Proposition 4.1, Eq. (4.8)):
for a strict Archimedean copula `C = Copula.ofStrictLaplace ψ hψ` with inverse
`φ = strictLaplaceInv ψ` differentiable a.e. on `(0, 1)`,
`CCTE_{X₁}(s; t) = C̄(1 - s, 1 - t)⁻¹ * ((1 - s) * CTE_{X₁}(s) - ∫_s^1 F_{X₁}⁻¹(u) φ'(u) /`
`φ'(C(u, t)) du)`. -/
theorem copulaCondTailExpFun_ofStrictLaplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {ψ φ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.ofStrictLaplace ψ hψ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < (Copula.ofStrictLaplace ψ hψ).survival.cdf (1 - s) (1 - t))
    (hφ' : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (strictLaplaceInv ψ) (φ' u) u)
    (hφ'_C : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (strictLaplaceInv ψ) (φ' ((Copula.ofStrictLaplace ψ hψ).cdf u t))
        ((Copula.ofStrictLaplace ψ hψ).cdf u t) ∧
        φ' ((Copula.ofStrictLaplace ψ hψ).cdf u t) ≠ 0) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ((Copula.ofStrictLaplace ψ hψ).survival.cdf (1 - s) (1 - t))⁻¹ *
        ((1 - s) * rvCte P s X₁ -
          ∫ u in Set.Ioo s 1, (P.map X₁).quantile u *
            (φ' u / φ' ((Copula.ofStrictLaplace ψ hψ).cdf u t))) := by
  let C := Copula.ofStrictLaplace ψ hψ
  let Cu : ℝ → ℝ := fun u ↦ φ' u / φ' (C.cdf u t)
  have hderiv : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (fun x ↦ C.cdf x t) (Cu u) u := by
    filter_upwards [hφ', hφ'_C, ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
    exact hasDerivAt_strictArchimedean_left hψ hu ht h1 h2.1 h2.2
  have hmain := copulaCondTailExpFun_eq_integral_deriv hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv hderiv
  have hQ_int : IntegrableOn (P.map X₁).quantile (Set.Ioo s 1) :=
    (integrableOn_quantile_Ioo hX₁).mono_set (Set.Ioo_subset_Ioo_left hs.1.le)
  have hae : Cu =ᵐ[volume.restrict (Set.Ioo s 1)] fun u ↦ C.condCdf u t :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hs.1.le)
      (ae_eq_condCdf_of_ae_hasDerivAt C t hderiv)
  have hQ_Cu_int : IntegrableOn (fun u ↦ (P.map X₁).quantile u * Cu u) (Set.Ioo s 1) :=
    (integrableOn_mul_condCdf C t hQ_int (Measure.measurable_quantile _)).congr_fun_ae
      (hae.mono fun u hu ↦ by dsimp only; rw [hu])
  have hsub_eq : (∫ u in Set.Ioo s 1, (P.map X₁).quantile u * (1 - Cu u)) =
      (∫ u in Set.Ioo s 1, (P.map X₁).quantile u) -
        ∫ u in Set.Ioo s 1, (P.map X₁).quantile u * Cu u := by
    rw [show (fun u ↦ (P.map X₁).quantile u * (1 - Cu u)) =
        fun u ↦ (P.map X₁).quantile u - (P.map X₁).quantile u * Cu u from by ext u; ring,
      integral_sub hQ_int hQ_Cu_int]
  have hcte_q : (1 - s) * rvCte P s X₁ = ∫ u in Set.Ioo s 1, (P.map X₁).quantile u := by
    rw [rvCte_eq_inv_one_sub_mul_integral_quantile hX₁ hno₁ hs, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hs.2.ne'), one_mul]
  rw [hmain, hsub_eq, ← hcte_q, div_eq_inv_mul, mul_comm]

/-- Pointwise-differentiable specialization of `copulaCondTailExpFun_ofStrictLaplace` on `(0, 1)`.
-/
theorem copulaCondTailExpFun_ofStrictLaplace_of_forall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₁ : NullSingletonClass (P.map X₁))
    (hno₂ : NullSingletonClass (P.map X₂)) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {ψ φ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.ofStrictLaplace ψ hψ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < (Copula.ofStrictLaplace ψ hψ).survival.cdf (1 - s) (1 - t))
    (hφ' : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (strictLaplaceInv ψ) (φ' u) u ∧ φ' u ≠ 0) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ((Copula.ofStrictLaplace ψ hψ).survival.cdf (1 - s) (1 - t))⁻¹ *
        ((1 - s) * rvCte P s X₁ -
          ∫ u in Set.Ioo s 1, (P.map X₁).quantile u *
            (φ' u / φ' ((Copula.ofStrictLaplace ψ hψ).cdf u t))) := by
  let C := Copula.ofStrictLaplace ψ hψ
  refine copulaCondTailExpFun_ofStrictLaplace hX₁ hX₂ hno₁ hno₂ hs ht hψ hC hsurv
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (hφ' u hu).1)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  have hC_Ioo : C.cdf u t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [C.cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self ht)]
    exact ⟨Copula.ofStrictLaplace_pos hψ hu.1 ht.1,
      (C.le_left ⟨u, Set.Ioo_subset_Icc_self hu⟩ ⟨t, Set.Ioo_subset_Icc_self ht⟩).trans_lt hu.2⟩
  exact hφ' (C.cdf u t) hC_Ioo

private lemma strictLaplaceGenerator_image_Ioi {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    ψ '' Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 := by
  ext u; constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hψ.apply_pos hs.le, hψ.map_zero ▸ hψ.strictAntiOn le_rfl hs.le hs⟩
  · intro hu
    have hu_Ioc : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    rw [← hψ.image_Ici] at hu_Ioc
    obtain ⟨s, hs, rfl⟩ := hu_Ioc
    refine ⟨s, lt_of_le_of_ne hs ?_, rfl⟩
    rintro rfl; rw [hψ.map_zero] at hu; exact lt_irrefl 1 hu.2

private lemma integral_strictLaplaceInv_div_deriv {ψ ψ' φ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hφ' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (strictLaplaceInv ψ) (φ' u) u) :
    (∫ u in Set.Ioo (0 : ℝ) 1, strictLaplaceInv ψ u / φ' u) =
      -∫ s in Set.Ioi (0 : ℝ), s * (ψ' s) ^ 2 := by
  have himg : ψ '' Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 := strictLaplaceGenerator_image_Ioi hψ
  have hjac := MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn
    measurableSet_Ioi (fun s hs ↦ (hψ' s hs).hasDerivWithinAt)
    (hψ.antitoneOn.mono Set.Ioi_subset_Ici_self) (fun u ↦ strictLaplaceInv ψ u / φ' u)
  rw [himg] at hjac
  have hcongr : (fun s : ℝ ↦ (-ψ' s) • (strictLaplaceInv ψ (ψ s) / φ' (ψ s))) =ᵐ[
      volume.restrict (Set.Ioi 0)] fun s : ℝ ↦ -(s * (ψ' s) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hcomp := (hφ' (ψ s) (himg ▸ ⟨s, hs, rfl⟩)).comp s (hψ' s hs)
    have hid_deriv : HasDerivAt (fun t ↦ strictLaplaceInv ψ (ψ t)) 1 s :=
      (hasDerivAt_id s).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hs) fun _ ht ↦ strictLaplaceInv_apply_self hψ ht.le)
    have hmul1 : φ' (ψ s) * ψ' s = 1 := hcomp.unique hid_deriv
    have hinv : (φ' (ψ s))⁻¹ = ψ' s := by
      rw [← mul_one (φ' (ψ s))⁻¹, ← hmul1, ← mul_assoc,
        inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hmul1), one_mul]
    rw [smul_eq_mul, strictLaplaceInv_apply_self hψ hs.le, div_eq_mul_inv, hinv]; ring
  rw [hjac, integral_congr_ae hcongr, integral_neg]

/-- **Genest–MacKay Kendall's tau inverse-generator formula** (Eq. (4.7)): for a `C²` strict
Laplace-type generator `ψ` with inverse `φ = strictLaplaceInv ψ` differentiable on `(0, 1)`,
`kendallTau π = 4 * (∫ u in (0, 1), φ u / φ' u) + 1`. -/
theorem kendallTau_of_strictLaplaceInv {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {ψ ψ' ψ'' φ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s) (hcont'' : ContinuousOn ψ'' (Set.Ioi 0))
    (hφ' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (strictLaplaceInv ψ) (φ' u) u)
    (hcop : sklarCopula π = Copula.ofStrictLaplace ψ hψ) :
    kendallTau π = 4 * (∫ u in Set.Ioo (0 : ℝ) 1, strictLaplaceInv ψ u / φ' u) + 1 := by
  rw [kendallTau_of_sklarCopula_ofStrictLaplace hψ hψ' hψ'' hcont'' hcop,
    integral_strictLaplaceInv_div_deriv hψ hψ' hφ']
  ring

/-- **Survival-copula Genest–MacKay Kendall's tau inverse-generator formula**:
if `(sklarCopula π).survival = Copula.ofStrictLaplace ψ hψ`, then
`kendallTau π = 4 * (∫ u in (0, 1), φ u / φ' u) + 1`. -/
theorem kendallTau_survival_of_strictLaplaceInv {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {ψ ψ' ψ'' φ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s) (hcont'' : ContinuousOn ψ'' (Set.Ioi 0))
    (hφ' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (strictLaplaceInv ψ) (φ' u) u)
    (hcop : (sklarCopula π).survival = Copula.ofStrictLaplace ψ hψ) :
    kendallTau π = 4 * (∫ u in Set.Ioo (0 : ℝ) 1, strictLaplaceInv ψ u / φ' u) + 1 := by
  rw [kendallTau_of_sklarCopula_survival_ofStrictLaplace hψ hψ' hψ'' hcont'' hcop,
    integral_strictLaplaceInv_div_deriv hψ hψ' hφ']
  ring

private lemma strictLaplaceGenerator_deriv_ne_zero {ψ ψ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    {s : ℝ} (hs : 0 < s) : ψ' s ≠ 0 := by
  intro h0
  have hcont : ContinuousOn ψ (Set.Icc s (s + 1)) :=
    hψ.continuousOn.mono fun _ hx ↦ hs.le.trans hx.1
  obtain ⟨c, ⟨hc1, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' (lt_add_one s)
    hcont (fun x hx ↦ hψ' x (hs.trans hx.1))
  have hc_pos : 0 < c := hs.trans hc1
  have hc0 : ψ' c = 0 := le_antisymm (hψ.deriv_nonpos hψ' hc_pos)
    (h0 ▸ hψ.monotoneOn_deriv hψ' hs hc_pos hc1.le)
  rw [hc0] at hslope
  have hlt : ψ (s + 1) < ψ s :=
    hψ.strictAntiOn (a := s) (b := s + 1) hs.le (Set.mem_Ici.mpr (by linarith)) (lt_add_one s)
  have heq : ψ (s + 1) - ψ s = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by norm_num)
  linarith

private lemma tendsto_strictLaplaceInv_nhdsLT_one {ψ : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) :
    Tendsto (strictLaplaceInv ψ) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let s : ℝ := min (ε / 2) 1
    have hs_pos : 0 < s := lt_min (half_pos hε) zero_lt_one
    have hψs_lt : ψ s < 1 := hψ.map_zero ▸ hψ.strictAntiOn le_rfl hs_pos.le hs_pos
    have hmem : Set.Ioo (ψ s) 1 ∈ 𝓝[Set.Ioo (0 : ℝ) 1] 1 :=
      mem_nhdsWithin.mpr ⟨Set.Ioi (ψ s), isOpen_Ioi, hψs_lt, fun _ h ↦ ⟨h.1, h.2.2⟩⟩
    filter_upwards [hmem] with u hu
    have hψs_pos : 0 < ψ s := hψ.apply_pos hs_pos.le
    have hanti : strictLaplaceInv ψ u < strictLaplaceInv ψ (ψ s) :=
      strictAntiOn_strictLaplaceInv hψ ⟨hψs_pos, hψs_lt.le⟩ ⟨hψs_pos.trans hu.1, hu.2.le⟩ hu.1
    rw [strictLaplaceInv_apply_self hψ hs_pos.le] at hanti
    have hu_pos : 0 < strictLaplaceInv ψ u :=
      strictLaplaceInv_pos hψ ⟨hψs_pos.trans hu.1, hu.2⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
    exact lt_trans hanti ((min_le_left _ _).trans_lt (half_lt_self hε))
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact strictLaplaceInv_pos hψ hu

private lemma tendsto_strictLaplaceInv_nhdsGT_zero {ψ : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) :
    Tendsto (strictLaplaceInv ψ) (𝓝[Set.Ioo (0 : ℝ) 1] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let s : ℝ := max M 0
  have hs_nn : 0 ≤ s := le_max_right M 0
  have hψs_pos : 0 < ψ s := hψ.apply_pos hs_nn
  have hmem : Set.Ioo (0 : ℝ) (min (ψ s) 1) ∈ 𝓝[Set.Ioo (0 : ℝ) 1] 0 :=
    mem_nhdsWithin.mpr ⟨Set.Iio (min (ψ s) 1), isOpen_Iio, lt_min hψs_pos zero_lt_one,
      fun _ ⟨hu1, hu0, _⟩ ↦ ⟨hu0, hu1⟩⟩
  filter_upwards [hmem] with u ⟨hu0, hu_lt⟩
  have hanti : strictLaplaceInv ψ (ψ s) < strictLaplaceInv ψ u :=
    strictAntiOn_strictLaplaceInv hψ ⟨hu0, (hu_lt.trans_le (min_le_right _ _)).le⟩
      ⟨hψs_pos, hψ.apply_le_one hs_nn⟩ (hu_lt.trans_le (min_le_left _ _))
  rw [strictLaplaceInv_apply_self hψ hs_nn] at hanti
  exact (le_max_left M 0).trans hanti.le

/-- **Joe's upper tail-dependence formula** (Section 4.2, lines `627–629`): for a differentiable
strict Laplace-type generator `ψ` satisfying `ψ'(2s) / ψ'(s) → L` as `s → 0⁺`,
`Copula.ofStrictLaplace ψ hψ` has upper tail-dependence coefficient `2 - 2 * L`. -/
theorem hasUpperTailDep_of_strictLaplaceInv_deriv_ratio {ψ ψ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) {L : ℝ}
    (hlim : Tendsto (fun s ↦ ψ' (2 * s) / ψ' s) (𝓝[>] 0) (𝓝 L)) :
    (Copula.ofStrictLaplace ψ hψ).HasUpperTailDep (2 - 2 * L) := by
  have hff' : ∀ᶠ s in 𝓝[>] 0, HasDerivAt (fun x ↦ 1 - ψ (2 * x)) (-(ψ' (2 * s) * 2)) s := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact ((hψ' (2 * s) (mul_pos two_pos hs)).comp s
      (by simpa using (hasDerivAt_id s).const_mul 2)).const_sub 1
  have hgg' : ∀ᶠ s in 𝓝[>] 0, HasDerivAt (fun x ↦ 1 - ψ x) (-ψ' s) s :=
    Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) ↦ (hψ' s hs).const_sub 1
  have hg' : ∀ᶠ s in 𝓝[>] 0, -ψ' s ≠ 0 :=
    Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) ↦
      neg_ne_zero.mpr (strictLaplaceGenerator_deriv_ne_zero hψ hψ' hs)
  have hψ0 : Tendsto ψ (𝓝[>] 0) (𝓝 1) := by
    rw [← hψ.map_zero]
    exact (hψ.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h20 : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).const_mul 2
  have h2s : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h20.mono_left nhdsWithin_le_nhds)
      (Eventually.mono self_mem_nhdsWithin fun _ (hs : 0 < _) ↦ mul_pos two_pos hs)
  have hdiv : Tendsto (fun s ↦ -(ψ' (2 * s) * 2) / -ψ' s) (𝓝[>] 0) (𝓝 (2 * L)) :=
    (hlim.const_mul 2).congr' (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [neg_div_neg_eq]; ring)
  have hlhop := HasDerivAt.lhopital_zero_nhdsGT hff' hgg' hg'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hψ0.comp h2s))
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hψ0) hdiv
  have hcomp : Tendsto (fun u ↦ 2 - (1 - ψ (2 * strictLaplaceInv ψ u)) /
      (1 - ψ (strictLaplaceInv ψ u))) (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - 2 * L)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).sub (hlhop.comp (tendsto_strictLaplaceInv_nhdsLT_one hψ))
  rw [Copula.hasUpperTailDep_iff]
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(Copula.ofStrictLaplace ψ hψ).upperTailQuotient_of_mem_Ioo hu,
    Copula.ofStrictLaplace_apply_of_pos hψ hu.1 hu.1]
  dsimp only [Function.comp_apply]
  rw [apply_strictLaplaceInv hψ ⟨hu.1, hu.2.le⟩, ← two_mul]
  have hne : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  field_simp [hne]; ring

/-- **Joe's lower tail-dependence formula** (Section 4.2, lines `632–633`): for a differentiable
strict Laplace-type generator `ψ` satisfying `ψ'(2s) / ψ'(s) → L` as `s → +∞`,
`Copula.ofStrictLaplace ψ hψ` has lower tail-dependence coefficient `2 * L`. -/
theorem hasLowerTailDep_of_strictLaplaceInv_deriv_ratio {ψ ψ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) {L : ℝ}
    (hlim : Tendsto (fun s ↦ ψ' (2 * s) / ψ' s) atTop (𝓝 L)) :
    (Copula.ofStrictLaplace ψ hψ).HasLowerTailDep (2 * L) := by
  have hff' : ∀ᶠ s in atTop, HasDerivAt (fun x ↦ ψ (2 * x)) (ψ' (2 * s) * 2) s := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    exact (hψ' (2 * s) (mul_pos two_pos hs)).comp s
      (by simpa using (hasDerivAt_id s).const_mul 2)
  have hgg' : ∀ᶠ s in atTop, HasDerivAt ψ (ψ' s) s :=
    Eventually.mono (Ioi_mem_atTop (0 : ℝ)) fun s hs ↦ hψ' s hs
  have hg' : ∀ᶠ s in atTop, ψ' s ≠ 0 :=
    Eventually.mono (Ioi_mem_atTop (0 : ℝ)) fun s hs ↦
      strictLaplaceGenerator_deriv_ne_zero hψ hψ' hs
  have hdiv : Tendsto (fun s ↦ ψ' (2 * s) * 2 / ψ' s) atTop (𝓝 (2 * L)) :=
    (hlim.const_mul 2).congr' (Eventually.of_forall fun _ ↦ by ring)
  have hlhop := HasDerivAt.lhopital_zero_atTop hff' hgg' hg'
    (hψ.tendsto_atTop.comp (Tendsto.const_mul_atTop two_pos tendsto_id)) hψ.tendsto_atTop hdiv
  rw [Copula.hasLowerTailDep_iff]
  refine (hlhop.comp (tendsto_strictLaplaceInv_nhdsGT_zero hψ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(Copula.ofStrictLaplace ψ hψ).lowerTailQuotient_of_mem_Ioo hu,
    Copula.ofStrictLaplace_apply_of_pos hψ hu.1 hu.1]
  dsimp only [Function.comp_apply]
  rw [apply_strictLaplaceInv hψ ⟨hu.1, hu.2.le⟩, ← two_mul]

end Papers.arxiv_1205_4345

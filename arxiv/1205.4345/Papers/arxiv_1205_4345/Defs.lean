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

public import PaperLib.Probability.Copula.Archimedean.GumbelHougaard
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Statistics.Dependence.Quadrant.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Pareto.Quantile

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.ConditionalProbability

/-!
# Core Definitions and Marginal Helpers for `arXiv:1205.4345v4`

This module introduces the Conditional Tail Expectation (`rvCte`), Copula Conditional Tail
Expectation (`copulaCondTailExp` and `copulaCondTailExpFun`), finite-level tail-dependence quotients
(`tildeLambdaU` and `tildeLambdaL`), and the Pareto Type I and Lomax marginal distribution lemmas
used across the formalization of Brahim Brahimi's paper *Involving copula functions in Conditional
Tail Expectation* (`arXiv:1205.4345v4`, `CCTE-rev2014.tex`, revised April 2, 2014).

## Main declarations

* `Papers.arxiv_1205_4345.rvCte`: conditional expectation `E[X ∣ X > VaR_X(s)]`, with bridge
  `Papers.arxiv_1205_4345.rvCte_eq_rvExpectedShortfall` to `ProbabilityTheory.rvExpectedShortfall`
  for atomless integrable losses.
* `Papers.arxiv_1205_4345.copulaCondTailExp` and
  `Papers.arxiv_1205_4345.copulaCondTailExpFun`: Copula Conditional Tail Expectation (CCTE) at
  joint law level on `ℝ × ℝ` and random-variable level on `(Ω, P)`, with transfer lemma
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_eq_copulaCondTailExp`.
* `Papers.arxiv_1205_4345.tildeLambdaU` and `Papers.arxiv_1205_4345.tildeLambdaL`:
  finite-horizon upper and lower tail-dependence quotients.
* `Papers.arxiv_1205_4345.lomaxMeasure`: the Lomax `(1 + x)^{-α}` distribution `(x ≥ 0)`
  defined as the `- 1` shift of `paretoMeasure 1 α`, with CDF, survival, quantile, expectation, and
  Expected Shortfall formulas alongside Pareto Type I counterparts.

## Source correspondence

* Section 1, Eq. (1.1) in `CCTE-rev2014.tex`: `Papers.arxiv_1205_4345.rvCte`.
* Section 1, Eq. (1.2) (lines `159–163`): `Papers.arxiv_1205_4345.copulaCondTailExp`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_eq_copulaCondTailExp`.
* Section 2, Eq. (2.1): `Papers.arxiv_1205_4345.rvCte_eq_setIntegral`,
  `Papers.arxiv_1205_4345.rvCte_eq_rvExpectedShortfall`.
* Section 3 (lines `354–357`): `Papers.arxiv_1205_4345.tildeLambdaU`,
  `Papers.arxiv_1205_4345.tildeLambdaL`.
* Section 4.1, Eqs. (4.2)–(4.4): `Papers.arxiv_1205_4345.lomaxMeasure`,
  `Papers.arxiv_1205_4345.survivalFun_lomaxMeasure`,
  `Papers.arxiv_1205_4345.valueAtRisk_paretoMeasure`,
  `Papers.arxiv_1205_4345.expectedShortfall_paretoMeasure`,
  `Papers.arxiv_1205_4345.valueAtRisk_lomaxMeasure`,
  `Papers.arxiv_1205_4345.expectedShortfall_lomaxMeasure`.

## Notes

The Pareto Type I vs. Lomax `- 1` marginal shift comparison is proved explicitly in
`Papers.arxiv_1205_4345.Errata`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_1205_4345

/-! ### 1. Conditional Tail Expectation and Copula Conditional Tail Expectation -/

/-- **Conditional Tail Expectation (CTE)** of a real random variable `X` at level `s`:
`CTE_X(s) = E[X ∣ X > VaR_X(s)]`. -/
def rvCte {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂(P[|{ω | rvValueAtRisk P s X < X ω}])

/-- Definitional unfolding of `rvCte`. -/
theorem rvCte_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ) (X : Ω → ℝ) :
    rvCte P s X = ∫ ω, X ω ∂(P[|{ω | rvValueAtRisk P s X < X ω}]) := (rfl)

/-- Pointwise evaluation of `rvCte`. -/
@[simp, grind =] theorem rvCte_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (X : Ω → ℝ) :
    rvCte P s X = ∫ ω, X ω ∂(P[|{ω | rvValueAtRisk P s X < X ω}]) := (rfl)

/-- **Copula Conditional Tail Expectation (CCTE)** at the bivariate law level on `ℝ × ℝ`:
`CCTE(π; s, t) = E_π[p.1 ∣ p.1 > VaR_{π.fst}(s), p.2 > VaR_{π.snd}(t)]`. -/
def copulaCondTailExp (π : Measure (ℝ × ℝ)) (s t : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, p.1 ∂(π[|{p | valueAtRisk π.fst s < p.1 ∧ valueAtRisk π.snd t < p.2}])

/-- Definitional unfolding of `copulaCondTailExp`. -/
theorem copulaCondTailExp_def (π : Measure (ℝ × ℝ)) (s t : ℝ) :
    copulaCondTailExp π s t =
      ∫ p : ℝ × ℝ, p.1 ∂(π[|{p | valueAtRisk π.fst s < p.1 ∧ valueAtRisk π.snd t < p.2}]) :=
  (rfl)

/-- Pointwise evaluation of `copulaCondTailExp`. -/
@[simp, grind =] theorem copulaCondTailExp_apply (π : Measure (ℝ × ℝ)) (s t : ℝ) :
    copulaCondTailExp π s t =
      ∫ p : ℝ × ℝ, p.1 ∂(π[|{p | valueAtRisk π.fst s < p.1 ∧ valueAtRisk π.snd t < p.2}]) :=
  (rfl)

/-- **Copula Conditional Tail Expectation (CCTE)** of a target risk `X₁` given an associated risk
`X₂` on `(Ω, P)` at thresholds `(s, t)`:
`CCTE_{X₁}(s; t) = E[X₁ ∣ X₁ > VaR_{X₁}(s), X₂ > VaR_{X₂}(t)]`. -/
def copulaCondTailExpFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s t : ℝ)
    (X₁ X₂ : Ω → ℝ) : ℝ :=
  ∫ ω, X₁ ω ∂(P[|{ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω}])

/-- Definitional unfolding of `copulaCondTailExpFun`. -/
theorem copulaCondTailExpFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s t : ℝ)
    (X₁ X₂ : Ω → ℝ) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ∫ ω, X₁ ω ∂(P[|{ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω}]) := (rfl)

/-- Pointwise evaluation of `copulaCondTailExpFun`. -/
@[simp, grind =] theorem copulaCondTailExpFun_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s t : ℝ) (X₁ X₂ : Ω → ℝ) :
    copulaCondTailExpFun P s t X₁ X₂ =
      ∫ ω, X₁ ω ∂(P[|{ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω}]) := (rfl)

/-- Joint-law reduction: `copulaCondTailExpFun P s t X₁ X₂` depends only on the joint law
`P.map (fun ω ↦ (X₁ ω, X₂ ω))`. -/
theorem copulaCondTailExpFun_eq_copulaCondTailExp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (s t : ℝ) :
    copulaCondTailExpFun P s t X₁ X₂ =
      copulaCondTailExp (P.map fun ω ↦ (X₁ ω, X₂ ω)) s t := by
  let π := P.map fun ω ↦ (X₁ ω, X₂ ω)
  have hfst : π.fst = P.map X₁ := by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hX₁.prodMk hX₂)]
    rfl
  have hsnd : π.snd = P.map X₂ := by
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hX₁.prodMk hX₂)]
    rfl
  let A : Set (ℝ × ℝ) := Set.Ioi (rvValueAtRisk P s X₁) ×ˢ Set.Ioi (rvValueAtRisk P t X₂)
  have hA : MeasurableSet A := measurableSet_Ioi.prod measurableSet_Ioi
  have hpre : (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' A =
      {ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω} := by
    ext ω; simp [A]
  have hπ_set : {p : ℝ × ℝ | valueAtRisk π.fst s < p.1 ∧ valueAtRisk π.snd t < p.2} = A := by
    ext p; simp [A, hfst, hsnd, rvValueAtRisk_apply]
  rw [copulaCondTailExpFun_apply, copulaCondTailExp_apply, hπ_set]
  let φ := (hX₁.prodMk hX₂).mk (fun ω ↦ (X₁ ω, X₂ ω))
  have hφm : Measurable φ := (hX₁.prodMk hX₂).measurable_mk
  have hae : (fun ω ↦ (X₁ ω, X₂ ω)) =ᵐ[P] φ := (hX₁.prodMk hX₂).ae_eq_mk
  have hae₁ : X₁ =ᵐ[P] fun ω ↦ (φ ω).1 := hae.mono fun ω hω ↦ congrArg Prod.fst hω
  have hae_set : {ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω} =ᵐ[P]
      φ ⁻¹' A := by
    filter_upwards [hae] with ω hω
    simp [A, ← hω]
  have hπ_eq : π = P.map φ := Measure.map_congr hae
  have hcond_eq : (P[|φ ⁻¹' A]).map φ = π[|A] := by
    rw [hπ_eq]
    refine map_cond_preimage hφm one_ne_zero ENNReal.one_ne_top (fun B hB ↦ ?_) hA
    rw [one_mul, Measure.map_apply hφm hB]
  have hae_cond : X₁ =ᵐ[P[|φ ⁻¹' A]] fun ω ↦ (φ ω).1 := by
    change ∀ᵐ ω ∂P[|φ ⁻¹' A], X₁ ω = (φ ω).1
    rw [ae_iff, ProbabilityTheory.cond_apply (hφm hA)]
    have hnull : P (φ ⁻¹' A ∩ {a | ¬ X₁ a = (φ a).1}) = 0 :=
      measure_mono_null Set.inter_subset_right (ae_iff.mp hae₁)
    rw [hnull, mul_zero]
  rw [cond_congr_ae hae_set, integral_congr_ae hae_cond]
  change ∫ ω, (φ ω).1 ∂(P[|φ ⁻¹' A]) = ∫ p : ℝ × ℝ, p.1 ∂(π[|A])
  rw [← hcond_eq, integral_map hφm.aemeasurable measurable_fst.aestronglyMeasurable]

/-- Integral representation of `rvCte` over the exceedance event `{ω | VaR_X(s) < X ω}`. -/
theorem rvCte_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (s : ℝ) :
    rvCte P s X = (1 - cdf (P.map X) (rvValueAtRisk P s X))⁻¹ *
      ∫ ω in {ω | rvValueAtRisk P s X < X ω}, X ω ∂P := by
  let v := rvValueAtRisk P s X
  let S : Set Ω := {ω | v < X ω}
  have hP_top : P S ≠ ⊤ := measure_ne_top P S
  have hsmul := Measure.toNNReal_smul_integral_cond_eq_setIntegral P S X hP_top
  have hmass : (P S).toReal = 1 - cdf (P.map X) v := by
    have hae : S =ᵐ[P] hX.mk X ⁻¹' Set.Ioi v :=
      hX.ae_eq_mk.mono fun ω hω ↦ by simp [S, hω]
    rw [← measureReal_def, measureReal_congr hae,
      ← map_measureReal_apply hX.measurable_mk measurableSet_Ioi,
      ← Measure.map_congr hX.ae_eq_mk, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hcoeff : ((P S).toNNReal : ℝ) = 1 - cdf (P.map X) v := by
    rw [← hmass, ENNReal.coe_toNNReal_eq_toReal]
  rw [rvCte_apply]
  change ∫ ω, X ω ∂(P[|S]) = (1 - cdf (P.map X) v)⁻¹ * ∫ ω in S, X ω ∂P
  rw [← hsmul, NNReal.smul_def, smul_eq_mul, hcoeff]
  rcases eq_or_lt_of_le (by
      rw [← hmass]; exact measureReal_nonneg : 0 ≤ 1 - cdf (P.map X) v) with h0 | hpos
  · have hPS0 : P S = 0 :=
      ((ENNReal.toReal_eq_zero_iff (x := P S)).mp (by linarith [hmass])).resolve_right hP_top
    rw [← h0, inv_zero, zero_mul, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hPS0,
      smul_zero, integral_zero_measure]
  · rw [inv_mul_cancel_left₀ hpos.ne']

/-- **Equivalence of CTE and Expected Shortfall**: for an integrable random variable `X` with
atom-free law `P.map X` and `s ∈ (0, 1)`, `rvCte P s X = rvExpectedShortfall P s X`. -/
theorem rvCte_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hno : NullSingletonClass (P.map X)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rvCte P s X = rvExpectedShortfall P s X := by
  let μ := P.map X
  let v := rvValueAtRisk P s X
  have hv_eq : v = μ.quantile s := by simp [v, μ]
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hcdf_v : cdf μ (μ.quantile s) = s := Measure.cdf_quantile_of_noAtoms μ hs.1 hs.2
  rw [rvCte_eq_setIntegral hX.aemeasurable s, show cdf μ v = s from by rw [hv_eq, hcdf_v],
    rvExpectedShortfall_apply, expectedShortfall_apply]
  congr 1
  have hmap_int : ∫ ω in {ω | v < X ω}, X ω ∂P = ∫ x in Set.Ioi v, id x ∂μ := by
    let Y := hX.aemeasurable.mk X
    have hYm : Measurable Y := hX.aemeasurable.measurable_mk
    have hae : X =ᵐ[P] Y := hX.aemeasurable.ae_eq_mk
    have hS : ({ω | v < X ω} : Set Ω) =ᵐ[P] Y ⁻¹' Set.Ioi v :=
      hae.mono fun ω hω ↦ by simp [hω]
    rw [setIntegral_congr_set hS, setIntegral_congr_ae (hYm measurableSet_Ioi)
        (hae.mono fun _ h _ ↦ h)]
    change (∫ ω in Y ⁻¹' Set.Ioi v, id (Y ω) ∂P) = ∫ x in Set.Ioi v, id x ∂μ
    rw [← setIntegral_map measurableSet_Ioi aestronglyMeasurable_id hYm.aemeasurable,
      ← Measure.map_congr hae]
  rw [hmap_int, ← Measure.map_quantile_volume_Ioo μ,
    setIntegral_map measurableSet_Ioi aestronglyMeasurable_id
      (Measure.measurable_quantile μ).aemeasurable,
    Measure.restrict_restrict ((Measure.measurable_quantile μ) measurableSet_Ioi)]
  congr 1
  have hinter : μ.quantile ⁻¹' Set.Ioi v ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo s 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, hv_eq]
    refine ⟨fun ⟨hgt, hu0, hu1⟩ ↦ ⟨?_, hu1⟩, fun ⟨hsu, hu1⟩ ↦ ⟨?_, hs.1.trans hsu, hu1⟩⟩
    · by_contra hle; push Not at hle
      exact hgt.not_ge ((Measure.quantile_le_iff μ hu0 hu1).mpr (hle.trans_eq hcdf_v.symm))
    · by_contra hle; push Not at hle
      have hcd := (Measure.quantile_le_iff μ (hs.1.trans hsu) hu1).mp hle
      rw [hcdf_v] at hcd
      linarith
  rw [hinter]

/-! ### 2. Finite-Horizon Tail-Dependence Quotients -/

/-- The **finite-horizon upper tail quotient**
`tildeLambdaU C u v = (1 - u - v + C(u, v)) / (1 - v)`. -/
def tildeLambdaU (C : Copula) (u v : unitInterval) : ℝ :=
  (1 - (u : ℝ) - v + C u v) / (1 - v)

/-- Definitional unfolding of `tildeLambdaU`. -/
theorem tildeLambdaU_def (C : Copula) (u v : unitInterval) :
    tildeLambdaU C u v = (1 - (u : ℝ) - v + C u v) / (1 - v) := (rfl)

/-- Pointwise evaluation of `tildeLambdaU`. -/
@[simp, grind =] theorem tildeLambdaU_apply (C : Copula) (u v : unitInterval) :
    tildeLambdaU C u v = (1 - (u : ℝ) - v + C u v) / (1 - v) := (rfl)

/-- Survival copula relation `(1 - v) * tildeLambdaU C u v = C.survival (1 - u) (1 - v)` for
`v < 1`. -/
theorem one_sub_mul_tildeLambdaU_eq_survival (C : Copula) (u v : unitInterval) (hv : (v : ℝ) < 1) :
    (1 - (v : ℝ)) * tildeLambdaU C u v =
      C.survival (unitInterval.symm u) (unitInterval.symm v) := by
  have hden : 1 - (v : ℝ) ≠ 0 := sub_ne_zero.mpr hv.ne'
  rw [tildeLambdaU_apply, mul_div_cancel₀ _ hden, Copula.survival_apply, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq, unitInterval.symm_symm, unitInterval.symm_symm]
  ring

/-- Along the diagonal `u = v`, `tildeLambdaU C u u` equals `C.upperTailQuotient u`. -/
theorem tildeLambdaU_diag (C : Copula) (u : unitInterval) :
    tildeLambdaU C u u = C.upperTailQuotient u := by
  rw [tildeLambdaU_apply, C.upperTailQuotient_coe u]
  ring

/-- The **finite-horizon lower tail quotient** `tildeLambdaL C u v = C(u, v) / v`. -/
def tildeLambdaL (C : Copula) (u v : unitInterval) : ℝ := C u v / v

/-- Definitional unfolding of `tildeLambdaL`. -/
theorem tildeLambdaL_def (C : Copula) (u v : unitInterval) :
    tildeLambdaL C u v = C u v / v := (rfl)

/-- Pointwise evaluation of `tildeLambdaL`. -/
@[simp, grind =] theorem tildeLambdaL_apply (C : Copula) (u v : unitInterval) :
    tildeLambdaL C u v = C u v / v := (rfl)

/-- Along the diagonal `u = v`, `tildeLambdaL C u u` equals `C.lowerTailQuotient u`. -/
theorem tildeLambdaL_diag (C : Copula) (u : unitInterval) :
    tildeLambdaL C u u = C.lowerTailQuotient u := by
  rw [tildeLambdaL_apply, C.lowerTailQuotient_coe u]

/-! ### 3. Pareto Type I and Lomax Marginal Distributions -/

/-- Any nondegenerate Pareto law `paretoMeasure t α` is atom-free (`NullSingletonClass`). -/
theorem nullSingletonClass_paretoMeasure (t α : ℝ) : NullSingletonClass (paretoMeasure t α) where
  measure_singleton x := by
    rw [paretoMeasure]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- Survival function of `paretoMeasure 1 α`: `(1 - cdf (paretoMeasure 1 α) x) = x ^ (-α)` for
`x ≥ 1` and `1` for `x < 1`. -/
theorem survivalFun_paretoMeasure {α : ℝ} (hα : 0 < α) (x : ℝ) :
    1 - cdf (paretoMeasure 1 α) x = if x < 1 then 1 else x ^ (-α) := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq one_pos hα]
  split_ifs with hx
  · ring
  · have hx1 : 1 ≤ x := not_lt.mp hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    rw [one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
    ring

/-- **Value-at-Risk of Pareto Type I**: for `α > 0` and `s ∈ (0, 1)`,
`valueAtRisk (paretoMeasure 1 α) s = (1 - s) ^ (-1 / α)`. -/
theorem valueAtRisk_paretoMeasure {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    valueAtRisk (paretoMeasure 1 α) s = (1 - s) ^ (-1 / α) := by
  rw [valueAtRisk_apply, TauCeti.Probability.quantile_paretoMeasure one_pos hα hs, one_mul]

/-- **Expected Shortfall (CTE) of Pareto Type I**: for `α > 1` and `s ∈ (0, 1)`,
`expectedShortfall (paretoMeasure 1 α) s = α * (1 - s) ^ (-1 / α) / (α - 1)`. -/
theorem expectedShortfall_paretoMeasure {α : ℝ} (hα : 1 < α) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    expectedShortfall (paretoMeasure 1 α) s = α * (1 - s) ^ (-1 / α) / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hp : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  let F : ℝ → ℝ := fun t ↦ -(α / (α - 1)) * (1 - t) ^ (1 - 1 / α)
  have h_cont : ContinuousOn F (Set.Icc s 1) :=
    continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp.le)
  have h_prim : ∀ u ∈ Set.Ioo s 1, HasDerivAt F ((1 - u) ^ (-1 / α)) u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 - 1 / α))
        ((1 - 1 / α) * (1 - u) ^ ((1 - 1 / α) - 1) * (-1)) u :=
      (hd1.rpow_const (p := 1 - 1 / α) (Or.inl h1u.ne')).congr_deriv (by ring)
    convert hd2.const_mul (-(α / (α - 1))) using 1
    rw [show (1 - 1 / α) - 1 = -1 / α by ring]
    field_simp [hα0.ne', hα1_pos.ne']
  have h_nn : ∀ u ∈ Set.Ioo s 1, 0 ≤ (1 - u) ^ (-1 / α) := fun u hu ↦
    Real.rpow_nonneg (sub_pos.mpr hu.2).le _
  have hftc : (∫ u in s..1, (1 - u) ^ (-1 / α)) = F 1 - F s :=
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      hs.2.le h_cont h_prim h_nn
  have h_int_eq : (∫ u in Set.Ioo s 1, (paretoMeasure 1 α).quantile u) =
      ∫ u in s..1, (1 - u) ^ (-1 / α) := by
    rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [TauCeti.Probability.quantile_paretoMeasure one_pos hα0 ⟨hs.1.trans hu.1, hu.2⟩, one_mul]
  rw [expectedShortfall_apply, h_int_eq, hftc]
  dsimp only [F]
  rw [sub_self, Real.zero_rpow hp.ne', mul_zero, zero_sub, neg_mul, neg_neg,
    ← mul_assoc, mul_comm (1 - s)⁻¹ (α / (α - 1))]
  calc (α / (α - 1)) * (1 - s)⁻¹ * (1 - s) ^ (1 - 1 / α)
      = (α / (α - 1)) * ((1 - s) ^ (-1 : ℝ) * (1 - s) ^ (1 - 1 / α)) := by
          rw [Real.rpow_neg_one]
          ring
    _ = (α / (α - 1)) * (1 - s) ^ (-1 / α) := by
          rw [← Real.rpow_add h1s_pos, show (-1 : ℝ) + (1 - 1 / α) = -1 / α by ring]
    _ = α * (1 - s) ^ (-1 / α) / (α - 1) := by ring

/-- The **Lomax (shifted Pareto Type II) distribution** with scale `1` and shape `α`, supported
on `[0, ∞)` with survival function `(1 + x) ^ (-α)`, realized as `x ↦ x - 1` of
`paretoMeasure 1 α`. -/
def lomaxMeasure (α : ℝ) : Measure ℝ := (paretoMeasure 1 α).map fun x ↦ x - 1

/-- Definitional unfolding of `lomaxMeasure`. -/
theorem lomaxMeasure_def (α : ℝ) :
    lomaxMeasure α = (paretoMeasure 1 α).map fun x ↦ x - 1 := (rfl)

/-- For every `α > 0`, `lomaxMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_lomaxMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (lomaxMeasure α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  have hm : AEMeasurable (fun x : ℝ ↦ x - 1) (paretoMeasure 1 α) :=
    (measurable_id.sub_const (1 : ℝ)).aemeasurable
  exact (Measure.isProbabilityMeasure_map_iff hm).mpr ‹_›

/-- For every `α`, `lomaxMeasure α` is atom-free (`NullSingletonClass`). -/
theorem nullSingletonClass_lomaxMeasure (α : ℝ) : NullSingletonClass (lomaxMeasure α) := by
  refine ⟨fun x ↦ ?_⟩
  have hm : Measurable (fun y : ℝ ↦ y - 1) := measurable_id.sub_const 1
  rw [lomaxMeasure_def, Measure.map_apply hm (measurableSet_singleton x)]
  have hpre : (fun y : ℝ ↦ y - 1) ⁻¹' {x} = {x + 1} := by
    ext y
    simp [sub_eq_iff_eq_add]
  rw [hpre]
  exact (nullSingletonClass_paretoMeasure 1 α).measure_singleton (x + 1)

/-- `lomaxMeasure α` is almost everywhere supported on `[0, ∞)`. -/
theorem ae_lomaxMeasure_nonneg (α : ℝ) : ∀ᵐ x : ℝ ∂lomaxMeasure α, 0 ≤ x := by
  have hm : AEMeasurable (fun y : ℝ ↦ y - 1) (paretoMeasure 1 α) :=
    (measurable_id.sub_const (1 : ℝ)).aemeasurable
  rw [lomaxMeasure_def, ae_map_iff hm measurableSet_Ici]
  exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun y hy ↦ sub_nonneg.mpr hy

/-- **CDF of Lomax**: for `α > 0`, `cdf (lomaxMeasure α) x` vanishes for `x < 0` and equals
`1 - (1 + x) ^ (-α)` for `x ≥ 0`. -/
theorem cdf_lomaxMeasure_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (lomaxMeasure α) x = if x < 0 then 0 else 1 - (1 + x) ^ (-α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  have : IsProbabilityMeasure (lomaxMeasure α) := isProbabilityMeasure_lomaxMeasure hα
  have hm : Measurable (fun y : ℝ ↦ y - 1) := measurable_id.sub_const 1
  have hpre : (fun y : ℝ ↦ y - 1) ⁻¹' Set.Iic x = Set.Iic (x + 1) := by
    ext y
    simp only [mem_preimage, mem_Iic, sub_le_iff_le_add]
  have hcdf : cdf (lomaxMeasure α) x = cdf (paretoMeasure 1 α) (x + 1) := by
    rw [cdf_eq_real, lomaxMeasure_def, map_measureReal_apply hm measurableSet_Iic, hpre,
      ← cdf_eq_real]
  rw [hcdf, TauCeti.Probability.cdf_paretoMeasure_eq one_pos hα (x + 1)]
  by_cases hx : x < 0
  · have hx1 : x + 1 < 1 := by linarith
    simp [hx, hx1]
  · have hx1 : ¬ x + 1 < 1 := by linarith
    have hx_nn : 0 ≤ x := not_lt.mp hx
    have h1x_pos : 0 < 1 + x := by linarith
    simp only [hx, ↓reduceIte, hx1, one_div]
    rw [Real.inv_rpow (by linarith : 0 ≤ x + 1), Real.rpow_neg h1x_pos.le, add_comm x 1]

/-- **Survival function of Lomax**: for `α > 0`, `1 - cdf (lomaxMeasure α) x` equals `1` for
`x < 0` and `(1 + x) ^ (-α)` for `x ≥ 0`. -/
theorem survivalFun_lomaxMeasure {α : ℝ} (hα : 0 < α) (x : ℝ) :
    1 - cdf (lomaxMeasure α) x = if x < 0 then 1 else (1 + x) ^ (-α) := by
  rw [cdf_lomaxMeasure_eq hα x]
  split_ifs <;> ring

/-- **Quantile of Lomax**: for `α > 0` and `s ∈ (0, 1)`,
`(lomaxMeasure α).quantile s = (1 - s) ^ (-1 / α) - 1`. -/
theorem quantile_lomaxMeasure {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (lomaxMeasure α).quantile s = (1 - s) ^ (-1 / α) - 1 := by
  have : IsProbabilityMeasure (lomaxMeasure α) := isProbabilityMeasure_lomaxMeasure hα
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hge1 : 1 ≤ (1 - s) ^ (-1 / α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1s_pos (by linarith [hs.1])
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff _ hs.1 hs.2, cdf_lomaxMeasure_eq hα x]
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte]
    exact iff_of_false (not_le.mpr hs.1) (not_le.mpr (by linarith))
  · simp only [hx, ↓reduceIte]
    have hx_nn : 0 ≤ x := not_lt.mp hx
    have h1x_pos : 0 < 1 + x := by linarith
    have he : -1 / α = (-α)⁻¹ := by simp [neg_div]
    rw [he, sub_le_iff_le_add, add_comm x 1,
      Real.rpow_inv_le_iff_of_neg h1s_pos h1x_pos (neg_neg_of_pos hα)]
    constructor <;> intro h <;> linarith

/-- **Value-at-Risk of Lomax**: for `α > 0` and `s ∈ (0, 1)`,
`valueAtRisk (lomaxMeasure α) s = (1 - s) ^ (-1 / α) - 1`. -/
theorem valueAtRisk_lomaxMeasure {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    valueAtRisk (lomaxMeasure α) s = (1 - s) ^ (-1 / α) - 1 := by
  rw [valueAtRisk_apply, quantile_lomaxMeasure hα hs]

/-- **Mean integrability of Lomax**: `id` is integrable under `lomaxMeasure α` iff `1 < α`. -/
theorem integrable_id_lomaxMeasure_iff {α : ℝ} (hα : 0 < α) :
    Integrable id (lomaxMeasure α) ↔ 1 < α := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  have hm : AEMeasurable (fun x : ℝ ↦ x - 1) (paretoMeasure 1 α) :=
    (measurable_id.sub_const (1 : ℝ)).aemeasurable
  have hmap : Integrable id (lomaxMeasure α) ↔
      Integrable (fun x : ℝ ↦ x - 1) (paretoMeasure 1 α) := by
    rw [lomaxMeasure_def, integrable_map_measure aestronglyMeasurable_id hm]
    rfl
  rw [hmap, ← TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos hα]
  constructor
  · intro h
    rw [show (id : ℝ → ℝ) = fun x ↦ (x - 1) + 1 by ext x; simp]
    exact h.add (integrable_const (1 : ℝ))
  · intro h
    exact h.sub (integrable_const (1 : ℝ))

/-- **Mean of Lomax**: for `α > 1`, `∫ x, x ∂lomaxMeasure α = 1 / (α - 1)`. -/
theorem integral_id_lomaxMeasure {α : ℝ} (hα : 1 < α) :
    ∫ x : ℝ, x ∂lomaxMeasure α = 1 / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα0
  have hint : Integrable id (paretoMeasure 1 α) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos hα0).mpr hα
  have hm : AEMeasurable (fun x : ℝ ↦ x - 1) (paretoMeasure 1 α) :=
    (measurable_id.sub_const (1 : ℝ)).aemeasurable
  change ∫ x : ℝ, id x ∂lomaxMeasure α = 1 / (α - 1)
  rw [lomaxMeasure_def, integral_map hm aestronglyMeasurable_id]
  change (∫ x : ℝ, (id x - 1) ∂paretoMeasure 1 α) = 1 / (α - 1)
  rw [integral_sub hint (integrable_const (1 : ℝ))]
  simp only [id_eq]
  rw [TauCeti.Probability.integral_id_paretoMeasure one_pos hα,
    integral_const, probReal_univ, one_smul, mul_one]
  field_simp [(sub_pos.mpr hα).ne']
  ring

/-- **Expected Shortfall (CTE) of Lomax**: for `α > 1` and `s ∈ (0, 1)`,
`expectedShortfall (lomaxMeasure α) s = α * (1 - s) ^ (-1 / α) / (α - 1) - 1`. -/
theorem expectedShortfall_lomaxMeasure {α : ℝ} (hα : 1 < α) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    expectedShortfall (lomaxMeasure α) s = α * (1 - s) ^ (-1 / α) / (α - 1) - 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hp : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  let F : ℝ → ℝ := fun t ↦ -(α / (α - 1)) * (1 - t) ^ (1 - 1 / α) - t
  have h_cont : ContinuousOn F (Set.Icc s 1) :=
    (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp.le)).sub
      continuousOn_id
  have h_prim : ∀ u ∈ Set.Ioo s 1, HasDerivAt F ((1 - u) ^ (-1 / α) - 1) u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 - 1 / α))
        ((1 - 1 / α) * (1 - u) ^ ((1 - 1 / α) - 1) * (-1)) u :=
      (hd1.rpow_const (p := 1 - 1 / α) (Or.inl h1u.ne')).congr_deriv (by ring)
    have hd3 := (hd2.const_mul (-(α / (α - 1)))).fun_sub (hasDerivAt_id' u)
    convert hd3 using 1
    rw [show (1 - 1 / α) - 1 = -1 / α by ring]
    field_simp [hα0.ne', hα1_pos.ne']
  have h_nn : ∀ u ∈ Set.Ioo s 1, 0 ≤ (1 - u) ^ (-1 / α) - 1 := fun u hu ↦ by
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have h1u_le : 1 - u ≤ 1 := by linarith [hs.1.trans hu.1]
    exact sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1u_pos h1u_le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα0.le))
  have hftc : (∫ u in s..1, ((1 - u) ^ (-1 / α) - 1)) = F 1 - F s :=
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      hs.2.le h_cont h_prim h_nn
  have h_int_eq : (∫ u in Set.Ioo s 1, (lomaxMeasure α).quantile u) =
      ∫ u in s..1, ((1 - u) ^ (-1 / α) - 1) := by
    rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    exact quantile_lomaxMeasure hα0 ⟨hs.1.trans hu.1, hu.2⟩
  rw [expectedShortfall_apply, h_int_eq, hftc]
  dsimp only [F]
  rw [sub_self, Real.zero_rpow hp.ne', mul_zero, zero_sub]
  have hpow_mul : (1 - s)⁻¹ * (1 - s) ^ (1 - 1 / α) = (1 - s) ^ (-1 / α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1s_pos, show (-1 : ℝ) + (1 - 1 / α) = -1 / α by ring]
  calc (1 - s)⁻¹ * (-1 - (-(α / (α - 1)) * (1 - s) ^ (1 - 1 / α) - s))
      = (α / (α - 1)) * ((1 - s)⁻¹ * (1 - s) ^ (1 - 1 / α)) - (1 - s)⁻¹ * (1 - s) := by ring
    _ = α * (1 - s) ^ (-1 / α) / (α - 1) - 1 := by
          rw [hpow_mul, inv_mul_cancel₀ h1s_pos.ne']
          ring

end Papers.arxiv_1205_4345

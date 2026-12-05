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
public import PaperLib.Statistics.Dependence.Concordance.Spearman

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density

/-!
# Farlie–Gumbel–Morgenstern Copula Examples and Rank Correlations (`arXiv:1205.4345v4`)

This module formalizes Section 4.1 of Brahim Brahimi's paper *Involving copula functions in
Conditional Tail Expectation* (`arXiv:1205.4345v4`, `CCTE-rev2014.tex`, revised April 2, 2014):

1. **FGM copula definition, quadrant dependence, symmetries, and tail independence**:
   closed-form clamped evaluation (Eq. (4.1)), collapse to `Copula.indep` at `θ = 0`, PQD
   (`0 ≤ θ`) and NQD (`θ ≤ 0`) characterizations, coordinate-transpose and survival invariances, and
   vanishing lower and upper tail-dependence coefficients (`λ_L = λ_U = 0`).
2. **Spearman's rho and Kendall's tau**: exact values `ρ_S = θ / 3 ∈ [-1/3, 1/3]` and
   `τ = 2θ / 9 ∈ [-2/9, 2/9]`, proved for any atomless-marginal planar law with FGM Sklar copula
   via the explicit canonical density law `fgmMeasure θ` on `[0, 1]²`.
3. **Survival factor, partial derivative, and slice concavity/convexity**: Eq. (4.5), strict
   positivity on `(0, 1)²`, first-coordinate partial derivative, and slice concavity (`0 ≤ θ`) and
   convexity (`θ ≤ 0`) on `[0, 1]`.
4. **Closed-form FGM CCTE and CTE ordering (Eq. (4.6))**: explicit CCTE formulas for both
   Pareto Type I (`paretoMeasure 1 α`) and Lomax (`lomaxMeasure α`) target marginals, Pareto and
   Lomax CTE identities (Eq. (4.3)), general `CTE ≤ CCTE` (`0 ≤ θ`) and `CCTE ≤ CTE` (`θ ≤ 0`)
   comparisons, and independence collapse at `θ = 0`.

## Main declarations

* `Papers.arxiv_1205_4345.fgm_cdf_eq`, `Papers.arxiv_1205_4345.fgm_zero`,
  `Papers.arxiv_1205_4345.indep_le_fgm_of_nonneg`,
  `Papers.arxiv_1205_4345.indep_lt_fgm_of_pos`,
  `Papers.arxiv_1205_4345.isPosQuadrantDep_of_sklarCopula_fgm`,
  `Papers.arxiv_1205_4345.fgm_le_indep_of_nonpos`,
  `Papers.arxiv_1205_4345.fgm_lt_indep_of_neg`,
  `Papers.arxiv_1205_4345.isNegQuadrantDep_of_sklarCopula_fgm`,
  `Papers.arxiv_1205_4345.swap_fgm`, `Papers.arxiv_1205_4345.survival_fgm`,
  `Papers.arxiv_1205_4345.hasLowerTailDep_fgm_zero`,
  `Papers.arxiv_1205_4345.hasUpperTailDep_fgm_zero`.
* `Papers.arxiv_1205_4345.spearmanRho_fgm_eq`,
  `Papers.arxiv_1205_4345.spearmanRho_fgm_mem_Icc`, `Papers.arxiv_1205_4345.fgmMeasure`,
  `Papers.arxiv_1205_4345.isProbabilityMeasure_fgmMeasure`,
  `Papers.arxiv_1205_4345.fst_fgmMeasure`, `Papers.arxiv_1205_4345.snd_fgmMeasure`,
  `Papers.arxiv_1205_4345.jointCdf_fgmMeasure`,
  `Papers.arxiv_1205_4345.sklarCopula_fgmMeasure`,
  `Papers.arxiv_1205_4345.kendallTau_of_sklarCopula_fgm`,
  `Papers.arxiv_1205_4345.kendallTau_fgm_mem_Icc`.
* `Papers.arxiv_1205_4345.fgm_survival_one_sub`,
  `Papers.arxiv_1205_4345.fgm_survival_one_sub_pos`,
  `Papers.arxiv_1205_4345.hasDerivAt_fgm_cdf_left`,
  `Papers.arxiv_1205_4345.concaveOn_fgm_cdf_left`,
  `Papers.arxiv_1205_4345.convexOn_fgm_cdf_left`.
* `Papers.arxiv_1205_4345.rvCte_paretoMeasure`,
  `Papers.arxiv_1205_4345.rvCte_lomaxMeasure`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_fgm_pareto`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_fgm_lomax`,
  `Papers.arxiv_1205_4345.rvCte_le_copulaCondTailExpFun_fgm`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_le_rvCte_fgm`,
  `Papers.arxiv_1205_4345.copulaCondTailExpFun_fgm_zero`.

## Source correspondence

* Eq. (4.1) (lines `395–400`) in `CCTE-rev2014.tex`: `fgm_cdf_eq`, `fgm_zero`.
* Section 4.1 (`402–412`): `indep_le_fgm_of_nonneg`, `indep_lt_fgm_of_pos`,
  `isPosQuadrantDep_of_sklarCopula_fgm`, `fgm_le_indep_of_nonpos`, `fgm_lt_indep_of_neg`,
  `isNegQuadrantDep_of_sklarCopula_fgm`, `swap_fgm`, `survival_fgm`, `hasLowerTailDep_fgm_zero`,
  `hasUpperTailDep_fgm_zero`, `spearmanRho_fgm_eq`, `spearmanRho_fgm_mem_Icc`, `fgmMeasure`,
  `kendallTau_of_sklarCopula_fgm`, `kendallTau_fgm_mem_Icc`.
* Eq. (4.3) (`462–465`): `rvCte_paretoMeasure`, `rvCte_lomaxMeasure`.
* Eq. (4.5) (`473–476`): `fgm_survival_one_sub`, `fgm_survival_one_sub_pos`,
  `hasDerivAt_fgm_cdf_left`, `concaveOn_fgm_cdf_left`, `convexOn_fgm_cdf_left`.
* Eq. (4.6) (`478–496`): `copulaCondTailExpFun_fgm_pareto`,
  `copulaCondTailExpFun_fgm_lomax`, `rvCte_le_copulaCondTailExpFun_fgm`,
  `copulaCondTailExpFun_le_rvCte_fgm`, `copulaCondTailExpFun_fgm_zero`.

## Notes

Both the Pareto Type I (`paretoMeasure 1 α`) and Lomax (`lomaxMeasure α`) versions of Eq. (4.6)
are formalized explicitly to resolve the `- 1` shift between Eq. (4.2) and Eqs. (4.3)–(4.6).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_1205_4345

/-! ### 1. FGM Copula Formula, Quadrant Dependence, Symmetries, and Tail Independence -/

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **FGM copula CDF formula** (Eq. (4.1)): for `θ ∈ [-1, 1]` and `u, v ∈ [0, 1]`,
`(Copula.fgm θ hθ).cdf u v = u * v + θ * u * v * (1 - u) * (1 - v)`. -/
theorem fgm_cdf_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (Copula.fgm θ hθ).cdf u v = u * v + θ * u * v * (1 - u) * (1 - v) := by
  rw [Copula.cdf_of_mem_Icc _ hu hv, Copula.fgm_apply]

/-- At parameter `θ = 0`, the Farlie–Gumbel–Morgenstern copula collapses to `Copula.indep`. -/
theorem fgm_zero : Copula.fgm 0 ⟨by norm_num, by norm_num⟩ = Copula.indep := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  change Copula.fgm 0 h0 = Copula.indep
  ext u v
  simp

/-- Monotonicity of `Copula.fgm` in the dependence parameter `θ ∈ [-1, 1]`. -/
theorem fgm_mono {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1) (h12 : θ₁ ≤ θ₂) :
    Copula.fgm θ₁ hθ₁ ≤ Copula.fgm θ₂ hθ₂ := by
  intro u v
  simp only [Copula.fgm_apply]
  have hprod : 0 ≤ (u : ℝ) * v * (1 - u) * (1 - v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v))
      (unitInterval.one_sub_nonneg u)) (unitInterval.one_sub_nonneg v)
  nlinarith

/-- For `θ ∈ [0, 1]`, the FGM copula dominates the independence copula (`Copula.indep ≤ fgm`). -/
theorem indep_le_fgm_of_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Copula.indep ≤ Copula.fgm θ ⟨by linarith [hθ.1], hθ.2⟩ := by
  simpa only [fgm_zero] using fgm_mono ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hθ.1], hθ.2⟩ hθ.1

/-- For `θ ∈ (0, 1]`, the FGM copula strictly dominates `Copula.indep`. -/
theorem indep_lt_fgm_of_pos {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    Copula.indep < Copula.fgm θ ⟨by linarith [hθ.1], hθ.2⟩ := by
  have hθ' : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  change Copula.indep < Copula.fgm θ hθ'
  refine lt_of_le_of_ne (indep_le_fgm_of_nonneg ⟨hθ.1.le, hθ.2⟩) fun heq ↦ ?_
  have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) heq
  rw [Copula.indep_apply, Copula.fgm_apply] at hval
  simp only [halfUnit] at hval
  linarith [hθ.1]

/-- Any bivariate probability measure with atomless marginals and FGM Sklar copula of parameter
`θ ≥ 0` is positively quadrant dependent (`IsPosQuadrantDep`). -/
theorem isPosQuadrantDep_of_sklarCopula_fgm (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ₀ : 0 ≤ θ) (hcop : sklarCopula π = Copula.fgm θ hθ) :
    IsPosQuadrantDep π :=
  isPosQuadrantDep_iff_indep_le_sklarCopula.mpr
    (hcop ▸ indep_le_fgm_of_nonneg ⟨hθ₀, hθ.2⟩)

/-- For `θ ∈ [-1, 0]`, the FGM copula is dominated by `Copula.indep` (`fgm ≤ Copula.indep`). -/
theorem fgm_le_indep_of_nonpos {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) :
    Copula.fgm θ ⟨hθ.1, by linarith [hθ.2]⟩ ≤ Copula.indep := by
  simpa only [fgm_zero] using fgm_mono ⟨hθ.1, by linarith [hθ.2]⟩
    ⟨by norm_num, by norm_num⟩ hθ.2

/-- For `θ ∈ [-1, 0)`, the FGM copula is strictly dominated by `Copula.indep`. -/
theorem fgm_lt_indep_of_neg {θ : ℝ} (hθ : θ ∈ Set.Ico (-1 : ℝ) 0) :
    Copula.fgm θ ⟨hθ.1, by linarith [hθ.2]⟩ < Copula.indep := by
  have hθ' : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
  change Copula.fgm θ hθ' < Copula.indep
  refine lt_of_le_of_ne (fgm_le_indep_of_nonpos ⟨hθ.1, hθ.2.le⟩) fun heq ↦ ?_
  have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) heq
  rw [Copula.fgm_apply, Copula.indep_apply] at hval
  simp only [halfUnit] at hval
  linarith [hθ.2]

/-- Any bivariate probability measure with atomless marginals and FGM Sklar copula of parameter
`θ ≤ 0` is negatively quadrant dependent (`IsNegQuadrantDep`). -/
theorem isNegQuadrantDep_of_sklarCopula_fgm (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ₀ : θ ≤ 0) (hcop : sklarCopula π = Copula.fgm θ hθ) :
    IsNegQuadrantDep π :=
  isNegQuadrantDep_iff_sklarCopula_le_indep.mpr
    (hcop ▸ fgm_le_indep_of_nonpos ⟨hθ.1, hθ₀⟩)

/-- Every FGM copula is symmetric under coordinate transposition. -/
theorem swap_fgm {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).swap = Copula.fgm θ hθ := by
  ext u v
  simp only [Copula.swap_apply, Copula.fgm_apply]
  ring

/-- Every FGM copula is invariant under survival duality. -/
theorem survival_fgm {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).survival = Copula.fgm θ hθ := by
  ext u v
  simp only [Copula.survival_apply, Copula.fgm_apply, unitInterval.coe_symm_eq]
  ring

/-- Every FGM copula has lower tail-dependence coefficient `0`. -/
theorem hasLowerTailDep_fgm_zero {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).HasLowerTailDep 0 :=
  Copula.hasLowerTailDep_fgm θ hθ

/-- Every FGM copula has upper tail-dependence coefficient `0`. -/
theorem hasUpperTailDep_fgm_zero {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).HasUpperTailDep 0 :=
  Copula.hasUpperTailDep_fgm θ hθ

/-! ### 2. Spearman's Rho and Kendall's Tau of the FGM Family -/

/-- Spearman's rho of `Copula.fgm θ hθ` equals `θ / 3`. -/
theorem spearmanRho_fgm_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).spearmanRho = θ / 3 :=
  Copula.spearmanRho_fgm θ hθ

/-- For `θ ∈ [-1, 1]`, Spearman's rho of `Copula.fgm θ hθ` lies in `[-1 / 3, 1 / 3]`. -/
theorem spearmanRho_fgm_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).spearmanRho ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) := by
  rw [spearmanRho_fgm_eq hθ]
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private def fgmDensity (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + θ * (1 - 2 * p.1) * (1 - 2 * p.2)

/-- The canonical bivariate **FGM density measure** on `[0, 1]²` with parameter `θ` and density
`1 + θ (1 - 2u)(1 - 2v)` relative to `unitUniformMeasure.prod unitUniformMeasure` (a probability
measure with `sklarCopula = Copula.fgm θ hθ` for `θ ∈ [-1, 1]`). -/
def fgmMeasure (θ : ℝ) : Measure (ℝ × ℝ) :=
  (unitUniformMeasure.prod unitUniformMeasure).withDensity
    fun p ↦ ENNReal.ofReal (1 + θ * (1 - 2 * p.1) * (1 - 2 * p.2))

/-- Definitional unfolding of `fgmMeasure`. -/
theorem fgmMeasure_def (θ : ℝ) :
    fgmMeasure θ = (unitUniformMeasure.prod unitUniformMeasure).withDensity
      fun p ↦ ENNReal.ofReal (1 + θ * (1 - 2 * p.1) * (1 - 2 * p.2)) := (rfl)

private lemma fgmDensity_bounds {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ fgmDensity θ p ∧ fgmDensity θ p ≤ 2 := by
  have h1 : |1 - 2 * p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
  have h2 : |1 - 2 * p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp2.2], by linarith [hp2.1]⟩
  have hprod : |θ * (1 - 2 * p.1) * (1 - 2 * p.2)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    calc |θ| * |1 - 2 * p.1| * |1 - 2 * p.2|
        ≤ 1 * 1 * 1 := by gcongr; exact abs_le.mpr hθ
      _ = 1 := by norm_num
  have hab := abs_le.mp hprod
  exact ⟨by dsimp [fgmDensity]; linarith [hab.1], by dsimp [fgmDensity]; linarith [hab.2]⟩

private lemma ae_mem_Icc_unitUniform_prod :
    ∀ᵐ p : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
  (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    ae_mem_Icc_unitUniformMeasure).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      ae_mem_Icc_unitUniformMeasure)

private lemma ae_fgmDensity_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ᵐ[unitUniformMeasure.prod unitUniformMeasure] fgmDensity θ :=
  ae_mem_Icc_unitUniform_prod.mono fun _ hp ↦ (fgmDensity_bounds hθ hp.1 hp.2).1

private lemma continuous_fgmDensity (θ : ℝ) : Continuous (fgmDensity θ) := by
  change Continuous fun p : ℝ × ℝ ↦ 1 + θ * (1 - 2 * p.1) * (1 - 2 * p.2)
  fun_prop

private lemma integrable_fgmDensity (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    Integrable (fgmDensity θ) (unitUniformMeasure.prod unitUniformMeasure) := by
  refine Integrable.of_bound (continuous_fgmDensity θ).aestronglyMeasurable 2 ?_
  filter_upwards [ae_mem_Icc_unitUniform_prod] with p hp
  have hb := fgmDensity_bounds hθ hp.1 hp.2
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private lemma integral_unitUniform_eq_sub (F f : ℝ → ℝ) (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) :
    ∫ u, f u ∂unitUniformMeasure = F 1 - F 0 := by
  rw [integral_unitUniformMeasure]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hf.intervalIntegrable 0 1)

private lemma integral_unitUniform_one_sub_two_mul :
    ∫ u, (1 - 2 * u) ∂unitUniformMeasure = 0 := by
  let F : ℝ → ℝ := fun t ↦ t - t ^ 2
  have h := integral_unitUniform_eq_sub F (fun u ↦ 1 - 2 * u) (by fun_prop) fun x ↦ by
    simpa [F, pow_one] using
      ((hasDerivAt_id' x).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  simpa [F] using h

private lemma setIntegral_Iic_unitUniform_one_sub_two_mul (x : ℝ) :
    ∫ u in Set.Iic x, (1 - 2 * u) ∂unitUniformMeasure =
      (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) *
        (1 - Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  let x' : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one x
  have hx'_nn : 0 ≤ x' := (Set.projIcc (0 : ℝ) 1 zero_le_one x).2.1
  have hrest : unitUniformMeasure.restrict (Set.Iic x) = volume.restrict (Set.Ioc 0 x') := by
    rw [unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    refine Measure.restrict_congr_set ?_
    have hdiff1 : (Set.Iic x ∩ Set.Icc (0 : ℝ) 1) \ Set.Ioc 0 x' ⊆ ({0} : Set ℝ) := by
      rintro u ⟨⟨hux, hu0, hu1⟩, hnot⟩
      by_contra hu0'
      have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
      have hle : u ≤ x' := le_max_of_le_right (le_min hu1 hux)
      exact hnot ⟨hu_pos, hle⟩
    have hdiff2 : Set.Ioc 0 x' \ (Set.Iic x ∩ Set.Icc (0 : ℝ) 1) ⊆ ({0} : Set ℝ) := by
      rintro u ⟨⟨hu0, hux'⟩, hnot⟩
      exfalso
      have hle_min : u ≤ min 1 x := by
        rcases le_max_iff.mp hux' with h0 | hmin
        · exact absurd hu0 h0.not_gt
        · exact hmin
      exact hnot ⟨(le_min_iff.mp hle_min).2, hu0.le, (le_min_iff.mp hle_min).1⟩
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff1 (measure_singleton 0),
      measure_mono_null hdiff2 (measure_singleton 0)⟩
  let F : ℝ → ℝ := fun t ↦ t - t ^ 2
  have hF : ∀ t, HasDerivAt F (1 - 2 * t) t := fun t ↦ by
    simpa [F, pow_one] using
      ((hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  rw [hrest, ← intervalIntegral.integral_of_le hx'_nn,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).intervalIntegrable 0 x')]
  dsimp [F]
  ring

private lemma integral_prod_fgmDensity_rect (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (A B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (fgmMeasure θ).real (A ×ˢ B) =
      unitUniformMeasure.real A * unitUniformMeasure.real B +
        θ * (∫ u in A, (1 - 2 * u) ∂unitUniformMeasure) *
          (∫ v in B, (1 - 2 * v) ∂unitUniformMeasure) := by
  let U := unitUniformMeasure
  have hint_prod : IntegrableOn (fgmDensity θ) (A ×ˢ B) (U.prod U) :=
    (integrable_fgmDensity θ hθ).integrableOn
  have hnn : 0 ≤ᵐ[(U.prod U).restrict (A ×ˢ B)] fgmDensity θ :=
    ae_restrict_of_ae (ae_fgmDensity_nonneg hθ)
  have hdens :=
    TauCeti.Probability.measureReal_withDensity_ofReal hnn (hA.prod hB) hint_prod.aemeasurable
  change (fgmMeasure θ).real (A ×ˢ B) = _
  rw [fgmMeasure_def]
  change ((U.prod U).withDensity (fun p ↦ ENNReal.ofReal (fgmDensity θ p))).real (A ×ˢ B) = _
  rw [hdens, ← integral_indicator (hA.prod hB)]
  have hind_eq : (A ×ˢ B).indicator (fgmDensity θ) = fun p : ℝ × ℝ ↦
      A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2 +
        θ * (A.indicator (fun u ↦ 1 - 2 * u) p.1 * B.indicator (fun v ↦ 1 - 2 * v) p.2) := by
    ext ⟨u, v⟩
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ B <;> simp [fgmDensity, hu, hv, mul_assoc]
  have hA1 : Integrable (A.indicator fun _ : ℝ ↦ (1 : ℝ)) U :=
    (integrable_const (1 : ℝ)).indicator hA
  have hB1 : Integrable (B.indicator fun _ : ℝ ↦ (1 : ℝ)) U :=
    (integrable_const (1 : ℝ)).indicator hB
  have hlin_int : Integrable (fun t : ℝ ↦ 1 - 2 * t) U := by
    change Integrable (fun t : ℝ ↦ 1 - 2 * t) unitUniformMeasure
    rw [unitUniformMeasure_def]
    exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).continuousOn.integrableOn_Icc
  have hA2 : Integrable (A.indicator fun u : ℝ ↦ 1 - 2 * u) U := hlin_int.indicator hA
  have hB2 : Integrable (B.indicator fun v : ℝ ↦ 1 - 2 * v) U := hlin_int.indicator hB
  rw [hind_eq, integral_add (hA1.mul_prod hB1) ((hA2.mul_prod hB2).const_mul θ),
    integral_const_mul, integral_prod_mul, integral_prod_mul,
    integral_indicator hA, integral_indicator hB, integral_indicator hA, integral_indicator hB,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  dsimp only [U]
  ring

/-- For every `θ ∈ [-1, 1]`, `fgmMeasure θ` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (fgmMeasure θ) := by
  refine ⟨?_⟩
  have hreal : (fgmMeasure θ).real (Set.univ ×ˢ Set.univ) = 1 := by
    rw [integral_prod_fgmDensity_rect θ hθ Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ,
      setIntegral_univ, integral_unitUniform_one_sub_two_mul, probReal_univ]
    ring
  rw [Set.univ_prod_univ] at hreal
  have htop : fgmMeasure θ Set.univ ≠ ⊤ := by
    rw [fgmMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    change (∫⁻ p, ENNReal.ofReal (fgmDensity θ p) ∂(unitUniformMeasure.prod
      unitUniformMeasure)) ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fgmDensity θ hθ)
      (ae_fgmDensity_nonneg hθ)]
    exact ENNReal.ofReal_ne_top
  rw [← ofReal_measureReal htop, hreal, ENNReal.ofReal_one]

/-- The first marginal of `fgmMeasure θ` is `unitUniformMeasure`. -/
theorem fst_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgmMeasure θ).fst = unitUniformMeasure := by
  have hprob : IsProbabilityMeasure (fgmMeasure θ) := isProbabilityMeasure_fgmMeasure hθ
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic x = Set.Iic x ×ˢ Set.univ := by ext p; simp
  rw [Measure.fst, map_measureReal_apply measurable_fst measurableSet_Iic, hpre,
    integral_prod_fgmDensity_rect θ hθ (Set.Iic x) Set.univ measurableSet_Iic MeasurableSet.univ,
    setIntegral_univ, integral_unitUniform_one_sub_two_mul, probReal_univ]
  ring

/-- The second marginal of `fgmMeasure θ` is `unitUniformMeasure`. -/
theorem snd_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgmMeasure θ).snd = unitUniformMeasure := by
  have hprob : IsProbabilityMeasure (fgmMeasure θ) := isProbabilityMeasure_fgmMeasure hθ
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Iic y = Set.univ ×ˢ Set.Iic y := by ext p; simp
  rw [Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iic, hpre,
    integral_prod_fgmDensity_rect θ hθ Set.univ (Set.Iic y) MeasurableSet.univ measurableSet_Iic,
    setIntegral_univ, integral_unitUniform_one_sub_two_mul, probReal_univ]
  ring

/-- The first marginal of `fgmMeasure θ` is atom-free. -/
theorem nullSingletonClass_fst_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (fgmMeasure θ).fst := by
  rw [fst_fgmMeasure hθ]
  infer_instance

/-- The second marginal of `fgmMeasure θ` is atom-free. -/
theorem nullSingletonClass_snd_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (fgmMeasure θ).snd := by
  rw [snd_fgmMeasure hθ]
  infer_instance

/-- The joint CDF of `fgmMeasure θ` equals `(Copula.fgm θ hθ).cdf` everywhere on `ℝ × ℝ`. -/
theorem jointCdf_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (x y : ℝ) :
    jointCdf (fgmMeasure θ) x y = (Copula.fgm θ hθ).cdf x y := by
  rw [jointCdf_def,
    integral_prod_fgmDensity_rect θ hθ (Set.Iic x) (Set.Iic y) measurableSet_Iic measurableSet_Iic,
    measureReal_Iic_unitUniformMeasure, measureReal_Iic_unitUniformMeasure,
    setIntegral_Iic_unitUniform_one_sub_two_mul, setIntegral_Iic_unitUniform_one_sub_two_mul,
    Copula.cdf_def, Copula.fgm_apply]
  have hpx : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = max 0 (min x 1) := by
    rw [Set.coe_projIcc, min_comm]
  have hpy : (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) = max 0 (min y 1) := by
    rw [Set.coe_projIcc, min_comm]
  rw [hpx, hpy]
  ring

/-- Extracting Sklar's copula from `fgmMeasure θ` recovers `Copula.fgm θ hθ`. -/
theorem sklarCopula_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    [IsProbabilityMeasure (fgmMeasure θ)]
    [NullSingletonClass (fgmMeasure θ).fst]
    [NullSingletonClass (fgmMeasure θ).snd] :
    sklarCopula (fgmMeasure θ) = Copula.fgm θ hθ := by
  symm
  refine eq_sklarCopula_of_jointCdf_eq (fgmMeasure θ) fun x y ↦ ?_
  rw [jointCdf_fgmMeasure hθ, fst_fgmMeasure hθ, snd_fgmMeasure hθ,
    cdfUnit_unitUniformMeasure, cdfUnit_unitUniformMeasure, Copula.cdf_def]

private lemma integral_unitUniform_linear :
    ∫ u, u ∂unitUniformMeasure = 1 / 2 := by
  have h := integral_unitUniform_eq_sub (fun t : ℝ ↦ t ^ 2 / 2) id (by fun_prop) fun x ↦ by
    simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  simpa using h

private lemma integral_unitUniform_id_mul_one_sub_two_mul :
    ∫ u, u * (1 - 2 * u) ∂unitUniformMeasure = -1 / 6 := by
  let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - 2 * t ^ 3 / 3
  have h := integral_unitUniform_eq_sub F (fun u ↦ u * (1 - 2 * u)) (by fun_prop) fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 / 3) (2 * x ^ 2) x := by
      simpa using (((hasDerivAt_pow 3 x).const_mul 2).div_const 3).congr_deriv (by ring)
    exact (h2.fun_sub h3).congr_deriv (by ring)
  rw [h]
  dsimp [F]
  norm_num

private lemma integral_unitUniform_id_mul_one_sub :
    ∫ u, u * (1 - u) ∂unitUniformMeasure = 1 / 6 := by
  let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t ^ 3 / 3
  have h := integral_unitUniform_eq_sub F (fun u ↦ u * (1 - u)) (by fun_prop) fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      simpa using ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    exact (h2.fun_sub h3).congr_deriv (by ring)
  rw [h]
  dsimp [F]
  norm_num

private lemma integral_unitUniform_cubic_zero :
    ∫ u, u * (1 - u) * (1 - 2 * u) ∂unitUniformMeasure = 0 := by
  let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t ^ 3 + t ^ 4 / 2
  have h := integral_unitUniform_eq_sub F (fun u ↦ u * (1 - u) * (1 - 2 * u)) (by fun_prop)
      fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 2) (2 * x ^ 3) x := by
      simpa using ((hasDerivAt_pow 4 x).div_const 2).congr_deriv (by ring)
    exact ((h2.fun_sub h3).fun_add h4).congr_deriv (by ring)
  rw [h]
  dsimp [F]
  norm_num

private lemma kendallTau_fgmMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    kendallTau (fgmMeasure θ) = 2 * θ / 9 := by
  have hprob : IsProbabilityMeasure (fgmMeasure θ) := isProbabilityMeasure_fgmMeasure hθ
  have hfst : NullSingletonClass (fgmMeasure θ).fst := nullSingletonClass_fst_fgmMeasure hθ
  have hsnd : NullSingletonClass (fgmMeasure θ).snd := nullSingletonClass_snd_fgmMeasure hθ
  let U := unitUniformMeasure
  rw [kendallTau_eq_four_mul_integral_jointCdf_sub_one (fgmMeasure θ)]
  simp_rw [jointCdf_fgmMeasure hθ]
  have hfgm_int : (∫ p : ℝ × ℝ, (Copula.fgm θ hθ).cdf p.1 p.2 ∂(fgmMeasure θ)) =
      ∫ p : ℝ × ℝ, fgmDensity θ p * (Copula.fgm θ hθ).cdf p.1 p.2 ∂(U.prod U) := by
    rw [fgmMeasure_def]
    exact TauCeti.Probability.integral_withDensity_ofReal
      (continuous_fgmDensity θ).aemeasurable
      (ae_fgmDensity_nonneg hθ) (fun p ↦ (Copula.fgm θ hθ).cdf p.1 p.2)
  have hae_poly : (fun p : ℝ × ℝ ↦ fgmDensity θ p * (Copula.fgm θ hθ).cdf p.1 p.2) =ᵐ[U.prod U]
      fun p : ℝ × ℝ ↦ p.1 * p.2 +
        (θ * (p.1 * (1 - 2 * p.1))) * (p.2 * (1 - 2 * p.2)) +
        ((θ * (p.1 * (1 - p.1))) * (p.2 * (1 - p.2)) +
        (θ ^ 2 * (p.1 * (1 - p.1) * (1 - 2 * p.1))) * (p.2 * (1 - p.2) * (1 - 2 * p.2))) := by
    filter_upwards [ae_mem_Icc_unitUniform_prod] with p hp
    rw [fgm_cdf_eq hθ hp.1 hp.2]
    dsimp [fgmDensity]
    ring
  have hint_c : ∀ f : ℝ → ℝ, Continuous f → Integrable f U := fun f hf ↦ by
    change Integrable f unitUniformMeasure
    rw [unitUniformMeasure_def]
    exact hf.continuousOn.integrableOn_Icc
  have hi1 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (U.prod U) :=
    (hint_c id continuous_id).mul_prod (hint_c id continuous_id)
  have hi2 : Integrable (fun p : ℝ × ℝ ↦
      (θ * (p.1 * (1 - 2 * p.1))) * (p.2 * (1 - 2 * p.2))) (U.prod U) :=
    (hint_c (fun u ↦ θ * (u * (1 - 2 * u))) (by fun_prop)).mul_prod
      (hint_c (fun v ↦ v * (1 - 2 * v)) (by fun_prop))
  have hi3 : Integrable (fun p : ℝ × ℝ ↦
      (θ * (p.1 * (1 - p.1))) * (p.2 * (1 - p.2))) (U.prod U) :=
    (hint_c (fun u ↦ θ * (u * (1 - u))) (by fun_prop)).mul_prod
      (hint_c (fun v ↦ v * (1 - v)) (by fun_prop))
  have hi4 : Integrable (fun p : ℝ × ℝ ↦
      (θ ^ 2 * (p.1 * (1 - p.1) * (1 - 2 * p.1))) *
        (p.2 * (1 - p.2) * (1 - 2 * p.2))) (U.prod U) :=
    (hint_c (fun u ↦ θ ^ 2 * (u * (1 - u) * (1 - 2 * u))) (by fun_prop)).mul_prod
      (hint_c (fun v ↦ v * (1 - v) * (1 - 2 * v)) (by fun_prop))
  have hadd1 := integral_add (hi1.add hi2) (hi3.add hi4)
  have hadd2 := integral_add hi1 hi2
  have hadd3 := integral_add hi3 hi4
  simp only [Pi.add_apply] at hadd1 hadd2 hadd3
  rw [hfgm_int, integral_congr_ae hae_poly, hadd1, hadd2, hadd3,
    integral_prod_mul (μ := U) (ν := U) (fun u ↦ u) (fun v ↦ v),
    integral_prod_mul (μ := U) (ν := U) (fun u ↦ θ * (u * (1 - 2 * u))) (fun v ↦ v * (1 - 2 * v)),
    integral_prod_mul (μ := U) (ν := U) (fun u ↦ θ * (u * (1 - u))) (fun v ↦ v * (1 - v)),
    integral_prod_mul (μ := U) (ν := U) (fun u ↦ θ ^ 2 * (u * (1 - u) * (1 - 2 * u)))
      (fun v ↦ v * (1 - v) * (1 - 2 * v)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  change 4 * ((∫ u, u ∂U) * (∫ v, v ∂U) + _ + (_ + _)) - 1 = 2 * θ / 9
  dsimp only [U]
  rw [integral_unitUniform_linear, integral_unitUniform_id_mul_one_sub_two_mul,
    integral_unitUniform_id_mul_one_sub, integral_unitUniform_cubic_zero]
  ring

/-- **Kendall's tau of any FGM Sklar copula law**: for any bivariate probability measure `π` on
`ℝ × ℝ` with atomless marginals and `sklarCopula π = Copula.fgm θ hθ`,
`kendallTau π = 2 * θ / 9`. -/
theorem kendallTau_of_sklarCopula_fgm (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hcop : sklarCopula π = Copula.fgm θ hθ) :
    kendallTau π = 2 * θ / 9 := by
  have hprob : IsProbabilityMeasure (fgmMeasure θ) := isProbabilityMeasure_fgmMeasure hθ
  have hfst : NullSingletonClass (fgmMeasure θ).fst := nullSingletonClass_fst_fgmMeasure hθ
  have hsnd : NullSingletonClass (fgmMeasure θ).snd := nullSingletonClass_snd_fgmMeasure hθ
  rw [eq_kendallTau_of_sklarCopula_eq (hcop.trans (sklarCopula_fgmMeasure hθ).symm),
    kendallTau_fgmMeasure hθ]

/-- For `θ ∈ [-1, 1]`, Kendall's tau of any atomless-marginal planar law with FGM Sklar copula
lies in `[-2 / 9, 2 / 9]`. -/
theorem kendallTau_fgm_mem_Icc (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hcop : sklarCopula π = Copula.fgm θ hθ) :
    kendallTau π ∈ Set.Icc (-2 / 9 : ℝ) (2 / 9) := by
  rw [kendallTau_of_sklarCopula_fgm π hθ hcop]
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-! ### 3. Survival Evaluation, Partial Derivative, and Slice Concavity/Convexity -/

/-- **FGM survival copula evaluation** (Eq. (4.5)): for `θ ∈ [-1, 1]` and `s, t ∈ [0, 1]`,
`(Copula.fgm θ hθ).survival.cdf (1 - s) (1 - t) = (1 - s) * (1 - t) * (s * t * θ + 1)`. -/
theorem fgm_survival_one_sub {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Copula.fgm θ hθ).survival.cdf (1 - s) (1 - t) =
      (1 - s) * (1 - t) * (s * t * θ + 1) := by
  rw [copula_survival_cdf_one_sub (Copula.fgm θ hθ) hs ht, fgm_cdf_eq hθ hs ht]
  ring

private lemma fgm_den_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < s * t * θ + 1 := by
  have hst_lt : s * t < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hst_nn : 0 ≤ s * t := mul_nonneg hs.1.le ht.1.le
  have habs : |s * t * θ| < 1 := by
    rw [abs_mul, abs_of_nonneg hst_nn]
    calc s * t * |θ|
        ≤ s * t * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hθ) hst_nn
      _ = s * t := mul_one _
      _ < 1 := hst_lt
  linarith [(abs_lt.mp habs).1]

/-- Strict positivity of `(Copula.fgm θ hθ).survival.cdf (1 - s) (1 - t)` for
`(s, t) ∈ (0, 1) × (0, 1)` and `θ ∈ [-1, 1]`. -/
theorem fgm_survival_one_sub_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (Copula.fgm θ hθ).survival.cdf (1 - s) (1 - t) := by
  rw [fgm_survival_one_sub hθ (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht)]
  exact mul_pos (mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)) (fgm_den_pos hθ hs ht)

/-- First-coordinate partial derivative of `(Copula.fgm θ hθ).cdf` on `(0, 1) × [0, 1]`:
`∂_u C_θ(u, t) = t + θ t (1 - 2u)(1 - t)`, with complement
`1 - ∂_u C_θ(u, t) = (1 - t)(2 t u θ - t θ + 1)`. -/
theorem hasDerivAt_fgm_cdf_left {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {u t : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ (Copula.fgm θ hθ).cdf x t)
      (t + θ * t * (1 - 2 * u) * (1 - t)) u := by
  let g : ℝ → ℝ := fun x ↦ x * t + θ * x * t * (1 - x) * (1 - t)
  have h1 : HasDerivAt (fun x : ℝ ↦ x * t) t u := by
    simpa using (hasDerivAt_id' u).mul_const t
  have h2 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    exact ((hasDerivAt_id' u).mul hsub).congr_deriv (by ring)
  have h3 : HasDerivAt g (t + θ * t * (1 - 2 * u) * (1 - t)) u := by
    have hmul : HasDerivAt (fun x : ℝ ↦ θ * t * (1 - t) * (x * (1 - x)))
        (θ * t * (1 - t) * (1 - 2 * u)) u := h2.const_mul (θ * t * (1 - t))
    have hadd := h1.fun_add hmul
    convert hadd using 1
    · ext x; dsimp [g]; ring
    · ring
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
  exact fgm_cdf_eq hθ (Set.Ioo_subset_Icc_self hx) ht

private lemma fgm_cdf_convex_comb_diff (θ t x y a b : ℝ) (hab : a + b = 1) :
    ((a * x + b * y) * t + θ * (a * x + b * y) * t * (1 - (a * x + b * y)) * (1 - t)) -
      (a * (x * t + θ * x * t * (1 - x) * (1 - t)) +
        b * (y * t + θ * y * t * (1 - y) * (1 - t))) =
      θ * t * (1 - t) * a * b * (x - y) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- For `θ ≥ 0` and `t ∈ [0, 1]`, the slice `u ↦ (Copula.fgm θ hθ).cdf u t` is concave on
`[0, 1]`. -/
theorem concaveOn_fgm_cdf_left {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ₀ : 0 ≤ θ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u ↦ (Copula.fgm θ hθ).cdf u t) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul, fgm_cdf_eq hθ hx ht, fgm_cdf_eq hθ hy ht, fgm_cdf_eq hθ hxy ht]
  have hid := fgm_cdf_convex_comb_diff θ t x y a b hab
  have hnn : 0 ≤ θ * t * (1 - t) * a * b * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ₀ ht.1) (sub_nonneg.mpr ht.2)) ha)
      hb) (sq_nonneg _)
  linarith

/-- For `θ ≤ 0` and `t ∈ [0, 1]`, the slice `u ↦ (Copula.fgm θ hθ).cdf u t` is convex on
`[0, 1]`. -/
theorem convexOn_fgm_cdf_left {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ₀ : θ ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u ↦ (Copula.fgm θ hθ).cdf u t) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul, fgm_cdf_eq hθ hx ht, fgm_cdf_eq hθ hy ht, fgm_cdf_eq hθ hxy ht]
  have hid := fgm_cdf_convex_comb_diff θ t x y a b hab
  have hnp : θ * t * (1 - t) * a * b * (x - y) ^ 2 ≤ 0 := by
    have h1 : 0 ≤ (-θ) * t * (1 - t) * a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hθ₀) ht.1)
        (sub_nonneg.mpr ht.2)) ha) hb) (sq_nonneg _)
    linarith
  linarith

/-! ### 4. Exact FGM CCTE Formula (Eq. (4.6)) and CTE Comparisons -/

/-- **Conditional Tail Expectation of Pareto Type I** (Eq. (4.3)): for `1 < α`,
`P.map X = paretoMeasure 1 α`, and `s ∈ (0, 1)`,
`rvCte P s X = α * (1 - s) ^ (-1 / α) / (α - 1)`. -/
theorem rvCte_paretoMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {α : ℝ} (hα : 1 < α) (hmap : P.map X = paretoMeasure 1 α)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rvCte P s X = α * (1 - s) ^ (-1 / α) / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hno : NullSingletonClass (P.map X) := hmap ▸ nullSingletonClass_paretoMeasure 1 α
  have hint : Integrable X P :=
    (integrable_map_measure aestronglyMeasurable_id hX).mp
      (hmap ▸ (TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos hα0).mpr hα)
  rw [rvCte_eq_rvExpectedShortfall hint hno hs, rvExpectedShortfall_apply, hmap,
    expectedShortfall_paretoMeasure hα hs]

/-- **Conditional Tail Expectation of Lomax**: for `1 < α`, `P.map X = lomaxMeasure α`, and
`s ∈ (0, 1)`, `rvCte P s X = α * (1 - s) ^ (-1 / α) / (α - 1) - 1`. -/
theorem rvCte_lomaxMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {α : ℝ} (hα : 1 < α) (hmap : P.map X = lomaxMeasure α)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rvCte P s X = α * (1 - s) ^ (-1 / α) / (α - 1) - 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hno : NullSingletonClass (P.map X) := hmap ▸ nullSingletonClass_lomaxMeasure α
  have hint : Integrable X P :=
    (integrable_map_measure aestronglyMeasurable_id hX).mp
      (hmap ▸ (integrable_id_lomaxMeasure_iff hα0).mpr hα)
  rw [rvCte_eq_rvExpectedShortfall hint hno hs, rvExpectedShortfall_apply, hmap,
    expectedShortfall_lomaxMeasure hα hs]

private lemma integrableOn_one_sub_rpow_neg_div {α : ℝ} (hα : 1 < α) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-1 / α)) (Set.Ioo s 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hprob : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure one_pos hα0
  have hint_q : IntegrableOn (paretoMeasure 1 α).quantile (Set.Ioo s 1) :=
    ((Measure.integrableOn_quantile_iff (paretoMeasure 1 α)).mpr
      ((TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos hα0).mpr hα)).mono_set
      (Set.Ioo_subset_Ioo_left hs.1.le)
  refine hint_q.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  rw [TauCeti.Probability.quantile_paretoMeasure one_pos hα0 ⟨hs.1.trans hu.1, hu.2⟩, one_mul]

private lemma setIntegral_one_sub_rpow_neg_div {α : ℝ} (hα : 1 < α) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ u in Set.Ioo s 1, (1 - u) ^ (-1 / α)) =
      (1 - s) * (α * (1 - s) ^ (-1 / α) / (α - 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hes := expectedShortfall_paretoMeasure hα hs
  rw [expectedShortfall_apply] at hes
  have hq : (∫ u in Set.Ioo s 1, (paretoMeasure 1 α).quantile u) =
      ∫ u in Set.Ioo s 1, (1 - u) ^ (-1 / α) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [TauCeti.Probability.quantile_paretoMeasure one_pos hα0 ⟨hs.1.trans hu.1, hu.2⟩, one_mul]
  rw [hq] at hes
  calc (∫ u in Set.Ioo s 1, (1 - u) ^ (-1 / α))
      = (1 - s) * ((1 - s)⁻¹ * ∫ u in Set.Ioo s 1, (1 - u) ^ (-1 / α)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h1s_ne, one_mul]
    _ = (1 - s) * (α * (1 - s) ^ (-1 / α) / (α - 1)) := by rw [hes]

private lemma setIntegral_one_sub_rpow_one_sub_div {α : ℝ} (hα : 1 < α) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ u in Set.Ioo s 1, (1 - u) ^ (1 - 1 / α)) =
      (α / (2 * α - 1)) * (1 - s) ^ 2 * (1 - s) ^ (-1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have h2α_pos : 0 < 2 * α - 1 := by linarith
  have hp : 0 < 2 - 1 / α := by
    have : 1 / α < 1 := (div_lt_one hα0).mpr hα
    linarith
  let G : ℝ → ℝ := fun t ↦ -(α / (2 * α - 1)) * (1 - t) ^ (2 - 1 / α)
  have h_cont : ContinuousOn G (Set.Icc s 1) :=
    continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp.le)
  have h_prim : ∀ u ∈ Set.Ioo s 1, HasDerivAt G ((1 - u) ^ (1 - 1 / α)) u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 - 1 / α))
        ((2 - 1 / α) * (1 - u) ^ ((2 - 1 / α) - 1) * (-1)) u :=
      (hd1.rpow_const (p := 2 - 1 / α) (Or.inl h1u.ne')).congr_deriv (by ring)
    have h21 : 2 - 1 / α = (2 * α - 1) / α := by
      conv_rhs => rw [sub_div, mul_div_cancel_right₀ _ hα0.ne']
    exact (hd2.const_mul (-(α / (2 * α - 1)))).congr_deriv (by
      rw [show (2 - 1 / α) - 1 = 1 - 1 / α by ring]
      calc -(α / (2 * α - 1)) * ((2 - 1 / α) * (1 - u) ^ (1 - 1 / α) * -1)
          = (α / (2 * α - 1)) * ((2 * α - 1) / α) * (1 - u) ^ (1 - 1 / α) := by
            rw [h21]; ring
        _ = (α * (2 * α - 1)) / ((2 * α - 1) * α) * (1 - u) ^ (1 - 1 / α) := by
            rw [div_mul_div_comm]
        _ = 1 * (1 - u) ^ (1 - 1 / α) := by
            rw [mul_comm (2 * α - 1) α, div_self (mul_ne_zero hα0.ne' h2α_pos.ne')]
        _ = (1 - u) ^ (1 - 1 / α) := one_mul _)
  have h_nn : ∀ u ∈ Set.Ioo s 1, 0 ≤ (1 - u) ^ (1 - 1 / α) := fun u hu ↦
    Real.rpow_nonneg (sub_pos.mpr hu.2).le _
  have hftc : (∫ u in s..1, (1 - u) ^ (1 - 1 / α)) = G 1 - G s :=
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      hs.2.le h_cont h_prim h_nn
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le, hftc]
  dsimp only [G]
  rw [sub_self, Real.zero_rpow hp.ne', mul_zero, zero_sub, neg_mul, neg_neg,
    show (2 : ℝ) - 1 / α = 2 + (-1 / α) by ring, Real.rpow_add h1s_pos, Real.rpow_two]
  ring

private lemma fgm_pareto_numerator_eq {α : ℝ} (hα : 1 < α) {s t θ : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ u in Set.Ioo s 1, (1 - u) ^ (-1 / α) * ((1 - t) * (2 * t * u * θ - t * θ + 1))) =
      (1 - s) * (1 - t) *
        (α * (2 * α + t * θ - 2 * s * t * θ + 2 * s * t * α * θ - 1) /
          (2 * α ^ 2 - 3 * α + 1)) * (1 - s) ^ (-1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1_ne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h2α_ne : 2 * α - 1 ≠ 0 := by linarith
  have hp1 : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have hint1 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-1 / α)) (Set.Ioo s 1) :=
    integrableOn_one_sub_rpow_neg_div hα hs
  have hint2 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (1 - 1 / α)) (Set.Ioo s 1) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr hp1.le).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hcongr : EqOn (fun u : ℝ ↦ (1 - u) ^ (-1 / α) * ((1 - t) * (2 * t * u * θ - t * θ + 1)))
      (fun u : ℝ ↦ ((1 - t) * (1 + t * θ)) * (1 - u) ^ (-1 / α) -
        (2 * t * θ * (1 - t)) * (1 - u) ^ (1 - 1 / α)) (Set.Ioo s 1) := fun u hu ↦ by
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow : (1 - u) ^ (-1 / α) * (1 - u) = (1 - u) ^ (1 - 1 / α) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 - u)]
      rw [← Real.rpow_add h1u, show (-1 / α) + 1 = 1 - 1 / α by ring]
    calc (1 - u) ^ (-1 / α) * ((1 - t) * (2 * t * u * θ - t * θ + 1))
        = ((1 - t) * (1 + t * θ)) * (1 - u) ^ (-1 / α) -
            (2 * t * θ * (1 - t)) * ((1 - u) ^ (-1 / α) * (1 - u)) := by ring
      _ = ((1 - t) * (1 + t * θ)) * (1 - u) ^ (-1 / α) -
            (2 * t * θ * (1 - t)) * (1 - u) ^ (1 - 1 / α) := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul]
  change ((1 - t) * (1 + t * θ)) * (∫ u in Set.Ioo s 1, (1 - u) ^ (-1 / α)) -
      (2 * t * θ * (1 - t)) * (∫ u in Set.Ioo s 1, (1 - u) ^ (1 - 1 / α)) = _
  rw [setIntegral_one_sub_rpow_neg_div hα hs, setIntegral_one_sub_rpow_one_sub_div hα hs,
    show 2 * α ^ 2 - 3 * α + 1 = (2 * α - 1) * (α - 1) by ring]
  have hL1 : ((1 - t) * (1 + t * θ)) * ((1 - s) * (α * (1 - s) ^ (-1 / α) / (α - 1))) =
      ((1 - t) * (1 + t * θ) * (1 - s) * α * (1 - s) ^ (-1 / α)) / (α - 1) := by ring
  have hL2 : (2 * t * θ * (1 - t)) * ((α / (2 * α - 1)) * (1 - s) ^ 2 * (1 - s) ^ (-1 / α)) =
      (2 * t * θ * (1 - t) * α * (1 - s) ^ 2 * (1 - s) ^ (-1 / α)) / (2 * α - 1) := by ring
  have hR : (1 - s) * (1 - t) *
        (α * (2 * α + t * θ - 2 * s * t * θ + 2 * s * t * α * θ - 1) /
          ((2 * α - 1) * (α - 1))) * (1 - s) ^ (-1 / α) =
      ((1 - s) * (1 - t) * α * (2 * α + t * θ - 2 * s * t * θ + 2 * s * t * α * θ - 1) *
        (1 - s) ^ (-1 / α)) / ((2 * α - 1) * (α - 1)) := by ring
  rw [hL1, hL2, hR, div_sub_div _ _ hα1_ne h2α_ne, mul_comm (α - 1) (2 * α - 1)]
  congr 1
  ring

/-- **FGM CCTE formula for Pareto Type I target marginal** (Eq. (4.6)): for `1 < α`,
`P.map X₁ = paretoMeasure 1 α`, atom-free `P.map X₂`, `s, t ∈ (0, 1)`, and `θ ∈ [-1, 1]`,
`copulaCondTailExpFun P s t X₁ X₂` equals
`(α * (2α + tθ - 2stθ + 2stαθ - 1) / ((2α² - 3α + 1)(stθ + 1))) * (1 - s)^(-1/α)`. -/
theorem copulaCondTailExpFun_fgm_pareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₂ : NullSingletonClass (P.map X₂))
    {α : ℝ} (hα : 1 < α) (hmap₁ : P.map X₁ = paretoMeasure 1 α)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.fgm θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ =
      (α * (2 * α + t * θ - 2 * s * t * θ + 2 * s * t * α * θ - 1) /
        ((2 * α ^ 2 - 3 * α + 1) * (s * t * θ + 1))) * (1 - s) ^ (-1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hno₁ : NullSingletonClass (P.map X₁) := hmap₁ ▸ nullSingletonClass_paretoMeasure 1 α
  have hint₁ : Integrable X₁ P :=
    (integrable_map_measure aestronglyMeasurable_id hX₁).mp
      (hmap₁ ▸ (TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos hα0).mpr hα)
  have hsurv := fgm_survival_one_sub_pos hθ hs ht
  let Cu : ℝ → ℝ := fun u ↦ t + θ * t * (1 - 2 * u) * (1 - t)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ (Copula.fgm θ hθ).cdf x t) (Cu u) u := fun u hu ↦
    hasDerivAt_fgm_cdf_left hθ hu (Set.Ioo_subset_Icc_self ht)
  rw [copulaCondTailExpFun_eq_integral_deriv_of_forall hint₁ hX₂ hno₁ hno₂ hs ht hC hsurv hderiv]
  have hcongr : EqOn (fun u ↦ (P.map X₁).quantile u * (1 - Cu u))
      (fun u ↦ (1 - u) ^ (-1 / α) * ((1 - t) * (2 * t * u * θ - t * θ + 1)))
      (Set.Ioo s 1) := fun u hu ↦ by
    dsimp only
    rw [hmap₁, TauCeti.Probability.quantile_paretoMeasure one_pos hα0 ⟨hs.1.trans hu.1, hu.2⟩,
      one_mul]
    dsimp [Cu]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, fgm_pareto_numerator_eq hα hs,
    fgm_survival_one_sub hθ (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht)]
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have h1t_ne : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hden_ne : s * t * θ + 1 ≠ 0 := (fgm_den_pos hθ hs ht).ne'
  have hquad_ne : 2 * α ^ 2 - 3 * α + 1 ≠ 0 := by nlinarith
  field_simp [h1s_ne, h1t_ne, hden_ne, hquad_ne]

/-- **FGM CCTE formula for Lomax target marginal**: for `1 < α`, `P.map X₁ = lomaxMeasure α`,
atom-free `P.map X₂`, `s, t ∈ (0, 1)`, and `θ ∈ [-1, 1]`, `copulaCondTailExpFun P s t X₁ X₂`
equals the `- 1` shifted form of Eq. (4.6). -/
theorem copulaCondTailExpFun_fgm_lomax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₂ : NullSingletonClass (P.map X₂))
    {α : ℝ} (hα : 1 < α) (hmap₁ : P.map X₁ = lomaxMeasure α)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.fgm θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ =
      (α * (2 * α + t * θ - 2 * s * t * θ + 2 * s * t * α * θ - 1) /
        ((2 * α ^ 2 - 3 * α + 1) * (s * t * θ + 1))) * (1 - s) ^ (-1 / α) - 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hno₁ : NullSingletonClass (P.map X₁) := hmap₁ ▸ nullSingletonClass_lomaxMeasure α
  have hint₁ : Integrable X₁ P :=
    (integrable_map_measure aestronglyMeasurable_id hX₁).mp
      (hmap₁ ▸ (integrable_id_lomaxMeasure_iff hα0).mpr hα)
  have hsurv := fgm_survival_one_sub_pos hθ hs ht
  let Cu : ℝ → ℝ := fun u ↦ t + θ * t * (1 - 2 * u) * (1 - t)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ (Copula.fgm θ hθ).cdf x t) (Cu u) u := fun u hu ↦
    hasDerivAt_fgm_cdf_left hθ hu (Set.Ioo_subset_Icc_self ht)
  rw [copulaCondTailExpFun_eq_integral_deriv_of_forall hint₁ hX₂ hno₁ hno₂ hs ht hC hsurv hderiv]
  have hp1 : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have hint_p1 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-1 / α)) (Set.Ioo s 1) :=
    integrableOn_one_sub_rpow_neg_div hα hs
  have hint_p2 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (1 - 1 / α)) (Set.Ioo s 1) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr hp1.le).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_num : IntegrableOn
      (fun u : ℝ ↦ (1 - u) ^ (-1 / α) * ((1 - t) * (2 * t * u * θ - t * θ + 1)))
      (Set.Ioo s 1) := by
    refine Integrable.congr ((hint_p1.const_mul ((1 - t) * (1 + t * θ))).sub
      (hint_p2.const_mul (2 * t * θ * (1 - t)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow : (1 - u) ^ (-1 / α) * (1 - u) = (1 - u) ^ (1 - 1 / α) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 - u)]
      rw [← Real.rpow_add h1u, show (-1 / α) + 1 = 1 - 1 / α by ring]
    calc ((1 - t) * (1 + t * θ)) * (1 - u) ^ (-1 / α) -
          (2 * t * θ * (1 - t)) * (1 - u) ^ (1 - 1 / α)
        = ((1 - t) * (1 + t * θ)) * (1 - u) ^ (-1 / α) -
            (2 * t * θ * (1 - t)) * ((1 - u) ^ (-1 / α) * (1 - u)) := by rw [hpow]
      _ = (1 - u) ^ (-1 / α) * ((1 - t) * (2 * t * u * θ - t * θ + 1)) := by ring
  have htail_cont : Continuous (fun u : ℝ ↦ (1 - t) * (2 * t * u * θ - t * θ + 1)) := by fun_prop
  have hint_tail : IntegrableOn
      (fun u : ℝ ↦ (1 - t) * (2 * t * u * θ - t * θ + 1)) (Set.Ioo s 1) :=
    (htail_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have htail_int : (∫ u in Set.Ioo s 1, (1 - t) * (2 * t * u * θ - t * θ + 1)) =
      (1 - s) * (1 - t) * (s * t * θ + 1) := by
    let H : ℝ → ℝ := fun u ↦ (1 - t) * (t * θ * u ^ 2 - t * θ * u + u)
    have hH : ∀ u, HasDerivAt H ((1 - t) * (2 * t * u * θ - t * θ + 1)) u := fun u ↦ by
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa [pow_one] using hasDerivAt_pow 2 u
      have hsub := ((h2.const_mul (t * θ)).fun_sub ((hasDerivAt_id' u).const_mul (t * θ))).fun_add
        (hasDerivAt_id' u)
      exact (hsub.const_mul (1 - t)).congr_deriv (by ring)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH u)
        (htail_cont.intervalIntegrable s 1)]
    dsimp [H]
    ring
  have hcongr : EqOn (fun u ↦ (P.map X₁).quantile u * (1 - Cu u))
      (fun u ↦ (1 - u) ^ (-1 / α) * ((1 - t) * (2 * t * u * θ - t * θ + 1)) -
        (1 - t) * (2 * t * u * θ - t * θ + 1)) (Set.Ioo s 1) := fun u hu ↦ by
    dsimp only
    rw [hmap₁, quantile_lomaxMeasure hα0 ⟨hs.1.trans hu.1, hu.2⟩]
    dsimp [Cu]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_sub hint_num hint_tail,
    fgm_pareto_numerator_eq hα hs, htail_int,
    fgm_survival_one_sub hθ (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht)]
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have h1t_ne : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hden_ne : s * t * θ + 1 ≠ 0 := (fgm_den_pos hθ hs ht).ne'
  have hquad_ne : 2 * α ^ 2 - 3 * α + 1 ≠ 0 := by nlinarith
  field_simp [h1s_ne, h1t_ne, hden_ne, hquad_ne]

/-- **Positively dependent FGM inequality**: for `θ ∈ [0, 1]`, `s, t ∈ (0, 1)`, and integrable
`X₁` with atomless marginals under an FGM copula, `rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂`.
-/
theorem rvCte_le_copulaCondTailExpFun_fgm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₁ : NullSingletonClass (P.map X₁))
    (hno₂ : NullSingletonClass (P.map X₂)) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ₀ : 0 ≤ θ)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.fgm θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂ :=
  rvCte_le_copulaCondTailExpFun_of_concaveOn hX₁ hX₂ hno₁ hno₂ hs ht hC
    (fgm_survival_one_sub_pos hθ hs ht)
    ⟨convex_Icc s 1, fun _ hx _ hy _ _ ha hb hab ↦
      (concaveOn_fgm_cdf_left hθ hθ₀ (Set.Ioo_subset_Icc_self ht)).2
        (Set.Icc_subset_Icc_left hs.1.le hx) (Set.Icc_subset_Icc_left hs.1.le hy) ha hb hab⟩

/-- **Negatively dependent FGM inequality**: for `θ ∈ [-1, 0]`, `s, t ∈ (0, 1)`, and integrable
`X₁` with atomless marginals under an FGM copula, `copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁`.
-/
theorem copulaCondTailExpFun_le_rvCte_fgm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₁ : NullSingletonClass (P.map X₁))
    (hno₂ : NullSingletonClass (P.map X₂)) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ₀ : θ ≤ 0)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.fgm θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁ :=
  copulaCondTailExpFun_le_rvCte_of_convexOn hX₁ hX₂ hno₁ hno₂ hs ht hC
    (fgm_survival_one_sub_pos hθ hs ht)
    ⟨convex_Icc s 1, fun _ hx _ hy _ _ ha hb hab ↦
      (convexOn_fgm_cdf_left hθ hθ₀ (Set.Ioo_subset_Icc_self ht)).2
        (Set.Icc_subset_Icc_left hs.1.le hx) (Set.Icc_subset_Icc_left hs.1.le hy) ha hb hab⟩

/-- **FGM independence collapse** (Section 4.1, lines `494–495`): at `θ = 0` with atom-free
`P.map X₂` and `t ∈ (0, 1)`, `copulaCondTailExpFun P s t X₁ X₂ = rvCte P s X₁`. -/
theorem copulaCondTailExpFun_fgm_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₂ : NullSingletonClass (P.map X₂))
    (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.fgm 0 ⟨by norm_num, by norm_num⟩).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P s t X₁ X₂ = rvCte P s X₁ := by
  have hpair : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := hX₁.prodMk hX₂
  have hprob_pair : IsProbabilityMeasure (P.map fun ω ↦ (X₁ ω, X₂ ω)) :=
    (Measure.isProbabilityMeasure_map_iff hpair).mpr inferInstance
  have hprob₁ : IsProbabilityMeasure (P.map X₁) :=
    (Measure.isProbabilityMeasure_map_iff hX₁).mpr inferInstance
  have hprob₂ : IsProbabilityMeasure (P.map X₂) :=
    (Measure.isProbabilityMeasure_map_iff hX₂).mpr inferInstance
  have hmap_prod : (P.map fun ω ↦ (X₁ ω, X₂ ω)) = (P.map X₁).prod (P.map X₂) := by
    refine eq_of_jointCdf_eq fun x y ↦ ?_
    rw [hC x y, fgm_zero, jointCdf_prod, Copula.cdf_def, Copula.indep_apply, projIcc_cdf,
      projIcc_cdf, coe_cdfUnit, coe_cdfUnit]
  have hind : X₁ ⟂ᵢ[P] X₂ := (indepFun_iff_map_prod_eq_prod_map_map hX₁ hX₂).mpr hmap_prod
  exact copulaCondTailExpFun_of_indepFun hX₁ hX₂ hno₂ hind s ht

end Papers.arxiv_1205_4345

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27),
https://arxiv.org/abs/1211.6399. Original paper copyright (c) 2012 Mostafa Hassanlou and
Hamid Vaezi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskCoefficient.HardyMultiplier
public import Papers.arxiv_1211_6399.Dvoretzky
public import Papers.arxiv_1211_6399.Weights

/-!
# Vector-Valued Weighted Hardy Spaces $H_v^p(X)$ and Weak Spaces $wH_v^p(X)$

This module formalizes the vector-valued weighted Hardy spaces $H_v^p(X)$ and their weak
counterparts $wH_v^p(X)$ for continuous, strictly positive, bounded weights
`v : Papers.arxiv_1211_6399.DiskWeight` on `Metric.ball (0 : ℂ) 1` and complex normed spaces `X`,
together with the sharp scalar and weak point-evaluation bounds when $v = |\mu|$ and the constant
and Dvoretzky polynomial test functions.

## Main declarations

* `Papers.arxiv_1211_6399.weightedRadialMean`, `Papers.arxiv_1211_6399.weightedRadialMean_one`,
  `Papers.arxiv_1211_6399.weightedRadialMean_eq_intervalIntegral`,
  `Papers.arxiv_1211_6399.HasWeightedHardyBound`: `v`-weighted radial $L^p$ means on concentric
  circles in `Metric.ball (0 : ℂ) 1` and the uniform radial-mean boundedness predicate.
* `Papers.arxiv_1211_6399.WeightedHardySpace`: the vector-valued weighted Hardy space
  $H_v^p(X)$, with `FunLike`, `@[ext]`, `mkOfDifferentiableOn`, vector space structure, normed
  space structure for `1 ≤ p` via weighted circle Minkowski (`MeasureTheory.eLpNorm_add_le`),
  `monomialSMul`, `instNontrivial`, the isometric scalar bridge
  `Papers.arxiv_1211_6399.WeightedHardySpace.toDiskHardySpace` (`norm_toDiskHardySpace`), and
  the sharp point-evaluation estimate
  `Papers.arxiv_1211_6399.WeightedHardySpace.norm_eval_le_of_hasAnalyticModulus`.
* `Papers.arxiv_1211_6399.IsWeakWeightedHardy`,
  `Papers.arxiv_1211_6399.WeakWeightedHardySpace`: the weak vector-valued weighted Hardy space
  $wH_v^p(X)$, with `scalarComp`, normed space structure for `1 ≤ p`, `monomialSMul`,
  `instNontrivial`, the sharp weak point-evaluation bound
  `Papers.arxiv_1211_6399.WeakWeightedHardySpace.norm_eval_le_of_hasAnalyticModulus`, the
  constant weighted test function `Papers.arxiv_1211_6399.WeakWeightedHardySpace.analyticRootSmul`
  (`norm_analyticRootSmul`), and the Dvoretzky polynomial test function
  `Papers.arxiv_1211_6399.WeakWeightedHardySpace.dvoretzkyTestPoly`
  (`norm_dvoretzkyTestPoly_le`).

## Source correspondence

In `main.tex` (arXiv:1211.6399v1):
- Section 1 (Introduction and Preliminaries, lines 75-85):
  `Papers.arxiv_1211_6399.weightedRadialMean`,
  `Papers.arxiv_1211_6399.WeightedHardySpace` ($H_v^p(X)$),
  `Papers.arxiv_1211_6399.WeakWeightedHardySpace` ($wH_v^p(X)$).
- Section 2: sharp interior point-evaluation bounds for $H_v^p$ and $wH_v^p(X)$
  (`Papers.arxiv_1211_6399.WeightedHardySpace.norm_eval_le_of_hasAnalyticModulus`,
  `Papers.arxiv_1211_6399.WeakWeightedHardySpace.norm_eval_le_of_hasAnalyticModulus`).
- Section 2: weighted analytic-root and Dvoretzky polynomial test
  functions (`Papers.arxiv_1211_6399.WeakWeightedHardySpace.analyticRootSmul`,
  `Papers.arxiv_1211_6399.WeakWeightedHardySpace.dvoretzkyTestPoly`,
  `Papers.arxiv_1211_6399.WeakWeightedHardySpace.norm_dvoretzkyTestPoly_le`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1211_6399

open Complex

/-! ### Section 1: Weighted Radial Means -/

section RadialMean

variable {X : Type*} [NormedAddCommGroup X]

private lemma radialPoint_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

/-- The `v`-weighted radial $p$-th mean
`∫ θ, ‖f (r * circleChar θ)‖ ^ p * v (r * circleChar θ) ∂unitCircleMeasure` of `f : ℂ → X`. -/
noncomputable def weightedRadialMean (v : DiskWeight) (p : ℝ) (f : ℂ → X) (r : ℝ) : ℝ :=
  ∫ θ : AddCircle (1 : ℝ),
    ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
      v ((r : ℂ) * PolydiscHardyCore.circleChar θ) ∂PolydiscHardyCore.unitCircleMeasure

/-- Definitional expansion of `Papers.arxiv_1211_6399.weightedRadialMean`. -/
theorem weightedRadialMean_def (v : DiskWeight) (p : ℝ) (f : ℂ → X) (r : ℝ) :
    weightedRadialMean v p f r =
      ∫ θ : AddCircle (1 : ℝ),
        ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
          v ((r : ℂ) * PolydiscHardyCore.circleChar θ) ∂PolydiscHardyCore.unitCircleMeasure := rfl

/-- Every `Papers.arxiv_1211_6399.weightedRadialMean` is nonnegative. -/
theorem weightedRadialMean_nonneg (v : DiskWeight) (p : ℝ) (f : ℂ → X) (r : ℝ) :
    0 ≤ weightedRadialMean v p f r :=
  integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v.nonneg _)

/-- For the unit weight `1 : DiskWeight` and `X = ℂ`, `weightedRadialMean` agrees with
`DiskHardySpace.radialMean` on `[0, 1)`. -/
theorem weightedRadialMean_one (p : ℝ) (f : ℂ → ℂ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightedRadialMean (1 : DiskWeight) p f r = DiskHardySpace.radialMean p f r := by
  rw [weightedRadialMean_def, DiskHardySpace.radialMean_def]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [DiskWeight.one_apply_of_mem (radialPoint_mem_ball hr.1 hr.2 θ), mul_one]

/-- Interval-integral formula for `Papers.arxiv_1211_6399.weightedRadialMean`. -/
theorem weightedRadialMean_eq_intervalIntegral (v : DiskWeight) (p : ℝ) (f : ℂ → X) (r : ℝ) :
    weightedRadialMean v p f r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p *
          v ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [weightedRadialMean_def, PolydiscHardyCore.unitCircleMeasure_def,
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0,
    zero_add]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      ‖f ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)))‖ ^ p *
        v ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))) =
      ‖f ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)))‖ ^ p *
        v ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))) := fun t ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real,
      show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
        Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring]
  simp_rw [hcomp]
  simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p *
      v ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'

/-- Uniform boundedness of the `v`-weighted radial $L^p$ means of `f : ℂ → X` on `(0, 1)`. -/
def HasWeightedHardyBound (v : DiskWeight) (p : ℝ) (f : ℂ → X) : Prop :=
  ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r ≤ M

/-- Definitional characterization of `Papers.arxiv_1211_6399.HasWeightedHardyBound`. -/
theorem hasWeightedHardyBound_iff (v : DiskWeight) (p : ℝ) (f : ℂ → X) :
    HasWeightedHardyBound v p f ↔
      ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r ≤ M := Iff.rfl

private lemma weightedRadialMean_congr_ball {v : DiskWeight} {p : ℝ} {f g : ℂ → X}
    (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightedRadialMean v p f r = weightedRadialMean v p g r := by
  rw [weightedRadialMean_def, weightedRadialMean_def]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [hfg (radialPoint_mem_ball hr.1 hr.2 θ)]

private lemma weightedRadialMean_zero_bound (v : DiskWeight) (p : ℝ) :
    HasWeightedHardyBound v p (fun _ : ℂ ↦ (0 : X)) := by
  obtain ⟨M, _, hM⟩ := v.upperBound
  refine ⟨max M 0, fun r hr ↦ ?_⟩
  rw [weightedRadialMean_def]
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖(0 : X)‖ ^ p * v ((r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
    continuous_const.mul (v.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (radialPoint_mem_ball hr.1.le hr.2))
  have hle : ∀ θ : AddCircle (1 : ℝ),
      ‖(0 : X)‖ ^ p * v ((r : ℂ) * PolydiscHardyCore.circleChar θ) ≤ max M 0 := fun θ ↦ by
    rw [norm_zero]
    by_cases hp0 : p = 0
    · subst hp0; rw [Real.rpow_zero, one_mul]
      exact (hM _ (radialPoint_mem_ball hr.1.le hr.2 θ)).trans (le_max_left _ _)
    · rw [Real.zero_rpow hp0, zero_mul]; exact le_max_right _ _
  calc ∫ θ : AddCircle (1 : ℝ), ‖(0 : X)‖ ^ p * v ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ _ : AddCircle (1 : ℝ), max M 0 ∂PolydiscHardyCore.unitCircleMeasure :=
        integral_mono (hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) hle
    _ = max M 0 := by simp [MeasureTheory.probReal_univ]

private lemma weightedRadialMean_neg_bound {v : DiskWeight} {p : ℝ} {f : ℂ → X}
    (hf : HasWeightedHardyBound v p f) : HasWeightedHardyBound v p (fun z ↦ -f z) := by
  rcases hf with ⟨M, hM⟩
  exact ⟨M, fun r hr ↦ by simpa only [weightedRadialMean_def, norm_neg] using hM r hr⟩

private lemma weightedRadialMean_smul_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (v : DiskWeight) (p : ℝ) (c : ℂ) (f : ℂ → Y) (r : ℝ) :
    weightedRadialMean v p (fun z ↦ c • f z) r = ‖c‖ ^ p * weightedRadialMean v p f r := by
  rw [weightedRadialMean_def, weightedRadialMean_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), mul_assoc]

private lemma weightedRadialMean_smul_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {v : DiskWeight} {p : ℝ} (c : ℂ) {f : ℂ → Y} (hf : HasWeightedHardyBound v p f) :
    HasWeightedHardyBound v p (fun z ↦ c • f z) := by
  rcases hf with ⟨M, hM⟩
  refine ⟨‖c‖ ^ p * M, fun r hr ↦ ?_⟩
  rw [weightedRadialMean_smul_eq]
  exact mul_le_mul_of_nonneg_left (hM r hr) (Real.rpow_nonneg (norm_nonneg c) p)

private lemma continuous_weightedRadialIntegrand {v : DiskWeight} {p : ℝ} (hp : 0 < p)
    {f : ℂ → X} (hf : ContinuousOn f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
        v ((r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
  (((hf.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (radialPoint_mem_ball hr.1 hr.2)).norm).rpow_const fun _ ↦ Or.inr hp.le).mul
    (v.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (radialPoint_mem_ball hr.1 hr.2))

private lemma eLpNorm_withDensity_eq {v : DiskWeight} {p : ℝ} (hp1 : 1 ≤ p)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {w : AddCircle (1 : ℝ) → X} (hw : Continuous w) :
    eLpNorm w (ENNReal.ofReal p)
        (PolydiscHardyCore.unitCircleMeasure.withDensity
          (fun θ ↦ ENNReal.ofReal (v ((r : ℂ) * PolydiscHardyCore.circleChar θ)))) =
      ENNReal.ofReal ((∫ θ : AddCircle (1 : ℝ),
        ‖w θ‖ ^ p * v ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let μ : Measure (AddCircle (1 : ℝ)) := PolydiscHardyCore.unitCircleMeasure.withDensity
    (fun θ ↦ ENNReal.ofReal (v ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
  have hv_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      v ((r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
    v.continuousOn.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (radialPoint_mem_ball hr.1.le hr.2)
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖w θ‖ ^ p * v ((r : ℂ) * PolydiscHardyCore.circleChar θ))
      PolydiscHardyCore.unitCircleMeasure :=
    ((hw.norm.rpow_const fun _ ↦ Or.inr hp0.le).mul hv_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hw.aestronglyMeasurable_of_compactSpace, eLpNorm', ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ θ, ‖w θ‖ₑ ^ p ∂μ =
      ENNReal.ofReal (∫ θ : AddCircle (1 : ℝ),
        ‖w θ‖ ^ p * v ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure) := by
    dsimp only [μ]
    rw [lintegral_withDensity_eq_lintegral_mul _ hv_cont.measurable.ennreal_ofReal
        (hw.eNorm.measurable.pow_const p),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v.nonneg _))]
    refine lintegral_congr fun θ ↦ ?_
    rw [Pi.mul_apply, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (v.nonneg _), mul_comm]
  rw [hlint, ← ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v.nonneg _))
    (by positivity)]

private lemma weightedRadialMean_add_rpow_le {v : DiskWeight} {p : ℝ} (hp1 : 1 ≤ p)
    {f g : ℂ → X} (hf : ContinuousOn f (ball (0 : ℂ) 1)) (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    weightedRadialMean v p (fun z ↦ f z + g z) r ^ (1 / p) ≤
      weightedRadialMean v p f r ^ (1 / p) + weightedRadialMean v p g r ^ (1 / p) := by
  let μ : Measure (AddCircle (1 : ℝ)) := PolydiscHardyCore.unitCircleMeasure.withDensity
    (fun θ ↦ ENNReal.ofReal (v ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
  let u : AddCircle (1 : ℝ) → X := fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  let w : AddCircle (1 : ℝ) → X := fun θ ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  have hc : Continuous (fun θ : AddCircle (1 : ℝ) ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ) :=
    continuous_const.mul PolydiscHardyCore.continuous_circleChar
  have hu_cont : Continuous u := hf.comp_continuous hc (radialPoint_mem_ball hr.1.le hr.2)
  have hw_cont : Continuous w := hg.comp_continuous hc (radialPoint_mem_ball hr.1.le hr.2)
  have htri := eLpNorm_add_le (f := u) (g := w) (μ := μ)
    (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1)
  rw [eLpNorm_withDensity_eq hp1 hr (hu_cont.add hw_cont), eLpNorm_withDensity_eq hp1 hr hu_cont,
    eLpNorm_withDensity_eq hp1 hr hw_cont] at htri
  have hu_nn : 0 ≤ weightedRadialMean v p f r ^ (1 / p) :=
    Real.rpow_nonneg (weightedRadialMean_nonneg v p f r) _
  have hw_nn : 0 ≤ weightedRadialMean v p g r ^ (1 / p) :=
    Real.rpow_nonneg (weightedRadialMean_nonneg v p g r) _
  change ENNReal.ofReal (weightedRadialMean v p (fun z ↦ f z + g z) r ^ (1 / p)) ≤
    ENNReal.ofReal (weightedRadialMean v p f r ^ (1 / p)) +
      ENNReal.ofReal (weightedRadialMean v p g r ^ (1 / p)) at htri
  rw [← ENNReal.ofReal_add hu_nn hw_nn] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hu_nn hw_nn)).mp htri

private lemma weightedRadialMean_add_le {v : DiskWeight} {p : ℝ} (hp1 : 1 ≤ p)
    {f g : ℂ → X} (hf : ContinuousOn f (ball (0 : ℂ) 1)) (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {Mf Mg : ℝ} (hMf : ∀ r ∈ Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r ≤ Mf)
    (hMg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, weightedRadialMean v p g r ≤ Mg) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      weightedRadialMean v p (fun z ↦ f z + g z) r ≤
        (max Mf 0 ^ (1 / p) + max Mg 0 ^ (1 / p)) ^ p := fun r hr ↦ by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h1 : weightedRadialMean v p (fun z ↦ f z + g z) r ^ (1 / p) ≤
      max Mf 0 ^ (1 / p) + max Mg 0 ^ (1 / p) :=
    (weightedRadialMean_add_rpow_le hp1 hf hg hr).trans <| add_le_add
      (Real.rpow_le_rpow (weightedRadialMean_nonneg v p f r)
        ((hMf r hr).trans (le_max_left _ _)) (by positivity))
      (Real.rpow_le_rpow (weightedRadialMean_nonneg v p g r)
        ((hMg r hr).trans (le_max_left _ _)) (by positivity))
  calc weightedRadialMean v p (fun z ↦ f z + g z) r
      = (weightedRadialMean v p (fun z ↦ f z + g z) r ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (weightedRadialMean_nonneg v p _ r), one_div_mul_cancel hp0.ne',
          Real.rpow_one]
    _ ≤ (max Mf 0 ^ (1 / p) + max Mg 0 ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg (weightedRadialMean_nonneg v p _ r) _) h1 hp0.le

private lemma weightedRadialMean_comp_monomial_bound {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedSpace ℂ X] (v : DiskWeight) {p : ℝ} (hp : 0 < p) (n : ℕ) (x : X)
    (L : X →L[ℂ] Y) (hL : ‖L‖ ≤ 1) {M : ℝ} (hM : ∀ z ∈ ball (0 : ℂ) 1, v z ≤ M)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    weightedRadialMean v p (fun z ↦ L (z ^ n • x)) r ≤ ‖x‖ ^ p * M := by
  rw [weightedRadialMean_def]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ L (z ^ n • x)) (ball (0 : ℂ) 1) :=
    L.differentiable.comp_differentiableOn ((differentiableOn_pow (𝕜 := ℂ) n).smul_const x)
  have hcont := continuous_weightedRadialIntegrand (v := v) hp hdiff.continuousOn ⟨hr.1.le, hr.2⟩
  have hle : ∀ θ : AddCircle (1 : ℝ),
      ‖L (((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ n • x)‖ ^ p *
        v ((r : ℂ) * PolydiscHardyCore.circleChar θ) ≤ ‖x‖ ^ p * M := fun θ ↦ by
    have hnorm : ‖L (((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ n • x)‖ ≤ ‖x‖ := by
      rw [map_smul, norm_smul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      calc r ^ n * ‖L x‖ ≤ 1 * (‖L‖ * ‖x‖) :=
            mul_le_mul (pow_le_one₀ hr.1.le hr.2.le) (L.le_opNorm x) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (norm_nonneg x)) zero_le_one
        _ = ‖x‖ := by ring
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hnorm hp.le)
      (hM _ (radialPoint_mem_ball hr.1.le hr.2 θ)) (v.nonneg _) (Real.rpow_nonneg (norm_nonneg x) p)
  calc ∫ θ : AddCircle (1 : ℝ),
        ‖L (((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ n • x)‖ ^ p *
          v ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ _ : AddCircle (1 : ℝ), ‖x‖ ^ p * M ∂PolydiscHardyCore.unitCircleMeasure :=
        integral_mono (hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) hle
    _ = ‖x‖ ^ p * M := by simp [MeasureTheory.probReal_univ]

end RadialMean

/-! ### Section 2: Vector-Valued Weighted Hardy Spaces $H_v^p(X)$ -/

/-- The vector-valued weighted Hardy space $H_v^p(X)$ of holomorphic functions `f : ℂ → X` on
`Metric.ball (0 : ℂ) 1` (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) whose `v`-weighted
radial $L^p$ means are uniformly bounded on `(0, 1)`. -/
structure WeightedHardySpace (v : DiskWeight) (p : ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The underlying function `ℂ → X`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → X
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Uniform boundedness of the `v`-weighted radial $L^p$ means on `(0, 1)`. -/
  bounded' : HasWeightedHardyBound v p toFun
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace WeightedHardySpace

section Core

variable {v : DiskWeight} {p : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `FunLike` instance viewing an element of `WeightedHardySpace v p X` as a function `ℂ → X`. -/
instance instFunLike : FunLike (WeightedHardySpace v p X) ℂ X where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → X) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : HasWeightedHardyBound v p f)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hb, h0⟩ : WeightedHardySpace v p X) z = f z := rfl

/-- Every element of `WeightedHardySpace v p X` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeightedHardySpace v p X) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Every element of `WeightedHardySpace v p X` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeightedHardySpace v p X) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `WeightedHardySpace v p X` has uniformly bounded `v`-weighted radial means. -/
theorem bounded (f : WeightedHardySpace v p X) : HasWeightedHardyBound v p f := f.bounded'

/-- Every element of `WeightedHardySpace v p X` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : WeightedHardySpace v p X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `WeightedHardySpace v p X` coincide iff they agree on `Metric.ball (0 : ℂ) 1`.
-/
@[ext]
theorem ext {f g : WeightedHardySpace v p X}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `WeightedHardySpace v p X` from any holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `HasWeightedHardyBound v p f`, extending it by `0` outside
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : HasWeightedHardyBound v p f) : WeightedHardySpace v p X where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  bounded' := by
    rcases hb with ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    rw [weightedRadialMean_congr_ball (fun _ hz ↦ indicator_of_mem hz f) ⟨hr.1.le, hr.2⟩]
    exact hM r hr
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `WeightedHardySpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (f : ℂ → X) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : HasWeightedHardyBound v p f) (z : ℂ) :
    mkOfDifferentiableOn f hf hb z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (f : ℂ → X) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : HasWeightedHardyBound v p f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hb z = f z := indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeightedHardySpace.mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : HasWeightedHardyBound v p f) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : mkOfDifferentiableOn f hf hb z = 0 := indicator_of_notMem hz f

/-- Zero element of `WeightedHardySpace v p X`. -/
instance instZero : Zero (WeightedHardySpace v p X) where
  zero := ⟨0, differentiableOn_const 0, by exact weightedRadialMean_zero_bound v p, fun _ _ ↦ rfl⟩

/-- Pointwise negation on `WeightedHardySpace v p X`. -/
instance instNeg : Neg (WeightedHardySpace v p X) where
  neg f := ⟨-f, f.differentiableOn.neg, by exact weightedRadialMean_neg_bound f.bounded,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `WeightedHardySpace v p X`. -/
instance instSMulComplex : SMul ℂ (WeightedHardySpace v p X) where
  smul c f := ⟨fun z ↦ c • f z, f.differentiableOn.const_smul c,
    by exact weightedRadialMean_smul_bound c f.bounded, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `WeightedHardySpace v p X`. -/
noncomputable instance instSMulReal : SMul ℝ (WeightedHardySpace v p X) where
  smul c f := ⟨fun z ↦ c • f z,
    (f.differentiableOn.const_smul (c : ℂ)).congr fun _ _ ↦ rfl,
    by exact weightedRadialMean_smul_bound (c : ℂ) f.bounded,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedHardySpace v p X) z = 0 := rfl
@[simp, grind =] theorem neg_apply (f : WeightedHardySpace v p X) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedHardySpace v p X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : WeightedHardySpace v p X) (z : ℂ) :
    (c • f) z = c • f z := rfl

/-- The weighted Hardy norm `(⨆ r : Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r) ^ (1 / p)`. -/
noncomputable instance instNorm : Norm (WeightedHardySpace v p X) where
  norm f := (⨆ r : Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r) ^ (1 / p)

/-- Definitional expansion of the norm on `WeightedHardySpace v p X`. -/
theorem norm_def (f : WeightedHardySpace v p X) :
    ‖f‖ = (⨆ r : Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r) ^ (1 / p) := rfl

private lemma bddAbove_weightedRadialMean (f : WeightedHardySpace v p X) :
    BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ weightedRadialMean v p f r) := by
  rcases f.bounded with ⟨M, hM⟩; exact ⟨M, by rintro _ ⟨r, rfl⟩; exact hM r.1 r.2⟩

private lemma iSup_weightedRadialMean_nonneg (f : WeightedHardySpace v p X) :
    0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r :=
  (weightedRadialMean_nonneg v p f (1 / 2)).trans
    (le_ciSup (bddAbove_weightedRadialMean f) ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Every `WeightedHardySpace v p X` norm is nonnegative. -/
theorem norm_nonneg (f : WeightedHardySpace v p X) : 0 ≤ ‖f‖ :=
  Real.rpow_nonneg (iSup_weightedRadialMean_nonneg f) (1 / p)

end Core

section VectorAndBanach

variable {v : DiskWeight} {p : ℝ} [Fact (1 ≤ p)] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma hp_ge_one : (1 : ℝ) ≤ p := Fact.out
private lemma hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out

/-- Pointwise addition on `WeightedHardySpace v p X` for `1 ≤ p`. -/
instance instAdd : Add (WeightedHardySpace v p X) where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn, by
    rcases f.bounded with ⟨Mf, hMf⟩; rcases g.bounded with ⟨Mg, hMg⟩
    exact ⟨_, weightedRadialMean_add_le hp_ge_one f.continuousOn g.continuousOn hMf hMg⟩,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise subtraction on `WeightedHardySpace v p X` for `1 ≤ p`. -/
instance instSub : Sub (WeightedHardySpace v p X) where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn, by
    rcases f.bounded with ⟨Mf, hMf⟩; rcases (weightedRadialMean_neg_bound g.bounded) with ⟨Mg, hMg⟩
    refine ⟨(max Mf 0 ^ (1 / p) + max Mg 0 ^ (1 / p)) ^ p, fun r hr ↦ ?_⟩
    rw [show (fun z ↦ f z - g z) = fun z ↦ f z + (-g z) from funext fun z ↦ sub_eq_add_neg _ _]
    exact weightedRadialMean_add_le hp_ge_one f.continuousOn g.continuousOn.neg hMf hMg r hr,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

@[simp, grind =] theorem add_apply (f g : WeightedHardySpace v p X) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem sub_apply (f g : WeightedHardySpace v p X) (z : ℂ) :
    (f - g) z = f z - g z := rfl

/-- Additive commutative group structure on `WeightedHardySpace v p X` for `1 ≤ p`. -/
instance instAddCommGroup : AddCommGroup (WeightedHardySpace v p X) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex vector space structure on `WeightedHardySpace v p X` for `1 ≤ p`. -/
instance instModuleComplex : Module ℂ (WeightedHardySpace v p X) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_smul]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [smul_add]
  add_smul _ _ _ := by ext z _; simp [add_smul]
  zero_smul _ := by ext z _; simp

/-- Real vector space structure on `WeightedHardySpace v p X` for `1 ≤ p`. -/
noncomputable instance instModuleReal : Module ℝ (WeightedHardySpace v p X) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_smul]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [smul_add]
  add_smul _ _ _ := by ext z _; simp [add_smul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → WeightedHardySpace v p X` for `1 ≤ p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedHardySpace v p X) where
  smul_assoc _ _ _ := by ext z _; simp [← Complex.coe_smul, mul_smul]

/-- The `p`-th power of `‖f‖` on `WeightedHardySpace v p X` equals
`⨆ r : Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r`. -/
theorem norm_rpow_eq_iSup (f : WeightedHardySpace v p X) :
    ‖f‖ ^ p = ⨆ r : Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r := by
  rw [norm_def, ← Real.rpow_mul (iSup_weightedRadialMean_nonneg f),
    one_div_mul_cancel (hp_pos (p := p)).ne', Real.rpow_one]

/-- Every weighted radial mean on `(0, 1)` is bounded above by `‖f‖ ^ p`. -/
theorem weightedRadialMean_le_norm_rpow (f : WeightedHardySpace v p X) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : weightedRadialMean v p f r ≤ ‖f‖ ^ p := by
  rw [norm_rpow_eq_iSup]; exact le_ciSup (bddAbove_weightedRadialMean f) ⟨r, hr⟩

/-- Uniform upper bound `weightedRadialMean v p f r ≤ M ^ p` on `(0, 1)` implies `‖f‖ ≤ M`. -/
theorem norm_le_of_forall_weightedRadialMean_le (f : WeightedHardySpace v p X) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, weightedRadialMean v p f r ≤ M ^ p) :
    ‖f‖ ≤ M := by
  have hp0 : 0 < p := hp_pos
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hrpow : ‖f‖ ^ p ≤ M ^ p := norm_rpow_eq_iSup f ▸ ciSup_le fun r ↦ h r.1 r.2
  calc ‖f‖ = (‖f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg f) p) hrpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma eq_zero_of_norm_eq_zero (f : WeightedHardySpace v p X) (hf : ‖f‖ = 0) : f = 0 := by
  have hp0 : 0 < p := hp_pos
  have hpow : ‖f‖ ^ p = 0 := by rw [hf, Real.zero_rpow hp0.ne']
  have hnz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z = 0 := fun z hz hz0 ↦ by
    have hr_mem : ‖z‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hz0, mem_ball_zero_iff.mp hz⟩
    have hmean : weightedRadialMean v p f ‖z‖ = 0 :=
      le_antisymm ((weightedRadialMean_le_norm_rpow f hr_mem).trans_eq hpow)
        (weightedRadialMean_nonneg v p f ‖z‖)
    have hcont := continuous_weightedRadialIntegrand (v := v) hp0 f.continuousOn
      ⟨hr_mem.1.le, hr_mem.2⟩
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun θ ↦ mul_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p) (v.nonneg _))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hmean
    let _ : PolydiscHardyCore.unitCircleMeasure.IsOpenPosMeasure := by
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      rw [PolydiscHardyCore.unitCircleMeasure_def]
      infer_instance
    have hall := (hcont.ae_eq_iff_eq (μ := PolydiscHardyCore.unitCircleMeasure)
      continuous_const).mp hae
    let θ : AddCircle (1 : ℝ) := ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    have hpt : (‖z‖ : ℂ) * PolydiscHardyCore.circleChar θ = z := by
      rw [PolydiscHardyCore.circleChar_coe_real]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) =
          (Complex.arg z : ℂ) * Complex.I := by push_cast; field_simp [hpi]
      rw [harg]; exact Complex.norm_mul_exp_arg_mul_I z
    have hval := congrFun hall θ
    rw [hpt] at hval
    have hrpow0 : ‖f z‖ ^ p = 0 := (mul_eq_zero.mp hval).resolve_right (v.pos hz).ne'
    exact _root_.norm_eq_zero.mp ((Real.rpow_eq_zero (_root_.norm_nonneg _) hp0.ne').mp hrpow0)
  ext z hz; rw [zero_apply]
  by_cases hz0 : z = 0
  · subst hz0
    let seq : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hlim : Tendsto (fun n : ℕ ↦ f (seq n)) atTop (𝓝 (f 0)) :=
      (f.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).tendsto.comp
        hseq_lim
    have heq : (fun n : ℕ ↦ f (seq n)) = fun _ ↦ (0 : X) := funext fun n ↦ hnz (seq n)
      (by have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hn.le),
            div_lt_one hn]; linarith)
      (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr (by positivity)).ne')
    rw [heq] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
  · exact hnz z hz hz0

/-- The canonical `NormedSpace.Core` witness on `WeightedHardySpace v p X` for `1 ≤ p`. -/
theorem normedCore : NormedSpace.Core ℂ (WeightedHardySpace v p X) where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff f := by
    refine ⟨eq_zero_of_norm_eq_zero f, ?_⟩; rintro rfl
    have hp0 : 0 < p := hp_pos
    have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    rw [norm_def]
    simp_rw [show ∀ r : Set.Ioo (0 : ℝ) 1,
        weightedRadialMean v p (0 : WeightedHardySpace v p X) r.1 = 0 from fun r ↦ by
      simp [weightedRadialMean_def, Real.zero_rpow hp0.ne'],
      ciSup_const, Real.zero_rpow (one_div_ne_zero hp0.ne')]
  norm_smul c f := by
    have hp0 : 0 < p := hp_pos
    have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    have hpt : ∀ r : Set.Ioo (0 : ℝ) 1,
        weightedRadialMean v p (c • f) r.1 = ‖c‖ ^ p * weightedRadialMean v p f r.1 := fun r ↦ by
      change weightedRadialMean v p (fun z ↦ c • f z) r.1 = _; rw [weightedRadialMean_smul_eq]
    rw [norm_def]
    simp_rw [hpt, ← Real.mul_iSup_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg c) p)]
    rw [Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg c) p)
        (iSup_weightedRadialMean_nonneg f),
      ← Real.rpow_mul (_root_.norm_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one, ← norm_def]
  norm_triangle f g := by
    have hp0 : 0 < p := hp_pos
    refine norm_le_of_forall_weightedRadialMean_le (f + g)
      (add_nonneg (norm_nonneg f) (norm_nonneg g)) fun r hr ↦ ?_
    have h1 : weightedRadialMean v p (fun z ↦ f z + g z) r ^ (1 / p) ≤ ‖f‖ + ‖g‖ :=
      (weightedRadialMean_add_rpow_le hp_ge_one f.continuousOn g.continuousOn hr).trans <|
        (add_le_add
          (Real.rpow_le_rpow (weightedRadialMean_nonneg v p f r)
            (weightedRadialMean_le_norm_rpow f hr) (by positivity))
          (Real.rpow_le_rpow (weightedRadialMean_nonneg v p g r)
            (weightedRadialMean_le_norm_rpow g hr) (by positivity))).trans_eq <| by
          rw [← Real.rpow_mul (norm_nonneg f), ← Real.rpow_mul (norm_nonneg g),
            mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
    change weightedRadialMean v p (fun z ↦ f z + g z) r ≤ (‖f‖ + ‖g‖) ^ p
    calc weightedRadialMean v p (fun z ↦ f z + g z) r
        = (weightedRadialMean v p (fun z ↦ f z + g z) r ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul (weightedRadialMean_nonneg v p _ r), one_div_mul_cancel hp0.ne',
            Real.rpow_one]
      _ ≤ (‖f‖ + ‖g‖) ^ p :=
          Real.rpow_le_rpow (Real.rpow_nonneg (weightedRadialMean_nonneg v p _ r) _) h1 hp0.le

/-- `WeightedHardySpace v p X` is a normed additive commutative group for `1 ≤ p`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedHardySpace v p X) :=
  NormedAddCommGroup.ofCore normedCore

/-- `WeightedHardySpace v p X` is a normed `ℂ`-vector space for `1 ≤ p`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (WeightedHardySpace v p X) :=
  NormedSpace.ofCore normedCore

/-- `WeightedHardySpace v p X` is a normed `ℝ`-vector space by scalar restriction from `ℂ`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (WeightedHardySpace v p X) :=
  NormedSpace.restrictScalars ℝ ℂ (WeightedHardySpace v p X)

end VectorAndBanach

section Monomials

variable (v : DiskWeight) (p : ℝ) [Fact (1 ≤ p)] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Vector-valued monomial `z ↦ z ^ n • x` in `WeightedHardySpace v p X` for `1 ≤ p`. -/
noncomputable def monomialSMul (n : ℕ) (x : X) : WeightedHardySpace v p X :=
  mkOfDifferentiableOn (fun z : ℂ ↦ z ^ n • x)
    ((differentiableOn_pow (𝕜 := ℂ) n).smul_const x) <| by
    obtain ⟨M, _, hM⟩ := v.upperBound
    exact ⟨‖x‖ ^ p * M, fun r hr ↦ weightedRadialMean_comp_monomial_bound v hp_pos n x
      (ContinuousLinearMap.id ℂ X) ContinuousLinearMap.norm_id_le (fun _ hz ↦ hM _ hz) hr⟩

/-- Definitional expansion of `WeightedHardySpace.monomialSMul`. -/
theorem monomialSMul_def (n : ℕ) (x : X) (z : ℂ) :
    monomialSMul v p n x z = (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ w ^ n • x) z := rfl

@[simp, grind =]
theorem monomialSMul_apply_of_mem (n : ℕ) (x : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomialSMul v p n x z = z ^ n • x := mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeightedHardySpace.monomialSMul` vanishes. -/
@[grind =]
theorem monomialSMul_apply_of_notMem (n : ℕ) (x : X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomialSMul v p n x z = 0 := mkOfDifferentiableOn_apply_of_notMem _ _ _ hz

/-- Whenever `X` is nontrivial and `1 ≤ p`, `WeightedHardySpace v p X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (WeightedHardySpace v p X) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine ⟨⟨monomialSMul v p 0 x, 0, fun h ↦ hx ?_⟩⟩
  simpa [mem_ball_self zero_lt_one] using congrArg (fun f : WeightedHardySpace v p X ↦ f 0) h

end Monomials

section AnalyticModulus

variable {v : DiskWeight} {p : ℝ} [Fact (1 ≤ p)] {μ : ℂ → ℂ}

private lemma weightedRadialMean_analyticPowerRoot_eq (f : WeightedHardySpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p
        (fun z ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z) r =
      weightedRadialMean v p f r := by
  rw [DiskHardySpace.radialMean_def, weightedRadialMean_def]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hmem := radialPoint_mem_ball hr.1 hr.2 θ
  have hroot := hv.norm_analyticPowerRoot_one_div_rpow (hp_pos (p := p)) hmem
  rw [norm_mul, Real.mul_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _), hroot, mul_comm]

private lemma toDiskHardySpace_radialMean_le (f : WeightedHardySpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p
        (fun z ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z) r ≤
      ‖f‖ ^ p := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · have hdiff : DifferentiableOn ℂ
        (fun z : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z) (ball (0 : ℂ) 1) :=
      (differentiableOn_analyticPowerRoot hv.1 hv.2.1 _).mul f.differentiableOn
    calc DiskHardySpace.radialMean p _ 0
        ≤ DiskHardySpace.radialMean p _ (1 / 2) :=
          DiskHardySpace.radialMean_mono hp_pos hdiff le_rfl (by norm_num) (by norm_num)
      _ = weightedRadialMean v p f (1 / 2) :=
          weightedRadialMean_analyticPowerRoot_eq f hv ⟨by norm_num, by norm_num⟩
      _ ≤ ‖f‖ ^ p := weightedRadialMean_le_norm_rpow f ⟨by norm_num, by norm_num⟩
  · rw [weightedRadialMean_analyticPowerRoot_eq f hv hr]
    exact weightedRadialMean_le_norm_rpow f ⟨hr0, hr.2⟩

/-- Isometric bridge from `WeightedHardySpace v p ℂ` into `DiskHardySpace p` when `v = |μ|`
via `z ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z` on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def toDiskHardySpace (f : WeightedHardySpace v p ℂ)
    (hv : HasAnalyticModulus v μ) : DiskHardySpace p :=
  DiskHardySpace.mkOfDifferentiableOn
    (fun z : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z)
    ((differentiableOn_analyticPowerRoot hv.1 hv.2.1 _).mul f.differentiableOn)
    (by
      exact (DiskHardySpace.satisfiesHardyBound_iff p _).mpr
        ⟨‖f‖ ^ p, fun _ hr ↦ toDiskHardySpace_radialMean_le f hv hr⟩)

@[simp, grind =]
theorem toDiskHardySpace_apply_of_mem (f : WeightedHardySpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.toDiskHardySpace hv z = analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeightedHardySpace.toDiskHardySpace` vanishes. -/
@[grind =]
theorem toDiskHardySpace_apply_of_notMem (f : WeightedHardySpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f.toDiskHardySpace hv z = 0 := (f.toDiskHardySpace hv).eq_zero_of_notMem hz

/-- Definitional pointwise expansion of `WeightedHardySpace.toDiskHardySpace`. -/
theorem toDiskHardySpace_def (f : WeightedHardySpace v p ℂ) (hv : HasAnalyticModulus v μ)
    (z : ℂ) :
    f.toDiskHardySpace hv z =
      (ball (0 : ℂ) 1).indicator
        (fun w ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) w * f w) z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [toDiskHardySpace_apply_of_mem f hv hz, indicator_of_mem hz]
  · rw [toDiskHardySpace_apply_of_notMem f hv hz, indicator_of_notMem hz]

/-- `WeightedHardySpace.toDiskHardySpace` preserves norms: `‖f.toDiskHardySpace hv‖ = ‖f‖`. -/
@[simp]
theorem norm_toDiskHardySpace (f : WeightedHardySpace v p ℂ) (hv : HasAnalyticModulus v μ) :
    ‖f.toDiskHardySpace hv‖ = ‖f‖ := by
  have hmean_eq : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      DiskHardySpace.radialMean p (f.toDiskHardySpace hv) r =
        DiskHardySpace.radialMean p
          (fun z ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z) r := fun r hr ↦ by
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [toDiskHardySpace_apply_of_mem f hv (radialPoint_mem_ball hr.1 hr.2 θ)]
  apply le_antisymm
  · refine DiskHardySpace.norm_le_of_forall_radialMean_le _ (norm_nonneg f) fun r hr ↦ ?_
    rw [hmean_eq r hr]; exact toDiskHardySpace_radialMean_le f hv hr
  · refine norm_le_of_forall_weightedRadialMean_le f (_root_.norm_nonneg (f.toDiskHardySpace hv))
      fun r hr ↦ ?_
    rw [← weightedRadialMean_analyticPowerRoot_eq f hv ⟨hr.1.le, hr.2⟩,
      ← hmean_eq r ⟨hr.1.le, hr.2⟩]
    exact DiskHardySpace.radialMean_le_norm_rpow (f.toDiskHardySpace hv) ⟨hr.1.le, hr.2⟩

/-- Sharp interior point-evaluation bound in `WeightedHardySpace v p ℂ` when `v = |μ|`
(`HasAnalyticModulus v μ`) and `1 ≤ p`:
`‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * v z ^ (-(1 / p)) * ‖f‖`. -/
theorem norm_eval_le_of_hasAnalyticModulus (f : WeightedHardySpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * v z ^ (-(1 / p)) * ‖f‖ := by
  have hv_pos : 0 < v z := v.pos hz
  have hroot_norm : ‖analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z‖ = v z ^ (1 / p) := by
    rw [norm_analyticPowerRoot_ofReal hv.1 hv.2.1 (1 / p) hz, hv.2.2 z hz]
  have heval := DiskHardySpace.norm_eval_le (f.toDiskHardySpace hv) hz
  rw [toDiskHardySpace_apply_of_mem f hv hz, norm_toDiskHardySpace, norm_mul, hroot_norm] at heval
  have hmul := mul_le_mul_of_nonneg_left heval (Real.rpow_nonneg hv_pos.le (-(1 / p)))
  have hcancel : v z ^ (-(1 / p)) * (v z ^ (1 / p) * ‖f z‖) = ‖f z‖ := by
    rw [← mul_assoc, ← Real.rpow_add hv_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hcancel] at hmul
  calc ‖f z‖ ≤ v z ^ (-(1 / p)) * ((1 - ‖z‖ ^ 2) ^ (-(1 / p)) * ‖f‖) := hmul
    _ = (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * v z ^ (-(1 / p)) * ‖f‖ := by ring

end AnalyticModulus

end WeightedHardySpace

/-! ### Section 3: Weak Vector-Valued Weighted Hardy Spaces $wH_v^p(X)$ -/

section WeakPredicate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Predicate expressing that `f : ℂ → X` belongs weakly to the weighted Hardy space $wH_v^p(X)$:
the weighted radial $L^p$ means of `xstar ∘ f` are uniformly bounded over all `r ∈ (0, 1)` and all
`xstar : StrongDual ℂ X` with `‖xstar‖ ≤ 1`. -/
def IsWeakWeightedHardy (v : DiskWeight) (p : ℝ) (f : ℂ → X) : Prop :=
  ∃ M : ℝ, ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, weightedRadialMean v p (fun z ↦ xstar (f z)) r ≤ M

/-- Definitional characterization of `Papers.arxiv_1211_6399.IsWeakWeightedHardy`. -/
theorem isWeakWeightedHardy_iff (v : DiskWeight) (p : ℝ) (f : ℂ → X) :
    IsWeakWeightedHardy v p f ↔
      ∃ M : ℝ, ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
        ∀ r ∈ Set.Ioo (0 : ℝ) 1, weightedRadialMean v p (fun z ↦ xstar (f z)) r ≤ M := Iff.rfl

/-- Every function satisfying `Papers.arxiv_1211_6399.IsWeakWeightedHardy` satisfies
`Papers.arxiv_1211_6399.HasWeightedHardyBound` after composition with any
`xstar : StrongDual ℂ X`. -/
theorem IsWeakWeightedHardy.hasWeightedHardyBound {v : DiskWeight} {p : ℝ} {f : ℂ → X}
    (hf : IsWeakWeightedHardy v p f) (xstar : StrongDual ℂ X) :
    HasWeightedHardyBound v p (fun z ↦ xstar (f z)) := by
  by_cases hx : xstar = 0
  · subst hx; simpa using weightedRadialMean_zero_bound v p (X := ℂ)
  · have hpos : 0 < ‖xstar‖ := norm_pos_iff.mpr hx
    let u : StrongDual ℂ X := ((‖xstar‖⁻¹ : ℝ) : ℂ) • xstar
    have hu : ‖u‖ ≤ 1 := by
      dsimp only [u]; rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    rcases hf with ⟨M, hM⟩
    refine ⟨‖xstar‖ ^ p * M, fun r hr ↦ ?_⟩
    have hcomp : (fun z ↦ xstar (f z)) = fun z ↦ (‖xstar‖ : ℂ) * u (f z) := funext fun z ↦ by
      dsimp only [u]; rw [smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
    rw [hcomp]
    have hsm := weightedRadialMean_smul_eq v p (‖xstar‖ : ℂ) (fun z ↦ u (f z)) r
    simp only [smul_eq_mul, Complex.norm_real, norm_norm] at hsm
    rw [hsm]; exact mul_le_mul_of_nonneg_left (hM u hu r hr) (Real.rpow_nonneg (norm_nonneg _) p)

end WeakPredicate

/-- The weak vector-valued weighted Hardy space $wH_v^p(X)$ of holomorphic functions `f : ℂ → X`
on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) satisfying
`Papers.arxiv_1211_6399.IsWeakWeightedHardy v p f`. -/
structure WeakWeightedHardySpace (v : DiskWeight) (p : ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The underlying function `ℂ → X`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → X
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Uniform weak weighted Hardy boundedness over the closed unit dual ball. -/
  bounded' : IsWeakWeightedHardy v p toFun
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace WeakWeightedHardySpace

section Core

variable {v : DiskWeight} {p : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `FunLike` instance viewing an element of `WeakWeightedHardySpace v p X` as a function
`ℂ → X`. -/
instance instFunLike : FunLike (WeakWeightedHardySpace v p X) ℂ X where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → X) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : IsWeakWeightedHardy v p f)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hb, h0⟩ : WeakWeightedHardySpace v p X) z = f z := rfl

/-- Every element of `WeakWeightedHardySpace v p X` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeakWeightedHardySpace v p X) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Every element of `WeakWeightedHardySpace v p X` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeakWeightedHardySpace v p X) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `WeakWeightedHardySpace v p X` satisfies
`Papers.arxiv_1211_6399.IsWeakWeightedHardy`. -/
theorem bounded (f : WeakWeightedHardySpace v p X) : IsWeakWeightedHardy v p f := f.bounded'

/-- Every element of `WeakWeightedHardySpace v p X` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : WeakWeightedHardySpace v p X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `WeakWeightedHardySpace v p X` coincide iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : WeakWeightedHardySpace v p X}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `WeakWeightedHardySpace v p X` from any holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `Papers.arxiv_1211_6399.IsWeakWeightedHardy v p f`,
extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : IsWeakWeightedHardy v p f) : WeakWeightedHardySpace v p X where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  bounded' := by
    rcases hb with ⟨M, hM⟩
    refine ⟨M, fun xstar hxstar r hr ↦ ?_⟩
    rw [weightedRadialMean_congr_ball (fun _ hz ↦ by rw [indicator_of_mem hz f]) ⟨hr.1.le, hr.2⟩]
    exact hM xstar hxstar r hr
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `WeakWeightedHardySpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (f : ℂ → X) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : IsWeakWeightedHardy v p f) (z : ℂ) :
    mkOfDifferentiableOn f hf hb z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (f : ℂ → X) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : IsWeakWeightedHardy v p f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hb z = f z := indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeakWeightedHardySpace.mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : IsWeakWeightedHardy v p f) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : mkOfDifferentiableOn f hf hb z = 0 := indicator_of_notMem hz f

/-- Scalar composition `z ↦ xstar (f z)` mapping `f : WeakWeightedHardySpace v p X` and
`xstar : StrongDual ℂ X` into `WeightedHardySpace v p ℂ`. -/
noncomputable def scalarComp (f : WeakWeightedHardySpace v p X) (xstar : StrongDual ℂ X) :
    WeightedHardySpace v p ℂ where
  toFun z := xstar (f z)
  differentiableOn' := xstar.differentiable.comp_differentiableOn f.differentiableOn
  bounded' := f.bounded.hasWeightedHardyBound xstar
  eq_zero_of_notMem' _ hz := by rw [f.apply_of_notMem hz, map_zero]

@[simp, grind =]
theorem scalarComp_apply (f : WeakWeightedHardySpace v p X) (xstar : StrongDual ℂ X) (z : ℂ) :
    f.scalarComp xstar z = xstar (f z) := rfl

private lemma isWeakWeightedHardy_smul {v : DiskWeight} {p : ℝ} (c : ℂ) {f : ℂ → X}
    (hf : IsWeakWeightedHardy v p f) : IsWeakWeightedHardy v p (fun z ↦ c • f z) := by
  rcases hf with ⟨M, hM⟩
  refine ⟨‖c‖ ^ p * M, fun xstar hxstar r hr ↦ ?_⟩
  have hcomp : (fun z ↦ xstar (c • f z)) = fun z ↦ c * xstar (f z) := funext fun z ↦ by simp
  rw [hcomp]
  have hsm := weightedRadialMean_smul_eq v p c (fun z ↦ xstar (f z)) r
  simp only [smul_eq_mul] at hsm
  rw [hsm]
  exact mul_le_mul_of_nonneg_left (hM xstar hxstar r hr) (Real.rpow_nonneg (norm_nonneg c) p)

/-- Zero element of `WeakWeightedHardySpace v p X`. -/
instance instZero : Zero (WeakWeightedHardySpace v p X) where
  zero := ⟨0, differentiableOn_const 0, by
    obtain ⟨M, hM⟩ := weightedRadialMean_zero_bound v p (X := ℂ)
    exact ⟨M, fun _ _ r hr ↦ by simpa only [Pi.zero_apply, map_zero] using hM r hr⟩,
    fun _ _ ↦ rfl⟩

/-- Pointwise negation on `WeakWeightedHardySpace v p X`. -/
instance instNeg : Neg (WeakWeightedHardySpace v p X) where
  neg f := ⟨-f, f.differentiableOn.neg, by
    rcases f.bounded with ⟨M, hM⟩
    exact ⟨M, fun xstar hxstar r hr ↦ by
      simpa only [weightedRadialMean_def, Pi.neg_apply, map_neg, norm_neg]
        using hM xstar hxstar r hr⟩,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `WeakWeightedHardySpace v p X`. -/
instance instSMulComplex : SMul ℂ (WeakWeightedHardySpace v p X) where
  smul c f := ⟨fun z ↦ c • f z, f.differentiableOn.const_smul c,
    by exact isWeakWeightedHardy_smul c f.bounded, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `WeakWeightedHardySpace v p X`. -/
noncomputable instance instSMulReal : SMul ℝ (WeakWeightedHardySpace v p X) where
  smul c f := ⟨fun z ↦ c • f z,
    (f.differentiableOn.const_smul (c : ℂ)).congr fun _ _ ↦ rfl,
    by exact isWeakWeightedHardy_smul (c : ℂ) f.bounded,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeakWeightedHardySpace v p X) z = 0 := rfl
@[simp, grind =] theorem neg_apply (f : WeakWeightedHardySpace v p X) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeakWeightedHardySpace v p X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : WeakWeightedHardySpace v p X) (z : ℂ) :
    (c • f) z = c • f z := rfl

@[simp] theorem scalarComp_zero (xstar : StrongDual ℂ X) :
    (0 : WeakWeightedHardySpace v p X).scalarComp xstar = 0 := by ext z _; simp
@[simp] theorem scalarComp_neg (f : WeakWeightedHardySpace v p X) (xstar : StrongDual ℂ X) :
    (-f).scalarComp xstar = -f.scalarComp xstar := by ext z _; simp
@[simp] theorem scalarComp_smul (c : ℂ) (f : WeakWeightedHardySpace v p X)
    (xstar : StrongDual ℂ X) :
    (c • f).scalarComp xstar = c • f.scalarComp xstar := by ext z _; simp [smul_eq_mul]
@[simp] theorem scalarComp_real_smul (c : ℝ) (f : WeakWeightedHardySpace v p X)
    (xstar : StrongDual ℂ X) :
    (c • f).scalarComp xstar = c • f.scalarComp xstar := by ext z _; simp

/-- The weak weighted Hardy norm
`⨆ xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1}, ‖f.scalarComp xstar.1‖`. -/
noncomputable instance instNorm : Norm (WeakWeightedHardySpace v p X) where
  norm f := ⨆ xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1}, ‖f.scalarComp xstar.1‖

/-- Definitional expansion of the norm on `WeakWeightedHardySpace v p X`. -/
theorem norm_def (f : WeakWeightedHardySpace v p X) :
    ‖f‖ = ⨆ xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1}, ‖f.scalarComp xstar.1‖ := rfl

/-- Bounding `‖f‖` on `WeakWeightedHardySpace v p X` via a uniform bound on `‖f.scalarComp xstar‖`
over the unit dual ball `‖xstar‖ ≤ 1`. -/
theorem norm_le_of_forall_scalarComp_le (f : WeakWeightedHardySpace v p X) {M : ℝ}
    (h : ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 → ‖f.scalarComp xstar‖ ≤ M) : ‖f‖ ≤ M := by
  have : Nonempty {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  rw [norm_def]; exact ciSup_le fun xstar ↦ h xstar.1 xstar.2

end Core

section VectorAndBanach

variable {v : DiskWeight} {p : ℝ} [Fact (1 ≤ p)] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma weak_hp_ge_one : (1 : ℝ) ≤ p := Fact.out
private lemma weak_hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out

/-- Pointwise addition on `WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
instance instAdd : Add (WeakWeightedHardySpace v p X) where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn, by
    rcases f.bounded with ⟨Mf, hMf⟩; rcases g.bounded with ⟨Mg, hMg⟩
    refine ⟨(max Mf 0 ^ (1 / p) + max Mg 0 ^ (1 / p)) ^ p, fun xstar hxstar r hr ↦ ?_⟩
    rw [show (fun z ↦ xstar (f z + g z)) =
        fun z ↦ (f.scalarComp xstar) z + (g.scalarComp xstar) z from
      funext fun z ↦ map_add xstar _ _]
    exact weightedRadialMean_add_le weak_hp_ge_one (f.scalarComp xstar).continuousOn
      (g.scalarComp xstar).continuousOn (hMf xstar hxstar) (hMg xstar hxstar) r hr,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise subtraction on `WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
instance instSub : Sub (WeakWeightedHardySpace v p X) where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn, by
    rcases f.bounded with ⟨Mf, hMf⟩; rcases (-g).bounded with ⟨Mg, hMg⟩
    refine ⟨(max Mf 0 ^ (1 / p) + max Mg 0 ^ (1 / p)) ^ p, fun xstar hxstar r hr ↦ ?_⟩
    rw [show (fun z ↦ xstar (f z - g z)) =
        fun z ↦ (f.scalarComp xstar) z + ((-g).scalarComp xstar) z from
      funext fun z ↦ by simp [sub_eq_add_neg]]
    exact weightedRadialMean_add_le weak_hp_ge_one (f.scalarComp xstar).continuousOn
      ((-g).scalarComp xstar).continuousOn (hMf xstar hxstar) (hMg xstar hxstar) r hr,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

@[simp, grind =] theorem add_apply (f g : WeakWeightedHardySpace v p X) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem sub_apply (f g : WeakWeightedHardySpace v p X) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp] theorem scalarComp_add (f g : WeakWeightedHardySpace v p X) (xstar : StrongDual ℂ X) :
    (f + g).scalarComp xstar = f.scalarComp xstar + g.scalarComp xstar := by ext z _; simp
@[simp] theorem scalarComp_sub (f g : WeakWeightedHardySpace v p X) (xstar : StrongDual ℂ X) :
    (f - g).scalarComp xstar = f.scalarComp xstar - g.scalarComp xstar := by ext z _; simp

/-- Additive commutative group structure on `WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
instance instAddCommGroup : AddCommGroup (WeakWeightedHardySpace v p X) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex vector space structure on `WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
instance instModuleComplex : Module ℂ (WeakWeightedHardySpace v p X) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_smul]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [smul_add]
  add_smul _ _ _ := by ext z _; simp [add_smul]
  zero_smul _ := by ext z _; simp

/-- Real vector space structure on `WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
noncomputable instance instModuleReal : Module ℝ (WeakWeightedHardySpace v p X) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_smul]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [smul_add]
  add_smul _ _ _ := by ext z _; simp [add_smul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeakWeightedHardySpace v p X) where
  smul_assoc _ _ _ := by ext z _; simp [← Complex.coe_smul, mul_smul]

private lemma bddAbove_scalarComp_norm (f : WeakWeightedHardySpace v p X) :
    BddAbove (Set.range fun xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1} ↦
      ‖f.scalarComp xstar.1‖) := by
  have hp0 : 0 < p := weak_hp_pos
  rcases f.bounded with ⟨M, hM⟩
  refine ⟨max M 0 ^ (1 / p), ?_⟩
  rintro _ ⟨xstar, rfl⟩
  refine WeightedHardySpace.norm_le_of_forall_weightedRadialMean_le _ (by positivity) fun r hr ↦ ?_
  rw [← Real.rpow_mul (le_max_right M 0), one_div_mul_cancel hp0.ne', Real.rpow_one]
  exact (hM xstar.1 xstar.2 r hr).trans (le_max_left M 0)

/-- Every `WeakWeightedHardySpace v p X` norm is nonnegative. -/
theorem norm_nonneg (f : WeakWeightedHardySpace v p X) : 0 ≤ ‖f‖ :=
  le_ciSup_of_le (bddAbove_scalarComp_norm f) ⟨0, by simp⟩ (_root_.norm_nonneg _)

/-- For `‖xstar‖ ≤ 1`, `‖f.scalarComp xstar‖ ≤ ‖f‖`. -/
theorem norm_scalarComp_le_of_norm_le_one (f : WeakWeightedHardySpace v p X)
    {xstar : StrongDual ℂ X} (hxstar : ‖xstar‖ ≤ 1) : ‖f.scalarComp xstar‖ ≤ ‖f‖ :=
  le_ciSup (bddAbove_scalarComp_norm f) ⟨xstar, hxstar⟩

/-- For every `xstar : StrongDual ℂ X`, `‖f.scalarComp xstar‖ ≤ ‖xstar‖ * ‖f‖`. -/
theorem norm_scalarComp_le (f : WeakWeightedHardySpace v p X) (xstar : StrongDual ℂ X) :
    ‖f.scalarComp xstar‖ ≤ ‖xstar‖ * ‖f‖ := by
  by_cases hx : xstar = 0
  · subst hx; simp [show f.scalarComp 0 = 0 by ext z _; simp]
  · have hpos : 0 < ‖xstar‖ := norm_pos_iff.mpr hx
    let u : StrongDual ℂ X := ((‖xstar‖⁻¹ : ℝ) : ℂ) • xstar
    have hu : ‖u‖ ≤ 1 := by
      dsimp only [u]; rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hcomp : f.scalarComp xstar = (‖xstar‖ : ℂ) • f.scalarComp u := by
      ext z _; dsimp only [u]
      rw [scalarComp_apply, WeightedHardySpace.smul_apply, scalarComp_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
        Complex.ofReal_one, one_mul]
    rw [hcomp, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left (norm_scalarComp_le_of_norm_le_one f hu) hpos.le

/-- The canonical `NormedSpace.Core` witness on `WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
theorem normedCore : NormedSpace.Core ℂ (WeakWeightedHardySpace v p X) where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff f := by
    refine ⟨fun hf ↦ ?_, fun h ↦ by
      rw [h]; refine le_antisymm ?_ (norm_nonneg 0)
      exact norm_le_of_forall_scalarComp_le 0 fun xstar _ ↦ by
        rw [scalarComp_zero, _root_.norm_zero]⟩
    ext z hz; rw [zero_apply]
    obtain ⟨xstar, hxstar, hval⟩ := exists_dual_vector'' ℂ (f z)
    have hcomp0 : f.scalarComp xstar = 0 := _root_.norm_eq_zero.mp <|
      le_antisymm ((norm_scalarComp_le_of_norm_le_one f hxstar).trans_eq hf) (_root_.norm_nonneg _)
    have h1 : (‖f z‖ : ℂ) = f.scalarComp xstar z := hval.symm
    rw [hcomp0, WeightedHardySpace.zero_apply] at h1
    exact _root_.norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h1)
  norm_smul c f := by
    have : Nonempty {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    rw [norm_def, norm_def, Real.mul_iSup_of_nonneg (_root_.norm_nonneg c)]
    congr 1; exact funext fun xstar ↦ by rw [scalarComp_smul, _root_.norm_smul]
  norm_triangle f g := by
    refine norm_le_of_forall_scalarComp_le (f + g) fun xstar hxstar ↦ ?_
    rw [scalarComp_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_scalarComp_le_of_norm_le_one f hxstar)
      (norm_scalarComp_le_of_norm_le_one g hxstar))

/-- `WeakWeightedHardySpace v p X` is a normed additive commutative group for `1 ≤ p`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeakWeightedHardySpace v p X) :=
  NormedAddCommGroup.ofCore normedCore

/-- `WeakWeightedHardySpace v p X` is a normed `ℂ`-vector space for `1 ≤ p`. -/
noncomputable instance instNormedSpaceComplex :
    NormedSpace ℂ (WeakWeightedHardySpace v p X) :=
  NormedSpace.ofCore normedCore

/-- `WeakWeightedHardySpace v p X` is a normed `ℝ`-vector space by scalar restriction from `ℂ`. -/
noncomputable instance instNormedSpaceReal :
    NormedSpace ℝ (WeakWeightedHardySpace v p X) :=
  NormedSpace.restrictScalars ℝ ℂ (WeakWeightedHardySpace v p X)

/-- Sharp weak interior point-evaluation bound in `WeakWeightedHardySpace v p X` when `v = |μ|`
(`HasAnalyticModulus v μ`) and `1 ≤ p`:
`‖f z‖ ^ p ≤ ((1 - ‖z‖ ^ 2) * v z)⁻¹ * ‖f‖ ^ p`. -/
theorem norm_eval_le_of_hasAnalyticModulus {μ : ℂ → ℂ} (f : WeakWeightedHardySpace v p X)
    (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ p ≤ ((1 - ‖z‖ ^ 2) * v z)⁻¹ * ‖f‖ ^ p := by
  have hp0 : 0 < p := weak_hp_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z]
  have hv_pos : 0 < v z := v.pos hz
  obtain ⟨xstar, hxstar, hval⟩ := exists_dual_vector'' ℂ (f z)
  have hnorm_fz : ‖f z‖ = ‖f.scalarComp xstar z‖ := by simp [scalarComp_apply, hval]
  have hle : ‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * v z ^ (-(1 / p)) * ‖f‖ := by
    rw [hnorm_fz]
    exact ((f.scalarComp xstar).norm_eval_le_of_hasAnalyticModulus hv hz).trans
      (mul_le_mul_of_nonneg_left (f.norm_scalarComp_le_of_norm_le_one hxstar)
        (mul_nonneg (Real.rpow_nonneg h1z2_pos.le _) (Real.rpow_nonneg hv_pos.le _)))
  have hrpow := Real.rpow_le_rpow (_root_.norm_nonneg (f z)) hle hp0.le
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h1z2_pos.le _)
      (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg f),
    Real.mul_rpow (Real.rpow_nonneg h1z2_pos.le _) (Real.rpow_nonneg hv_pos.le _),
    ← Real.rpow_mul h1z2_pos.le, ← Real.rpow_mul hv_pos.le,
    show -(1 / p) * p = -1 by field_simp [hp0.ne'],
    Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv_rev, mul_comm (v z)] at hrpow
  exact hrpow

end VectorAndBanach

section Monomials

variable (v : DiskWeight) (p : ℝ) [Fact (1 ≤ p)] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Vector-valued monomial `z ↦ z ^ n • x` in `WeakWeightedHardySpace v p X` for `1 ≤ p`. -/
noncomputable def monomialSMul (n : ℕ) (x : X) : WeakWeightedHardySpace v p X :=
  mkOfDifferentiableOn (fun z : ℂ ↦ z ^ n • x)
    ((differentiableOn_pow (𝕜 := ℂ) n).smul_const x) <| by
    obtain ⟨M, _, hM⟩ := v.upperBound
    exact ⟨‖x‖ ^ p * M, fun xstar hxstar r hr ↦ weightedRadialMean_comp_monomial_bound v
      weak_hp_pos n x xstar hxstar (fun _ hz ↦ hM _ hz) hr⟩

/-- Definitional expansion of `WeakWeightedHardySpace.monomialSMul`. -/
theorem monomialSMul_def (n : ℕ) (x : X) (z : ℂ) :
    monomialSMul v p n x z = (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ w ^ n • x) z := rfl

@[simp, grind =]
theorem monomialSMul_apply_of_mem (n : ℕ) (x : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomialSMul v p n x z = z ^ n • x := mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeakWeightedHardySpace.monomialSMul` vanishes. -/
@[grind =]
theorem monomialSMul_apply_of_notMem (n : ℕ) (x : X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomialSMul v p n x z = 0 := mkOfDifferentiableOn_apply_of_notMem _ _ _ hz

/-- Whenever `X` is nontrivial and `1 ≤ p`, `WeakWeightedHardySpace v p X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (WeakWeightedHardySpace v p X) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine ⟨⟨monomialSMul v p 0 x, 0, fun h ↦ hx ?_⟩⟩
  simpa [mem_ball_self zero_lt_one] using congrArg (fun f : WeakWeightedHardySpace v p X ↦ f 0) h

end Monomials

section TestFunctions

private lemma weightedRadialMean_analyticPowerRoot_neg_smul {v : DiskWeight} {p : ℝ} (hp : 0 < p)
    {μ : ℂ → ℂ} (hv : HasAnalyticModulus v μ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (xstar : StrongDual ℂ X) (h : ℂ → X) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightedRadialMean v p
        (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • h z)) r =
      DiskHardySpace.radialMean p (fun z ↦ xstar (h z)) r := by
  rw [weightedRadialMean_def, DiskHardySpace.radialMean_def]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
  have hmem := radialPoint_mem_ball hr.1 hr.2 θ
  have hroot := hv.norm_analyticPowerRoot_neg_one_div_rpow hp hmem
  rw [map_smul, smul_eq_mul, norm_mul, Real.mul_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _),
    hroot, mul_comm (v _)⁻¹, mul_assoc, inv_mul_cancel₀ (v.pos hmem).ne', mul_one]

section AnalyticRoot

variable {v : DiskWeight} {μ : ℂ → ℂ} (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X)

/-- Constant weighted test function `z ↦ analyticPowerRoot hv.1 hv.2.1 (-(1 / p)) z • x` in
`WeakWeightedHardySpace v p X`. -/
noncomputable def analyticRootSmul : WeakWeightedHardySpace v p X :=
  mkOfDifferentiableOn
    (fun z : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x)
    ((differentiableOn_analyticPowerRoot hv.1 hv.2.1 _).smul_const x) <| by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
    refine ⟨‖x‖ ^ p, fun xstar hxstar r hr ↦ ?_⟩
    rw [weightedRadialMean_analyticPowerRoot_neg_smul hp0 hv xstar (fun _ ↦ x) ⟨hr.1.le, hr.2⟩,
      DiskHardySpace.radialMean_def]
    simp only [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
    exact Real.rpow_le_rpow (_root_.norm_nonneg (xstar x))
      ((xstar.le_opNorm x).trans (mul_le_of_le_one_left (_root_.norm_nonneg x) hxstar)) hp0.le

/-- Definitional expansion of `WeakWeightedHardySpace.analyticRootSmul`. -/
theorem analyticRootSmul_def (z : ℂ) :
    analyticRootSmul hv p x z = (ball (0 : ℂ) 1).indicator
      (fun w : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) w • x) z := rfl

@[simp, grind =]
theorem analyticRootSmul_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticRootSmul hv p x z = analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x :=
  mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeakWeightedHardySpace.analyticRootSmul` vanishes. -/
@[grind =]
theorem analyticRootSmul_apply_of_notMem {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    analyticRootSmul hv p x z = 0 := mkOfDifferentiableOn_apply_of_notMem _ _ _ hz

private lemma weightedRadialMean_analyticRootSmul_eq (xstar : StrongDual ℂ X) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightedRadialMean v p ((analyticRootSmul hv p x).scalarComp xstar) r = ‖xstar x‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hcongr : weightedRadialMean v p ((analyticRootSmul hv p x).scalarComp xstar) r =
      weightedRadialMean v p
        (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x)) r :=
    weightedRadialMean_congr_ball
      (fun z hz ↦ by simp [analyticRootSmul_apply_of_mem hv p x hz]) hr
  rw [hcongr, weightedRadialMean_analyticPowerRoot_neg_smul hp0 hv xstar (fun _ ↦ x) hr,
    DiskHardySpace.radialMean_def]
  simp [MeasureTheory.probReal_univ]

/-- Exact norm of the constant weighted test function: `‖analyticRootSmul hv p x‖ = ‖x‖`. -/
@[simp]
theorem norm_analyticRootSmul : ‖analyticRootSmul hv p x‖ = ‖x‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  apply le_antisymm
  · refine norm_le_of_forall_scalarComp_le _ fun xstar hxstar ↦ ?_
    refine WeightedHardySpace.norm_le_of_forall_weightedRadialMean_le _
      (_root_.norm_nonneg x) fun r hr ↦ ?_
    rw [weightedRadialMean_analyticRootSmul_eq hv p x xstar ⟨hr.1.le, hr.2⟩]
    exact Real.rpow_le_rpow (_root_.norm_nonneg (xstar x))
      ((xstar.le_opNorm x).trans (mul_le_of_le_one_left (_root_.norm_nonneg x) hxstar)) hp0.le
  · obtain ⟨xstar, hxstar, hval⟩ := exists_dual_vector'' ℂ x
    have hrpow_le : ‖x‖ ^ p ≤ ‖analyticRootSmul hv p x‖ ^ p := by
      have hmean : ‖x‖ ^ p =
          weightedRadialMean v p ((analyticRootSmul hv p x).scalarComp xstar) (1 / 2) := by
        rw [weightedRadialMean_analyticRootSmul_eq hv p x xstar ⟨by norm_num, by norm_num⟩, hval]
        simp
      calc ‖x‖ ^ p
          = weightedRadialMean v p ((analyticRootSmul hv p x).scalarComp xstar) (1 / 2) := hmean
        _ ≤ ‖(analyticRootSmul hv p x).scalarComp xstar‖ ^ p :=
            WeightedHardySpace.weightedRadialMean_le_norm_rpow _ ⟨by norm_num, by norm_num⟩
        _ ≤ ‖analyticRootSmul hv p x‖ ^ p :=
            Real.rpow_le_rpow (_root_.norm_nonneg _)
              (norm_scalarComp_le_of_norm_le_one _ hxstar) hp0.le
    exact (Real.rpow_le_rpow_iff (_root_.norm_nonneg x) (_root_.norm_nonneg _) hp0).mp hrpow_le

end AnalyticRoot

private lemma dvoretzkyTestPoly_differentiableOn {v : DiskWeight} {μ : ℂ → ℂ}
    (hv : HasAnalyticModulus v μ) (p : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] X)
    (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
        ∑ j : Fin n, (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) •
          T (e j)) (ball (0 : ℂ) 1) :=
  (differentiableOn_analyticPowerRoot hv.1 hv.2.1 _).smul <|
    DifferentiableOn.fun_sum fun j _ ↦
      ((differentiableOn_const _).mul (differentiableOn_pow (𝕜 := ℂ) (j.1 + 1))).smul_const
        (T (e j))

section DvoretzkyTest

variable {v : DiskWeight} {μ : ℂ → ℂ} (hv : HasAnalyticModulus v μ) {p : ℝ} (hp : 2 ≤ p)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
  (T : EuclideanSpace ℂ (Fin n) →L[ℂ] X)
  (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
  (hT : ∀ a : Fin n → ℂ, ‖∑ j : Fin n, a j • T (e j)‖ ≤ √(∑ j : Fin n, ‖a j‖ ^ 2))

include hp hT in
private lemma dvoretzkyTestPoly_scalarMean_le {xstar : StrongDual ℂ X} (hxstar : ‖xstar‖ ≤ 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightedRadialMean v p
        (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
          ∑ j : Fin n,
            (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)))
        r ≤ DiskHardySpace.hardyCoeffMultiplierConst p ^ p := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  let c : Fin n → ℂ := fun j ↦ xstar (T (e j))
  let P : DiskHardySpace p := ∑ j : Fin n,
    (c j * ((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) •
      DiskHardySpace.monomial p (j.1 + 1)
  have hP_eval : ∀ z ∈ ball (0 : ℂ) 1, P z = xstar (∑ j : Fin n,
      (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)) :=
    fun z hz ↦ by
      rw [← DiskHardySpace.evalCLM_apply p z hz, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, DiskHardySpace.evalCLM_apply, DiskHardySpace.monomial_apply_of_mem _ hz,
        smul_eq_mul, map_smul, smul_eq_mul]; dsimp only [c]; ring
  have hP_norm : ‖P‖ ≤ DiskHardySpace.hardyCoeffMultiplierConst p := by
    have hsqrt : √(∑ j : Fin n, ‖c j‖ ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (sum_norm_dual_apply_sq_le_one hT hxstar)
    calc ‖P‖ ≤ DiskHardySpace.hardyCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2) :=
          DiskHardySpace.norm_sum_rpow_mul_monomial_fin_le hp n c
      _ ≤ DiskHardySpace.hardyCoeffMultiplierConst p * 1 :=
          mul_le_mul_of_nonneg_left hsqrt (DiskHardySpace.hardyCoeffMultiplierConst_pos hp).le
      _ = DiskHardySpace.hardyCoeffMultiplierConst p := mul_one _
  have hmean_eq : DiskHardySpace.radialMean p (fun z ↦ xstar (∑ j : Fin n,
        (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j))) r =
      DiskHardySpace.radialMean p P r := by
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [hP_eval _ (radialPoint_mem_ball hr.1 hr.2 θ)]
  rw [weightedRadialMean_analyticPowerRoot_neg_smul hp0 hv xstar _ hr, hmean_eq]
  exact (DiskHardySpace.radialMean_le_norm_rpow P hr).trans
    (Real.rpow_le_rpow (_root_.norm_nonneg P) hP_norm hp0.le)

/-- Dvoretzky polynomial test function
`z ↦ analyticPowerRoot hv.1 hv.2.1 (-(1 / p)) z •
  ∑ j : Fin n, (((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℂ) * z ^ (j.1 + 1) • T (e j)`
in `WeakWeightedHardySpace v p X` for `2 ≤ p`. -/
noncomputable def dvoretzkyTestPoly : WeakWeightedHardySpace v p X :=
  mkOfDifferentiableOn
    (fun z : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
      ∑ j : Fin n,
        (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j))
    (by exact dvoretzkyTestPoly_differentiableOn hv p T e)
    (by
      exact ⟨DiskHardySpace.hardyCoeffMultiplierConst p ^ p, fun _ hxstar r hr ↦
        dvoretzkyTestPoly_scalarMean_le hv hp T e hT hxstar ⟨hr.1.le, hr.2⟩⟩)

/-- Definitional expansion of `WeakWeightedHardySpace.dvoretzkyTestPoly`. -/
theorem dvoretzkyTestPoly_def (z : ℂ) :
    dvoretzkyTestPoly hv hp T e hT z = (ball (0 : ℂ) 1).indicator
      (fun w : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) w •
        ∑ j : Fin n,
          (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * w ^ (j.1 + 1)) • T (e j)) z :=
  rfl

@[simp, grind =]
theorem dvoretzkyTestPoly_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dvoretzkyTestPoly hv hp T e hT z =
      analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
        ∑ j : Fin n,
          (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j) :=
  mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeakWeightedHardySpace.dvoretzkyTestPoly` vanishes. -/
@[grind =]
theorem dvoretzkyTestPoly_apply_of_notMem {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    dvoretzkyTestPoly hv hp T e hT z = 0 := mkOfDifferentiableOn_apply_of_notMem _ _ _ hz

/-- Uniform $wH_v^p(X)$-norm bound on `dvoretzkyTestPoly` for `2 ≤ p`:
`‖dvoretzkyTestPoly hv hp T e hT‖ ≤ DiskHardySpace.hardyCoeffMultiplierConst p`. -/
theorem norm_dvoretzkyTestPoly_le :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖dvoretzkyTestPoly hv hp T e hT‖ ≤ DiskHardySpace.hardyCoeffMultiplierConst p := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  refine norm_le_of_forall_scalarComp_le _ fun xstar hxstar ↦ ?_
  refine WeightedHardySpace.norm_le_of_forall_weightedRadialMean_le _
    (DiskHardySpace.hardyCoeffMultiplierConst_pos hp).le fun r hr ↦ ?_
  have hcongr : weightedRadialMean v p ((dvoretzkyTestPoly hv hp T e hT).scalarComp xstar) r =
      weightedRadialMean v p
        (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
          ∑ j : Fin n,
            (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)))
        r :=
    weightedRadialMean_congr_ball
      (fun z hz ↦ by simp [dvoretzkyTestPoly_apply_of_mem hv hp T e hT hz]) ⟨hr.1.le, hr.2⟩
  rw [hcongr]
  exact dvoretzkyTestPoly_scalarMean_le hv hp T e hT hxstar ⟨hr.1.le, hr.2⟩

end DvoretzkyTest

end TestFunctions

end WeakWeightedHardySpace

end Papers.arxiv_1211_6399

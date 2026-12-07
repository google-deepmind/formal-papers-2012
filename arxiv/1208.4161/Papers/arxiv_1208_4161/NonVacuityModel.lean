module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojing Shen, Pramod K. Varshney, Yunmin
   Zhu, "Robust Distributed Maximum Likelihood Estimation with Dependent Quantized Data",
   arXiv:1208.4161 (v3), https://arxiv.org/abs/1208.4161v3. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1208_4161.ClaytonGammaExample
public import Papers.arxiv_1208_4161.QuantizedModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Dependent Two-Sensor Model and Cell-Probability Computations for Joint Non-Vacuity

This module defines the explicit non-degenerate `d = 2, L = 2, J = 2` dependent bivariate
continuous-density quantized-sensor model on $[0, 1]^2$ with parameter space
$\Theta = \overline{B}((0, 1/4), 1/4) \subset \mathbb{R}^2$, threshold quantizer profiles
$I^{(0)} = (1/2, 1/2)$ and $I^{(1)} = (1/4, 1/2)$, and weights $\omega = (1/2, 1/2)$, together
with exact cell-probability formulas, positivity, measurability, identifiability, and $C^4$
smoothness.

## Main declarations

- `Papers.arxiv_1208_4161.depTheta0`, `Papers.arxiv_1208_4161.depDomain`,
  `Papers.arxiv_1208_4161.depJointDensity`, `Papers.arxiv_1208_4161.depQuantizer`,
  `Papers.arxiv_1208_4161.depWeights`, `Papers.arxiv_1208_4161.depUnbiasedEstimator`
- `Papers.arxiv_1208_4161.depJointDensity_integrable`,
  `Papers.arxiv_1208_4161.depJointDensity_integral_eq_one`
- `Papers.arxiv_1208_4161.quantizedPmf_depQuantizer_zero`,
  `Papers.arxiv_1208_4161.quantizedPmf_depQuantizer_one`
- `Papers.arxiv_1208_4161.depDomain_abs_bounds`, `Papers.arxiv_1208_4161.depPmf_pos`,
  `Papers.arxiv_1208_4161.depQuantizer_measurable`,
  `Papers.arxiv_1208_4161.depPmf0_identifiable`, `Papers.arxiv_1208_4161.depPmf_contDiff`

## Source correspondence

- Supporting model definition and cell-probability computations for Sections 2–3 of
  `Auto_single_MLE.tex` (`arXiv:1208.4161v3`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators Matrix

namespace Papers.arxiv_1208_4161

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### 1. Dependent Two-Sensor Model Definition and Exact Cell Integrals -/

/-- True parameter $\theta^* = (0, 1/4)$ with genuine cross-sensor dependence
($\theta_1^* \ne 0$). -/
noncomputable def depTheta0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1 / 4]

/-- Definitional unfolding of `depTheta0`. -/
theorem depTheta0_def : depTheta0 = WithLp.toLp 2 ![0, 1 / 4] := by
  unfold depTheta0; rfl

/-- Compact parameter domain $\Theta = \overline{B}(\theta^*, 1/4) \subset \mathbb{R}^2$. -/
noncomputable def depDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall depTheta0 (1 / 4)

/-- Definitional unfolding of `depDomain`. -/
theorem depDomain_def : depDomain = Metric.closedBall depTheta0 (1 / 4) := by
  unfold depDomain; rfl

/-- Dependent two-sensor probability density on $[0, 1]^2$:
$p(y_1, y_2 \mid \theta) = 1 + \theta_0 (2 y_1 - 1) + \theta_1 (2 y_1 - 1)(2 y_2 - 1)$ on $[0, 1]^2$
and $0$ elsewhere. -/
noncomputable def depJointDensity (θ : EuclideanSpace ℝ (Fin 2))
    (y : SensorSpace 2 (fun _ ↦ 1)) : ℝ :=
  if y 0 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 0 ∈ Set.Icc (0 : ℝ) 1 then
    1 + θ 0 * (2 * y 0 0 - 1) + θ 1 * ((2 * y 0 0 - 1) * (2 * y 1 0 - 1))
  else 0

/-- Definitional unfolding of `depJointDensity`. -/
theorem depJointDensity_def (θ : EuclideanSpace ℝ (Fin 2)) (y : SensorSpace 2 (fun _ ↦ 1)) :
    depJointDensity θ y =
      if y 0 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 0 ∈ Set.Icc (0 : ℝ) 1 then
        1 + θ 0 * (2 * y 0 0 - 1) + θ 1 * ((2 * y 0 0 - 1) * (2 * y 1 0 - 1))
      else 0 := by
  unfold depJointDensity; rfl

/-- Pair of threshold quantizer profiles ($J = 2$): group `0` uses thresholds `(1/2, 1/2)` and
group `1` uses thresholds `(1/4, 1/2)`. -/
noncomputable def depQuantizer : Fin 2 → QuantizerProfile 2 (fun _ ↦ 1)
  | 0 => ![thresholdBit (1 / 2), thresholdBit (1 / 2)]
  | 1 => ![thresholdBit (1 / 4), thresholdBit (1 / 2)]

/-- Definitional evaluation of `depQuantizer` at group `0`. -/
theorem depQuantizer_zero :
    depQuantizer 0 = ![thresholdBit (1 / 2), thresholdBit (1 / 2)] := by
  unfold depQuantizer; rfl

/-- Definitional evaluation of `depQuantizer` at group `1`. -/
theorem depQuantizer_one :
    depQuantizer 1 = ![thresholdBit (1 / 4), thresholdBit (1 / 2)] := by
  unfold depQuantizer; rfl

/-- Uniform limiting weights $\omega = (1/2, 1/2)$ for the $J = 2$ quantizer groups. -/
noncomputable def depWeights : Fin 2 → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional unfolding of `depWeights`. -/
theorem depWeights_def : depWeights = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  unfold depWeights; rfl

/-- Exact finite-sample 1-observation unbiased estimator $T(u) = (2(2u_0 - 1), 4(2u_0 - 1)(2u_1 -
1))$ for `quantizedPmf depJointDensity (depQuantizer 0)`. -/
noncomputable def depUnbiasedEstimator (u : Fin 2 → Fin 2) : Fin 2 → ℝ
  | 0 => if u 0 = 1 then 2 else -2
  | 1 => if u 0 = u 1 then 4 else -4

/-- Definitional unfolding of `depUnbiasedEstimator`. -/
theorem depUnbiasedEstimator_def (u : Fin 2 → Fin 2) :
    depUnbiasedEstimator u = fun a : Fin 2 ↦
      match a with
      | 0 => if u 0 = 1 then 2 else -2
      | 1 => if u 0 = u 1 then 4 else -4 := by
  ext a
  fin_cases a <;> rfl

section IntegralComputations

private noncomputable def coord1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma coord1Equiv_measurePreserving :
    MeasurePreserving coord1Equiv (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (volume : Measure ℝ) :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma integrable_comp_coord0 {g : ℝ → ℝ} (hg : Integrable g (volume : Measure ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (coord1Equiv_measurePreserving.integrable_comp_emb coord1Equiv.measurableEmbedding).mpr hg

private lemma integral_comp_coord0 (g : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), g (x 0) = ∫ t : ℝ, g t :=
  coord1Equiv_measurePreserving.integral_comp' g

private noncomputable def prod2 (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (y : SensorSpace 2 (fun _ ↦ 1)) : ℝ :=
  ∏ i : Fin 2, if i = 0 then f₀ (y i) else f₁ (y i)

private lemma prod2_apply (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (y : SensorSpace 2 (fun _ ↦ 1)) :
    prod2 f₀ f₁ y = f₀ (y 0) * f₁ (y 1) := by
  unfold prod2
  rw [Fin.prod_univ_two]
  simp

private lemma integrable_prod2 {f₀ f₁ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (h₀ : Integrable f₀ (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (h₁ : Integrable f₁ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    Integrable (prod2 f₀ f₁) (sensorVolume (fun _ ↦ 1)) := by
  rw [sensorVolume_def]
  refine Integrable.fintype_prod (f := fun i x ↦ if i = (0 : Fin 2) then f₀ x else f₁ x) ?_
  intro i
  rcases fin_two_cases i with rfl | rfl
  · simpa using h₀
  · simpa using h₁

private lemma integral_prod2 (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ y, prod2 f₀ f₁ y ∂(sensorVolume (fun _ ↦ 1)) = (∫ x, f₀ x) * (∫ x, f₁ x) := by
  rw [sensorVolume_def]
  unfold prod2
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i (x : EuclideanSpace ℝ (Fin 1)) ↦ if i = (0 : Fin 2) then f₀ x else f₁ x),
    Fin.prod_univ_two]
  simp

private noncomputable def gConst (t : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) t

private noncomputable def gLin (t : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ 2 * s - 1) t

private lemma integrable_gConst : Integrable gConst (volume : Measure ℝ) :=
  (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma integrable_gLin : Integrable gLin (volume : Measure ℝ) :=
  ((((continuous_const.mul continuous_id).sub
    continuous_const).continuousOn).integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma integral_gConst_eq : ∫ t : ℝ, gConst t = 1 := by
  unfold gConst
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp

private lemma integral_gLin_eq : ∫ t : ℝ, gLin t = 0 := by
  unfold gLin
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t - 1) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa using h1.fun_sub (hasDerivAt_id t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable 0 1)]
  norm_num

private lemma depJointDensity_eq_separable (θ : EuclideanSpace ℝ (Fin 2))
    (y : SensorSpace 2 (fun _ ↦ 1)) :
    depJointDensity θ y =
      prod2 (fun x ↦ gConst (x 0)) (fun x ↦ gConst (x 0)) y +
        θ 0 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gConst (x 0)) y +
        θ 1 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gLin (x 0)) y := by
  rw [depJointDensity_def, prod2_apply, prod2_apply, prod2_apply]
  by_cases h0 : y 0 0 ∈ Set.Icc (0 : ℝ) 1 <;> by_cases h1 : y 1 0 ∈ Set.Icc (0 : ℝ) 1
  · simp [gConst, gLin, h0, h1, Set.indicator_of_mem]
  · simp [gConst, gLin, h0, h1, Set.indicator_of_mem, Set.indicator_of_notMem]
  · simp [gConst, gLin, h0, h1, Set.indicator_of_mem, Set.indicator_of_notMem]
  · simp [gConst, gLin, h0, h1, Set.indicator_of_notMem]

/-- Integrability of `depJointDensity θ` with respect to `sensorVolume (fun _ ↦ 1)`. -/
theorem depJointDensity_integrable (θ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (depJointDensity θ) (sensorVolume (fun _ ↦ 1)) := by
  have heq : depJointDensity θ = fun y ↦
      prod2 (fun x ↦ gConst (x 0)) (fun x ↦ gConst (x 0)) y +
        θ 0 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gConst (x 0)) y +
        θ 1 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gLin (x 0)) y :=
    funext (depJointDensity_eq_separable θ)
  rw [heq]
  have i1 := integrable_prod2 (integrable_comp_coord0 integrable_gConst)
    (integrable_comp_coord0 integrable_gConst)
  have i2 := (integrable_prod2 (integrable_comp_coord0 integrable_gLin)
    (integrable_comp_coord0 integrable_gConst)).const_mul (θ 0)
  have i3 := (integrable_prod2 (integrable_comp_coord0 integrable_gLin)
    (integrable_comp_coord0 integrable_gLin)).const_mul (θ 1)
  exact (i1.add i2).add i3

/-- Total integral normalization $\int p(y \mid \theta)\,dy = 1$ for all
$\theta \in \mathbb{R}^2$. -/
theorem depJointDensity_integral_eq_one (θ : EuclideanSpace ℝ (Fin 2)) :
    ∫ y, depJointDensity θ y ∂(sensorVolume (fun _ ↦ 1)) = 1 := by
  have heq : depJointDensity θ = fun y ↦
      prod2 (fun x ↦ gConst (x 0)) (fun x ↦ gConst (x 0)) y +
        θ 0 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gConst (x 0)) y +
        θ 1 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gLin (x 0)) y :=
    funext (depJointDensity_eq_separable θ)
  rw [heq]
  let f1 := prod2 (fun x ↦ gConst (x 0)) (fun x ↦ gConst (x 0))
  let f2 := fun y ↦ θ 0 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gConst (x 0)) y
  let f3 := fun y ↦ θ 1 * prod2 (fun x ↦ gLin (x 0)) (fun x ↦ gLin (x 0)) y
  have i1 : Integrable f1 (sensorVolume (fun _ ↦ 1)) :=
    integrable_prod2 (integrable_comp_coord0 integrable_gConst)
      (integrable_comp_coord0 integrable_gConst)
  have i2 : Integrable f2 (sensorVolume (fun _ ↦ 1)) :=
    (integrable_prod2 (integrable_comp_coord0 integrable_gLin)
      (integrable_comp_coord0 integrable_gConst)).const_mul (θ 0)
  have i3 : Integrable f3 (sensorVolume (fun _ ↦ 1)) :=
    (integrable_prod2 (integrable_comp_coord0 integrable_gLin)
      (integrable_comp_coord0 integrable_gLin)).const_mul (θ 1)
  have h12 : ∫ y, (f1 y + f2 y + f3 y) ∂(sensorVolume (fun _ ↦ 1)) =
      ∫ y, (f1 y + f2 y) ∂(sensorVolume (fun _ ↦ 1)) + ∫ y, f3 y ∂(sensorVolume (fun _ ↦ 1)) :=
    integral_add (i1.add i2) i3
  have h1 : ∫ y, (f1 y + f2 y) ∂(sensorVolume (fun _ ↦ 1)) =
      ∫ y, f1 y ∂(sensorVolume (fun _ ↦ 1)) + ∫ y, f2 y ∂(sensorVolume (fun _ ↦ 1)) :=
    integral_add i1 i2
  rw [h12, h1]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_prod2, integral_prod2, integral_prod2]
  simp_rw [integral_comp_coord0, integral_gConst_eq, integral_gLin_eq]
  ring

private noncomputable def bitInd (c : ℝ) (b : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if thresholdBit c x = b then 1 else 0

private lemma bitInd_mul_gConst_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b : Fin 2)
    (x : EuclideanSpace ℝ (Fin 1)) :
    bitInd c b x * gConst (x 0) =
      (if b = 0 then Set.Ico (0 : ℝ) c else Set.Icc c 1).indicator (fun _ ↦ 1) (x 0) := by
  dsimp [bitInd, gConst]
  rcases fin_two_cases b with rfl | rfl
  · simp only [↓reduceIte, thresholdBit_eq_zero_iff]
    by_cases h0 : 0 ≤ x 0 <;> by_cases hc : x 0 < c <;> by_cases h1 : x 0 ≤ 1
    · simp [Set.indicator, h0, hc, h1]
    · exfalso; exact h1 (hc.le.trans hc1)
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]
  · simp only [one_ne_zero, ↓reduceIte, thresholdBit_eq_one_iff]
    by_cases h0 : 0 ≤ x 0 <;> by_cases hc : c ≤ x 0 <;> by_cases h1 : x 0 ≤ 1
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · exfalso; exact h0 (hc0.trans hc)
    · exfalso; exact h0 (hc0.trans hc)
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]

private lemma bitInd_mul_gLin_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b : Fin 2)
    (x : EuclideanSpace ℝ (Fin 1)) :
    bitInd c b x * gLin (x 0) =
      (if b = 0 then Set.Ico (0 : ℝ) c else Set.Icc c 1).indicator (fun s ↦ 2 * s - 1) (x 0) := by
  dsimp [bitInd, gLin]
  rcases fin_two_cases b with rfl | rfl
  · simp only [↓reduceIte, thresholdBit_eq_zero_iff]
    by_cases h0 : 0 ≤ x 0 <;> by_cases hc : x 0 < c <;> by_cases h1 : x 0 ≤ 1
    · simp [Set.indicator, h0, hc, h1]
    · exfalso; exact h1 (hc.le.trans hc1)
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]
  · simp only [one_ne_zero, ↓reduceIte, thresholdBit_eq_one_iff]
    by_cases h0 : 0 ≤ x 0 <;> by_cases hc : c ≤ x 0 <;> by_cases h1 : x 0 ≤ 1
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · simp [Set.indicator, h0, hc, h1]
    · exfalso; exact h0 (hc0.trans hc)
    · exfalso; exact h0 (hc0.trans hc)
    · simp [Set.indicator, h0, hc]
    · simp [Set.indicator, h0, hc]

private noncomputable def mu1 (c : ℝ) (b : Fin 2) : ℝ :=
  if b = 0 then c else 1 - c

private noncomputable def mu2 (c : ℝ) (b : Fin 2) : ℝ :=
  if b = 0 then c ^ 2 - c else c - c ^ 2

private lemma integrable_bit_const {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ bitInd c b x * gConst (x 0))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  simp_rw [bitInd_mul_gConst_eq hc0 hc1 b]
  refine integrable_comp_coord0 ?_
  rcases fin_two_cases b with rfl | rfl
  · simp only [↓reduceIte]
    exact (continuousOn_const.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  · simp only [one_ne_zero, ↓reduceIte]
    exact (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma integrable_bit_lin {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ bitInd c b x * gLin (x 0))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  simp_rw [bitInd_mul_gLin_eq hc0 hc1 b]
  refine integrable_comp_coord0 ?_
  have hcont : Continuous (fun s : ℝ ↦ 2 * s - 1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  rcases fin_two_cases b with rfl | rfl
  · simp only [↓reduceIte]
    exact (hcont.continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  · simp only [one_ne_zero, ↓reduceIte]
    exact (hcont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma integral_bit_const {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 1), bitInd c b x * gConst (x 0) = mu1 c b := by
  simp_rw [bitInd_mul_gConst_eq hc0 hc1 b]
  rw [integral_comp_coord0]
  rcases fin_two_cases b with rfl | rfl
  · simp only [↓reduceIte, mu1]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc0]
    simp
  · simp only [one_ne_zero, ↓reduceIte, mu1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc1]
    simp

private lemma integral_bit_lin {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 1), bitInd c b x * gLin (x 0) = mu2 c b := by
  simp_rw [bitInd_mul_gLin_eq hc0 hc1 b]
  rw [integral_comp_coord0]
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa using h1.fun_sub (hasDerivAt_id t)
  have hint : ∀ a b' : ℝ, IntervalIntegrable (fun s : ℝ ↦ 2 * s - 1) volume a b' := fun a b' ↦
    ((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable a b'
  rcases fin_two_cases b with rfl | rfl
  · simp only [↓reduceIte, mu2]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hint 0 c)]
    ring
  · simp only [one_ne_zero, ↓reduceIte, mu2]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hint c 1)]
    ring

private lemma quantizedPmf_threshold_pair {c₀ c₁ : ℝ} (hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1)
    (hc₁0 : 0 ≤ c₁) (hc₁1 : c₁ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → Fin 2) :
    quantizedPmf depJointDensity ![thresholdBit c₀, thresholdBit c₁] θ u =
      mu1 c₀ (u 0) * mu1 c₁ (u 1) + θ 0 * (mu2 c₀ (u 0) * mu1 c₁ (u 1)) +
        θ 1 * (mu2 c₀ (u 0) * mu2 c₁ (u 1)) := by
  let I : QuantizerProfile 2 (fun _ ↦ 1) := ![thresholdBit c₀, thresholdBit c₁]
  have hI_meas : ∀ i : Fin 2, Measurable (I i) := fun i ↦ by
    rcases fin_two_cases i with rfl | rfl <;> exact measurable_thresholdBit _
  rw [quantizedPmf_def, ← integral_indicator (measurableSet_quantizationCell hI_meas u)]
  let f1 := prod2 (fun x ↦ bitInd c₀ (u 0) x * gConst (x 0))
    (fun x ↦ bitInd c₁ (u 1) x * gConst (x 0))
  let f2 := fun y ↦ θ 0 * prod2 (fun x ↦ bitInd c₀ (u 0) x * gLin (x 0))
    (fun x ↦ bitInd c₁ (u 1) x * gConst (x 0)) y
  let f3 := fun y ↦ θ 1 * prod2 (fun x ↦ bitInd c₀ (u 0) x * gLin (x 0))
    (fun x ↦ bitInd c₁ (u 1) x * gLin (x 0)) y
  have hind : (quantizationCell I u).indicator (depJointDensity θ) = fun y ↦
      f1 y + f2 y + f3 y := by
    ext y
    dsimp only [f1, f2, f3]
    rw [Set.indicator]
    split_ifs with hy
    · rw [mem_quantizationCell_iff, funext_iff] at hy
      have hy0 : thresholdBit c₀ (y 0) = u 0 := by
        simpa [I, jointQuantizer_apply] using hy 0
      have hy1 : thresholdBit c₁ (y 1) = u 1 := by
        simpa [I, jointQuantizer_apply] using hy 1
      rw [depJointDensity_eq_separable]
      simp only [prod2_apply, bitInd, hy0, hy1, ↓reduceIte, one_mul]
    · have hnot : ¬ (thresholdBit c₀ (y 0) = u 0 ∧ thresholdBit c₁ (y 1) = u 1) := by
        intro ⟨h0, h1⟩
        apply hy
        rw [mem_quantizationCell_iff, funext_iff]
        intro i
        rcases fin_two_cases i with rfl | rfl
        · simpa [I, jointQuantizer_apply] using h0
        · simpa [I, jointQuantizer_apply] using h1
      rw [not_and_or] at hnot
      simp only [prod2_apply, bitInd]
      rcases hnot with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [hind]
  have i1 : Integrable f1 (sensorVolume (fun _ ↦ 1)) :=
    integrable_prod2 (integrable_bit_const hc₀0 hc₀1 (u 0))
      (integrable_bit_const hc₁0 hc₁1 (u 1))
  have i2 : Integrable f2 (sensorVolume (fun _ ↦ 1)) :=
    (integrable_prod2 (integrable_bit_lin hc₀0 hc₀1 (u 0))
      (integrable_bit_const hc₁0 hc₁1 (u 1))).const_mul (θ 0)
  have i3 : Integrable f3 (sensorVolume (fun _ ↦ 1)) :=
    (integrable_prod2 (integrable_bit_lin hc₀0 hc₀1 (u 0))
      (integrable_bit_lin hc₁0 hc₁1 (u 1))).const_mul (θ 1)
  have h12 : ∫ y, (f1 y + f2 y + f3 y) ∂(sensorVolume (fun _ ↦ 1)) =
      ∫ y, (f1 y + f2 y) ∂(sensorVolume (fun _ ↦ 1)) + ∫ y, f3 y ∂(sensorVolume (fun _ ↦ 1)) :=
    integral_add (i1.add i2) i3
  have h1 : ∫ y, (f1 y + f2 y) ∂(sensorVolume (fun _ ↦ 1)) =
      ∫ y, f1 y ∂(sensorVolume (fun _ ↦ 1)) + ∫ y, f2 y ∂(sensorVolume (fun _ ↦ 1)) :=
    integral_add i1 i2
  rw [h12, h1]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_prod2, integral_prod2, integral_prod2,
    integral_bit_const hc₀0 hc₀1 (u 0), integral_bit_const hc₁0 hc₁1 (u 1),
    integral_bit_lin hc₀0 hc₀1 (u 0), integral_bit_lin hc₁0 hc₁1 (u 1)]

/-- Explicit affine closed form for `quantizedPmf depJointDensity (depQuantizer 0)`. -/
theorem quantizedPmf_depQuantizer_zero (θ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → Fin 2) :
    quantizedPmf depJointDensity (depQuantizer 0) θ u =
      1 / 4 + θ 0 * ((if u 0 = 0 then (-1 / 4 : ℝ) else 1 / 4) * (1 / 2)) +
        θ 1 * ((if u 0 = 0 then (-1 / 4 : ℝ) else 1 / 4) *
          (if u 1 = 0 then (-1 / 4 : ℝ) else 1 / 4)) := by
  rw [depQuantizer_zero, quantizedPmf_threshold_pair (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  have h1 : ∀ b : Fin 2, mu1 (1 / 2) b = 1 / 2 := fun b ↦ by
    rcases fin_two_cases b with rfl | rfl <;> norm_num [mu1]
  have h2 : ∀ b : Fin 2, mu2 (1 / 2) b = if b = 0 then (-1 / 4 : ℝ) else 1 / 4 := fun b ↦ by
    rcases fin_two_cases b with rfl | rfl <;> norm_num [mu2]
  rw [h1 (u 0), h1 (u 1), h2 (u 0), h2 (u 1)]
  ring

/-- Explicit affine closed form for `quantizedPmf depJointDensity (depQuantizer 1)`. -/
theorem quantizedPmf_depQuantizer_one (θ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → Fin 2) :
    quantizedPmf depJointDensity (depQuantizer 1) θ u =
      (if u 0 = 0 then (1 / 4 : ℝ) else 3 / 4) * (1 / 2) +
        θ 0 * ((if u 0 = 0 then (-3 / 16 : ℝ) else 3 / 16) * (1 / 2)) +
        θ 1 * ((if u 0 = 0 then (-3 / 16 : ℝ) else 3 / 16) *
          (if u 1 = 0 then (-1 / 4 : ℝ) else 1 / 4)) := by
  rw [depQuantizer_one, quantizedPmf_threshold_pair (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  have h1 : ∀ b : Fin 2, mu1 (1 / 4) b = if b = 0 then (1 / 4 : ℝ) else 3 / 4 := fun b ↦ by
    rcases fin_two_cases b with rfl | rfl <;> norm_num [mu1]
  have h1' : mu1 (1 / 2) (u 1) = 1 / 2 := by
    rcases fin_two_cases (u 1) with hu | hu <;> simp [mu1, hu]; norm_num
  have h2a : ∀ b : Fin 2, mu2 (1 / 4) b = if b = 0 then (-3 / 16 : ℝ) else 3 / 16 := fun b ↦ by
    rcases fin_two_cases b with rfl | rfl <;> norm_num [mu2]
  have h2b : ∀ b : Fin 2, mu2 (1 / 2) b = if b = 0 then (-1 / 4 : ℝ) else 1 / 4 := fun b ↦ by
    rcases fin_two_cases b with rfl | rfl <;> norm_num [mu2]
  rw [h1 (u 0), h1', h2a (u 0), h2b (u 1)]

end IntegralComputations

/-! ### 2. Domain Bounds, Positivity, Measurability, Identifiability, and Smoothness -/

/-- Coordinate bounds $|\theta_0| \le 1/4$ and $|\theta_1| \le 1/2$ on `depDomain`. -/
theorem depDomain_abs_bounds {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ depDomain) :
    |θ 0| ≤ 1 / 4 ∧ |θ 1| ≤ 1 / 2 := by
  rw [depDomain_def, Metric.mem_closedBall, dist_eq_norm] at hθ
  have h0 : |θ 0 - depTheta0 0| ≤ 1 / 4 :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (θ - depTheta0) 0)).trans hθ
  have h1 : |θ 1 - depTheta0 1| ≤ 1 / 4 :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (θ - depTheta0) 1)).trans hθ
  have hd0 : depTheta0 0 = 0 := by simp [depTheta0_def]
  have hd1 : depTheta0 1 = 1 / 4 := by simp [depTheta0_def]
  rw [hd0, sub_zero] at h0
  rw [hd1] at h1
  refine ⟨h0, ?_⟩
  have htri : |θ 1| ≤ |θ 1 - 1 / 4| + |1 / 4| := by
    calc |θ 1| = |(θ 1 - 1 / 4) + 1 / 4| := by ring_nf
      _ ≤ |θ 1 - 1 / 4| + |1 / 4| := abs_add_le _ _
  linarith [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

/-- Strict positivity of `quantizedPmf depJointDensity (depQuantizer j) θ u` on `depDomain`. -/
theorem depPmf_pos (j : Fin 2) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ depDomain)
    (u : Fin 2 → Fin 2) :
    0 < quantizedPmf depJointDensity (depQuantizer j) θ u := by
  obtain ⟨h0, h1⟩ := depDomain_abs_bounds hθ
  obtain ⟨h0l, h0u⟩ := abs_le.mp h0
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  rcases fin_two_cases j with rfl | rfl
  · rw [quantizedPmf_depQuantizer_zero]
    rcases fin_two_cases (u 0) with hu0 | hu0 <;>
      rcases fin_two_cases (u 1) with hu1 | hu1 <;>
      simp [hu0, hu1] <;> linarith
  · rw [quantizedPmf_depQuantizer_one]
    rcases fin_two_cases (u 0) with hu0 | hu0 <;>
      rcases fin_two_cases (u 1) with hu1 | hu1 <;>
      simp [hu0, hu1] <;> linarith

/-- Measurability of every sensor component of `depQuantizer`. -/
theorem depQuantizer_measurable (j : Fin 2) (i : Fin 2) :
    Measurable (depQuantizer j i) := by
  rcases fin_two_cases j with rfl | rfl <;>
    rcases fin_two_cases i with rfl | rfl
  · rw [depQuantizer_zero]; exact measurable_thresholdBit _
  · rw [depQuantizer_zero]; exact measurable_thresholdBit _
  · rw [depQuantizer_one]; exact measurable_thresholdBit _
  · rw [depQuantizer_one]; exact measurable_thresholdBit _

/-- Global parameter identifiability of `quantizedPmf depJointDensity (depQuantizer 0)`. -/
theorem depPmf0_identifiable {θ θ' : EuclideanSpace ℝ (Fin 2)} (hne : θ ≠ θ') :
    ∃ u : Fin 2 → Fin 2,
      quantizedPmf depJointDensity (depQuantizer 0) θ u ≠
        quantizedPmf depJointDensity (depQuantizer 0) θ' u := by
  by_contra! hall
  have hsum0 : (quantizedPmf depJointDensity (depQuantizer 0) θ ![1, 0] +
      quantizedPmf depJointDensity (depQuantizer 0) θ ![1, 1]) -
      (quantizedPmf depJointDensity (depQuantizer 0) θ ![0, 0] +
      quantizedPmf depJointDensity (depQuantizer 0) θ ![0, 1]) =
      (quantizedPmf depJointDensity (depQuantizer 0) θ' ![1, 0] +
      quantizedPmf depJointDensity (depQuantizer 0) θ' ![1, 1]) -
      (quantizedPmf depJointDensity (depQuantizer 0) θ' ![0, 0] +
      quantizedPmf depJointDensity (depQuantizer 0) θ' ![0, 1]) := by
    rw [hall ![1, 0], hall ![1, 1], hall ![0, 0], hall ![0, 1]]
  have hsum1 : (quantizedPmf depJointDensity (depQuantizer 0) θ ![0, 0] +
      quantizedPmf depJointDensity (depQuantizer 0) θ ![1, 1]) -
      (quantizedPmf depJointDensity (depQuantizer 0) θ ![0, 1] +
      quantizedPmf depJointDensity (depQuantizer 0) θ ![1, 0]) =
      (quantizedPmf depJointDensity (depQuantizer 0) θ' ![0, 0] +
      quantizedPmf depJointDensity (depQuantizer 0) θ' ![1, 1]) -
      (quantizedPmf depJointDensity (depQuantizer 0) θ' ![0, 1] +
      quantizedPmf depJointDensity (depQuantizer 0) θ' ![1, 0]) := by
    rw [hall ![0, 0], hall ![1, 1], hall ![0, 1], hall ![1, 0]]
  simp only [quantizedPmf_depQuantizer_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, one_ne_zero, ↓reduceIte] at hsum0 hsum1
  have hθ0 : θ 0 = θ' 0 := by linarith
  have hθ1 : θ 1 = θ' 1 := by linarith
  exact hne (by ext i; rcases fin_two_cases i with rfl | rfl <;> assumption)

private lemma contDiff_affine_pmf (a b c : ℝ) :
    ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ a + θ 0 * b + θ 1 * c) := by
  have hp0 : ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hp1 : ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  exact (contDiff_const.add (hp0.mul contDiff_const)).add (hp1.mul contDiff_const)

/-- $C^4$ smoothness of `quantizedPmf depJointDensity (depQuantizer j) · u` on $\mathbb{R}^2$. -/
theorem depPmf_contDiff (j : Fin 2) (u : Fin 2 → Fin 2) :
    ContDiff ℝ 4 (fun θ ↦ quantizedPmf depJointDensity (depQuantizer j) θ u) := by
  rcases fin_two_cases j with rfl | rfl
  · simp_rw [quantizedPmf_depQuantizer_zero]
    exact contDiff_affine_pmf _ _ _
  · simp_rw [quantizedPmf_depQuantizer_one]
    exact contDiff_affine_pmf _ _ _

end Papers.arxiv_1208_4161

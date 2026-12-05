module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27),
https://arxiv.org/abs/1211.6399. Original paper copyright (c) 2012 Mostafa Hassanlou and
Hamid Vaezi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1211_6399.BergmanSpaces
public import Papers.arxiv_1211_6399.HardySpaces

/-!
# Weighted Composition Operators and Upper Norm Bounds (Proposition `\label{g1}`)

This module defines the weighted composition operator $uC_\varphi(f)(z) = u(z) f(\varphi(z))$
acting from weak vector-valued weighted Bergman spaces $wA_v^p(X)$ to strong spaces $A_{v'}^p(X)$
and from weak vector-valued weighted Hardy spaces $wH_v^p(X)$ to strong spaces $H_{v'}^p(X)$,
and proves both parts of Proposition `\label{g1}` (`\eqref{r2}` and `\eqref{r1}`).

## Main declarations

* `Papers.arxiv_1211_6399.bergmanWeightedCompIntegrand`,
  `Papers.arxiv_1211_6399.bergmanWeightedCompKernelENNReal`,
  `Papers.arxiv_1211_6399.lintegral_weightedComp_le`,
  `Papers.arxiv_1211_6399.weightedCompBergmanCLM`,
  `Papers.arxiv_1211_6399.norm_weightedCompBergmanCLM_le`,
  `Papers.arxiv_1211_6399.norm_weightedCompBergmanCLM_le_of_realizes`: the Bergman kernel
  integrand, unconditional `ℝ≥0∞` domination, bounded continuous linear operator
  `wA_v^p(X) →L[ℂ] A_{v'}^p(X)` under integrability of the kernel, and the upper operator-norm
  estimate `\eqref{r2}`.
* `Papers.arxiv_1211_6399.hardyWeightedCompIntegrand`,
  `Papers.arxiv_1211_6399.hardyWeightedCompMean`,
  `Papers.arxiv_1211_6399.weightedRadialMean_comp_le`,
  `Papers.arxiv_1211_6399.weightedCompHardyCLM`,
  `Papers.arxiv_1211_6399.norm_weightedCompHardyCLM_le`,
  `Papers.arxiv_1211_6399.norm_weightedCompHardyCLM_le_iSup_rpow`,
  `Papers.arxiv_1211_6399.norm_weightedCompHardyCLM_le_of_realizes`: the Hardy kernel integrand
  and radial circle means, unconditional radial-mean domination, bounded continuous linear operator
  `wH_v^p(X) →L[ℂ] H_{v'}^p(X)` under uniform boundedness of the radial means, and the upper
  operator-norm estimate `\eqref{r1}`.

## Source correspondence

In `main.tex` (arXiv:1211.6399v1):
- Section 1 (lines 86-88): weighted composition operator $uC_\varphi(f)(z) = u(z) f(\varphi(z))$.
- Section 2 (`\label{g1}`, `\eqref{r2}`, lines 105-111):
  `Papers.arxiv_1211_6399.weightedCompBergmanCLM`,
  `Papers.arxiv_1211_6399.norm_weightedCompBergmanCLM_le`.
- Section 2 (`\label{g1}`, `\eqref{r1}`, lines 112-114):
  `Papers.arxiv_1211_6399.weightedCompHardyCLM`,
  `Papers.arxiv_1211_6399.norm_weightedCompHardyCLM_le`.

## Formalization Notes

None for Proposition `\label{g1}` itself (noting that in the source TeX `\end{prop}` appears
between `\eqref{r2}` and `\eqref{r1}` and the proof display line 124 prints $(1-|z|^2)^2$ in place
of $(1-|\varphi(z)|^2)^2$).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1211_6399

open Complex

private lemma measurable_of_continuousOn_ball_of_eq_zero {g : ℂ → ℝ}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → g z = 0) :
    Measurable g := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ g ⁻¹' U) :=
    hg.isOpen_inter_preimage isOpen_ball hU
  by_cases h0U : (0 : ℝ) ∈ U
  · have hpre : g ⁻¹' U = (ball (0 : ℂ) 1 ∩ g ⁻¹' U) ∪ (ball (0 : ℂ) 1)ᶜ := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, h0 hz, h0U]
    rw [hpre]
    exact hopen.measurableSet.union isOpen_ball.measurableSet.compl
  · have hpre : g ⁻¹' U = ball (0 : ℂ) 1 ∩ g ⁻¹' U := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, h0 hz, h0U]
    rw [hpre]
    exact hopen.measurableSet

/-! ### Section 1: Bergman Weighted Composition and Proposition `\label{g1}` (`\eqref{r2}`) -/

section BergmanWeightedComposition

/-- Kernel integrand `‖u z‖ ^ p * v' z / ((1 - ‖φ z‖ ^ 2) ^ 2 * v (φ z))` appearing in
`\eqref{r2}` and `\eqref{r4}` for weighted composition operators $uC_\varphi : wA_v^p(X) \to
A_{v'}^p(X)$. Outside `Metric.ball (0 : ℂ) 1`, this vanishes since `v' z = 0`. -/
def bergmanWeightedCompIntegrand (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) (z : ℂ) : ℝ :=
  ‖u z‖ ^ p * v' z / ((1 - ‖φ z‖ ^ 2) ^ 2 * v (φ z))

/-- Definitional expansion of `Papers.arxiv_1211_6399.bergmanWeightedCompIntegrand`. -/
theorem bergmanWeightedCompIntegrand_def (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) (z : ℂ) :
    bergmanWeightedCompIntegrand u φ v v' p z =
      ‖u z‖ ^ p * v' z / ((1 - ‖φ z‖ ^ 2) ^ 2 * v (φ z)) :=
  rfl

/-- `Papers.arxiv_1211_6399.bergmanWeightedCompIntegrand` is everywhere nonnegative. -/
theorem bergmanWeightedCompIntegrand_nonneg (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) (z : ℂ) :
    0 ≤ bergmanWeightedCompIntegrand u φ v v' p z :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z))
    (mul_nonneg (sq_nonneg _) (v.nonneg _))

/-- Outside `Metric.ball (0 : ℂ) 1`,
`Papers.arxiv_1211_6399.bergmanWeightedCompIntegrand` vanishes. -/
@[simp, grind =]
theorem bergmanWeightedCompIntegrand_apply_of_notMem (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanWeightedCompIntegrand u φ v v' p z = 0 := by
  rw [bergmanWeightedCompIntegrand_def, v'.apply_of_notMem hz, mul_zero, zero_div]

/-- Continuity of `Papers.arxiv_1211_6399.bergmanWeightedCompIntegrand` on
`Metric.ball (0 : ℂ) 1` when `0 ≤ p`, `u` and `φ` are holomorphic on `Metric.ball (0 : ℂ) 1`, and
`φ` maps the disc into itself. -/
theorem continuousOn_bergmanWeightedCompIntegrand (u φ : ℂ → ℂ) (v v' : DiskWeight) {p : ℝ}
    (hp : 0 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1)) :
    ContinuousOn (bergmanWeightedCompIntegrand u φ v v' p) (ball (0 : ℂ) 1) := by
  refine ((hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp).mul v'.continuousOn).div ?_ ?_
  · refine (((continuousOn_const.sub (hφ.continuousOn.norm.pow 2)).pow 2).mul
      (v.continuousOn.comp hφ.continuousOn hφ_maps))
  · intro z hz
    have hφ1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz)
    have h1 : 0 < (1 - ‖φ z‖ ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [norm_nonneg (φ z)])
    exact mul_ne_zero h1.ne' (v.pos (hφ_maps hz)).ne'

/-- Borel measurability of `Papers.arxiv_1211_6399.bergmanWeightedCompIntegrand` on `ℂ` when
`0 ≤ p`, `u` and `φ` are holomorphic on `Metric.ball (0 : ℂ) 1`, and `φ` maps the disc into
itself. -/
theorem measurable_bergmanWeightedCompIntegrand (u φ : ℂ → ℂ) (v v' : DiskWeight) {p : ℝ}
    (hp : 0 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1)) :
    Measurable (bergmanWeightedCompIntegrand u φ v v' p) :=
  measurable_of_continuousOn_ball_of_eq_zero
    (continuousOn_bergmanWeightedCompIntegrand u φ v v' hp hu hφ hφ_maps)
    (fun _ hz ↦ bergmanWeightedCompIntegrand_apply_of_notMem u φ v v' p hz)

/-- Extended nonnegative kernel integral
`∫⁻ z, ENNReal.ofReal (bergmanWeightedCompIntegrand u φ v v' p z) ∂diskAreaMeasure`. -/
def bergmanWeightedCompKernelENNReal (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (bergmanWeightedCompIntegrand u φ v v' p z) ∂diskAreaMeasure

/-- Definitional expansion of `Papers.arxiv_1211_6399.bergmanWeightedCompKernelENNReal`. -/
theorem bergmanWeightedCompKernelENNReal_def (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) :
    bergmanWeightedCompKernelENNReal u φ v v' p =
      ∫⁻ z, ENNReal.ofReal (bergmanWeightedCompIntegrand u φ v v' p z) ∂diskAreaMeasure :=
  rfl

/-- Finiteness of `Papers.arxiv_1211_6399.bergmanWeightedCompKernelENNReal` is equivalent to
`Integrable` for `Papers.arxiv_1211_6399.bergmanWeightedCompIntegrand` against
`Complex.diskAreaMeasure`. -/
theorem bergmanWeightedCompKernelENNReal_lt_top_iff_integrable {u φ : ℂ → ℂ} {v v' : DiskWeight}
    {p : ℝ} (hp : 0 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1)) :
    bergmanWeightedCompKernelENNReal u φ v v' p < ⊤ ↔
      Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure := by
  have hm := measurable_bergmanWeightedCompIntegrand u φ v v' hp hu hφ hφ_maps
  rw [bergmanWeightedCompKernelENNReal_def]
  constructor
  · intro hlt
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (bergmanWeightedCompIntegrand_nonneg u φ v v' p))]
    exact hlt
  · intro hint
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (bergmanWeightedCompIntegrand_nonneg u φ v v' p))).mp hint.hasFiniteIntegral

/-- When `bergmanWeightedCompIntegrand` is integrable against `diskAreaMeasure`, its `ℝ≥0∞`
integral equals `ENNReal.ofReal` of its Bochner integral. -/
theorem bergmanWeightedCompKernelENNReal_eq_ofReal {u φ : ℂ → ℂ} {v v' : DiskWeight} {p : ℝ}
    (hint : Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure) :
    bergmanWeightedCompKernelENNReal u φ v v' p =
      ENNReal.ofReal (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) :=
  (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall
    (bergmanWeightedCompIntegrand_nonneg u φ v v' p))).symm

/-- Pointwise weighted norm estimate for `u z • f (φ z)` at `z ∈ Metric.ball (0 : ℂ) 1` when
`v = |μ|` (`HasAnalyticModulus v μ`) and `1 ≤ p`. -/
theorem weightedComp_norm_rpow_mul_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (f : WeakWeightedBergmanSpace v p X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖u z • f (φ z)‖ ^ p * v' z ≤
      bergmanWeightedCompIntegrand u φ v v' p z * ‖f‖ ^ p := by
  have heval := f.norm_eval_le_of_hasAnalyticModulus hv (hφ_maps hz)
  have hmul : ‖f (φ z)‖ ^ p * (‖u z‖ ^ p * v' z) ≤
      (((1 - ‖φ z‖ ^ 2) ^ 2 * v (φ z))⁻¹ * ‖f‖ ^ p) * (‖u z‖ ^ p * v' z) :=
    mul_le_mul_of_nonneg_right heval (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z))
  calc ‖u z • f (φ z)‖ ^ p * v' z
      = (‖u z‖ * ‖f (φ z)‖) ^ p * v' z := by rw [norm_smul]
    _ = ‖f (φ z)‖ ^ p * (‖u z‖ ^ p * v' z) := by
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring
    _ ≤ (((1 - ‖φ z‖ ^ 2) ^ 2 * v (φ z))⁻¹ * ‖f‖ ^ p) * (‖u z‖ ^ p * v' z) := hmul
    _ = bergmanWeightedCompIntegrand u φ v v' p z * ‖f‖ ^ p := by
        rw [bergmanWeightedCompIntegrand_def, div_eq_mul_inv]; ring

/-- Unconditional `ℝ≥0∞` version of Proposition `\label{g1}` (`\eqref{r2}`): for every
`f : WeakWeightedBergmanSpace v p X`, the weighted $A_{v'}^p$-energy of `z ↦ u z • f (φ z)` is
bounded by `bergmanWeightedCompKernelENNReal u φ v v' p * ENNReal.ofReal (‖f‖ ^ p)`. -/
theorem lintegral_weightedComp_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (f : WeakWeightedBergmanSpace v p X) :
    ∫⁻ z, ENNReal.ofReal (‖u z • f (φ z)‖ ^ p * v' z) ∂diskAreaMeasure ≤
      bergmanWeightedCompKernelENNReal u φ v v' p * ENNReal.ofReal (‖f‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hm : Measurable (fun z ↦ ENNReal.ofReal (bergmanWeightedCompIntegrand u φ v v' p z)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_bergmanWeightedCompIntegrand u φ v v' hp0.le hu hφ hφ_maps)
  rw [bergmanWeightedCompKernelENNReal_def, ← lintegral_mul_const (ENNReal.ofReal (‖f‖ ^ p)) hm]
  refine lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  rw [← ENNReal.ofReal_mul (bergmanWeightedCompIntegrand_nonneg u φ v v' p z)]
  exact ENNReal.ofReal_le_ofReal (weightedComp_norm_rpow_mul_le hv hφ_maps f hz)

/-- Under integrability of `bergmanWeightedCompIntegrand`, `z ↦ u z • f (φ z)` lies in
`MemLp _ (ENNReal.ofReal p) v'.areaMeasure` for every `f : WeakWeightedBergmanSpace v p X`. -/
theorem memLp_weightedComp_of_integrable {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hint : Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure)
    (f : WeakWeightedBergmanSpace v p X) :
    MemLp (fun z ↦ u z • f (φ z)) (ENNReal.ofReal p) v'.areaMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hcomp_diff : DifferentiableOn ℂ (fun z ↦ u z • f (φ z)) (ball (0 : ℂ) 1) :=
    hu.smul (f.differentiableOn.comp hφ hφ_maps)
  have haesm_disk : AEStronglyMeasurable (fun z ↦ ‖u z • f (φ z)‖ ^ p * v' z) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      ((hcomp_diff.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).mul v'.continuousOn)
  have haesm_v' : AEStronglyMeasurable (fun z ↦ u z • f (φ z)) v'.areaMeasure := by
    rw [DiskWeight.areaMeasure_def]
    exact (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hcomp_diff.continuousOn).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hint_comp : Integrable (fun z ↦ ‖u z • f (φ z)‖ ^ p * v' z) diskAreaMeasure := by
    refine (hint.mul_const (‖f‖ ^ p)).mono' haesm_disk
      (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z))]
    exact weightedComp_norm_rpow_mul_le hv hφ_maps f hz
  refine (integrable_norm_rpow_iff haesm_v' (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  exact v'.integrable_areaMeasure_real_iff.mpr hint_comp

/-- **Bounded weighted composition operator $uC_\varphi : wA_v^p(X) \to A_{v'}^p(X)$** when
`bergmanWeightedCompIntegrand` is integrable against `diskAreaMeasure`. -/
def weightedCompBergmanCLM {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hint : Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure) :
    WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WeightedBergmanSpace.mkOfDifferentiableOn v' p
        (fun z ↦ u z • f (φ z)) (hu.smul (f.differentiableOn.comp hφ hφ_maps))
        (memLp_weightedComp_of_integrable hv hu hφ hφ_maps hint f)
      map_add' := fun f g ↦ by
        ext z hz
        rw [WeightedBergmanSpace.add_apply,
          WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
          WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
          WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
          WeakWeightedBergmanSpace.add_apply, smul_add]
      map_smul' := fun c f ↦ by
        ext z hz
        rw [RingHom.id_apply, WeightedBergmanSpace.smul_apply,
          WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
          WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
          WeakWeightedBergmanSpace.smul_apply, smul_comm] }
    ((∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p))
    (fun f ↦ by
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
      let F : WeightedBergmanSpace v' p X := WeightedBergmanSpace.mkOfDifferentiableOn v' p
        (fun z ↦ u z • f (φ z)) (hu.smul (f.differentiableOn.comp hφ hφ_maps))
        (memLp_weightedComp_of_integrable hv hu hφ hφ_maps hint f)
      change ‖F‖ ≤ (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) * ‖f‖
      have hint_F : Integrable (fun z ↦ ‖F z‖ ^ p * v' z) diskAreaMeasure :=
        v'.integrable_areaMeasure_real_iff.mp F.integrable_norm_rpow
      have hint_RHS : Integrable (fun z ↦ bergmanWeightedCompIntegrand u φ v v' p z * ‖f‖ ^ p)
          diskAreaMeasure :=
        hint.mul_const (‖f‖ ^ p)
      have hpow_le : ‖F‖ ^ p ≤
          (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) * ‖f‖ ^ p := by
        rw [F.norm_rpow_eq_integral_diskAreaMeasure, ← integral_mul_const]
        refine integral_mono_ae hint_F hint_RHS (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
        dsimp only [F]
        rw [WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
        exact weightedComp_norm_rpow_mul_le hv hφ_maps f hz
      have hI_nn : 0 ≤ ∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure :=
        integral_nonneg (bergmanWeightedCompIntegrand_nonneg u φ v v' p)
      have hRHS_nn :
          0 ≤ (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) * ‖f‖ :=
        mul_nonneg (Real.rpow_nonneg hI_nn _) (norm_nonneg f)
      refine (Real.rpow_le_rpow_iff (norm_nonneg F) hRHS_nn hp0).mp ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hI_nn _) (norm_nonneg f), ← Real.rpow_mul hI_nn,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
      exact hpow_le)

@[simp, grind =]
theorem weightedCompBergmanCLM_apply_of_mem {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hint : Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure)
    (f : WeakWeightedBergmanSpace v p X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompBergmanCLM hv hu hφ hφ_maps hint f z = u z • f (φ z) := by
  dsimp only [weightedCompBergmanCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `Papers.arxiv_1211_6399.weightedCompBergmanCLM`
vanishes. -/
@[grind =]
theorem weightedCompBergmanCLM_apply_of_notMem {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hint : Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure)
    (f : WeakWeightedBergmanSpace v p X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    weightedCompBergmanCLM hv hu hφ hφ_maps hint f z = 0 := by
  dsimp only [weightedCompBergmanCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz]

/-- **Proposition `\label{g1}` (`\eqref{r2}`):** upper operator-norm bound for
$uC_\varphi : wA_v^p(X) \to A_{v'}^p(X)$ when `1 ≤ p` and `v = |μ|` for zero-free holomorphic
`μ` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_weightedCompBergmanCLM_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hint : Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure) :
    ‖weightedCompBergmanCLM (X := X) hv hu hφ hφ_maps hint‖ ≤
      (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) :=
  LinearMap.mkContinuous_norm_le _
    (Real.rpow_nonneg (integral_nonneg (bergmanWeightedCompIntegrand_nonneg u φ v v' p)) _) _

/-- Any continuous linear operator `T : wA_v^p(X) →L[ℂ] A_{v'}^p(X)` acting by
`T f z = u z • f (φ z)` on `Metric.ball (0 : ℂ) 1` satisfies `\eqref{r2}` when the Bergman kernel
integrand is integrable. -/
theorem norm_weightedCompBergmanCLM_le_of_realizes {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hint : Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure)
    (T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X)
    (hT : ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    ‖T‖ ≤ (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) := by
  have hTeq : T = weightedCompBergmanCLM hv hu hφ hφ_maps hint := by
    ext f z hz
    rw [hT f z hz, weightedCompBergmanCLM_apply_of_mem hv hu hφ hφ_maps hint f hz]
  rw [hTeq]
  exact norm_weightedCompBergmanCLM_le hv hu hφ hφ_maps hint

end BergmanWeightedComposition

/-! ### Section 2: Hardy Weighted Composition Operators and Proposition `\label{g1}` (`\eqref{r1}`)
-/

section HardyWeightedComposition

private lemma radialPoint_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

/-- Kernel integrand `‖u z‖ ^ p * v' z / ((1 - ‖φ z‖ ^ 2) * v (φ z))` appearing in
`\eqref{r1}` and `\eqref{r5}` for weighted composition operators $uC_\varphi : wH_v^p(X) \to
H_{v'}^p(X)$. -/
def hardyWeightedCompIntegrand (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) (z : ℂ) : ℝ :=
  ‖u z‖ ^ p * v' z / ((1 - ‖φ z‖ ^ 2) * v (φ z))

/-- Definitional expansion of `Papers.arxiv_1211_6399.hardyWeightedCompIntegrand`. -/
theorem hardyWeightedCompIntegrand_def (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) (z : ℂ) :
    hardyWeightedCompIntegrand u φ v v' p z =
      ‖u z‖ ^ p * v' z / ((1 - ‖φ z‖ ^ 2) * v (φ z)) :=
  rfl

/-- `Papers.arxiv_1211_6399.hardyWeightedCompIntegrand` is nonnegative wherever `‖φ z‖ ≤ 1`. -/
theorem hardyWeightedCompIntegrand_nonneg {u φ : ℂ → ℂ} {v v' : DiskWeight} {p : ℝ} {z : ℂ}
    (hφ : ‖φ z‖ ≤ 1) : 0 ≤ hardyWeightedCompIntegrand u φ v v' p z :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z))
    (mul_nonneg (by nlinarith [norm_nonneg (φ z)]) (v.nonneg _))

/-- Normalized circle mean of `Papers.arxiv_1211_6399.hardyWeightedCompIntegrand` at radius `r`:
`∫ θ, hardyWeightedCompIntegrand u φ v v' p (r * circleChar θ) ∂unitCircleMeasure`. -/
def hardyWeightedCompMean (u φ : ℂ → ℂ) (v v' : DiskWeight) (p r : ℝ) : ℝ :=
  ∫ θ : AddCircle (1 : ℝ),
    hardyWeightedCompIntegrand u φ v v' p ((r : ℂ) * PolydiscHardyCore.circleChar θ)
    ∂PolydiscHardyCore.unitCircleMeasure

/-- Definitional expansion of `Papers.arxiv_1211_6399.hardyWeightedCompMean`. -/
theorem hardyWeightedCompMean_def (u φ : ℂ → ℂ) (v v' : DiskWeight) (p r : ℝ) :
    hardyWeightedCompMean u φ v v' p r =
      ∫ θ : AddCircle (1 : ℝ),
        hardyWeightedCompIntegrand u φ v v' p ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure :=
  rfl

/-- Interval-integral formula for `Papers.arxiv_1211_6399.hardyWeightedCompMean`. -/
theorem hardyWeightedCompMean_eq_intervalIntegral (u φ : ℂ → ℂ) (v v' : DiskWeight) (p r : ℝ) :
    hardyWeightedCompMean u φ v v' p r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        hardyWeightedCompIntegrand u φ v v' p
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [hardyWeightedCompMean_def, PolydiscHardyCore.unitCircleMeasure_def,
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0,
    zero_add]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      hardyWeightedCompIntegrand u φ v v' p
          ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))) =
      hardyWeightedCompIntegrand u φ v v' p
        ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))) := fun t ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real,
      show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
        Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring]
  simp_rw [hcomp]
  simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ hardyWeightedCompIntegrand u φ v v' p
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'

/-- Nonnegativity of `Papers.arxiv_1211_6399.hardyWeightedCompMean` for `r ∈ Set.Ico 0 1`
when `φ` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem hardyWeightedCompMean_nonneg {u φ : ℂ → ℂ} {v v' : DiskWeight} {p r : ℝ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1)) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ hardyWeightedCompMean u φ v v' p r :=
  integral_nonneg fun θ ↦ hardyWeightedCompIntegrand_nonneg
    (mem_ball_zero_iff.mp (hφ_maps (radialPoint_mem_ball hr.1 hr.2 θ))).le

/-- Continuity of `θ ↦ hardyWeightedCompIntegrand u φ v v' p (r * circleChar θ)` on
`AddCircle (1 : ℝ)` for `r ∈ Set.Ico 0 1`. -/
theorem continuous_hardyWeightedCompIntegrand_circle {u φ : ℂ → ℂ} {v v' : DiskWeight} {p r : ℝ}
    (hp : 0 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦
      hardyWeightedCompIntegrand u φ v v' p ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := by
  have hcont_ball : ContinuousOn (hardyWeightedCompIntegrand u φ v v' p) (ball (0 : ℂ) 1) := by
    refine ((hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp).mul v'.continuousOn).div ?_ ?_
    · refine ((continuousOn_const.sub (hφ.continuousOn.norm.pow 2)).mul
        (v.continuousOn.comp hφ.continuousOn hφ_maps))
    · intro z hz
      have hφ1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz)
      exact mul_ne_zero (by nlinarith [norm_nonneg (φ z)]) (v.pos (hφ_maps hz)).ne'
  exact hcont_ball.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (radialPoint_mem_ball hr.1 hr.2)

/-- Circle integrability of `θ ↦ hardyWeightedCompIntegrand u φ v v' p (r * circleChar θ)` for
`r ∈ Set.Ico 0 1`. -/
theorem integrable_hardyWeightedCompIntegrand_circle {u φ : ℂ → ℂ} {v v' : DiskWeight} {p r : ℝ}
    (hp : 0 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦
      hardyWeightedCompIntegrand u φ v v' p ((r : ℂ) * PolydiscHardyCore.circleChar θ))
      PolydiscHardyCore.unitCircleMeasure :=
  (continuous_hardyWeightedCompIntegrand_circle hp hu hφ hφ_maps hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Unconditional pointwise radial-mean domination for Hardy weighted composition: for every
`f : WeakWeightedHardySpace v p X` and `r ∈ Set.Ioo 0 1`,
`weightedRadialMean v' p (fun z ↦ u z • f (φ z)) r ≤
  hardyWeightedCompMean u φ v v' p r * ‖f‖ ^ p`. -/
theorem weightedRadialMean_comp_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (f : WeakWeightedHardySpace v p X) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    weightedRadialMean v' p (fun z ↦ u z • f (φ z)) r ≤
      hardyWeightedCompMean u φ v v' p r * ‖f‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hcomp_diff : DifferentiableOn ℂ (fun z ↦ u z • f (φ z)) (ball (0 : ℂ) 1) :=
    hu.smul (f.differentiableOn.comp hφ hφ_maps)
  have hcont_lhs : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ) •
        f (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p *
      v' ((r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
    (((hcomp_diff.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (radialPoint_mem_ball hr.1.le hr.2)).norm).rpow_const fun _ ↦ Or.inr hp0.le).mul
      (v'.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (radialPoint_mem_ball hr.1.le hr.2))
  have hint_lhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ) •
        f (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p *
      v' ((r : ℂ) * PolydiscHardyCore.circleChar θ)) PolydiscHardyCore.unitCircleMeasure :=
    hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      hardyWeightedCompIntegrand u φ v v' p ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
        ‖f‖ ^ p) PolydiscHardyCore.unitCircleMeasure :=
    (integrable_hardyWeightedCompIntegrand_circle hp0.le hu hφ hφ_maps
      ⟨hr.1.le, hr.2⟩).mul_const _
  rw [weightedRadialMean_def, hardyWeightedCompMean_def, ← integral_mul_const]
  refine integral_mono hint_lhs hint_rhs fun θ ↦ ?_
  have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 :=
    radialPoint_mem_ball hr.1.le hr.2 θ
  have heval := f.norm_eval_le_of_hasAnalyticModulus hv (hφ_maps hz)
  have hmul := mul_le_mul_of_nonneg_right heval
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg (u ((r : ℂ) * PolydiscHardyCore.circleChar θ))) p)
      (v'.nonneg ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
  calc ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ) •
          f (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p *
        v' ((r : ℂ) * PolydiscHardyCore.circleChar θ)
      = ‖f (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p *
          (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
            v' ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := by
          rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring
    _ ≤ (((1 - ‖φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) *
            v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)))⁻¹ * ‖f‖ ^ p) *
          (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
            v' ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := hmul
    _ = hardyWeightedCompIntegrand u φ v v' p ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
          ‖f‖ ^ p := by
        rw [hardyWeightedCompIntegrand_def, div_eq_mul_inv]; ring

/-- Uniform boundedness of `hardyWeightedCompMean` on `(0, 1)` implies `HasWeightedHardyBound` for
`z ↦ u z • f (φ z)` for every `f : WeakWeightedHardySpace v p X`. -/
theorem hasWeightedHardyBound_comp_of_bddAbove {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1))
    (f : WeakWeightedHardySpace v p X) :
    HasWeightedHardyBound v' p (fun z ↦ u z • f (φ z)) := by
  refine ⟨(⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) * ‖f‖ ^ p, fun r hr ↦ ?_⟩
  refine (weightedRadialMean_comp_le hv hu hφ hφ_maps f hr).trans ?_
  exact mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨r, hr⟩) (Real.rpow_nonneg (norm_nonneg f) p)

/-- **Bounded weighted composition operator $uC_\varphi : wH_v^p(X) \to H_{v'}^p(X)$** when the
radial Hardy kernel means are uniformly bounded on `(0, 1)`. -/
def weightedCompHardyCLM {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1)) :
    WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WeightedHardySpace.mkOfDifferentiableOn (fun z ↦ u z • f (φ z))
        (hu.smul (f.differentiableOn.comp hφ hφ_maps))
        (hasWeightedHardyBound_comp_of_bddAbove hv hu hφ hφ_maps hbdd f)
      map_add' := fun f g ↦ by
        ext z hz
        rw [WeightedHardySpace.add_apply,
          WeightedHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz,
          WeightedHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz,
          WeightedHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz,
          WeakWeightedHardySpace.add_apply, smul_add]
      map_smul' := fun c f ↦ by
        ext z hz
        rw [RingHom.id_apply, WeightedHardySpace.smul_apply,
          WeightedHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz,
          WeightedHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz,
          WeakWeightedHardySpace.smul_apply, smul_comm] }
    ((⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p))
    (fun f ↦ by
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
      set S : ℝ := ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1
      have hS_nn : 0 ≤ S := (hardyWeightedCompMean_nonneg hφ_maps ⟨by norm_num, by norm_num⟩).trans
        (le_ciSup hbdd ⟨1 / 2, by norm_num, by norm_num⟩)
      have hRHS_nn : 0 ≤ S ^ (1 / p) * ‖f‖ := mul_nonneg (Real.rpow_nonneg hS_nn _) (norm_nonneg f)
      let F : WeightedHardySpace v' p X := WeightedHardySpace.mkOfDifferentiableOn
        (fun z ↦ u z • f (φ z)) (hu.smul (f.differentiableOn.comp hφ hφ_maps))
        (hasWeightedHardyBound_comp_of_bddAbove hv hu hφ hφ_maps hbdd f)
      change ‖F‖ ≤ S ^ (1 / p) * ‖f‖
      refine WeightedHardySpace.norm_le_of_forall_weightedRadialMean_le F hRHS_nn fun r hr ↦ ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hS_nn _) (norm_nonneg f), ← Real.rpow_mul hS_nn,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hcongr : weightedRadialMean v' p F r =
          weightedRadialMean v' p (fun z ↦ u z • f (φ z)) r := by
        rw [weightedRadialMean_def, weightedRadialMean_def]
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        dsimp only [F]
        rw [WeightedHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ _
          (radialPoint_mem_ball hr.1.le hr.2 θ)]
      rw [hcongr]
      exact (weightedRadialMean_comp_le hv hu hφ hφ_maps f hr).trans
        (mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨r, hr⟩) (Real.rpow_nonneg (norm_nonneg f) p)))

@[simp, grind =]
theorem weightedCompHardyCLM_apply_of_mem {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1))
    (f : WeakWeightedHardySpace v p X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompHardyCLM hv hu hφ hφ_maps hbdd f z = u z • f (φ z) := by
  dsimp only [weightedCompHardyCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WeightedHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `Papers.arxiv_1211_6399.weightedCompHardyCLM`
vanishes. -/
@[grind =]
theorem weightedCompHardyCLM_apply_of_notMem {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1))
    (f : WeakWeightedHardySpace v p X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    weightedCompHardyCLM hv hu hφ hφ_maps hbdd f z = 0 := by
  dsimp only [weightedCompHardyCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WeightedHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ hz]

/-- **Proposition `\label{g1}` (`\eqref{r1}`):** upper operator-norm bound for
$uC_\varphi : wH_v^p(X) \to H_{v'}^p(X)$ when `1 ≤ p` and `v = |μ|` for zero-free holomorphic
`μ` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_weightedCompHardyCLM_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1)) :
    ‖weightedCompHardyCLM (X := X) hv hu hφ hφ_maps hbdd‖ ≤
      (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p) := by
  have hS_nn : 0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 :=
    (hardyWeightedCompMean_nonneg hφ_maps ⟨by norm_num, by norm_num⟩).trans
      (le_ciSup hbdd ⟨1 / 2, by norm_num, by norm_num⟩)
  exact LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hS_nn _) _

/-- Any continuous linear operator `T : wH_v^p(X) →L[ℂ] H_{v'}^p(X)` acting by
`T f z = u z • f (φ z)` on `Metric.ball (0 : ℂ) 1` satisfies `\eqref{r1}` when the radial Hardy
kernel means are uniformly bounded on `(0, 1)`. -/
theorem norm_weightedCompHardyCLM_le_of_realizes {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    ‖T‖ ≤ (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p) := by
  have hTeq : T = weightedCompHardyCLM hv hu hφ hφ_maps hbdd := by
    ext f z hz
    rw [hT f z hz, weightedCompHardyCLM_apply_of_mem hv hu hφ hφ_maps hbdd f hz]
  rw [hTeq]
  exact norm_weightedCompHardyCLM_le hv hu hφ hφ_maps hbdd

/-- **Proposition `\label{g1}` (`\eqref{r1}`), supremum-of-roots form:** upper operator-norm bound
with the `(1 / p)` power inside the supremum over `r ∈ (0, 1)`, matching the literal display in
`\eqref{r1}`. -/
theorem norm_weightedCompHardyCLM_le_iSup_rpow {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1)) :
    ‖weightedCompHardyCLM (X := X) hv hu hφ hφ_maps hbdd‖ ≤
      ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have h1p : 0 < 1 / p := div_pos zero_lt_one hp0
  have hnonempty : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hbdd_rpow : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
      hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨max M 0 ^ (1 / p), ?_⟩
    rintro _ ⟨r, rfl⟩
    exact Real.rpow_le_rpow (hardyWeightedCompMean_nonneg hφ_maps ⟨r.2.1.le, r.2.2⟩)
      ((hM ⟨r, rfl⟩).trans (le_max_left M 0)) h1p.le
  refine (norm_weightedCompHardyCLM_le hv hu hφ hφ_maps hbdd).trans ?_
  have hS_nn : 0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 :=
    (hardyWeightedCompMean_nonneg hφ_maps ⟨by norm_num, by norm_num⟩).trans
      (le_ciSup hbdd ⟨1 / 2, by norm_num, by norm_num⟩)
  have hRHS_nn : 0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p) :=
    (Real.rpow_nonneg (hardyWeightedCompMean_nonneg hφ_maps ⟨by norm_num, by norm_num⟩) _).trans
      (le_ciSup hbdd_rpow ⟨1 / 2, by norm_num, by norm_num⟩)
  refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hS_nn _) hRHS_nn hp0).mp ?_
  rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
  refine ciSup_le fun r ↦ ?_
  calc hardyWeightedCompMean u φ v v' p r.1
      = (hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul (hardyWeightedCompMean_nonneg hφ_maps ⟨r.2.1.le, r.2.2⟩),
            one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ (⨆ s : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p s.1 ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (Real.rpow_nonneg
            (hardyWeightedCompMean_nonneg hφ_maps ⟨r.2.1.le, r.2.2⟩) _)
            (le_ciSup hbdd_rpow r) hp0.le

end HardyWeightedComposition

end Papers.arxiv_1211_6399

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27),
https://arxiv.org/abs/1211.6399. Original paper copyright (c) 2012 Mostafa Hassanlou and
Hamid Vaezi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1211_6399.BergmanNormEquivalence
public import Papers.arxiv_1211_6399.HardyNormEquivalence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Formalization Notes Counterexamples and Non-Degenerate Intended-Domain Witnesses

This module provides:
1. Two counterexamples on genuine spaces (`X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 2`) satisfying all
   standing and local assumptions of `arXiv:1211.6399v1` that refute the printed
   $\mathbb{T}$-boundary integral form `\eqref{r5}` of Theorem `\label{g5}`
   (`main.tex`, lines 186-192 and 221-227):
   - `Papers.arxiv_1211_6399.erratum_r5_upper_bound_counterexample`: with `v = 1`,
     `v'(z) = 1 - ‖z‖`, `u = 1`, `φ = 0`, the operator $uC_\varphi : wH_1^2(X) \to H_{v'}^2(X)$ is
     bounded with strictly positive norm, while the radial boundary limit of the kernel integrand is
     identically `0` on $\mathbb{T}$, refuting `‖T‖ ≤ C * (∫_𝕋 limit)^(1/2)` for every `C : ℝ`.
   - `Papers.arxiv_1211_6399.erratum_r5_unbounded_counterexample`: with `v = 1`, `v' = 1`,
     `φ = 0`, and `u(z) = Complex.exp ((1 + z) / (1 - z))`, the radial boundary limit of the kernel
     integrand equals `1` almost everywhere on $\mathbb{T}$ (boundary integral `1`), yet the radial
     means `Papers.arxiv_1211_6399.hardyWeightedCompMean u φ 1 1 2 r` are unbounded on `(0, 1)`,
     so no bounded operator `T : wH_1^2(X) →L[ℂ] H_1^2(X)` realizes `uC_φ`.
2. Non-degenerate intended-domain witnesses (`Papers.arxiv_1211_6399.witnessBergmanCLM`,
   `Papers.arxiv_1211_6399.witnessBergmanNormEquiv`, `Papers.arxiv_1211_6399.witnessHardyCLM`,
   `Papers.arxiv_1211_6399.witnessHardyNormEquiv`) verifying joint satisfiability and
   nontriviality of the hypotheses of Theorem `\label{g4}` and repaired Theorem `\label{g5}` for
   `X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 3`, non-constant weight
   `v = v' = Papers.arxiv_1211_6399.DiskWeight.twoAddNorm`, `u(z) = 1 + z`, and `φ(z) = z / 2`.

## Main declarations

* `Papers.arxiv_1211_6399.oneSubNormWeight`: valid `Papers.arxiv_1211_6399.DiskWeight` given
  by `z ↦ 1 - ‖z‖` on the open disc.
* `Papers.arxiv_1211_6399.erratum_r5_upper_bound_counterexample`: disproof of the upper bound in
  printed `\eqref{r5}`.
* `Papers.arxiv_1211_6399.erratum_r5_unbounded_counterexample`: disproof of the boundedness
  sufficiency of the printed boundary integral in `\eqref{r5}`.
* `Papers.arxiv_1211_6399.witnessBergmanCLM`,
  `Papers.arxiv_1211_6399.witnessBergmanNormEquiv`: non-degenerate intended-domain witness for
  Theorem `\label{g4}`.
* `Papers.arxiv_1211_6399.witnessHardyCLM`, `Papers.arxiv_1211_6399.witnessHardyNormEquiv`:
  non-degenerate intended-domain witness for repaired Theorem `\label{g5}`.

## Source correspondence

In `main.tex` (arXiv:1211.6399v1):
- Section 2 (`\label{g5}`, `\eqref{r5}`, lines 186-192, 221-227):
  `Papers.arxiv_1211_6399.erratum_r5_upper_bound_counterexample`,
  `Papers.arxiv_1211_6399.erratum_r5_unbounded_counterexample`.
- Section 2: `Papers.arxiv_1211_6399.witnessBergmanNormEquiv`,
  `Papers.arxiv_1211_6399.witnessHardyNormEquiv`.

## Formalization Notes

Documents and refutes the printed $\mathbb{T}$-boundary form `\eqref{r5}` (lines 186-192,
221-227); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1211_6399

open Complex

private lemma fact_one_le_two : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

/-! ### Section 1: Counterexample 1 to Printed `\eqref{r5}` (Vanishing Boundary Limit) -/

section CounterexampleUpperBound

/-- Continuous strictly positive bounded disc weight `z ↦ 1 - ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
def oneSubNormWeight : DiskWeight :=
  DiskWeight.mkOfIsDiskWeight (fun z : ℂ ↦ 1 - ‖z‖)
    ⟨continuousOn_const.sub continuous_norm.continuousOn,
      fun _ hz ↦ sub_pos.mpr (mem_ball_zero_iff.mp hz),
      ⟨1, by rintro _ ⟨z, _, rfl⟩; linarith [norm_nonneg z]⟩⟩

@[simp, grind =]
theorem oneSubNormWeight_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    oneSubNormWeight z = 1 - ‖z‖ :=
  DiskWeight.mkOfIsDiskWeight_apply_of_mem _ _ hz

private lemma oneSubNormWeight_integrand_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyWeightedCompIntegrand (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℂ)) 1 oneSubNormWeight 2 z =
      1 - ‖z‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rw [hardyWeightedCompIntegrand_def, norm_one, Real.one_rpow, one_mul,
    oneSubNormWeight_apply_of_mem hz, norm_zero, sq, mul_zero, sub_zero,
    DiskWeight.one_apply_of_mem h0, mul_one, div_one]

private lemma oneSubNormWeight_mean_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    hardyWeightedCompMean (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℂ)) 1 oneSubNormWeight 2 r =
      1 - r := by
  rw [hardyWeightedCompMean_def]
  have hcongr : ∀ θ : AddCircle (1 : ℝ),
      hardyWeightedCompIntegrand (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℂ)) 1 oneSubNormWeight 2
        ((r : ℂ) * PolydiscHardyCore.circleChar θ) = 1 - r := fun θ ↦ by
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    rw [oneSubNormWeight_integrand_eq hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, PolydiscHardyCore.norm_circleChar, mul_one]
  simp_rw [hcongr]
  simp [MeasureTheory.probReal_univ]

/-- **Erratum counterexample 1 to printed `\eqref{r5}` (`arXiv:1211.6399v1`, lines 186-192,
221-227):** for `X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 2`, `v = 1`, `v'(z) = 1 - ‖z‖`, `u = 1`, and
`φ = 0`, all standing assumptions hold and there is a bounded operator
`T : wH_1^2(X) →L[ℂ] H_{v'}^2(X)` realizing `uC_φ` with `0 < ‖T‖`, whereas the radial boundary
limit of the Hardy kernel integrand is `0` at every point of `AddCircle (1 : ℝ)`, refuting every
upper bound `‖T‖ ≤ C * (∫_𝕋 limit) ^ (1 / 2)`. -/
theorem erratum_r5_upper_bound_counterexample :
    let X := lp (fun _ : ℕ ↦ ℂ) 2
    let u : ℂ → ℂ := fun _ ↦ 1
    let φ : ℂ → ℂ := fun _ ↦ 0
    ¬ FiniteDimensional ℂ X ∧
      HasAnalyticModulus (1 : DiskWeight) (fun _ ↦ (1 : ℂ)) ∧
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball 0 1) ∧
      (∃ T : WeakWeightedHardySpace 1 2 X →L[ℂ] WeightedHardySpace oneSubNormWeight 2 X,
        (∀ f : WeakWeightedHardySpace 1 2 X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) ∧
        0 < ‖T‖ ∧
        (∀ θ : AddCircle (1 : ℝ),
          Tendsto (fun r : ℝ ↦ hardyWeightedCompIntegrand u φ 1 oneSubNormWeight 2
            ((r : ℂ) * PolydiscHardyCore.circleChar θ)) (𝓝[<] 1) (𝓝 0)) ∧
        ∀ C : ℝ, ¬ ‖T‖ ≤ C * (∫ _θ : AddCircle (1 : ℝ), (0 : ℝ)
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / (2 : ℝ))) := by
  let _ : Fact ((1 : ℝ) ≤ 2) := fact_one_le_two
  let X := lp (fun _ : ℕ ↦ ℂ) 2
  let u : ℂ → ℂ := fun _ ↦ 1
  let φ : ℂ → ℂ := fun _ ↦ 0
  have hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := differentiableOn_const 1
  have hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := differentiableOn_const 0
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1) := fun _ _ ↦ mem_ball_self zero_lt_one
  have hbdd : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
      hardyWeightedCompMean u φ 1 oneSubNormWeight 2 r.1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, rfl⟩
    dsimp only
    rw [show u = fun _ ↦ (1 : ℂ) from rfl, show φ = fun _ ↦ (0 : ℂ) from rfl,
      oneSubNormWeight_mean_eq r.2]
    linarith [r.2.1]
  let T : WeakWeightedHardySpace 1 2 X →L[ℂ] WeightedHardySpace oneSubNormWeight 2 X :=
    weightedCompHardyCLM hasAnalyticModulus_one hu hφ hφ_maps hbdd
  have hT_real : ∀ f : WeakWeightedHardySpace 1 2 X, ∀ z ∈ ball (0 : ℂ) 1,
      T f z = u z • f (φ z) := fun f _ hz ↦
    weightedCompHardyCLM_apply_of_mem hasAnalyticModulus_one hu hφ hφ_maps hbdd f hz
  let x0 : X := lp.single 2 0 (1 : ℂ)
  have hx0_norm : ‖x0‖ = 1 := by
    dsimp only [x0]
    rw [lp.norm_single, norm_one]
    norm_num
  let g : WeakWeightedHardySpace 1 2 X :=
    WeakWeightedHardySpace.analyticRootSmul hasAnalyticModulus_one 2 x0
  have hg_norm : ‖g‖ = 1 := by
    rw [WeakWeightedHardySpace.norm_analyticRootSmul, hx0_norm]
  have hTg0 : (T g) 0 ≠ 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    rw [hT_real g 0 h0, WeakWeightedHardySpace.analyticRootSmul_apply_of_mem
      hasAnalyticModulus_one 2 x0 h0]
    dsimp only [u, φ]
    rw [one_smul]
    intro hzero
    have hx00 : (x0 : ℕ → ℂ) 0 = 1 := by simp [x0]
    have hc := congrArg (fun x : X ↦ x 0) hzero
    rw [lp.coeFn_smul, lp.coeFn_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hx00,
      mul_one] at hc
    exact analyticPowerRoot_ne_zero _ _ _ _ hc
  have hTg_ne : T g ≠ 0 := fun h ↦ hTg0 (by rw [h, WeightedHardySpace.zero_apply])
  have hT_pos : 0 < ‖T‖ := by
    have h1 : 0 < ‖T g‖ := norm_pos_iff.mpr hTg_ne
    have h2 : ‖T g‖ ≤ ‖T‖ := by simpa [hg_norm] using T.le_opNorm g
    exact h1.trans_le h2
  refine ⟨not_finiteDimensional_lp_two_complex, hasAnalyticModulus_one, hu, hφ, hφ_maps,
    T, hT_real, hT_pos, fun θ ↦ ?_, fun C hle ↦ ?_⟩
  · have htend : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    rw [oneSubNormWeight_integrand_eq hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, PolydiscHardyCore.norm_circleChar, mul_one]
  · simp only [integral_zero, Real.zero_rpow (by norm_num : (1 / (2 : ℝ)) ≠ 0), mul_zero] at hle
    linarith

end CounterexampleUpperBound

/-! ### Section 2: Counterexample 2 to Printed `\eqref{r5}` (Unbounded with Boundary Limit `1`) -/

section CounterexampleUnbounded

private lemma cayleyExpWeight_differentiableOn :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp ((1 + z) / (1 - z))) (ball (0 : ℂ) 1) := by
  refine (((differentiableOn_const 1).add differentiableOn_id).div
    ((differentiableOn_const 1).sub differentiableOn_id) fun z hz hsub ↦ ?_).cexp
  have hz1 : z = 1 := (sub_eq_zero.mp hsub).symm
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [hz1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma re_one_add_div_one_sub {w : ℂ} (hw : w ≠ 1) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hnorm_sub : Complex.normSq (1 - w) = ‖1 - w‖ ^ 2 := Complex.normSq_eq_norm_sq (1 - w)
  have hnorm_w : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hnorm_sub_apply : ‖1 - w‖ ^ 2 = (1 - w.re) * (1 - w.re) + (-w.im) * (-w.im) := by
    rw [← hnorm_sub, Complex.normSq_apply]
    simp
  rw [Complex.div_re, hnorm_sub]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
    Complex.sub_re, Complex.sub_im, zero_sub, mul_neg]
  rw [hnorm_w, hnorm_sub_apply]
  have hpos : 0 < (1 - w.re) * (1 - w.re) + (-w.im) * (-w.im) := by
    rw [← hnorm_sub_apply]
    exact sq_pos_of_pos (norm_pos_iff.mpr h1w)
  field_simp [hpos.ne']
  ring

private lemma cayleyExpWeight_integrand_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 z =
      ‖Complex.exp ((1 + z) / (1 - z))‖ ^ 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rw [hardyWeightedCompIntegrand_def, DiskWeight.one_apply_of_mem hz, mul_one,
    norm_zero, sq, mul_zero, sub_zero, DiskWeight.one_apply_of_mem h0, mul_one, div_one,
    Real.rpow_two]

private lemma circleChar_ne_one_ae :
    ∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
      PolydiscHardyCore.circleChar θ ≠ 1 := by
  have hiff : ∀ θ : AddCircle (1 : ℝ), PolydiscHardyCore.circleChar θ = 1 ↔ θ = 0 := fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      rw [PolydiscHardyCore.circleChar_coe_real, Complex.exp_eq_one_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hmul : (2 * Real.pi : ℂ) * Complex.I * (x : ℂ) =
            (2 * Real.pi : ℂ) * Complex.I * (k : ℂ) := by
          rw [hk]; ring
        have hx : x = (k : ℝ) := Complex.ofReal_injective (mul_left_cancel₀ hpi hmul)
        rw [hx, AddCircle.coe_eq_zero_iff]
        exact ⟨k, by simp⟩
      · intro hx0
        rw [AddCircle.coe_eq_zero_iff] at hx0
        obtain ⟨k, hk⟩ := hx0
        refine ⟨k, ?_⟩
        simp only [zsmul_eq_mul, mul_one] at hk
        rw [← hk, Complex.ofReal_intCast]
        ring
  have hint0 : ∫ θ : AddCircle (1 : ℝ),
      ({(0 : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))).indicator (1 : AddCircle (1 : ℝ) → ℝ) θ
      ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
    simp only [inv_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    rw [Set.mem_singleton_iff, AddCircle.coe_eq_zero_iff] at hmem
    obtain ⟨n, hn⟩ := hmem
    simp only [zsmul_eq_mul, mul_one] at hn
    rcases le_or_gt n 0 with hn0 | hn1
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      linarith [ht.1]
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith [ht.2]
  have hreal0 : PolydiscHardyCore.unitCircleMeasure.real {(0 : AddCircle (1 : ℝ))} = 0 := by
    have hind : (∫ θ : AddCircle (1 : ℝ),
        ({(0 : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))).indicator
          (1 : AddCircle (1 : ℝ) → ℝ) θ ∂PolydiscHardyCore.unitCircleMeasure) =
        PolydiscHardyCore.unitCircleMeasure.real {(0 : AddCircle (1 : ℝ))} := by
      rw [integral_indicator_one (MeasurableSet.singleton (0 : AddCircle (1 : ℝ)))]
    exact hind ▸ hint0
  have hmeas0 : PolydiscHardyCore.unitCircleMeasure {(0 : AddCircle (1 : ℝ))} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right
      (measure_ne_top PolydiscHardyCore.unitCircleMeasure _)
  have hset : {θ : AddCircle (1 : ℝ) | PolydiscHardyCore.circleChar θ = 1} =
      {(0 : AddCircle (1 : ℝ))} := Set.ext fun θ ↦ by simp [hiff θ]
  rw [ae_iff]
  simpa [hset] using hmeas0

private lemma norm_one_sub_exp_I_mul_le {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ θ := by
  have hnorm_sq : ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    have hre : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h2
      linarith
    nlinarith
  have hsin : 4 * Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 := by
    have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2))]) hs
    linarith
  have hle_sq : ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ θ ^ 2 := hnorm_sq ▸ hsin
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hθ] using (sq_le_sq.mp hle_sq)

private lemma cayleyExpWeight_mean_lower {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r < 1) :
    (16 * Real.pi * (1 - r))⁻¹ ≤
      hardyWeightedCompMean (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 r := by
  have hr0 : 0 < r := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr2
  have h1r_lt : 1 - r ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  rw [hardyWeightedCompMean_eq_intervalIntegral]
  have hcont : Continuous (fun θ : ℝ ↦
      hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    have hball : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 :=
      fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr2
    have hcont_w : Continuous (fun θ : ℝ ↦
        ‖Complex.exp ((1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ 2) :=
      ((cayleyExpWeight_differentiableOn.continuousOn.comp_continuous
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp)
        hball).norm).pow 2
    refine hcont_w.congr fun θ ↦ (cayleyExpWeight_integrand_eq (hball θ)).symm
  have hint_full : IntervalIntegrable (fun θ : ℝ ↦
      hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) volume
      0 (2 * Real.pi) :=
    hcont.intervalIntegrable 0 (2 * Real.pi)
  have hint_sub : IntervalIntegrable (fun θ : ℝ ↦
      hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) volume
      0 (1 - r) :=
    hcont.intervalIntegrable 0 (1 - r)
  let c : ℝ := (8 * (1 - r) ^ 2)⁻¹
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (1 - r),
      c ≤ hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := fun θ hθ ↦ by
    let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw_norm : ‖w‖ = r := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_norm]; exact hr2
    have hw_ne : w ≠ 1 := fun h ↦ by
      have : ‖w‖ = 1 := by rw [h, norm_one]
      linarith [hw_norm]
    have hsub_le : ‖1 - w‖ ≤ 2 * (1 - r) := by
      have hdecomp : 1 - w = ((1 - r : ℝ) : ℂ) +
          (r : ℂ) * (1 - Complex.exp (Complex.I * (θ : ℂ))) := by
        dsimp only [w]; push_cast; ring
      rw [hdecomp]
      calc ‖((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - Complex.exp (Complex.I * (θ : ℂ)))‖
          ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (1 - Complex.exp (Complex.I * (θ : ℂ)))‖ :=
            norm_add_le _ _
        _ = (1 - r) + r * ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg h1r.le, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le]
        _ ≤ (1 - r) + r * θ :=
            add_le_add (le_refl (1 - r))
              (mul_le_mul_of_nonneg_left (norm_one_sub_exp_I_mul_le hθ.1) hr0.le)
        _ ≤ (1 - r) + 1 * (1 - r) :=
            add_le_add (le_refl (1 - r)) (mul_le_mul hr2.le hθ.2 hθ.1 zero_le_one)
        _ = 2 * (1 - r) := by ring
    have hden_pos : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne.symm))
    have hden_le : ‖1 - w‖ ^ 2 ≤ 4 * (1 - r) ^ 2 := by
      calc ‖1 - w‖ ^ 2 ≤ (2 * (1 - r)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (1 - w)]) hsub_le
        _ = 4 * (1 - r) ^ 2 := by ring
    have hre_ge : 1 / (4 * (1 - r)) ≤ ((1 + w) / (1 - w)).re := by
      rw [re_one_add_div_one_sub hw_ne, hw_norm]
      have hnum : 1 - r ≤ 1 - r ^ 2 := by nlinarith
      calc 1 / (4 * (1 - r)) = (1 - r) / (4 * (1 - r) ^ 2) := by
            field_simp [h1r.ne']
        _ ≤ (1 - r ^ 2) / (4 * (1 - r) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (1 - r ^ 2) / ‖1 - w‖ ^ 2 :=
            div_le_div_of_nonneg_left (by nlinarith) hden_pos hden_le
    have hexp_ge : c ≤ ‖Complex.exp ((1 + w) / (1 - w))‖ ^ 2 := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat]
      have harg_eq : (2 * (1 - r))⁻¹ = 2 * (1 / (4 * (1 - r))) := by
        field_simp [h1r.ne']; ring
      have harg : (2 * (1 - r))⁻¹ ≤ 2 * ((1 + w) / (1 - w)).re := by
        rw [harg_eq]; linarith
      have hexp_poly := Real.sum_le_exp_of_nonneg
        (inv_nonneg.mpr (by positivity) : 0 ≤ (2 * (1 - r))⁻¹) 3
      have hquad : c ≤ ∑ i ∈ Finset.range 3, ((2 * (1 - r))⁻¹) ^ i / (i.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
          Nat.factorial_two, Nat.cast_ofNat]
        have hx0 : 0 ≤ (2 * (1 - r))⁻¹ := inv_nonneg.mpr (by positivity)
        have hc_eq : c = ((2 * (1 - r))⁻¹) ^ 2 / 2 := by
          dsimp only [c]; field_simp [h1r.ne']; ring
        linarith
      exact hquad.trans (hexp_poly.trans (Real.exp_le_exp.mpr harg))
    exact hexp_ge.trans_eq (cayleyExpWeight_integrand_eq hw_ball).symm
  have hsub_le : (1 - r) * c ≤ ∫ θ in (0 : ℝ)..(1 - r),
      hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    have hconst_int : ∫ _θ in (0 : ℝ)..(1 - r), c = (1 - r) * c := by
      simp [intervalIntegral.integral_const]
    rw [← hconst_int]
    refine intervalIntegral.integral_mono_on h1r.le intervalIntegrable_const hint_sub fun θ hθ ↦ ?_
    exact hpt θ hθ
  have hfull_ge : ∫ θ in (0 : ℝ)..(1 - r),
      hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
      hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
        (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_sub
      (hcont.intervalIntegrable (1 - r) (2 * Real.pi))
    rw [← hsplit]
    have htail_nn : 0 ≤ ∫ θ in (1 - r)..(2 * Real.pi),
        hardyWeightedCompIntegrand (fun w : ℂ ↦ Complex.exp ((1 + w) / (1 - w)))
          (fun _ ↦ (0 : ℂ)) 1 1 2 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
      intervalIntegral.integral_nonneg h1r_lt fun θ _ ↦
        hardyWeightedCompIntegrand_nonneg (by rw [norm_zero]; exact zero_le_one)
    linarith
  have hprod : (16 * Real.pi * (1 - r))⁻¹ ≤ (2 * Real.pi)⁻¹ * ((1 - r) * c) := by
    dsimp only [c]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show (2 * Real.pi)⁻¹ * ((1 - r) * (8 * (1 - r) ^ 2)⁻¹) = (16 * Real.pi * (1 - r))⁻¹ by
      field_simp [hpi.ne', h1r.ne']; ring]
  exact hprod.trans (mul_le_mul_of_nonneg_left (hsub_le.trans hfull_ge)
    (inv_nonneg.mpr Real.two_pi_pos.le))

/-- **Erratum counterexample 2 to printed `\eqref{r5}` (`arXiv:1211.6399v1`, lines 186-192,
221-227):** for `X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 2`, `v = 1`, `v' = 1`, `φ = 0`, and
`u(z) = Complex.exp ((1 + z) / (1 - z))`, all standing assumptions hold and the radial boundary
limit of the Hardy kernel integrand equals `1` almost everywhere on `AddCircle (1 : ℝ)` (with
boundary integral `1 < ∞`), yet the radial means
`Papers.arxiv_1211_6399.hardyWeightedCompMean u φ 1 1 2 r` are unbounded on `(0, 1)`, so no
bounded operator `T : wH_1^2(X) →L[ℂ] H_1^2(X)` realizes `uC_φ`. -/
theorem erratum_r5_unbounded_counterexample :
    let X := lp (fun _ : ℕ ↦ ℂ) 2
    let u : ℂ → ℂ := fun z ↦ Complex.exp ((1 + z) / (1 - z))
    let φ : ℂ → ℂ := fun _ ↦ 0
    ¬ FiniteDimensional ℂ X ∧
      HasAnalyticModulus (1 : DiskWeight) (fun _ ↦ (1 : ℂ)) ∧
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball 0 1) ∧
      (∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
        Tendsto (fun r : ℝ ↦ hardyWeightedCompIntegrand u φ 1 1 2
          ((r : ℂ) * PolydiscHardyCore.circleChar θ)) (𝓝[<] 1) (𝓝 1)) ∧
      (∫ _θ : AddCircle (1 : ℝ), (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure = 1) ∧
      ¬ BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ 1 1 2 r.1) ∧
      ¬ ∃ T : WeakWeightedHardySpace 1 2 X →L[ℂ] WeightedHardySpace 1 2 X,
        ∀ f : WeakWeightedHardySpace 1 2 X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z) := by
  let _ : Fact ((1 : ℝ) ≤ 2) := fact_one_le_two
  let X := lp (fun _ : ℕ ↦ ℂ) 2
  let u : ℂ → ℂ := fun z ↦ Complex.exp ((1 + z) / (1 - z))
  let φ : ℂ → ℂ := fun _ ↦ 0
  have hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := cayleyExpWeight_differentiableOn
  have hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := differentiableOn_const 0
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1) := fun _ _ ↦ mem_ball_self zero_lt_one
  have hae : ∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ hardyWeightedCompIntegrand u φ 1 1 2
        ((r : ℂ) * PolydiscHardyCore.circleChar θ)) (𝓝[<] 1) (𝓝 1) := by
    filter_upwards [circleChar_ne_one_ae] with θ hζ
    have hcont : ContinuousAt (fun r : ℝ ↦
        ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) 1 := by
      have h1ζ : 1 - ((1 : ℂ) * PolydiscHardyCore.circleChar θ) ≠ 0 := by
        rw [one_mul]; exact sub_ne_zero.mpr hζ.symm
      have hg : ContinuousAt (fun r : ℝ ↦
          (1 + (r : ℂ) * PolydiscHardyCore.circleChar θ) /
            (1 - (r : ℂ) * PolydiscHardyCore.circleChar θ)) 1 :=
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.div
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          h1ζ)
      exact ((Complex.continuous_exp.continuousAt.comp hg).norm.pow 2)
    have hlim1 : ‖u (((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 = 1 := by
      rw [Complex.ofReal_one, one_mul]
      dsimp only [u]
      rw [Complex.norm_exp, re_one_add_div_one_sub hζ, PolydiscHardyCore.norm_circleChar,
        one_pow, sub_self, zero_div, Real.exp_zero, one_pow]
    have htend_norm : Tendsto (fun r : ℝ ↦
        ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) (𝓝[<] 1) (𝓝 1) := by
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      rwa [hlim1] at ht
    refine htend_norm.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    exact (cayleyExpWeight_integrand_eq hz).symm
  have hunbdd : ¬ BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
      hardyWeightedCompMean u φ 1 1 2 r.1) := by
    rintro ⟨M, hM⟩
    let K : ℝ := max M 1 + 1
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := (16 * Real.pi * K)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : 1 ≤ K := by dsimp only [K]; linarith [le_max_right M 1]
      nlinarith [Real.two_le_pi]
    let r : ℝ := 1 - δ
    have hr1 : 1 / 2 ≤ r := by dsimp only [r]; linarith
    have hr2 : r < 1 := by dsimp only [r]; linarith
    have hmem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hr2⟩
    have hlow := cayleyExpWeight_mean_lower hr1 hr2
    have hK_eq : (16 * Real.pi * (1 - r))⁻¹ = K := by
      dsimp only [r, δ]
      rw [sub_sub_cancel]
      field_simp [Real.pi_pos.ne', hK_pos.ne']
    have hle_M : hardyWeightedCompMean u φ 1 1 2 r ≤ M := hM ⟨⟨r, hmem⟩, rfl⟩
    have hlt_K : M < K := by dsimp only [K]; linarith [le_max_left M 1]
    linarith
  refine ⟨not_finiteDimensional_lp_two_complex, hasAnalyticModulus_one, hu, hφ, hφ_maps,
    hae, by simp [MeasureTheory.probReal_univ], hunbdd, fun ⟨T, hT⟩ ↦ ?_⟩
  exact hunbdd (bddAbove_hardyWeightedCompMean_of_realizes (le_refl 2)
    not_finiteDimensional_lp_two_complex hasAnalyticModulus_one hu hφ hφ_maps T hT)

end CounterexampleUnbounded

/-! ### Section 3: Non-Degenerate Intended-Domain Witnesses (`\label{g4}` and `\label{g5}`) -/

section NondegenerateWitnesses

private lemma differentiableOn_witnessU :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 + z) (ball (0 : ℂ) 1) :=
  ((differentiable_const 1).add differentiable_id).differentiableOn

private lemma differentiableOn_witnessPhi :
    DifferentiableOn ℂ (fun z : ℂ ↦ z / 2) (ball (0 : ℂ) 1) :=
  (differentiable_id.div_const 2).differentiableOn

private lemma mapsTo_witnessPhi : MapsTo (fun z : ℂ ↦ z / 2) (ball (0 : ℂ) 1) (ball 0 1) := by
  intro z hz
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
  linarith

private lemma witnessPhi_norm_sq_bound {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    3 / 4 ≤ 1 - ‖z / 2‖ ^ 2 := by
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hphi : ‖z / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  nlinarith [norm_nonneg (z / 2)]

private lemma witnessWeight_phi_lower {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    3 / 2 ≤ DiskWeight.twoAddNorm (z / 2) := by
  have hphi_lt : ‖z / 2‖ < 1 / 2 := by
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [norm_div, Complex.norm_ofNat]
    linarith
  rw [DiskWeight.twoAddNorm_apply_of_mem (mapsTo_witnessPhi hz)]
  have htri : ‖(2 : ℂ)‖ - ‖z / 2‖ ≤ ‖2 + z / 2‖ := by
    have h := norm_sub_le (2 + z / 2) (z / 2)
    simpa [add_sub_cancel_right] using h
  rw [Complex.norm_ofNat] at htri
  linarith

private lemma integrable_witnessBergman :
    Integrable (bergmanWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
      DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3) diskAreaMeasure := by
  have hm := measurable_bergmanWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
    DiskWeight.twoAddNorm DiskWeight.twoAddNorm (by norm_num : (0 : ℝ) ≤ 3)
    differentiableOn_witnessU differentiableOn_witnessPhi mapsTo_witnessPhi
  refine (integrable_const (256 / 9 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (bergmanWeightedCompIntegrand_nonneg _ _ _ _ _ _)]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hu_le : ‖(1 : ℂ) + z‖ ^ (3 : ℝ) ≤ 8 := by
    have h1 : ‖(1 : ℂ) + z‖ ≤ 2 := by
      calc ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 1 + ‖z‖ := by rw [norm_one]
        _ ≤ 2 := by linarith
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)).trans_eq (by norm_num)
  have hv'_le : DiskWeight.twoAddNorm z ≤ 3 := by
    rw [DiskWeight.twoAddNorm_apply_of_mem hz]
    calc ‖(2 : ℂ) + z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 2 + ‖z‖ := by rw [Complex.norm_ofNat]
      _ ≤ 3 := by linarith
  have hden_ge : 27 / 32 ≤
      (1 - ‖z / 2‖ ^ 2) ^ 2 * DiskWeight.twoAddNorm (z / 2) := by
    have h1 : 9 / 16 ≤ (1 - ‖z / 2‖ ^ 2) ^ 2 := by
      have h := witnessPhi_norm_sq_bound hz
      nlinarith
    have h2 := witnessWeight_phi_lower hz
    nlinarith
  have hnum_le : ‖(1 : ℂ) + z‖ ^ (3 : ℝ) * DiskWeight.twoAddNorm z ≤ 24 :=
    (mul_le_mul hu_le hv'_le (DiskWeight.twoAddNorm.nonneg z) (by norm_num)).trans_eq (by norm_num)
  rw [bergmanWeightedCompIntegrand_def]
  exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge).trans_eq (by norm_num)

private lemma bddAbove_witnessHardy :
    BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
      hardyWeightedCompMean (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
        DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 r.1) := by
  refine ⟨64 / 3, ?_⟩
  rintro _ ⟨r, rfl⟩
  dsimp only
  rw [hardyWeightedCompMean_def]
  have hcont := continuous_hardyWeightedCompIntegrand_circle (v := DiskWeight.twoAddNorm)
    (v' := DiskWeight.twoAddNorm) (by norm_num : (0 : ℝ) ≤ 3) differentiableOn_witnessU
    differentiableOn_witnessPhi mapsTo_witnessPhi ⟨r.2.1.le, r.2.2⟩
  have hle : ∀ θ : AddCircle (1 : ℝ),
      hardyWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
        DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3
        ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ) ≤ 64 / 3 := fun θ ↦ by
    have hz : (r.1 : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact r.2.2
    have hz_lt : ‖(r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖ < 1 := mem_ball_zero_iff.mp hz
    have hu_le : ‖(1 : ℂ) + (r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖ ^ (3 : ℝ) ≤ 8 := by
      have h1 : ‖(1 : ℂ) + (r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖ ≤ 2 := by
        calc ‖(1 : ℂ) + (r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖
            ≤ ‖(1 : ℂ)‖ + ‖(r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖ := norm_add_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)).trans_eq (by norm_num)
    have hv'_le : DiskWeight.twoAddNorm ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ) ≤ 3 := by
      rw [DiskWeight.twoAddNorm_apply_of_mem hz]
      calc ‖(2 : ℂ) + (r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖
          ≤ ‖(2 : ℂ)‖ + ‖(r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖ := norm_add_le _ _
        _ ≤ 3 := by rw [Complex.norm_ofNat]; linarith
    have hden_ge : 9 / 8 ≤
        (1 - ‖(r.1 : ℂ) * PolydiscHardyCore.circleChar θ / 2‖ ^ 2) *
          DiskWeight.twoAddNorm ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ / 2) := by
      have h1 := witnessPhi_norm_sq_bound hz
      have h2 := witnessWeight_phi_lower hz
      nlinarith
    have hnum_le : ‖(1 : ℂ) + (r.1 : ℂ) * PolydiscHardyCore.circleChar θ‖ ^ (3 : ℝ) *
        DiskWeight.twoAddNorm ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ) ≤ 24 :=
      (mul_le_mul hu_le hv'_le (DiskWeight.twoAddNorm.nonneg _) (by norm_num)).trans_eq
        (by norm_num)
    rw [hardyWeightedCompIntegrand_def]
    exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge).trans_eq (by norm_num)
  calc ∫ θ : AddCircle (1 : ℝ),
        hardyWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
          DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3
          ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ) ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ _θ : AddCircle (1 : ℝ), (64 / 3 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure :=
        integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) hle
    _ = 64 / 3 := by simp [MeasureTheory.probReal_univ]

/-- Non-degenerate intended-domain bounded weighted composition operator on Bergman spaces for
`X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 3`, non-constant weight `v = v' = DiskWeight.twoAddNorm`,
`u(z) = 1 + z`, and `φ(z) = z / 2`. -/
def witnessBergmanCLM :
    let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
    WeakWeightedBergmanSpace DiskWeight.twoAddNorm 3 (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      WeightedBergmanSpace DiskWeight.twoAddNorm 3 (lp (fun _ : ℕ ↦ ℂ) 2) :=
  let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
  weightedCompBergmanCLM hasAnalyticModulus_twoAddNorm differentiableOn_witnessU
    differentiableOn_witnessPhi mapsTo_witnessPhi integrable_witnessBergman

/-- Intended-domain joint non-vacuity and nontriviality witness for Theorem `\label{g4}`
(`\eqref{r4}`) with `X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 3`, `v = v' = DiskWeight.twoAddNorm`,
`u(z) = 1 + z`, and `φ(z) = z / 2`. -/
theorem witnessBergmanNormEquiv :
    let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      DiskWeight.twoAddNorm 0 ≠ DiskWeight.twoAddNorm (1 / 2 : ℂ) ∧
      0 < ‖witnessBergmanCLM‖ ∧
      0 < ∫ z, bergmanWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
        DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 z ∂diskAreaMeasure ∧
      ∃ c : ℝ, 0 < c ∧
        c * (∫ z, bergmanWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
          DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 z ∂diskAreaMeasure) ^ (1 / (3 : ℝ)) ≤
          ‖witnessBergmanCLM‖ ∧
        ‖witnessBergmanCLM‖ ≤
          (∫ z, bergmanWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
            DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 z ∂diskAreaMeasure) ^ (1 / (3 : ℝ)) := by
  let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
  have hreal : ∀ f : WeakWeightedBergmanSpace DiskWeight.twoAddNorm 3 (lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ z ∈ ball (0 : ℂ) 1, witnessBergmanCLM f z = (1 + z) • f (z / 2) :=
    fun f _ hz ↦ weightedCompBergmanCLM_apply_of_mem hasAnalyticModulus_twoAddNorm
      differentiableOn_witnessU differentiableOn_witnessPhi mapsTo_witnessPhi
      integrable_witnessBergman f hz
  let x0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hx0_norm : ‖x0‖ = 1 := by
    dsimp only [x0]
    rw [lp.norm_single, norm_one]
    norm_num
  let g := WeakWeightedBergmanSpace.analyticRootSmul hasAnalyticModulus_twoAddNorm 3 x0
  have hg_norm : ‖g‖ = 1 := by rw [WeakWeightedBergmanSpace.norm_analyticRootSmul, hx0_norm]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hTg0 : (witnessBergmanCLM g) 0 ≠ 0 := by
    rw [hreal g 0 h0, WeakWeightedBergmanSpace.analyticRootSmul_apply_of_mem
      hasAnalyticModulus_twoAddNorm 3 x0 (mapsTo_witnessPhi h0)]
    have hu0 : (1 : ℂ) + 0 = 1 := add_zero 1
    rw [hu0, one_smul]
    intro hzero
    have hx00 : (x0 : ℕ → ℂ) 0 = 1 := by simp [x0]
    have hcoeff := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) hzero
    rw [lp.coeFn_smul, lp.coeFn_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hx00,
      mul_one] at hcoeff
    exact analyticPowerRoot_ne_zero _ _ _ _ hcoeff
  have hTg_ne : witnessBergmanCLM g ≠ 0 := fun h ↦ hTg0 (by rw [h]; rfl)
  have hT_pos : 0 < ‖witnessBergmanCLM‖ :=
    (norm_pos_iff.mpr hTg_ne).trans_le (by simpa [hg_norm] using witnessBergmanCLM.le_opNorm g)
  have hequiv := weightedCompBergman_norm_equiv (by norm_num : (2 : ℝ) ≤ 3)
    not_finiteDimensional_lp_two_complex hasAnalyticModulus_twoAddNorm differentiableOn_witnessU
    differentiableOn_witnessPhi mapsTo_witnessPhi witnessBergmanCLM hreal
  have hint_nn : 0 ≤ ∫ z, bergmanWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
      DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 z ∂diskAreaMeasure :=
    integral_nonneg (bergmanWeightedCompIntegrand_nonneg _ _ _ _ _)
  have hint_pos : 0 < ∫ z, bergmanWeightedCompIntegrand (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
      DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 z ∂diskAreaMeasure := by
    refine lt_of_le_of_ne hint_nn fun h0_eq ↦ ?_
    obtain ⟨_, _, _, hup⟩ := hequiv
    rw [h0_eq.symm, Real.zero_rpow (by norm_num : (1 / (3 : ℝ)) ≠ 0)] at hup
    exact absurd hup (not_le_of_gt hT_pos)
  exact ⟨not_finiteDimensional_lp_two_complex, DiskWeight.twoAddNorm_nonconstant, hT_pos,
    hint_pos, hequiv⟩

/-- Non-degenerate intended-domain bounded weighted composition operator on Hardy spaces for
`X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 3`, non-constant weight `v = v' = DiskWeight.twoAddNorm`,
`u(z) = 1 + z`, and `φ(z) = z / 2`. -/
def witnessHardyCLM :
    let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
    WeakWeightedHardySpace DiskWeight.twoAddNorm 3 (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      WeightedHardySpace DiskWeight.twoAddNorm 3 (lp (fun _ : ℕ ↦ ℂ) 2) :=
  let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
  weightedCompHardyCLM hasAnalyticModulus_twoAddNorm differentiableOn_witnessU
    differentiableOn_witnessPhi mapsTo_witnessPhi bddAbove_witnessHardy

/-- Intended-domain joint non-vacuity and nontriviality witness for repaired Theorem `\label{g5}`
with `X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 3`, `v = v' = DiskWeight.twoAddNorm`, `u(z) = 1 + z`, and
`φ(z) = z / 2`. -/
theorem witnessHardyNormEquiv :
    let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      DiskWeight.twoAddNorm 0 ≠ DiskWeight.twoAddNorm (1 / 2 : ℂ) ∧
      0 < ‖witnessHardyCLM‖ ∧
      0 < ⨆ r : Set.Ioo (0 : ℝ) 1,
        hardyWeightedCompMean (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
          DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 r.1 ∧
      ∃ c : ℝ, 0 < c ∧
        c * (⨆ r : Set.Ioo (0 : ℝ) 1,
          hardyWeightedCompMean (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
            DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 r.1) ^ (1 / (3 : ℝ)) ≤
          ‖witnessHardyCLM‖ ∧
        ‖witnessHardyCLM‖ ≤ (⨆ r : Set.Ioo (0 : ℝ) 1,
          hardyWeightedCompMean (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
            DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 r.1) ^ (1 / (3 : ℝ)) := by
  let _ : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩
  have hreal : ∀ f : WeakWeightedHardySpace DiskWeight.twoAddNorm 3 (lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ z ∈ ball (0 : ℂ) 1, witnessHardyCLM f z = (1 + z) • f (z / 2) :=
    fun f _ hz ↦ weightedCompHardyCLM_apply_of_mem hasAnalyticModulus_twoAddNorm
      differentiableOn_witnessU differentiableOn_witnessPhi mapsTo_witnessPhi
      bddAbove_witnessHardy f hz
  let x0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hx0_norm : ‖x0‖ = 1 := by
    dsimp only [x0]
    rw [lp.norm_single, norm_one]
    norm_num
  let g := WeakWeightedHardySpace.analyticRootSmul hasAnalyticModulus_twoAddNorm 3 x0
  have hg_norm : ‖g‖ = 1 := by rw [WeakWeightedHardySpace.norm_analyticRootSmul, hx0_norm]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hTg0 : (witnessHardyCLM g) 0 ≠ 0 := by
    rw [hreal g 0 h0, WeakWeightedHardySpace.analyticRootSmul_apply_of_mem
      hasAnalyticModulus_twoAddNorm 3 x0 (mapsTo_witnessPhi h0)]
    have hu0 : (1 : ℂ) + 0 = 1 := add_zero 1
    rw [hu0, one_smul]
    intro hzero
    have hx00 : (x0 : ℕ → ℂ) 0 = 1 := by simp [x0]
    have hcoeff := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) hzero
    rw [lp.coeFn_smul, lp.coeFn_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hx00,
      mul_one] at hcoeff
    exact analyticPowerRoot_ne_zero _ _ _ _ hcoeff
  have hTg_ne : witnessHardyCLM g ≠ 0 := fun h ↦ hTg0 (by rw [h]; rfl)
  have hT_pos : 0 < ‖witnessHardyCLM‖ :=
    (norm_pos_iff.mpr hTg_ne).trans_le (by simpa [hg_norm] using witnessHardyCLM.le_opNorm g)
  have hequiv := weightedCompHardy_norm_equiv (by norm_num : (2 : ℝ) ≤ 3)
    not_finiteDimensional_lp_two_complex hasAnalyticModulus_twoAddNorm differentiableOn_witnessU
    differentiableOn_witnessPhi mapsTo_witnessPhi witnessHardyCLM hreal
  have hsup_nn : 0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1,
      hardyWeightedCompMean (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
        DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 r.1 :=
    (hardyWeightedCompMean_nonneg mapsTo_witnessPhi ⟨by norm_num, by norm_num⟩).trans
      (le_ciSup bddAbove_witnessHardy ⟨1 / 2, by norm_num, by norm_num⟩)
  have hsup_pos : 0 < ⨆ r : Set.Ioo (0 : ℝ) 1,
      hardyWeightedCompMean (fun z : ℂ ↦ 1 + z) (fun z : ℂ ↦ z / 2)
        DiskWeight.twoAddNorm DiskWeight.twoAddNorm 3 r.1 := by
    refine lt_of_le_of_ne hsup_nn fun h0_eq ↦ ?_
    obtain ⟨_, _, _, hup⟩ := hequiv
    rw [h0_eq.symm, Real.zero_rpow (by norm_num : (1 / (3 : ℝ)) ≠ 0)] at hup
    exact absurd hup (not_le_of_gt hT_pos)
  exact ⟨not_finiteDimensional_lp_two_complex, DiskWeight.twoAddNorm_nonconstant, hT_pos,
    hsup_pos, hequiv⟩

end NondegenerateWitnesses

end Papers.arxiv_1211_6399

end

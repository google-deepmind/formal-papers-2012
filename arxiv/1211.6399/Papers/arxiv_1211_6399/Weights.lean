module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27), https://arxiv.org/abs/1211.6399.
Original paper copyright (c) 2012 Mostafa Hassanlou and Hamid Vaezi, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 at
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Weights on the Open Unit Disc and Analytic Weight Roots

This module defines continuous, strictly positive, bounded weights on the open unit disc
`Metric.ball (0 : ℂ) 1`, their associated weighted area measures
$v(z)\,\mathrm{d}A(z)$ built via `MeasureTheory.Measure.withDensity` on `Complex.diskAreaMeasure`,
and holomorphic fractional powers $\mu^s = \exp(s \log \mu)$ for zero-free holomorphic weight
factors $\mu$ on the open unit disc.

## Main declarations

* `Papers.arxiv_1211_6399.IsDiskWeight`, `Papers.arxiv_1211_6399.isDiskWeight_iff`: predicate
  characterizing continuous, strictly positive, bounded-above real-valued weights on
  `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_1211_6399.DiskWeight`,
  `Papers.arxiv_1211_6399.DiskWeight.mkOfIsDiskWeight`,
  `Papers.arxiv_1211_6399.DiskWeight.upperBound`,
  `Papers.arxiv_1211_6399.DiskWeight.exists_pos_min_on_compact`,
  `Papers.arxiv_1211_6399.DiskWeight.instOne`,
  `Papers.arxiv_1211_6399.DiskWeight.ofAbsAnalytic`,
  `Papers.arxiv_1211_6399.DiskWeight.twoAddNorm`: bundled disc weights normalized to vanish
  outside `Metric.ball (0 : ℂ) 1`, together with constant and non-constant examples.
* `Papers.arxiv_1211_6399.DiskWeight.areaMeasure`,
  `Papers.arxiv_1211_6399.DiskWeight.areaMeasure_one`,
  `Papers.arxiv_1211_6399.DiskWeight.instIsFiniteMeasureAreaMeasure`,
  `Papers.arxiv_1211_6399.DiskWeight.areaMeasure_univ_pos`,
  `Papers.arxiv_1211_6399.DiskWeight.areaMeasure_real_univ_pos`,
  `Papers.arxiv_1211_6399.DiskWeight.integral_one_areaMeasure_pos`,
  `Papers.arxiv_1211_6399.DiskWeight.integrable_areaMeasure_iff`,
  `Papers.arxiv_1211_6399.DiskWeight.integral_areaMeasure_eq`,
  `Papers.arxiv_1211_6399.DiskWeight.ae_mem_ball_areaMeasure`,
  `Papers.arxiv_1211_6399.DiskWeight.eqOn_open_of_ae_eq_areaMeasure`: weighted normalized area
  measure $v\,\mathrm{d}A$ on the open unit disc, its strictly positive total mass, and its
  integrability and continuity-a.e. identity API.
* `Papers.arxiv_1211_6399.analyticLog`, `Papers.arxiv_1211_6399.analyticLog_spec`,
  `Papers.arxiv_1211_6399.analyticPowerRoot`,
  `Papers.arxiv_1211_6399.differentiableOn_analyticPowerRoot`,
  `Papers.arxiv_1211_6399.analyticPowerRoot_ne_zero`,
  `Papers.arxiv_1211_6399.analyticPowerRoot_add`,
  `Papers.arxiv_1211_6399.analyticPowerRoot_neg`,
  `Papers.arxiv_1211_6399.norm_analyticPowerRoot_one_div_rpow`,
  `Papers.arxiv_1211_6399.norm_analyticPowerRoot_neg_one_div_rpow`,
  `Papers.arxiv_1211_6399.HasAnalyticModulus`, `Papers.arxiv_1211_6399.hasAnalyticModulus_one`,
  `Papers.arxiv_1211_6399.hasAnalyticModulus_twoAddNorm`: holomorphic logarithm branches, complex
  fractional powers of zero-free holomorphic functions on the disc, and weights of the form
  $v = |\mu|$.

## Source correspondence

In `main.tex` (arXiv:1211.6399v1):
- Section 1 (Introduction and Preliminaries): weights $v : \mathbb{D} \to \mathbb{R}^+$
  (`Papers.arxiv_1211_6399.IsDiskWeight`, `Papers.arxiv_1211_6399.DiskWeight`) and weighted
  area integration $v(z)\,\mathrm{d}A(z)$ (`Papers.arxiv_1211_6399.DiskWeight.areaMeasure`).
- Section 2: weights of the form $v = |\mu|$ with
  holomorphic zero-free $\mu$ (`Papers.arxiv_1211_6399.HasAnalyticModulus`) and holomorphic
  fractional powers $\mu^{\pm 1/p}$ (`Papers.arxiv_1211_6399.analyticLog`,
  `Papers.arxiv_1211_6399.analyticPowerRoot`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1211_6399

open Complex

/-! ### Section 1: Continuous Strictly Positive Bounded Disc Weights -/

/-- A real-valued function `v : ℂ → ℝ` is a disc weight on `Metric.ball (0 : ℂ) 1` if it is
continuous, strictly positive, and bounded above on the open unit disc. -/
def IsDiskWeight (v : ℂ → ℝ) : Prop :=
  ContinuousOn v (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, 0 < v z) ∧
    BddAbove (v '' ball (0 : ℂ) 1)

/-- Definitional characterization of `Papers.arxiv_1211_6399.IsDiskWeight`. -/
theorem isDiskWeight_iff (v : ℂ → ℝ) :
    IsDiskWeight v ↔
      ContinuousOn v (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, 0 < v z) ∧
        BddAbove (v '' ball (0 : ℂ) 1) :=
  Iff.rfl

/-- A strictly positive, bounded, continuous weight on `Metric.ball (0 : ℂ) 1`, normalized to `0`
outside `Metric.ball (0 : ℂ) 1`. -/
structure DiskWeight where
  /-- The underlying weight function `ℂ → ℝ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`.
  -/
  toFun : ℂ → ℝ
  /-- Continuity on `Metric.ball (0 : ℂ) 1`. -/
  continuousOn' : ContinuousOn toFun (ball (0 : ℂ) 1)
  /-- Strict positivity on `Metric.ball (0 : ℂ) 1`. -/
  pos' : ∀ z ∈ ball (0 : ℂ) 1, 0 < toFun z
  /-- Boundedness above on `Metric.ball (0 : ℂ) 1`. -/
  bddAbove' : BddAbove (toFun '' ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskWeight

/-- `FunLike` instance viewing a `Papers.arxiv_1211_6399.DiskWeight` as a function `ℂ → ℝ`. -/
instance instFunLike : FunLike DiskWeight ℂ ℝ where
  coe v := v.toFun
  coe_injective v w h := by cases v; cases w; cases h; rfl

@[simp, grind =]
theorem coe_mk (v : ℂ → ℝ) (hc : ContinuousOn v (ball (0 : ℂ) 1))
    (hp : ∀ z ∈ ball (0 : ℂ) 1, 0 < v z) (hb : BddAbove (v '' ball (0 : ℂ) 1))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → v z = 0) (z : ℂ) :
    (⟨v, hc, hp, hb, h0⟩ : DiskWeight) z = v z :=
  rfl

/-- Every `DiskWeight` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (v : DiskWeight) : ContinuousOn v (ball (0 : ℂ) 1) :=
  v.continuousOn'

/-- Every `DiskWeight` is strictly positive on `Metric.ball (0 : ℂ) 1`. -/
theorem pos (v : DiskWeight) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < v z :=
  v.pos' z hz

/-- Every `DiskWeight` is bounded above on `Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove (v : DiskWeight) : BddAbove (v '' ball (0 : ℂ) 1) :=
  v.bddAbove'

/-- Every `DiskWeight` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (v : DiskWeight) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : v z = 0 :=
  v.eq_zero_of_notMem' hz

/-- Every `DiskWeight` is nonnegative everywhere on `ℂ`. -/
theorem nonneg (v : DiskWeight) (z : ℂ) : 0 ≤ v z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact (v.pos hz).le
  · rw [v.apply_of_notMem hz]

/-- Two `DiskWeight`s coincide if and only if they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {v w : DiskWeight} (h : ∀ z ∈ ball (0 : ℂ) 1, v z = w z) : v = w := by
  refine DFunLike.ext v w fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [v.apply_of_notMem hz, w.apply_of_notMem hz]

/-- Every `DiskWeight` satisfies the unbundled predicate `Papers.arxiv_1211_6399.IsDiskWeight`. -/
theorem isDiskWeight (v : DiskWeight) : IsDiskWeight v :=
  ⟨v.continuousOn, v.pos', v.bddAbove⟩

/-- Every `DiskWeight` is Borel measurable on `ℂ`. -/
theorem measurable (v : DiskWeight) : Measurable (v : ℂ → ℝ) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (v : ℂ → ℝ) ⁻¹' U) :=
    v.continuousOn.isOpen_inter_preimage isOpen_ball hU
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (v : ℂ → ℝ) ⁻¹' U = (ball (0 : ℂ) 1 ∩ (v : ℂ → ℝ) ⁻¹' U) ∪ (ball (0 : ℂ) 1)ᶜ := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, v.apply_of_notMem hz, h0]
    rw [hpre]
    exact hopen.measurableSet.union isOpen_ball.measurableSet.compl
  · have hpre : (v : ℂ → ℝ) ⁻¹' U = ball (0 : ℂ) 1 ∩ (v : ℂ → ℝ) ⁻¹' U := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, v.apply_of_notMem hz, h0]
    rw [hpre]
    exact hopen.measurableSet

/-- Construct a `DiskWeight` from any function `v : ℂ → ℝ` satisfying
`Papers.arxiv_1211_6399.IsDiskWeight v`, extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
noncomputable def mkOfIsDiskWeight (v : ℂ → ℝ) (hv : IsDiskWeight v) : DiskWeight where
  toFun := (ball (0 : ℂ) 1).indicator v
  continuousOn' := hv.1.congr fun _ hz ↦ indicator_of_mem hz v
  pos' z hz := by rw [indicator_of_mem hz v]; exact hv.2.1 z hz
  bddAbove' := by
    obtain ⟨M, hM⟩ := hv.2.2
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [indicator_of_mem hz v]
    exact hM ⟨z, hz, rfl⟩
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz v

/-- Definitional expansion of `Papers.arxiv_1211_6399.DiskWeight.mkOfIsDiskWeight`. -/
theorem mkOfIsDiskWeight_def (v : ℂ → ℝ) (hv : IsDiskWeight v) (z : ℂ) :
    mkOfIsDiskWeight v hv z = (ball (0 : ℂ) 1).indicator v z :=
  rfl

@[simp, grind =]
theorem mkOfIsDiskWeight_apply_of_mem (v : ℂ → ℝ) (hv : IsDiskWeight v) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : mkOfIsDiskWeight v hv z = v z :=
  indicator_of_mem hz v

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfIsDiskWeight` vanishes. -/
@[grind =]
theorem mkOfIsDiskWeight_apply_of_notMem (v : ℂ → ℝ) (hv : IsDiskWeight v) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : mkOfIsDiskWeight v hv z = 0 :=
  indicator_of_notMem hz v

/-- Every `DiskWeight` admits a strictly positive uniform upper bound on `Metric.ball (0 : ℂ) 1`.
-/
theorem upperBound (v : DiskWeight) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ ball (0 : ℂ) 1, v z ≤ M := by
  obtain ⟨M, hM⟩ := v.bddAbove
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  refine ⟨M, lt_of_lt_of_le (v.pos h0) (hM ⟨0, h0, rfl⟩), fun z hz ↦ hM ⟨z, hz, rfl⟩⟩

/-- Every `DiskWeight` has a strictly positive lower bound on any compact subset `K` of
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_pos_min_on_compact (v : DiskWeight) {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ ball (0 : ℂ) 1) : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, m ≤ v z := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · obtain ⟨z₀, hz₀K, hmin⟩ := hK.exists_isMinOn hKne (v.continuousOn.mono hK_sub)
    exact ⟨v z₀, v.pos (hK_sub hz₀K), fun z hz ↦ hmin hz⟩

/-- The constant unit weight `1` on `Metric.ball (0 : ℂ) 1` (and `0` outside). -/
noncomputable instance instOne : One DiskWeight where
  one := mkOfIsDiskWeight (fun _ ↦ (1 : ℝ))
    ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, ⟨1, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩⟩

@[simp, grind =]
theorem one_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (1 : DiskWeight) z = 1 :=
  mkOfIsDiskWeight_apply_of_mem _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, the unit weight `(1 : DiskWeight)` vanishes. -/
@[grind =]
theorem one_apply_of_notMem {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : (1 : DiskWeight) z = 0 :=
  (1 : DiskWeight).apply_of_notMem hz

/-- Default inhabited instance on `DiskWeight`, given by the constant unit weight `1`. -/
noncomputable instance instInhabited : Inhabited DiskWeight :=
  ⟨1⟩

/-- Construct a `DiskWeight` from the modulus `z ↦ ‖μ z‖` of a bounded zero-free holomorphic
function `μ` on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def ofAbsAnalytic (μ : ℂ → ℂ)
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0)
    (hμ_bdd : BddAbove ((fun z ↦ ‖μ z‖) '' ball (0 : ℂ) 1)) : DiskWeight :=
  mkOfIsDiskWeight (fun z ↦ ‖μ z‖)
    ⟨hμ_diff.continuousOn.norm, fun z hz ↦ norm_pos_iff.mpr (hμ_nz z hz), hμ_bdd⟩

/-- Definitional expansion of `Papers.arxiv_1211_6399.DiskWeight.ofAbsAnalytic`. -/
theorem ofAbsAnalytic_def (μ : ℂ → ℂ) (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0)
    (hμ_bdd : BddAbove ((fun z ↦ ‖μ z‖) '' ball (0 : ℂ) 1)) (z : ℂ) :
    ofAbsAnalytic μ hμ_diff hμ_nz hμ_bdd z = (ball (0 : ℂ) 1).indicator (fun w ↦ ‖μ w‖) z :=
  rfl

@[simp, grind =]
theorem ofAbsAnalytic_apply_of_mem (μ : ℂ → ℂ) (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0)
    (hμ_bdd : BddAbove ((fun z ↦ ‖μ z‖) '' ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ofAbsAnalytic μ hμ_diff hμ_nz hμ_bdd z = ‖μ z‖ :=
  mkOfIsDiskWeight_apply_of_mem _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `ofAbsAnalytic` vanishes. -/
@[grind =]
theorem ofAbsAnalytic_apply_of_notMem (μ : ℂ → ℂ)
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0)
    (hμ_bdd : BddAbove ((fun z ↦ ‖μ z‖) '' ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    ofAbsAnalytic μ hμ_diff hμ_nz hμ_bdd z = 0 :=
  mkOfIsDiskWeight_apply_of_notMem _ _ hz

/-- A concrete non-constant `DiskWeight`, given by `z ↦ ‖2 + z‖` on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def twoAddNorm : DiskWeight :=
  ofAbsAnalytic (fun z : ℂ ↦ 2 + z)
    ((differentiable_const (2 : ℂ)).add differentiable_id).differentiableOn
    (fun z hz h ↦ by
      have hz_eq : z = -(2 : ℂ) := eq_neg_of_add_eq_zero_right h
      have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [hz_eq, norm_neg, Complex.norm_ofNat] at hlt
      linarith)
    ⟨3, by
      rintro _ ⟨z, hz, rfl⟩
      have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      calc ‖(2 : ℂ) + z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 2 + ‖z‖ := by rw [Complex.norm_ofNat]
        _ ≤ 3 := by linarith⟩

@[simp, grind =]
theorem twoAddNorm_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    twoAddNorm z = ‖(2 : ℂ) + z‖ :=
  ofAbsAnalytic_apply_of_mem _ _ _ _ hz

/-- `Papers.arxiv_1211_6399.DiskWeight.twoAddNorm` is non-constant on `Metric.ball (0 : ℂ) 1`,
taking distinct values at `0` and `1 / 2`. -/
theorem twoAddNorm_nonconstant : twoAddNorm 0 ≠ twoAddNorm (1 / 2 : ℂ) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  rw [twoAddNorm_apply_of_mem h0, twoAddNorm_apply_of_mem hhalf, add_zero, Complex.norm_ofNat,
    show (2 : ℂ) + 1 / 2 = ((5 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  norm_num

end DiskWeight

/-! ### Section 2: Weighted Normalized Area Measure on the Open Unit Disc -/

namespace DiskWeight

/-- The weighted area measure $v(z)\,\mathrm{d}A(z)$ on the open unit disc associated to a
`Papers.arxiv_1211_6399.DiskWeight` `v`. -/
noncomputable def areaMeasure (v : DiskWeight) : Measure ℂ :=
  diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (v z))

/-- Definitional expansion of `Papers.arxiv_1211_6399.DiskWeight.areaMeasure`. -/
theorem areaMeasure_def (v : DiskWeight) :
    v.areaMeasure = diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (v z)) :=
  rfl

private lemma measurable_ofReal_weight (v : DiskWeight) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal (v z)) :=
  ENNReal.measurable_ofReal.comp v.measurable

/-- The weighted area measure associated to the unit weight `1` is `Complex.diskAreaMeasure`. -/
@[simp]
theorem areaMeasure_one : (1 : DiskWeight).areaMeasure = diskAreaMeasure := by
  rw [areaMeasure_def]
  have hae : (fun z : ℂ ↦ ENNReal.ofReal ((1 : DiskWeight) z)) =ᵐ[diskAreaMeasure] 1 := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    simp [one_apply_of_mem hz]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- Every weighted area measure `v.areaMeasure` is a finite measure on `ℂ`. -/
instance instIsFiniteMeasureAreaMeasure (v : DiskWeight) :
    IsFiniteMeasure v.areaMeasure := by
  refine ⟨?_⟩
  obtain ⟨M, hM_pos, hM⟩ := v.upperBound
  rw [areaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ z, ENNReal.ofReal (v z) ∂diskAreaMeasure ≤
      ∫⁻ _z, ENNReal.ofReal M ∂diskAreaMeasure := by
    refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact hM z hz
    · rw [v.apply_of_notMem hz]; exact hM_pos.le
  refine lt_of_le_of_lt hle ?_
  simp [ENNReal.ofReal_lt_top]

/-- `v.areaMeasure` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_areaMeasure (v : DiskWeight) :
    ∀ᵐ z ∂v.areaMeasure, z ∈ ball (0 : ℂ) 1 :=
  withDensity_absolutelyContinuous diskAreaMeasure _ ae_mem_ball_diskAreaMeasure

/-- `Complex.diskAreaMeasure` is absolutely continuous with respect to `v.areaMeasure`, since
`v` is strictly positive on `Metric.ball (0 : ℂ) 1`. -/
theorem diskAreaMeasure_absolutelyContinuous_areaMeasure (v : DiskWeight) :
    diskAreaMeasure ≪ v.areaMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [areaMeasure_def, withDensity_apply _ hs,
    lintegral_eq_zero_iff (measurable_ofReal_weight v)] at h0
  have hball : ∀ᵐ z ∂diskAreaMeasure.restrict s, z ∈ ball (0 : ℂ) 1 :=
    ae_restrict_of_ae ae_mem_ball_diskAreaMeasure
  have hfalse : ∀ᵐ z ∂diskAreaMeasure.restrict s, False := by
    filter_upwards [h0, hball] with z hz0 hzB
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (v z) := ENNReal.ofReal_pos.mpr (v.pos hzB)
    exact hpos.ne' hz0
  have hnull : diskAreaMeasure.restrict s Set.univ = 0 := by
    rw [ae_iff] at hfalse
    simpa using hfalse
  simpa using hnull

/-- The almost-everywhere filter of `v.areaMeasure` coincides with that of
`Complex.diskAreaMeasure`. -/
theorem ae_areaMeasure_eq (v : DiskWeight) :
    ae v.areaMeasure = ae diskAreaMeasure :=
  le_antisymm
    (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous diskAreaMeasure _))
    (Measure.AbsolutelyContinuous.ae_le
      (diskAreaMeasure_absolutelyContinuous_areaMeasure v))

/-- The total `toReal` mass of `v.areaMeasure` is strictly positive. -/
theorem areaMeasure_univ_pos (v : DiskWeight) : 0 < (v.areaMeasure Set.univ).toReal := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top v.areaMeasure Set.univ)
  intro h0
  have hd : diskAreaMeasure Set.univ = 0 :=
    v.diskAreaMeasure_absolutelyContinuous_areaMeasure h0
  rw [measure_univ] at hd
  exact one_ne_zero hd

/-- The real total mass `v.areaMeasure.real Set.univ` is strictly positive. -/
theorem areaMeasure_real_univ_pos (v : DiskWeight) : 0 < v.areaMeasure.real Set.univ :=
  v.areaMeasure_univ_pos

/-- Lebesgue integration against `v.areaMeasure` inserts the factor `ENNReal.ofReal (v z)` into
the integral against `Complex.diskAreaMeasure`. -/
theorem lintegral_areaMeasure_eq (v : DiskWeight) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g z ∂v.areaMeasure =
      ∫⁻ z, ENNReal.ofReal (v z) * g z ∂diskAreaMeasure := by
  rw [areaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_weight v) hg]
  rfl

/-- Integrability with respect to `v.areaMeasure` is equivalent to integrability of
`z ↦ v z • g z` with respect to `Complex.diskAreaMeasure`. -/
theorem integrable_areaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : DiskWeight} {g : ℂ → E} :
    Integrable g v.areaMeasure ↔ Integrable (fun z ↦ v z • g z) diskAreaMeasure := by
  rw [areaMeasure_def,
    integrable_withDensity_iff_integrable_smul' (measurable_ofReal_weight v)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (v.nonneg _)]

/-- Real-valued integrability against `v.areaMeasure` is equivalent to integrability of
`z ↦ g z * v z` against `Complex.diskAreaMeasure`. -/
theorem integrable_areaMeasure_real_iff {v : DiskWeight} {g : ℂ → ℝ} :
    Integrable g v.areaMeasure ↔ Integrable (fun z ↦ g z * v z) diskAreaMeasure := by
  rw [integrable_areaMeasure_iff]
  simp_rw [smul_eq_mul, mul_comm]

/-- Bochner integration against `v.areaMeasure` equals integration of `z ↦ v z • g z` against
`Complex.diskAreaMeasure`. -/
theorem integral_areaMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : DiskWeight) (g : ℂ → E) :
    ∫ z, g z ∂v.areaMeasure = ∫ z, v z • g z ∂diskAreaMeasure := by
  rw [areaMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_weight v)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (v.nonneg _)]

/-- Real-valued Bochner integration against `v.areaMeasure` equals integration of
`z ↦ g z * v z` against `Complex.diskAreaMeasure`. -/
theorem integral_areaMeasure_real_eq (v : DiskWeight) (g : ℂ → ℝ) :
    ∫ z, g z ∂v.areaMeasure = ∫ z, g z * v z ∂diskAreaMeasure := by
  rw [integral_areaMeasure_eq]
  simp_rw [smul_eq_mul, mul_comm]

/-- The integral of the constant function `1` against `v.areaMeasure` is strictly positive. -/
theorem integral_one_areaMeasure_pos (v : DiskWeight) : 0 < ∫ _z, (1 : ℝ) ∂v.areaMeasure := by
  rw [integral_const, smul_eq_mul, mul_one]
  exact v.areaMeasure_real_univ_pos

/-- Two functions continuous on an open subset `U ⊆ Metric.ball (0 : ℂ) 1` that agree almost
everywhere with respect to `v.areaMeasure` agree everywhere on `U`. -/
theorem eqOn_open_of_ae_eq_areaMeasure {E : Type*} [TopologicalSpace E] [T2Space E]
    {v : DiskWeight} {U : Set ℂ} (hU : IsOpen U) (hU_sub : U ⊆ ball (0 : ℂ) 1) {f g : ℂ → E}
    (hae : f =ᵐ[v.areaMeasure] g) (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    EqOn f g U := by
  have hae_disk : f =ᵐ[diskAreaMeasure] g :=
    diskAreaMeasure_absolutelyContinuous_areaMeasure v hae
  rw [diskAreaMeasure_def] at hae_disk
  have hpi_ne : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  have hae_ball : f =ᵐ[volume.restrict (ball (0 : ℂ) 1)] g :=
    Measure.absolutelyContinuous_smul hpi_ne hae_disk
  have hae_U : f =ᵐ[volume.restrict U] g :=
    (Measure.restrict_mono hU_sub le_rfl).absolutelyContinuous hae_ball
  exact Measure.eqOn_open_of_ae_eq hae_U hU hf hg

end DiskWeight

/-! ### Section 3: Holomorphic Logarithms, Fractional Powers, and Analytic Modulus Factors -/

section AnalyticPowerRoot

/-- Every zero-free holomorphic function `μ` on `Metric.ball (0 : ℂ) 1` admits a holomorphic
logarithm branch `L` on `Metric.ball (0 : ℂ) 1` satisfying `Complex.exp (L z) = μ z`. -/
theorem exists_analyticLog {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L z) = μ z := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  have h0 : (0 : ℂ) ∉ μ '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hz0⟩
    exact hμ_nz z hz hz0
  obtain ⟨L, hLd, hLeq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hμ_diff h0
  exact ⟨L, hLd, fun z hz ↦ hLeq hz⟩

/-- A chosen holomorphic logarithm branch of a zero-free holomorphic function `μ` on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def analyticLog {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) : ℂ → ℂ :=
  Classical.choose (exists_analyticLog hμ_diff hμ_nz)

/-- Specification of `Papers.arxiv_1211_6399.analyticLog`: it is holomorphic on
`Metric.ball (0 : ℂ) 1` and satisfies `Complex.exp (analyticLog hμ_diff hμ_nz z) = μ z` there. -/
theorem analyticLog_spec {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) :
    DifferentiableOn ℂ (analyticLog hμ_diff hμ_nz) (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (analyticLog hμ_diff hμ_nz z) = μ z :=
  Classical.choose_spec (exists_analyticLog hμ_diff hμ_nz)

/-- `Papers.arxiv_1211_6399.analyticLog` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_analyticLog {μ : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) :
    DifferentiableOn ℂ (analyticLog hμ_diff hμ_nz) (ball (0 : ℂ) 1) :=
  (analyticLog_spec hμ_diff hμ_nz).1

/-- `Complex.exp (analyticLog hμ_diff hμ_nz z) = μ z` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exp_analyticLog {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.exp (analyticLog hμ_diff hμ_nz z) = μ z :=
  (analyticLog_spec hμ_diff hμ_nz).2 z hz

/-- The real part of `analyticLog hμ_diff hμ_nz z` equals `Real.log ‖μ z‖` on
`Metric.ball (0 : ℂ) 1`. -/
theorem re_analyticLog_eq_log_norm {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (analyticLog hμ_diff hμ_nz z).re = Real.log ‖μ z‖ := by
  have hexp : Real.exp (analyticLog hμ_diff hμ_nz z).re = ‖μ z‖ := by
    rw [← Complex.norm_exp, exp_analyticLog hμ_diff hμ_nz hz]
  rw [← hexp, Real.log_exp]

/-- The holomorphic fractional power $\mu(z)^s := \exp(s \log \mu(z))$ associated to a zero-free
holomorphic function `μ` on `Metric.ball (0 : ℂ) 1` and complex exponent `s : ℂ`. -/
noncomputable def analyticPowerRoot {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (s : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (s * analyticLog hμ_diff hμ_nz z)

/-- Definitional expansion of `Papers.arxiv_1211_6399.analyticPowerRoot`. -/
theorem analyticPowerRoot_def {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (s : ℂ) (z : ℂ) :
    analyticPowerRoot hμ_diff hμ_nz s z = Complex.exp (s * analyticLog hμ_diff hμ_nz z) :=
  rfl

/-- `Papers.arxiv_1211_6399.analyticPowerRoot hμ_diff hμ_nz s` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_analyticPowerRoot {μ : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (s : ℂ) :
    DifferentiableOn ℂ (analyticPowerRoot hμ_diff hμ_nz s) (ball (0 : ℂ) 1) :=
  fun z hz ↦ ((differentiableOn_analyticLog hμ_diff hμ_nz z hz).const_mul s).cexp

/-- `Papers.arxiv_1211_6399.analyticPowerRoot` never vanishes. -/
theorem analyticPowerRoot_ne_zero {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (s : ℂ) (z : ℂ) :
    analyticPowerRoot hμ_diff hμ_nz s z ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem analyticPowerRoot_zero {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (z : ℂ) :
    analyticPowerRoot hμ_diff hμ_nz 0 z = 1 := by
  rw [analyticPowerRoot_def, zero_mul, Complex.exp_zero]

/-- At exponent `1`, `analyticPowerRoot` recovers `μ` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticPowerRoot_one {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticPowerRoot hμ_diff hμ_nz 1 z = μ z := by
  rw [analyticPowerRoot_def, one_mul, exp_analyticLog hμ_diff hμ_nz hz]

/-- Exponent addition law for `Papers.arxiv_1211_6399.analyticPowerRoot`. -/
theorem analyticPowerRoot_add {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (s t : ℂ) (z : ℂ) :
    analyticPowerRoot hμ_diff hμ_nz (s + t) z =
      analyticPowerRoot hμ_diff hμ_nz s z * analyticPowerRoot hμ_diff hμ_nz t z := by
  rw [analyticPowerRoot_def, analyticPowerRoot_def, analyticPowerRoot_def, add_mul, Complex.exp_add]

/-- Exponent negation law for `Papers.arxiv_1211_6399.analyticPowerRoot`. -/
theorem analyticPowerRoot_neg {μ : ℂ → ℂ} (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (s : ℂ) (z : ℂ) :
    analyticPowerRoot hμ_diff hμ_nz (-s) z = (analyticPowerRoot hμ_diff hμ_nz s z)⁻¹ := by
  rw [analyticPowerRoot_def, analyticPowerRoot_def, neg_mul, Complex.exp_neg]

/-- For any real exponent `r : ℝ` and `z ∈ Metric.ball (0 : ℂ) 1`, the modulus of
`analyticPowerRoot hμ_diff hμ_nz (r : ℂ) z` equals `‖μ z‖ ^ r`. -/
theorem norm_analyticPowerRoot_ofReal {μ : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) (r : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖analyticPowerRoot hμ_diff hμ_nz (r : ℂ) z‖ = ‖μ z‖ ^ r := by
  rw [analyticPowerRoot_def, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_analyticLog_eq_log_norm hμ_diff hμ_nz hz,
    Real.rpow_def_of_pos (norm_pos_iff.mpr (hμ_nz z hz)), mul_comm]

/-- For `0 < p` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖analyticPowerRoot hμ_diff hμ_nz ((1 / p : ℝ) : ℂ) z‖ ^ p = ‖μ z‖`. -/
theorem norm_analyticPowerRoot_one_div_rpow {μ : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) {p : ℝ} (hp : 0 < p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖analyticPowerRoot hμ_diff hμ_nz ((1 / p : ℝ) : ℂ) z‖ ^ p = ‖μ z‖ := by
  rw [norm_analyticPowerRoot_ofReal hμ_diff hμ_nz (1 / p) hz, ← Real.rpow_mul (norm_nonneg _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For `0 < p` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖analyticPowerRoot hμ_diff hμ_nz ((-(1 / p) : ℝ) : ℂ) z‖ ^ p = (‖μ z‖)⁻¹`. -/
theorem norm_analyticPowerRoot_neg_one_div_rpow {μ : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) {p : ℝ} (hp : 0 < p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖analyticPowerRoot hμ_diff hμ_nz ((-(1 / p) : ℝ) : ℂ) z‖ ^ p = (‖μ z‖)⁻¹ := by
  rw [norm_analyticPowerRoot_ofReal hμ_diff hμ_nz (-(1 / p)) hz, ← Real.rpow_mul (norm_nonneg _),
    neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]

/-- A `Papers.arxiv_1211_6399.DiskWeight` `v` has analytic modulus factor `μ : ℂ → ℂ` if `μ` is
holomorphic and zero-free on `Metric.ball (0 : ℂ) 1` and `v z = ‖μ z‖` on
`Metric.ball (0 : ℂ) 1`. -/
def HasAnalyticModulus (v : DiskWeight) (μ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ μ (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) ∧
    (∀ z ∈ ball (0 : ℂ) 1, v z = ‖μ z‖)

/-- Definitional characterization of `Papers.arxiv_1211_6399.HasAnalyticModulus`. -/
theorem hasAnalyticModulus_iff (v : DiskWeight) (μ : ℂ → ℂ) :
    HasAnalyticModulus v μ ↔
      DifferentiableOn ℂ μ (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0) ∧
        (∀ z ∈ ball (0 : ℂ) 1, v z = ‖μ z‖) :=
  Iff.rfl

/-- The constant unit weight `1` satisfies `HasAnalyticModulus` with `μ = fun _ ↦ 1`. -/
theorem hasAnalyticModulus_one : HasAnalyticModulus (1 : DiskWeight) (fun _ ↦ (1 : ℂ)) :=
  ⟨differentiableOn_const 1, fun _ _ ↦ one_ne_zero, fun _ hz ↦ by
    rw [DiskWeight.one_apply_of_mem hz, norm_one]⟩

/-- Any weight built via `Papers.arxiv_1211_6399.DiskWeight.ofAbsAnalytic` satisfies
`HasAnalyticModulus` with its defining holomorphic factor `μ`. -/
theorem hasAnalyticModulus_ofAbsAnalytic (μ : ℂ → ℂ)
    (hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1))
    (hμ_nz : ∀ z ∈ ball (0 : ℂ) 1, μ z ≠ 0)
    (hμ_bdd : BddAbove ((fun z ↦ ‖μ z‖) '' ball (0 : ℂ) 1)) :
    HasAnalyticModulus (DiskWeight.ofAbsAnalytic μ hμ_diff hμ_nz hμ_bdd) μ :=
  ⟨hμ_diff, hμ_nz, fun _ hz ↦ DiskWeight.ofAbsAnalytic_apply_of_mem μ hμ_diff hμ_nz hμ_bdd hz⟩

/-- The non-constant weight `Papers.arxiv_1211_6399.DiskWeight.twoAddNorm` satisfies
`HasAnalyticModulus` with `μ z = 2 + z`. -/
theorem hasAnalyticModulus_twoAddNorm :
    HasAnalyticModulus DiskWeight.twoAddNorm (fun z : ℂ ↦ 2 + z) :=
  hasAnalyticModulus_ofAbsAnalytic _ _ _ _

/-- Under `HasAnalyticModulus v μ`, the `p`-th power of the modulus of the `(1 / p)`-th analytic
power root of `μ` recovers `v z` on `Metric.ball (0 : ℂ) 1`. -/
theorem HasAnalyticModulus.norm_analyticPowerRoot_one_div_rpow {v : DiskWeight} {μ : ℂ → ℂ}
    (hv : HasAnalyticModulus v μ) {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z‖ ^ p = v z := by
  rw [Papers.arxiv_1211_6399.norm_analyticPowerRoot_one_div_rpow hv.1 hv.2.1 hp hz,
    hv.2.2 z hz]

/-- Under `HasAnalyticModulus v μ`, the `p`-th power of the modulus of the `(-1 / p)`-th analytic
power root of `μ` recovers `(v z)⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem HasAnalyticModulus.norm_analyticPowerRoot_neg_one_div_rpow {v : DiskWeight} {μ : ℂ → ℂ}
    (hv : HasAnalyticModulus v μ) {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z‖ ^ p = (v z)⁻¹ := by
  rw [Papers.arxiv_1211_6399.norm_analyticPowerRoot_neg_one_div_rpow hv.1 hv.2.1 hp hz,
    hv.2.2 z hz]

end AnalyticPowerRoot

end Papers.arxiv_1211_6399

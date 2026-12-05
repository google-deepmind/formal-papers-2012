module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyue Ouyang, Vincent Andrieu, and
   Bayu Jayawardhana, "On the Characterization of the Duhem Hysteresis Operator with Clockwise
   Input-Output Dynamics", arXiv:1201.2035 (v2, 2012-07-19; Systems & Control Letters, 2013,
   DOI: 10.1016/j.sysconle.2012.11.022), https://arxiv.org/abs/1201.2035v2. Original paper copyright
   (c) 2012 Ruiyue Ouyang, Vincent Andrieu, and Bayu Jayawardhana, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Foundations for Clockwise Duhem Hysteresis Operators

Foundational definitions and well-posedness theory for the Duhem hysteresis operator, clockwise
(CW) and counterclockwise (CCW) input-output dynamics, the Dahl and Bouc–Wen hysteresis models,
and the anhysteresis decomposition from Ruiyue Ouyang, Vincent Andrieu, and Bayu Jayawardhana,
*On the Characterization of the Duhem Hysteresis Operator with Clockwise Input-Output Dynamics*
(`arXiv:1201.2035v2`, Systems & Control Letters, 2013), formalized in Lean with standard axioms.
All declarations live in namespace `Papers.arxiv_1201_2035`.

## Main declarations

* **Function spaces & one-sided derivatives**: `IsC1OnNonneg`, `IsACOnNonneg`,
  `IsC1OnNonneg.isACOnNonneg`, `IsACOnNonneg.comp_contDiffOn`,
  `hasDerivWithinAt_Ici_iff_tendsto_pos`, `hasDerivWithinAt_Iic_iff_tendsto_neg`.
* **Duhem operator & well-posedness**: `duhemSlope`, `max_zero_add_min_zero`,
  `max_zero_sub_min_zero`, `IsDuhemSolution`,
  `isDuhemSolution_iff_eq_add_intervalIntegral`, `IsDuhemSolution.isC1OnNonneg`,
  `eqOn_Ici_of_isDuhemSolution`, `HasDuhemOperatorOn`,
  `HasGlobalDuhemOperator`, `duhemOperator`,
  `hasGlobalDuhemOperator_of_oneSidedLipschitz`.
* **CW / CCW dynamics**: `IsClockwiseOn`, `IsCounterclockwiseOn`,
  `IsDuhemClockwiseOn`, `IsDuhemClockwise`,
  `bot_lt_liminf_ereal_iff_exists_eventually_le`,
  `sub_le_integral_of_isACOnNonneg_ae_deriv_le`,
  `sub_le_integral_of_continuousOn_hasDerivWithinAt_Ici_le`,
  `isClockwiseOn_of_storage`, `isCounterclockwiseOn_of_storage`,
  `isDuhemClockwise_of_storage`, `isDuhemClockwiseOn_of_storage`.
* **Dahl & Bouc–Wen models**: `dahlF1`, `dahlF2`, `duhemSlope_dahl_eq`,
  `contDiff_dahlF1`, `contDiff_dahlF2`, `hasGlobalDuhemOperator_dahl`,
  `boucWenF1`, `boucWenF2`, `duhemSlope_boucWen_eq`,
  `contDiff_boucWenF1`, `contDiff_boucWenF2`.
* **Anhysteresis & sign condition (A)**: `duhemF`, `duhemG`,
  `IsAnhysteresisFunctionOn`, `IsAnhysteresisFunction`,
  `IsInverseAnhysteresisFunction`, `HasClockwiseDirectionSignOn`,
  `HasClockwiseDirectionSign`.

## Source correspondence

* Section 1, Section 2, Section 2.1, Section 2.2, Section 3.1, and Section 3.4 condition **(A)**.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### Section 1: Function spaces and one-sided derivatives -/

section FunctionSpaces

/-- The space $C^1(\mathbb{R}_+)$ of continuously differentiable real functions on $[0, \infty)$. -/
def IsC1OnNonneg (f : ℝ → ℝ) : Prop := ContDiffOn ℝ 1 f (Set.Ici 0)
theorem isC1OnNonneg_def (f : ℝ → ℝ) : IsC1OnNonneg f = ContDiffOn ℝ 1 f (Set.Ici 0) := rfl

@[simp, grind =]
theorem isC1OnNonneg_iff (f : ℝ → ℝ) : IsC1OnNonneg f ↔ ContDiffOn ℝ 1 f (Set.Ici 0) := Iff.rfl

/-- A `C¹` function on `[0, ∞)` is continuous on `[0, ∞)`. -/
theorem IsC1OnNonneg.continuousOn {f : ℝ → ℝ} (hf : IsC1OnNonneg f) :
    ContinuousOn f (Set.Ici 0) := ContDiffOn.continuousOn hf

/-- The one-sided derivative of a `C¹` function on `[0, ∞)` is continuous on `[0, ∞)`. -/
theorem IsC1OnNonneg.continuousOn_derivWithin {f : ℝ → ℝ} (hf : IsC1OnNonneg f) :
    ContinuousOn (derivWithin f (Set.Ici 0)) (Set.Ici 0) :=
  ContDiffOn.continuousOn_derivWithin hf (uniqueDiffOn_Ici 0) le_rfl

/-- Every `C¹` function on `[0, ∞)` is right-differentiable at each `t ≥ 0`. -/
theorem IsC1OnNonneg.hasDerivWithinAt_Ici {f : ℝ → ℝ} (hf : IsC1OnNonneg f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (derivWithin f (Set.Ici 0) t) (Set.Ici t) t :=
  ((hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt).mono (Ici_subset_Ici.mpr ht)

/-- Every `C¹` function on `[0, ∞)` is differentiable at each interior point `t > 0`. -/
theorem IsC1OnNonneg.hasDerivAt {f : ℝ → ℝ} (hf : IsC1OnNonneg f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (deriv f t) t :=
  ((hf.differentiableOn one_ne_zero t ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt

/-- Every `C¹` function on `[0, ∞)` is left-differentiable at each `t > 0`. -/
theorem IsC1OnNonneg.hasDerivWithinAt_Iic {f : ℝ → ℝ} (hf : IsC1OnNonneg f) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt f (deriv f t) (Set.Iic t) t :=
  (hf.hasDerivAt ht).hasDerivWithinAt

/-- At any `t > 0`, the derivative of a `C¹` function within `[0, ∞)` equals its derivative. -/
theorem IsC1OnNonneg.derivWithin_eq_deriv {f : ℝ → ℝ} (hf : IsC1OnNonneg f) {t : ℝ} (ht : 0 < t) :
    derivWithin f (Set.Ici 0) t = deriv f t :=
  (hf.hasDerivAt ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)

/-- The space $AC(\mathbb{R}_+)$ of locally absolutely continuous functions on $[0, \infty)$. -/
def IsACOnNonneg (f : ℝ → ℝ) : Prop := ∀ T ≥ 0, AbsolutelyContinuousOnInterval f 0 T
theorem isACOnNonneg_def (f : ℝ → ℝ) :
    IsACOnNonneg f = ∀ T ≥ 0, AbsolutelyContinuousOnInterval f 0 T := rfl

@[simp, grind =]
theorem isACOnNonneg_iff (f : ℝ → ℝ) :
    IsACOnNonneg f ↔ ∀ T ≥ 0, AbsolutelyContinuousOnInterval f 0 T := Iff.rfl

/-- Every `C¹` function on `[0, ∞)` belongs to `AC([0, ∞))`. -/
theorem IsC1OnNonneg.isACOnNonneg {f : ℝ → ℝ} (hf : IsC1OnNonneg f) : IsACOnNonneg f :=
  fun _ hT ↦
    (hf.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval

/-- An `AC([0, ∞))` function is absolutely continuous on `[a, b]` for all `0 ≤ a, b`. -/
theorem IsACOnNonneg.absolutelyContinuousOnInterval {f : ℝ → ℝ} (hf : IsACOnNonneg f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : AbsolutelyContinuousOnInterval f a b := by
  have hT : 0 ≤ max a b := le_max_of_le_left ha
  refine (hf (max a b) hT).mono ?_
  rw [uIcc_of_le hT]
  exact uIcc_subset_Icc ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩

/-- Every `AC([0, ∞))` function is continuous on `[0, ∞)`. -/
theorem IsACOnNonneg.continuousOn {f : ℝ → ℝ} (hf : IsACOnNonneg f) :
    ContinuousOn f (Set.Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hcont := (hf (t + 1) hT).continuousOn
  rw [uIcc_of_le hT] at hcont
  refine (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ?_)
  exact ⟨Iio (t + 1), isOpen_Iio, by simp, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

/-- Every `AC([0, ∞))` function is differentiable almost everywhere on `[0, ∞)`. -/
theorem IsACOnNonneg.ae_hasDerivAt {f : ℝ → ℝ} (hf : IsACOnNonneg f) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0), HasDerivAt f (deriv f t) t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  have hall : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ uIcc (0 : ℝ) (n + 1) → DifferentiableAt ℝ f t :=
    ae_all_iff.mpr fun n ↦ (hf (n + 1) (by positivity)).ae_differentiableAt
  filter_upwards [hall] with t ht h0
  have hmem : t ∈ uIcc (0 : ℝ) ((⌊t⌋₊ : ℕ) + 1) := by
    rw [uIcc_of_le (by positivity)]; exact ⟨h0, (Nat.lt_floor_add_one t).le⟩
  exact (ht ⌊t⌋₊ hmem).hasDerivAt

/-- The derivative of an `AC([0, ∞))` function is interval integrable on `a..b` for `0 ≤ a, b`. -/
theorem IsACOnNonneg.intervalIntegrable_deriv {f : ℝ → ℝ} (hf : IsACOnNonneg f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (deriv f) volume a b :=
  (hf.absolutelyContinuousOnInterval ha hb).intervalIntegrable_deriv

/-- Fundamental theorem of calculus for an `AC([0, ∞))` function on `a..b` with `0 ≤ a, b`. -/
theorem IsACOnNonneg.integral_deriv_eq_sub {f : ℝ → ℝ} (hf : IsACOnNonneg f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∫ t in a..b, deriv f t = f b - f a :=
  (hf.absolutelyContinuousOnInterval ha hb).integral_deriv_eq_sub

/-- Composing a `C¹` function on an open set `D ⊆ ℝ²` with a pair of `AC([0, ∞))` curves staying
in `D` yields an `AC([0, ∞))` function. -/
theorem IsACOnNonneg.comp_contDiffOn {y u : ℝ → ℝ} {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hy : IsACOnNonneg y) (hu : IsACOnNonneg u) (hD : IsOpen D) (hφ : ContDiffOn ℝ 1 φ D)
    (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) : IsACOnNonneg (fun t ↦ φ (y t, u t)) := by
  intro T hT
  refine ((hy T hT).prodMk (hu T hT)).comp_of_contDiffAt (φ := φ) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [uIcc_of_le hT] at ht
  exact hφ.contDiffAt (hD.mem_nhds (hmem t ht.1))

private lemma hasDerivWithinAt_iff_tendsto_shift {z : ℝ → ℝ} {d t : ℝ} {s₀ s₁ : Set ℝ}
    (h1 : ∀ h ∈ s₀, t + h ∈ s₁ \ {t}) (h2 : ∀ x ∈ s₁ \ {t}, x - t ∈ s₀) :
    HasDerivWithinAt z d s₁ t ↔
      Tendsto (fun h ↦ (z (t + h) - z t) / h) (𝓝[s₀] 0) (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ha : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (continuous_const_add t).tendsto 0
  have hb : Tendsto (fun x : ℝ ↦ x - t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right t).tendsto t
  have hm1 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[s₀] 0) (𝓝[s₁ \ {t}] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin h1⟩
  have hm2 : Tendsto (fun x : ℝ ↦ x - t) (𝓝[s₁ \ {t}] t) (𝓝[s₀] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin h2⟩
  exact ⟨fun h ↦ (h.comp hm1).congr fun _ ↦ by simp [slope_def_field],
    fun h ↦ (h.comp hm2).congr fun _ ↦ by simp [slope_def_field]⟩

/-- Right-differentiability equivalence matching `lim_{h ↘ 0⁺} (z (t + h) - z t) / h`. -/
theorem hasDerivWithinAt_Ici_iff_tendsto_pos {z : ℝ → ℝ} {d t : ℝ} :
    HasDerivWithinAt z d (Set.Ici t) t ↔
      Tendsto (fun h ↦ (z (t + h) - z t) / h) (𝓝[Set.Ioi 0] 0) (𝓝 d) :=
  hasDerivWithinAt_iff_tendsto_shift
    (fun _ hh ↦ ⟨le_add_of_nonneg_right (mem_Ioi.mp hh).le,
      ne_of_gt (lt_add_of_pos_right t (mem_Ioi.mp hh))⟩)
    (fun _ ⟨h1, h2⟩ ↦ sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm h2)))

/-- Left-differentiability equivalence matching `lim_{h ↗ 0⁻} (z (t + h) - z t) / h`. -/
theorem hasDerivWithinAt_Iic_iff_tendsto_neg {z : ℝ → ℝ} {d t : ℝ} :
    HasDerivWithinAt z d (Set.Iic t) t ↔
      Tendsto (fun h ↦ (z (t + h) - z t) / h) (𝓝[Set.Iio 0] 0) (𝓝 d) :=
  hasDerivWithinAt_iff_tendsto_shift
    (fun _ hh ↦ ⟨add_le_of_nonpos_right (mem_Iio.mp hh).le,
      ne_of_lt (add_lt_of_neg_right t (mem_Iio.mp hh))⟩)
    (fun _ ⟨h1, h2⟩ ↦ sub_neg.mpr (lt_of_le_of_ne h1 h2))

end FunctionSpaces

/-! ### Section 2: Duhem operator, uniqueness, and global well-posedness -/

section DuhemOperator

private lemma integrableOn_mul_continuousOn {k g : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ k s * g s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- The Duhem hysteresis right-hand side `f₁(σ, ξ) max(0, v) + f₂(σ, ξ) min(0, v)`. -/
def duhemSlope (f₁ f₂ : ℝ × ℝ → ℝ) (σ ξ v : ℝ) : ℝ :=
  f₁ (σ, ξ) * max 0 v + f₂ (σ, ξ) * min 0 v

theorem duhemSlope_def (f₁ f₂ : ℝ × ℝ → ℝ) (σ ξ v : ℝ) :
    duhemSlope f₁ f₂ σ ξ v = f₁ (σ, ξ) * max 0 v + f₂ (σ, ξ) * min 0 v := rfl

@[simp, grind =]
theorem duhemSlope_zero (f₁ f₂ : ℝ × ℝ → ℝ) (σ ξ : ℝ) : duhemSlope f₁ f₂ σ ξ 0 = 0 := by
  simp [duhemSlope]

/-- Evaluation of `duhemSlope` when the input velocity is nonnegative. -/
theorem duhemSlope_of_nonneg (f₁ f₂ : ℝ × ℝ → ℝ) (σ ξ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    duhemSlope f₁ f₂ σ ξ v = f₁ (σ, ξ) * v := by simp [duhemSlope, max_eq_right hv, min_eq_left hv]

/-- Evaluation of `duhemSlope` when the input velocity is nonpositive. -/
theorem duhemSlope_of_nonpos (f₁ f₂ : ℝ × ℝ → ℝ) (σ ξ : ℝ) {v : ℝ} (hv : v ≤ 0) :
    duhemSlope f₁ f₂ σ ξ v = f₂ (σ, ξ) * v := by simp [duhemSlope, max_eq_left hv, min_eq_right hv]

/-- Positive-part plus negative-part decomposition: `max 0 v + min 0 v = v`. -/
theorem max_zero_add_min_zero (v : ℝ) : max 0 v + min 0 v = v := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_right hv, min_eq_left hv, add_zero]
  · rw [max_eq_left hv, min_eq_right hv, zero_add]

/-- Positive-part minus negative-part decomposition: `max 0 v - min 0 v = |v|`. -/
theorem max_zero_sub_min_zero (v : ℝ) : max 0 v - min 0 v = |v| := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_right hv, min_eq_left hv, sub_zero, abs_of_nonneg hv]
  · rw [max_eq_left hv, min_eq_right hv, zero_sub, abs_of_nonpos hv]

/-- Carathéodory solution predicate for the Duhem ODE on `[0, ∞)` with `y(0) = y₀`. -/
def IsDuhemSolution (f₁ f₂ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  IsACOnNonneg y ∧ y 0 = y₀ ∧
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      HasDerivAt y (duhemSlope f₁ f₂ (y t) (u t) (deriv u t)) t

theorem isDuhemSolution_def (f₁ f₂ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) :
    IsDuhemSolution f₁ f₂ u y₀ y = (IsACOnNonneg y ∧ y 0 = y₀ ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici 0),
        HasDerivAt y (duhemSlope f₁ f₂ (y t) (u t) (deriv u t)) t) := rfl

@[simp, grind =]
theorem isDuhemSolution_iff (f₁ f₂ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) :
    IsDuhemSolution f₁ f₂ u y₀ y ↔ IsACOnNonneg y ∧ y 0 = y₀ ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici 0),
        HasDerivAt y (duhemSlope f₁ f₂ (y t) (u t) (deriv u t)) t := Iff.rfl

theorem IsDuhemSolution.isACOnNonneg {f₁ f₂ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsDuhemSolution f₁ f₂ u y₀ y) : IsACOnNonneg y := hy.1
theorem IsDuhemSolution.initial {f₁ f₂ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsDuhemSolution f₁ f₂ u y₀ y) : y 0 = y₀ := hy.2.1
theorem IsDuhemSolution.ae_hasDerivAt {f₁ f₂ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsDuhemSolution f₁ f₂ u y₀ y) : ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      HasDerivAt y (duhemSlope f₁ f₂ (y t) (u t) (deriv u t)) t := hy.2.2

private lemma integrableOn_Icc_duhemSlope {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u y : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IsACOnNonneg u)
    (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D)
    (hy : ContinuousOn y (Set.Ici 0)) (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) :
    IntegrableOn (fun s ↦ duhemSlope f₁ f₂ (y s) (u s) (deriv u s)) (Icc 0 T) := by
  have hpair : ContinuousOn (fun s ↦ (y s, u s)) (Icc 0 T) :=
    (hy.mono Icc_subset_Ici_self).prodMk (hu.continuousOn.mono Icc_subset_Ici_self)
  have hmaps : MapsTo (fun s ↦ (y s, u s)) (Icc 0 T) D := fun s hs ↦ hmem s hs.1
  have hdu : IntegrableOn (deriv u) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hu.intervalIntegrable_deriv le_rfl hT)
  have hpos : IntegrableOn (fun s ↦ max 0 (deriv u s)) (Icc 0 T) :=
    hdu.norm.mono' ((continuous_const.max continuous_id).comp_aestronglyMeasurable
      hdu.aestronglyMeasurable) (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le (abs_nonneg _) (le_abs_self _))
  have hneg : IntegrableOn (fun s ↦ min 0 (deriv u s)) (Icc 0 T) :=
    hdu.norm.mono' ((continuous_const.min continuous_id).comp_aestronglyMeasurable
      hdu.aestronglyMeasurable) (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (min_le_left 0 _)]
        exact neg_le.mp (le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)))
  have hm1 : IntegrableOn (fun s ↦ f₁ (y s, u s) * max 0 (deriv u s)) (Icc 0 T) := by
    simpa only [mul_comm, Function.comp_apply] using
      integrableOn_mul_continuousOn hpos (hf₁.comp hpair hmaps)
  have hm2 : IntegrableOn (fun s ↦ f₂ (y s, u s) * min 0 (deriv u s)) (Icc 0 T) := by
    simpa only [mul_comm, Function.comp_apply] using
      integrableOn_mul_continuousOn hneg (hf₂.comp hpair hmaps)
  exact Integrable.add hm1 hm2

/-- Integral characterization of Duhem solutions for continuous `f₁, f₂` on a domain `D`. -/
theorem isDuhemSolution_iff_eq_add_intervalIntegral {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u y : ℝ → ℝ} {y₀ : ℝ} (hu : IsACOnNonneg u)
    (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D)
    (hy_cont : ContinuousOn y (Set.Ici 0)) (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) :
    IsDuhemSolution f₁ f₂ u y₀ y ↔
      ∀ t ≥ 0, y t = y₀ + ∫ s in (0 : ℝ)..t, duhemSlope f₁ f₂ (y s) (u s) (deriv u s) := by
  let g : ℝ → ℝ := fun s ↦ duhemSlope f₁ f₂ (y s) (u s) (deriv u s)
  have hg_int : ∀ T ≥ 0, IntegrableOn g (Icc 0 T) :=
    fun T hT ↦ integrableOn_Icc_duhemSlope hT hu hf₁ hf₂ hy_cont hmem
  constructor
  · intro hy t ht
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := y) ht (hg_int t ht)).mp ⟨hy.isACOnNonneg t ht,
        ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hy.ae_hasDerivAt⟩ t ⟨ht, le_rfl⟩
    rwa [hy.initial] at h
  · intro hint
    have hy0 : y 0 = y₀ := by simpa using hint 0 le_rfl
    have hac : IsACOnNonneg y := fun T hT ↦
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := y) hT (hg_int T hT)).mpr fun t ht ↦ by rw [hy0]; exact hint t ht.1).1
    refine ⟨hac, hy0, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ici]
    have hall : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Icc (0 : ℝ) (n + 1) → HasDerivAt y (g t) t :=
      ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp
        (((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          (x := y) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (hg_int _ (by positivity))).mpr
          fun t ht ↦ by rw [hy0]; exact hint t ht.1).2)
    filter_upwards [hall] with t ht h0
    exact ht ⌊t⌋₊ ⟨h0, (Nat.lt_floor_add_one t).le⟩

section C1Regularity

variable {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {u y : ℝ → ℝ} {y₀ : ℝ}

private lemma continuousOn_duhemSlope_Ici (hy : ContinuousOn y (Set.Ici 0)) (hu : IsC1OnNonneg u)
    (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D) (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) :
    ContinuousOn (fun s ↦ duhemSlope f₁ f₂ (y s) (u s) (derivWithin u (Set.Ici 0) s))
      (Set.Ici 0) := by
  have hpair : ContinuousOn (fun s ↦ (y s, u s)) (Ici 0) := hy.prodMk hu.continuousOn
  exact ((hf₁.comp hpair fun s hs ↦ hmem s hs).mul
      ((continuous_const.max continuous_id).comp_continuousOn hu.continuousOn_derivWithin)).add
    ((hf₂.comp hpair fun s hs ↦ hmem s hs).mul
      ((continuous_const.min continuous_id).comp_continuousOn hu.continuousOn_derivWithin))

private lemma IsDuhemSolution.hasDerivWithinAt_Ici_zero
    (hy : IsDuhemSolution f₁ f₂ u y₀ y) (hu : IsC1OnNonneg u)
    (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D)
    (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt y (duhemSlope f₁ f₂ (y t) (u t) (derivWithin u (Set.Ici 0) t))
      (Set.Ici 0) t := by
  let g : ℝ → ℝ := fun s ↦ duhemSlope f₁ f₂ (y s) (u s) (derivWithin u (Set.Ici 0) s)
  have hg_cont := continuousOn_duhemSlope_Ici hy.isACOnNonneg.continuousOn hu hf₁ hf₂ hmem
  have hint : ∀ r ≥ 0, y r = y₀ + ∫ s in (0 : ℝ)..r, g s := by
    intro r hr
    rw [(isDuhemSolution_iff_eq_add_intervalIntegral hu.isACOnNonneg hf₁ hf₂
      hy.isACOnNonneg.continuousOn hmem).mp hy r hr]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hr] at hs
    simp only [g, hu.derivWithin_eq_deriv hs.1]
  have hg_ii : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hF : HasDerivWithinAt (fun r ↦ y₀ + ∫ s in (0 : ℝ)..r, g s) (g t) (Ici 0) t := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hmeas : StronglyMeasurableAtFilter g (𝓝[Ioi 0] 0) volume :=
        (hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
      exact (intervalIntegral.integral_hasDerivWithinAt_right hg_ii hmeas
        ((hg_cont 0 le_rfl).mono Ioi_subset_Ici_self)).const_add y₀
    · have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
        (hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos
      exact ((intervalIntegral.integral_hasDerivAt_right hg_ii hmeas
        (hg_cont.continuousAt (Ici_mem_nhds ht_pos))).const_add y₀).hasDerivWithinAt
  exact hF.congr (fun r hr ↦ hint r hr) (hint t ht)

/-- When `u` is `C¹` on `[0, ∞)` and `f₁, f₂` are continuous on `D` containing `(y, u)`,
the Duhem solution `y` is `C¹` on `[0, ∞)`. -/
theorem IsDuhemSolution.isC1OnNonneg (hy : IsDuhemSolution f₁ f₂ u y₀ y) (hu : IsC1OnNonneg u)
    (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D)
    (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) : IsC1OnNonneg y := by
  rw [isC1OnNonneg_iff, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hy.hasDerivWithinAt_Ici_zero hu hf₁ hf₂ hmem ht).differentiableWithinAt,
    (continuousOn_duhemSlope_Ici hy.isACOnNonneg.continuousOn hu hf₁ hf₂ hmem).congr fun t ht ↦
      (hy.hasDerivWithinAt_Ici_zero hu hf₁ hf₂ hmem ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩

/-- Right-differentiability of a Duhem solution at every `t ≥ 0` when `u ∈ C¹([0, ∞))`. -/
theorem IsDuhemSolution.hasDerivWithinAt_Ici (hy : IsDuhemSolution f₁ f₂ u y₀ y)
    (hu : IsC1OnNonneg u) (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D)
    (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt y (duhemSlope f₁ f₂ (y t) (u t) (derivWithin u (Set.Ici 0) t))
      (Set.Ici t) t :=
  (hy.hasDerivWithinAt_Ici_zero hu hf₁ hf₂ hmem ht).mono (Ici_subset_Ici.mpr ht)

/-- Differentiability of a Duhem solution at every `t > 0` when `u ∈ C¹([0, ∞))`. -/
theorem IsDuhemSolution.hasDerivAt (hy : IsDuhemSolution f₁ f₂ u y₀ y) (hu : IsC1OnNonneg u)
    (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D)
    (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt y (duhemSlope f₁ f₂ (y t) (u t) (deriv u t)) t := by
  have h := (hy.hasDerivWithinAt_Ici_zero hu hf₁ hf₂ hmem ht.le).hasDerivAt (Ici_mem_nhds ht)
  rwa [hu.derivWithin_eq_deriv ht] at h

/-- Left-differentiability of a Duhem solution at every `t > 0` when `u ∈ C¹([0, ∞))`. -/
theorem IsDuhemSolution.hasDerivWithinAt_Iic (hy : IsDuhemSolution f₁ f₂ u y₀ y)
    (hu : IsC1OnNonneg u) (hf₁ : ContinuousOn f₁ D) (hf₂ : ContinuousOn f₂ D)
    (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt y (duhemSlope f₁ f₂ (y t) (u t) (deriv u t)) (Set.Iic t) t :=
  (hy.hasDerivAt hu hf₁ hf₂ hmem ht).hasDerivWithinAt

end C1Regularity

private lemma abs_duhemSlope_sub_le {f₁ f₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {K₁ K₂ : ℝ≥0}
    (hL₁ : LipschitzOnWith K₁ f₁ U) (hL₂ : LipschitzOnWith K₂ f₂ U)
    {σ₁ σ₂ ξ v : ℝ} (h₁ : (σ₁, ξ) ∈ U) (h₂ : (σ₂, ξ) ∈ U) :
    |duhemSlope f₁ f₂ σ₁ ξ v - duhemSlope f₁ f₂ σ₂ ξ v| ≤
      (max K₁ K₂ : ℝ) * |v| * |σ₁ - σ₂| := by
  have hdist : dist (σ₁, ξ) (σ₂, ξ) = |σ₁ - σ₂| := by simp [Prod.dist_eq, Real.dist_eq]
  have hf₁ : |f₁ (σ₁, ξ) - f₁ (σ₂, ξ)| ≤ (K₁ : ℝ) * |σ₁ - σ₂| := by
    simpa only [Real.dist_eq, hdist] using hL₁.dist_le_mul (σ₁, ξ) h₁ (σ₂, ξ) h₂
  have hf₂ : |f₂ (σ₁, ξ) - f₂ (σ₂, ξ)| ≤ (K₂ : ℝ) * |σ₁ - σ₂| := by
    simpa only [Real.dist_eq, hdist] using hL₂.dist_le_mul (σ₁, ξ) h₁ (σ₂, ξ) h₂
  rw [show duhemSlope f₁ f₂ σ₁ ξ v - duhemSlope f₁ f₂ σ₂ ξ v =
    (f₁ (σ₁, ξ) - f₁ (σ₂, ξ)) * max 0 v + (f₂ (σ₁, ξ) - f₂ (σ₂, ξ)) * min 0 v by
    simp only [duhemSlope]; ring]
  have hM₁ : (K₁ : ℝ) ≤ max (K₁ : ℝ) (K₂ : ℝ) := le_max_left _ _
  have hM₂ : (K₂ : ℝ) ≤ max (K₁ : ℝ) (K₂ : ℝ) := le_max_right _ _
  calc |(f₁ (σ₁, ξ) - f₁ (σ₂, ξ)) * max 0 v + (f₂ (σ₁, ξ) - f₂ (σ₂, ξ)) * min 0 v|
      ≤ |f₁ (σ₁, ξ) - f₁ (σ₂, ξ)| * max 0 v + |f₂ (σ₁, ξ) - f₂ (σ₂, ξ)| * (-min 0 v) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (le_max_left 0 v), abs_of_nonpos (min_le_left 0 v)]
    _ ≤ (max (K₁ : ℝ) (K₂ : ℝ) * |σ₁ - σ₂|) * max 0 v +
          (max (K₁ : ℝ) (K₂ : ℝ) * |σ₁ - σ₂|) * (-min 0 v) := by
        have hm1 := mul_le_mul_of_nonneg_right
          (hf₁.trans (mul_le_mul_of_nonneg_right hM₁ (abs_nonneg _))) (le_max_left 0 v)
        have hm2 := mul_le_mul_of_nonneg_right
          (hf₂.trans (mul_le_mul_of_nonneg_right hM₂ (abs_nonneg _)))
          (neg_nonneg.mpr (min_le_left 0 v))
        linarith
    _ = max (K₁ : ℝ) (K₂ : ℝ) * (max 0 v - min 0 v) * |σ₁ - σ₂| := by ring
    _ = (max K₁ K₂ : ℝ) * |v| * |σ₁ - σ₂| := by rw [max_zero_sub_min_zero]

private lemma eqOn_Icc_of_lipschitzOn {f₁ f₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {K₁ K₂ : ℝ≥0}
    {u y₁ y₂ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : IsACOnNonneg u)
    (hL₁ : LipschitzOnWith K₁ f₁ U) (hL₂ : LipschitzOnWith K₂ f₂ U)
    (hy₁_ac : AbsolutelyContinuousOnInterval y₁ a b)
    (hy₂_ac : AbsolutelyContinuousOnInterval y₂ a b) (hinit : y₁ a = y₂ a)
    (hy₁_d : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt y₁ (duhemSlope f₁ f₂ (y₁ t) (u t) (deriv u t)) t)
    (hy₂_d : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt y₂ (duhemSlope f₁ f₂ (y₂ t) (u t) (deriv u t)) t)
    (hmem₁ : ∀ t ∈ Icc a b, (y₁ t, u t) ∈ U) (hmem₂ : ∀ t ∈ Icc a b, (y₂ t, u t) ∈ U) :
    EqOn y₁ y₂ (Icc a b) := by
  let k : ℝ → ℝ := fun s ↦ (max K₁ K₂ : ℝ) * |deriv u s|
  have hk_int : IntegrableOn k (Icc a b) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hu.intervalIntegrable_deriv ha (ha.trans hab))).norm.const_mul _
  have hw_cont : ContinuousOn (fun t ↦ |y₁ t - y₂ t|) (Icc a b) :=
    ((uIcc_of_le hab ▸ hy₁_ac.continuousOn).sub (uIcc_of_le hab ▸ hy₂_ac.continuousOn)).abs
  have hgron : ∀ t ∈ Icc a b, |y₁ t - y₂ t| ≤ 0 + ∫ s in a..t, k s * |y₁ s - y₂ s| := by
    intro t ht
    rw [zero_add]
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
    have hdiff_eq : y₁ t - y₂ t = ∫ s in a..t, (deriv y₁ s - deriv y₂ s) := by
      rw [intervalIntegral.integral_sub (hy₁_ac.mono hsub).intervalIntegrable_deriv
        (hy₂_ac.mono hsub).intervalIntegrable_deriv,
        (hy₁_ac.mono hsub).integral_deriv_eq_sub, (hy₂_ac.mono hsub).integral_deriv_eq_sub, hinit]
      ring
    have hpt : ∀ᵐ s, s ∈ Ioc a t → ‖deriv y₁ s - deriv y₂ s‖ ≤ k s * |y₁ s - y₂ s| := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy₁_d,
        (ae_restrict_iff' measurableSet_Icc).mp hy₂_d] with s hs₁ hs₂ hst
      have hsb : s ∈ Icc a b := ⟨hst.1.le, hst.2.trans ht.2⟩
      rw [(hs₁ hsb).deriv, (hs₂ hsb).deriv, Real.norm_eq_abs]
      exact abs_duhemSlope_sub_le hL₁ hL₂ (hmem₁ s hsb) (hmem₂ s hsb)
    have hku_int : IntervalIntegrable (fun s ↦ k s * |y₁ s - y₂ s|) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_mul_continuousOn (hk_int.mono_set (Icc_subset_Icc_right ht.2))
          (hw_cont.mono (Icc_subset_Icc_right ht.2)))
    rw [hdiff_eq, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hku_int
  have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hw_cont hk_int
    (Eventually.of_forall fun _ ↦ by positivity) hgron
  intro t ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [zero_mul] using hle t ht))

/-- **Local-to-global uniqueness of Duhem solutions.**
If `f₁, f₂` are `C¹` on an open set `D ⊆ ℝ²`, `y₁` is a Duhem solution staying in `D` for all
`t ≥ 0`, and `y₂` is *any* Duhem solution with the same input `u ∈ AC([0, ∞))` and initial value
`y₀`, then `y₁` and `y₂` coincide on `[0, ∞)`. -/
theorem eqOn_Ici_of_isDuhemSolution {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u y₁ y₂ : ℝ → ℝ} {y₀ : ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hu : IsACOnNonneg u) (hy₁ : IsDuhemSolution f₁ f₂ u y₀ y₁)
    (hmem : ∀ t ≥ 0, (y₁ t, u t) ∈ D) (hy₂ : IsDuhemSolution f₁ f₂ u y₀ y₂) :
    EqOn y₁ y₂ (Set.Ici 0) := by
  intro T hT
  by_contra hne
  let A : Set ℝ := {t ∈ Icc 0 T | ∀ s ∈ Icc 0 t, y₁ s = y₂ s}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hT⟩, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1, hy₁.initial, hy₂.initial]⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup A
  have ht₀ : t₀ ∈ Icc 0 T := ⟨hA_ne.some_mem.1.1.trans (le_csSup hA_bdd hA_ne.some_mem),
    csSup_le hA_ne fun _ ht ↦ ht.1.2⟩
  have hlt : ∀ s ∈ Ico 0 t₀, y₁ s = y₂ s := fun s hs ↦
    let ⟨_, haA, hsa⟩ := exists_lt_of_lt_csSup hA_ne hs.2; haA.2 s ⟨hs.1, hsa.le⟩
  have ht₀_eq : y₁ t₀ = y₂ t₀ := by
    rcases ht₀.1.eq_or_lt with h0 | hpos
    · rw [← h0, hy₁.initial, hy₂.initial]
    · have hsub_c := (hy₁.isACOnNonneg.continuousOn.sub hy₂.isACOnNonneg.continuousOn) t₀ ht₀.1
      have hc : ContinuousWithinAt (fun s ↦ y₁ s - y₂ s) (Iio t₀) t₀ :=
        hsub_c.mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hpos, fun _ hx ↦ hx.1.le⟩)
      have hev : (fun s ↦ y₁ s - y₂ s) =ᶠ[𝓝[Iio t₀] t₀] 0 := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Ioi_mem_nhds hpos] with s hs_pos hs_lt
        exact sub_eq_zero.mpr (hlt s ⟨hs_pos.le, hs_lt⟩)
      exact sub_eq_zero.mp (tendsto_nhds_unique hc (tendsto_const_nhds.congr' hev.symm))
  have hle : ∀ s ∈ Icc 0 t₀, y₁ s = y₂ s := fun s hs ↦
    hs.2.eq_or_lt.elim (fun h ↦ h ▸ ht₀_eq) (fun h ↦ hlt s ⟨hs.1, h⟩)
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀.2 fun hEq ↦ hne (hle T ⟨hT, hEq.symm.le⟩)
  obtain ⟨K₁, U₁, hU₁, hL₁⟩ := (hf₁.contDiffAt (hD.mem_nhds (hmem t₀ ht₀.1))).exists_lipschitzOnWith
  obtain ⟨K₂, U₂, hU₂, hL₂⟩ := (hf₂.contDiffAt (hD.mem_nhds (hmem t₀ ht₀.1))).exists_lipschitzOnWith
  have hU : U₁ ∩ U₂ ∈ 𝓝 (y₁ t₀, u t₀) := inter_mem hU₁ hU₂
  have hc₁ := (hy₁.isACOnNonneg.continuousOn.prodMk hu.continuousOn) t₀ ht₀.1
  have hc₂ := (hy₂.isACOnNonneg.continuousOn.prodMk hu.continuousOn) t₀ ht₀.1
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (hc₁ hU) (hc₂ (by dsimp only; rwa [← ht₀_eq])))
  let δ : ℝ := min (ε / 2) (T - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (sub_pos.mpr ht₀_lt)
  have hsub_b : ∀ s ∈ Icc t₀ (t₀ + δ), s ∈ Metric.ball t₀ ε ∩ Ici 0 := fun s hs ↦
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_left (ε / 2) (T - t₀)], ht₀.1.trans hs.1⟩
  have heq_loc : EqOn y₁ y₂ (Icc t₀ (t₀ + δ)) :=
    eqOn_Icc_of_lipschitzOn ht₀.1 (by linarith) hu
      (hL₁.mono inter_subset_left) (hL₂.mono inter_subset_right)
      (hy₁.isACOnNonneg.absolutelyContinuousOnInterval ht₀.1 (by linarith [ht₀.1]))
      (hy₂.isACOnNonneg.absolutelyContinuousOnInterval ht₀.1 (by linarith [ht₀.1])) ht₀_eq
      (ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ht₀.1.trans hs.1) hy₁.ae_hasDerivAt)
      (ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ht₀.1.trans hs.1) hy₂.ae_hasDerivAt)
      (fun s hs ↦ (hε (hsub_b s hs)).1) (fun s hs ↦ (hε (hsub_b s hs)).2)
  have hmemA : t₀ + δ ∈ A :=
    ⟨⟨by linarith [ht₀.1], by linarith [min_le_right (ε / 2) (T - t₀)]⟩,
      fun s hs ↦ (le_total s t₀).elim (fun h ↦ hle s ⟨hs.1, h⟩) (fun h ↦ heq_loc ⟨h, hs.2⟩)⟩
  linarith [le_csSup hA_bdd hmemA]

/-- Well-posedness predicate on a domain `D ⊆ ℝ²`. -/
def HasDuhemOperatorOn (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D →
    ∃ y, IsDuhemSolution f₁ f₂ u y₀ y ∧ ∀ t ≥ 0, (y t, u t) ∈ D

theorem hasDuhemOperatorOn_def (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) :
    HasDuhemOperatorOn D f₁ f₂ = (∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D →
      ∃ y, IsDuhemSolution f₁ f₂ u y₀ y ∧ ∀ t ≥ 0, (y t, u t) ∈ D) := rfl

@[simp, grind =]
theorem hasDuhemOperatorOn_iff (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) :
    HasDuhemOperatorOn D f₁ f₂ ↔ ∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D →
      ∃ y, IsDuhemSolution f₁ f₂ u y₀ y ∧ ∀ t ≥ 0, (y t, u t) ∈ D := Iff.rfl

/-- Global well-posedness predicate for the Duhem operator on `ℝ²`. -/
def HasGlobalDuhemOperator (f₁ f₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ u, IsACOnNonneg u → ∀ y₀, ∃ y, IsDuhemSolution f₁ f₂ u y₀ y

theorem hasGlobalDuhemOperator_def (f₁ f₂ : ℝ × ℝ → ℝ) :
    HasGlobalDuhemOperator f₁ f₂ =
      (∀ u, IsACOnNonneg u → ∀ y₀, ∃ y, IsDuhemSolution f₁ f₂ u y₀ y) := rfl

@[simp, grind =]
theorem hasGlobalDuhemOperator_iff (f₁ f₂ : ℝ × ℝ → ℝ) :
    HasGlobalDuhemOperator f₁ f₂ ↔
      ∀ u, IsACOnNonneg u → ∀ y₀, ∃ y, IsDuhemSolution f₁ f₂ u y₀ y := Iff.rfl

/-- Domain well-posedness on `Set.univ` is equivalent to global well-posedness. -/
theorem hasDuhemOperatorOn_univ_iff (f₁ f₂ : ℝ × ℝ → ℝ) :
    HasDuhemOperatorOn Set.univ f₁ f₂ ↔ HasGlobalDuhemOperator f₁ f₂ := by
  simp [HasDuhemOperatorOn, HasGlobalDuhemOperator]

/-- The Duhem hysteresis operator `Φ(u, y₀)` selecting a solution of the Duhem differential
equation when one exists (and defaulting to the constant function `y₀` otherwise). -/
noncomputable def duhemOperator (f₁ f₂ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) : ℝ → ℝ :=
  @dite _ (∃ y, IsDuhemSolution f₁ f₂ u y₀ y) (Classical.propDecidable _)
    (fun h t ↦ @ite _ (t = 0) (Classical.propDecidable _) y₀ (Classical.choose h t))
    (fun _ _ ↦ y₀)

theorem duhemOperator_def (f₁ f₂ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) :
    duhemOperator f₁ f₂ u y₀ =
      @dite _ (∃ y, IsDuhemSolution f₁ f₂ u y₀ y) (Classical.propDecidable _)
        (fun h t ↦ @ite _ (t = 0) (Classical.propDecidable _) y₀ (Classical.choose h t))
        (fun _ _ ↦ y₀) := rfl

@[simp, grind =]
theorem duhemOperator_zero (f₁ f₂ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) :
    duhemOperator f₁ f₂ u y₀ 0 = y₀ := by rw [duhemOperator_def]; split_ifs <;> simp

private lemma isDuhemSolution_duhemOperator_of_exists {f₁ f₂ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {y₀ : ℝ}
    (hex : ∃ y, IsDuhemSolution f₁ f₂ u y₀ y) :
    IsDuhemSolution f₁ f₂ u y₀ (duhemOperator f₁ f₂ u y₀) := by
  have heq : duhemOperator f₁ f₂ u y₀ = Classical.choose hex := by
    rw [duhemOperator_def, dite_eq_left hex]
    funext t
    split_ifs with ht
    · rw [ht, (Classical.choose_spec hex).initial]
    · rfl
  exact heq ▸ Classical.choose_spec hex

/-- Under global well-posedness, `duhemOperator f₁ f₂ u y₀` solves the Duhem ODE. -/
theorem HasGlobalDuhemOperator.isDuhemSolution_duhemOperator {f₁ f₂ : ℝ × ℝ → ℝ}
    (h : HasGlobalDuhemOperator f₁ f₂) {u : ℝ → ℝ} (hu : IsACOnNonneg u) (y₀ : ℝ) :
    IsDuhemSolution f₁ f₂ u y₀ (duhemOperator f₁ f₂ u y₀) :=
  isDuhemSolution_duhemOperator_of_exists (h u hu y₀)

/-- Under domain well-posedness on `D`, `duhemOperator f₁ f₂ u y₀` solves the Duhem ODE whenever
`(y₀, u 0) ∈ D`. -/
theorem HasDuhemOperatorOn.isDuhemSolution_duhemOperator {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h : HasDuhemOperatorOn D f₁ f₂) {u : ℝ → ℝ} (hu : IsACOnNonneg u) {y₀ : ℝ}
    (h0 : (y₀, u 0) ∈ D) :
    IsDuhemSolution f₁ f₂ u y₀ (duhemOperator f₁ f₂ u y₀) :=
  let ⟨y, hy, _⟩ := h u hu y₀ h0; isDuhemSolution_duhemOperator_of_exists ⟨y, hy⟩

/-- When `f₁, f₂` are `C¹` on an open domain `D` supporting a Duhem operator, the canonical
trajectory `(duhemOperator f₁ f₂ u y₀ t, u t)` stays in `D` for all `t ≥ 0`. -/
theorem HasDuhemOperatorOn.duhemOperator_mem_of_isOpen {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h : HasDuhemOperatorOn D f₁ f₂) (hD : IsOpen D)
    (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) {y₀ : ℝ} (h0 : (y₀, u 0) ∈ D) :
    ∀ t ≥ 0, (duhemOperator f₁ f₂ u y₀ t, u t) ∈ D := by
  obtain ⟨y₁, hy₁, hmem₁⟩ := h u hu y₀ h0
  have heq := eqOn_Ici_of_isDuhemSolution hD hf₁ hf₂ hu hy₁ hmem₁
    (isDuhemSolution_duhemOperator_of_exists ⟨y₁, hy₁⟩)
  exact fun t ht ↦ heq ht ▸ hmem₁ t ht

/-- Any Duhem solution staying in an open `C¹` domain `D` agrees with `duhemOperator` on
`[0, ∞)`. -/
theorem eqOn_duhemOperator_of_isDuhemSolution {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u y : ℝ → ℝ} {y₀ : ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hu : IsACOnNonneg u) (hy : IsDuhemSolution f₁ f₂ u y₀ y)
    (hmem : ∀ t ≥ 0, (y t, u t) ∈ D) :
    EqOn y (duhemOperator f₁ f₂ u y₀) (Set.Ici 0) :=
  eqOn_Ici_of_isDuhemSolution hD hf₁ hf₂ hu hy hmem
    (isDuhemSolution_duhemOperator_of_exists ⟨y, hy⟩)

/-! #### Macki–Nistri–Zecca global well-posedness under one-sided Lipschitz conditions -/

private lemma clamp_oneSided_le {R x a Λ : ℝ} (hR : 0 < R) (hΛ : 0 ≤ Λ)
    (h : max (-R) (min R x) * a ≤ Λ * (max (-R) (min R x)) ^ 2) : x * a ≤ Λ * x ^ 2 := by
  set z : ℝ := max (-R) (min R x)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hz_neg : z < 0 := max_lt (neg_lt_zero.mpr hR) (min_lt_of_right_lt hx)
    have hxz : x ≤ z := le_max_of_le_right (min_eq_right (hx.le.trans hR.le)).ge
    have hmul := mul_le_mul_of_nonneg_left h (div_pos_of_neg_of_neg hx hz_neg).le
    rw [show x / z * (z * a) = x * a by field_simp [hz_neg.ne],
      show x / z * (Λ * z ^ 2) = Λ * (x * z) by field_simp [hz_neg.ne]] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (by nlinarith) hΛ)
  · simp
  · have hz_pos : 0 < z := lt_max_of_lt_right (lt_min hR hx)
    have hzx : z ≤ x := max_le (by linarith) (min_le_right R x)
    have hmul := mul_le_mul_of_nonneg_left h (div_pos hx hz_pos).le
    rw [show x / z * (z * a) = x * a by field_simp [hz_pos.ne'],
      show x / z * (Λ * z ^ 2) = Λ * (x * z) by field_simp [hz_pos.ne']] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (by nlinarith) hΛ)

private lemma clamped_duhemSlope_dissipative {f₁ f₂ : ℝ × ℝ → ℝ} {y₀ R Λ B ξ v σ : ℝ}
    (hR : 0 < R) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hf₁_bd : |f₁ (y₀, ξ)| ≤ B) (hf₂_bd : |f₂ (y₀, ξ)| ≤ B)
    (h₁ : ∀ σ₁, (σ₁ - y₀) * (f₁ (σ₁, ξ) - f₁ (y₀, ξ)) ≤ Λ * (σ₁ - y₀) ^ 2)
    (h₂ : ∀ σ₁, -(Λ * (σ₁ - y₀) ^ 2) ≤ (σ₁ - y₀) * (f₂ (σ₁, ξ) - f₂ (y₀, ξ))) :
    2 * (σ - y₀) * duhemSlope f₁ f₂ (max (y₀ - R) (min (y₀ + R) σ)) ξ v ≤
      ((2 * Λ + B) * |v|) * (σ - y₀) ^ 2 + B * |v| := by
  set c : ℝ := max (y₀ - R) (min (y₀ + R) σ)
  have hc_sub : c - y₀ = max (-R) (min R (σ - y₀)) := by
    simp only [c]
    rcases le_total (σ - y₀) R with h1 | h1 <;> rcases le_total (-R) (σ - y₀) with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right h1, max_eq_left h2, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_left h1, min_eq_left (by linarith : y₀ + R ≤ σ), max_eq_right (by linarith),
        max_eq_right (by linarith)]; ring
    · linarith
  have h1c : (σ - y₀) * (f₁ (c, ξ) - f₁ (y₀, ξ)) ≤ Λ * (σ - y₀) ^ 2 :=
    clamp_oneSided_le hR hΛ (by rw [← hc_sub]; exact h₁ c)
  have h2c : -(Λ * (σ - y₀) ^ 2) ≤ (σ - y₀) * (f₂ (c, ξ) - f₂ (y₀, ξ)) := by
    linarith [clamp_oneSided_le hR hΛ (a := -(f₂ (c, ξ) - f₂ (y₀, ξ)))
      (by rw [← hc_sub]; linarith [h₂ c])]
  have hbase : |duhemSlope f₁ f₂ y₀ ξ v| ≤ B * |v| := by
    calc |f₁ (y₀, ξ) * max 0 v + f₂ (y₀, ξ) * min 0 v|
        ≤ |f₁ (y₀, ξ)| * max 0 v + |f₂ (y₀, ξ)| * (-min 0 v) := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (le_max_left 0 v), abs_of_nonpos (min_le_left 0 v)]
      _ ≤ B * max 0 v + B * (-min 0 v) := by
          linarith [mul_le_mul_of_nonneg_right hf₁_bd (le_max_left 0 v),
            mul_le_mul_of_nonneg_right hf₂_bd (neg_nonneg.mpr (min_le_left 0 v))]
      _ = B * |v| := by rw [← max_zero_sub_min_zero v]; ring
  have ht1 : 2 * ((σ - y₀) * (f₁ (c, ξ) - f₁ (y₀, ξ))) * max 0 v ≤
      2 * Λ * (σ - y₀) ^ 2 * max 0 v := by
    linarith [mul_le_mul_of_nonneg_right h1c (le_max_left 0 v)]
  have ht2 : 2 * ((σ - y₀) * (f₂ (c, ξ) - f₂ (y₀, ξ))) * min 0 v ≤
      2 * Λ * (σ - y₀) ^ 2 * (-min 0 v) := by
    linarith [mul_le_mul_of_nonneg_right h2c (neg_nonneg.mpr (min_le_left 0 v))]
  have ht3 : 2 * (σ - y₀) * duhemSlope f₁ f₂ y₀ ξ v ≤ B * |v| * ((σ - y₀) ^ 2 + 1) := by
    have h_abs : 2 * (σ - y₀) * duhemSlope f₁ f₂ y₀ ξ v ≤
        2 * |σ - y₀| * |duhemSlope f₁ f₂ y₀ ξ v| := by
      calc _ ≤ |2 * (σ - y₀) * duhemSlope f₁ f₂ y₀ ξ v| := le_abs_self _
        _ = 2 * |σ - y₀| * |duhemSlope f₁ f₂ y₀ ξ v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have h_sq : 2 * |σ - y₀| ≤ (σ - y₀) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|σ - y₀| - 1), sq_abs (σ - y₀)]
    calc _ ≤ 2 * |σ - y₀| * (B * |v|) :=
          h_abs.trans (mul_le_mul_of_nonneg_left hbase (by positivity))
      _ ≤ ((σ - y₀) ^ 2 + 1) * (B * |v|) := mul_le_mul_of_nonneg_right h_sq (by positivity)
      _ = B * |v| * ((σ - y₀) ^ 2 + 1) := by ring
  have hsum : 2 * (σ - y₀) * duhemSlope f₁ f₂ c ξ v =
      2 * ((σ - y₀) * (f₁ (c, ξ) - f₁ (y₀, ξ))) * max 0 v +
      2 * ((σ - y₀) * (f₂ (c, ξ) - f₂ (y₀, ξ))) * min 0 v +
      2 * (σ - y₀) * duhemSlope f₁ f₂ y₀ ξ v := by simp only [duhemSlope]; ring
  have h12 : 2 * Λ * (σ - y₀) ^ 2 * max 0 v + 2 * Λ * (σ - y₀) ^ 2 * (-min 0 v) =
      2 * Λ * |v| * (σ - y₀) ^ 2 := by rw [← max_zero_sub_min_zero v]; ring
  rw [hsum]
  linarith

private lemma exists_ac_duhem_on_Icc {f₁ f₂ : ℝ × ℝ → ℝ} {l₁ l₂ : ℝ → ℝ} {u : ℝ → ℝ}
    {y₀ T : ℝ} (hT : 0 ≤ T) (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hl₁_cont : Continuous l₁) (hl₂_cont : Continuous l₂)
    (hl₁_nn : ∀ ξ, 0 ≤ l₁ ξ) (hl₂_nn : ∀ ξ, 0 ≤ l₂ ξ)
    (h₁ : ∀ σ₁ σ₂ ξ, (σ₁ - σ₂) * (f₁ (σ₁, ξ) - f₁ (σ₂, ξ)) ≤ l₁ ξ * (σ₁ - σ₂) ^ 2)
    (h₂ : ∀ σ₁ σ₂ ξ, -(l₂ ξ * (σ₁ - σ₂) ^ 2) ≤ (σ₁ - σ₂) * (f₂ (σ₁, ξ) - f₂ (σ₂, ξ)))
    (hu : IsACOnNonneg u) :
    ∃ y : ℝ → ℝ, y 0 = y₀ ∧ AbsolutelyContinuousOnInterval y 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt y (duhemSlope f₁ f₂ (y t) (u t) (deriv u t)) t := by
  have hu_c : ContinuousOn u (Icc 0 T) := hu.continuousOn.mono Icc_subset_Ici_self
  have hdu : IntegrableOn (deriv u) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hu.intervalIntegrable_deriv le_rfl hT)
  obtain ⟨U_bd, hU_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  obtain ⟨Λ₁, hΛ₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hl₁_cont.comp_continuousOn hu_c)
  obtain ⟨Λ₂, hΛ₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hl₂_cont.comp_continuousOn hu_c)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf₁.continuous.comp_continuousOn (continuousOn_const.prodMk hu_c))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf₂.continuous.comp_continuousOn (continuousOn_const.prodMk hu_c))
  let Λ : ℝ := max (max Λ₁ Λ₂) 0
  let B : ℝ := max (max B₁ B₂) 0
  have hΛ_nn : 0 ≤ Λ := le_max_right _ _
  have hB_nn : 0 ≤ B := le_max_right _ _
  let Iu : ℝ := ∫ s in (0 : ℝ)..T, |deriv u s|
  have hIu_nn : 0 ≤ Iu := intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  let C : ℝ := B * Iu
  let M : ℝ := C * Real.exp ((2 * Λ + B) * Iu) + 1
  have hM_pos : 0 < M := by positivity
  let R : ℝ := Real.sqrt M + 1
  have hR_pos : 0 < R := by positivity
  let cl : ℝ → ℝ := fun σ ↦ max (y₀ - R) (min (y₀ + R) σ)
  have hcl_lip : ∀ σ₁ σ₂, |cl σ₁ - cl σ₂| ≤ |σ₁ - σ₂| := fun σ₁ σ₂ ↦ by
    have h2 : LipschitzWith (max 0 (max 0 1)) cl :=
      (LipschitzWith.const (y₀ - R)).max ((LipschitzWith.const (y₀ + R)).min LipschitzWith.id)
    simpa only [Real.dist_eq, max_eq_right zero_le_one, NNReal.coe_one, one_mul] using
      h2.dist_le_mul σ₁ σ₂
  let Kbox : Set (ℝ × ℝ) := Icc (y₀ - R) (y₀ + R) ×ˢ Icc (-max U_bd 0) (max U_bd 0)
  obtain ⟨L₁, hL₁⟩ := hf₁.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨L₂, hL₂⟩ := hf₂.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  have hpair_mem : ∀ t ∈ Icc 0 T, ∀ σ, (cl σ, u t) ∈ Kbox := fun t ht σ ↦
    ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      abs_le.mp ((Real.norm_eq_abs _ ▸ hU_bd t ht).trans (le_max_left _ 0))⟩
  let F : ℝ → ℝ → ℝ := fun t σ ↦ duhemSlope f₁ f₂ (cl σ) (u t) (deriv u t)
  have hF_car : ODE.IsCaratheodoryLipschitzOn F 0 T (fun t ↦ (max L₁ L₂ : ℝ) * |deriv u t|) := by
    refine ⟨hT, hdu.norm.const_mul _, Eventually.of_forall fun _ ↦ by positivity, ?_, ?_, ?_⟩
    · intro σ
      have h1 : ContinuousOn (fun t ↦ f₁ (cl σ, u t)) (Icc 0 T) :=
        hf₁.continuous.comp_continuousOn (continuousOn_const.prodMk hu_c)
      have h2 : ContinuousOn (fun t ↦ f₂ (cl σ, u t)) (Icc 0 T) :=
        hf₂.continuous.comp_continuousOn (continuousOn_const.prodMk hu_c)
      exact ((h1.aestronglyMeasurable measurableSet_Icc).mul
          ((continuous_const.max continuous_id).comp_aestronglyMeasurable
            hdu.aestronglyMeasurable)).add
        ((h2.aestronglyMeasurable measurableSet_Icc).mul
          ((continuous_const.min continuous_id).comp_aestronglyMeasurable
            hdu.aestronglyMeasurable))
    · exact integrableOn_Icc_duhemSlope (D := Set.univ) hT hu hf₁.continuous.continuousOn
        hf₂.continuous.continuousOn continuousOn_const (fun _ _ ↦ trivial)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht σ₁ σ₂
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_duhemSlope_sub_le hL₁ hL₂ (hpair_mem t ht σ₁) (hpair_mem t ht σ₂)).trans
        (mul_le_mul_of_nonneg_left (hcl_lip σ₁ σ₂) (by positivity))
  let y : ℝ → ℝ := hF_car.forwardSol y₀
  have hy0 : y 0 = y₀ := hF_car.forwardSol_initial y₀
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
    hF_car.absolutelyContinuousOnInterval_forwardSol y₀
  have hy_d : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (F t (y t)) t :=
    hF_car.ae_hasDerivAt_forwardSol y₀
  let w : ℝ → ℝ := fun t ↦ (y t - y₀) ^ 2
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T := by
    have hs : AbsolutelyContinuousOnInterval (fun t ↦ y t - y₀) 0 T :=
      hy_ac.sub ((LipschitzWith.const y₀).lipschitzOnWith.absolutelyContinuousOnInterval)
    exact (hs.mul hs).congr fun t _ ↦ by simp [w, sq]
  have hw_c : ContinuousOn w (Icc 0 T) := uIcc_of_le hT ▸ hw_ac.continuousOn
  let q : ℝ → ℝ := fun s ↦ (2 * Λ + B) * |deriv u s|
  have hq_int : IntegrableOn q (Icc 0 T) := hdu.norm.const_mul _
  have hgron_w : ∀ t ∈ Icc 0 T, w t ≤ C + ∫ s in (0 : ℝ)..t, q s * w s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hwt : w t = ∫ s in (0 : ℝ)..t, deriv w s := by
      have h := (hw_ac.mono hsub).integral_deriv_eq_sub
      simp only [w, hy0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] at h
      exact h.symm
    have hqw_i : IntervalIntegrable (fun s ↦ q s * w s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_mul_continuousOn (hq_int.mono_set (Icc_subset_Icc_right ht.2))
          (hw_c.mono (Icc_subset_Icc_right ht.2)))
    have hB_int : IntegrableOn (fun s ↦ B * |deriv u s|) (Icc 0 T) := hdu.norm.const_mul B
    have hB_i : IntervalIntegrable (fun s ↦ B * |deriv u s|) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hB_int.mono_set (Icc_subset_Icc_right ht.2))
    have hd_le : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv w s ≤ q s * w s + B * |deriv u s| := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hy_d,
        ae_restrict_mem measurableSet_Icc] with s hs_d hs_m
      have hsb : s ∈ Icc 0 T := ⟨hs_m.1, hs_m.2.trans ht.2⟩
      have hdw : HasDerivAt w (2 * (y s - y₀) * F s (y s)) s := by
        have hsq : HasDerivAt (fun r ↦ (y r - y₀) * (y r - y₀))
            (F s (y s) * (y s - y₀) + (y s - y₀) * F s (y s)) s :=
          (hs_d.sub_const y₀).mul (hs_d.sub_const y₀)
        exact (hsq.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ sq _)).congr_deriv (by ring)
      rw [hdw.deriv]
      exact clamped_duhemSlope_dissipative hR_pos hΛ_nn hB_nn
        ((Real.norm_eq_abs _ ▸ hB₁ s hsb).trans ((le_max_left _ _).trans (le_max_left _ 0)))
        ((Real.norm_eq_abs _ ▸ hB₂ s hsb).trans ((le_max_right _ _).trans (le_max_left _ 0)))
        (fun σ₁ ↦ (h₁ σ₁ y₀ (u s)).trans (mul_le_mul_of_nonneg_right
          ((by simpa [Real.norm_eq_abs, abs_of_nonneg (hl₁_nn (u s))] using hΛ₁ s hsb :
            l₁ (u s) ≤ Λ₁).trans ((le_max_left _ _).trans (le_max_left _ 0))) (sq_nonneg _)))
        (fun σ₁ ↦ by
          have h2le : l₂ (u s) ≤ Λ :=
            (by simpa [Real.norm_eq_abs, abs_of_nonneg (hl₂_nn (u s))] using hΛ₂ s hsb :
              l₂ (u s) ≤ Λ₂).trans ((le_max_right _ _).trans (le_max_left _ 0))
          linarith [h₂ σ₁ y₀ (u s), mul_le_mul_of_nonneg_right h2le (sq_nonneg (σ₁ - y₀))])
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1
      (hw_ac.mono hsub).intervalIntegrable_deriv (hqw_i.add hB_i) hd_le
    rw [intervalIntegral.integral_add hqw_i hB_i, ← hwt] at hint_le
    have hB_le : (∫ s in (0 : ℝ)..t, B * |deriv u s|) ≤ C :=
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ by positivity)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hB_int)).trans_eq
        (intervalIntegral.integral_const_mul B _)
    linarith
  have hw_le := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hw_c hq_int
    (Eventually.of_forall fun _ ↦ by positivity) hgron_w
  have hcl_eq : ∀ t ∈ Icc 0 T, cl (y t) = y t := by
    intro t ht
    have hq_le : (∫ s in (0 : ℝ)..t, q s) ≤ (2 * Λ + B) * Iu :=
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ by positivity)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hq_int)).trans_eq
        (intervalIntegral.integral_const_mul (2 * Λ + B) _)
    have hw_lt : (y t - y₀) ^ 2 < R ^ 2 := by
      have hM_lt : M < R ^ 2 := by nlinarith [Real.sq_sqrt hM_pos.le, Real.sqrt_nonneg M]
      calc (y t - y₀) ^ 2 ≤ C * Real.exp (∫ s in (0 : ℝ)..t, q s) := hw_le t ht
        _ ≤ C * Real.exp ((2 * Λ + B) * Iu) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq_le) (mul_nonneg hB_nn hIu_nn)
        _ < M := by simp only [M]; linarith
        _ < R ^ 2 := hM_lt
    have habs : |y t - y₀| < R := by nlinarith [sq_abs (y t - y₀), abs_nonneg (y t - y₀)]
    simp only [cl, min_eq_right (by linarith [(abs_lt.mp habs).2] : y t ≤ y₀ + R),
      max_eq_right (by linarith [(abs_lt.mp habs).1] : y₀ - R ≤ y t)]
  refine ⟨y, hy0, hy_ac, ?_⟩
  filter_upwards [hy_d, ae_restrict_mem measurableSet_Icc] with t ht_d ht_m
  have ht_d' : HasDerivAt y (duhemSlope f₁ f₂ (cl (y t)) (u t) (deriv u t)) t := ht_d
  rwa [hcl_eq t ht_m] at ht_d'

/-- **Macki–Nistri–Zecca global well-posedness of the Duhem operator.**
If `f₁, f₂ : ℝ² → ℝ` are `C¹` and satisfy the one-sided Lipschitz conditions
`(σ₁ - σ₂) (f₁(σ₁, ξ) - f₁(σ₂, ξ)) ≤ l₁(ξ) (σ₁ - σ₂)²` and
`-(l₂(ξ) (σ₁ - σ₂)²) ≤ (σ₁ - σ₂) (f₂(σ₁, ξ) - f₂(σ₂, ξ))` for continuous nonnegative
`l₁, l₂ : ℝ → ℝ`, then a global Duhem solution exists for every `u ∈ AC([0, ∞))` and `y₀ ∈ ℝ`. -/
theorem hasGlobalDuhemOperator_of_oneSidedLipschitz {f₁ f₂ : ℝ × ℝ → ℝ} {l₁ l₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hl₁_cont : Continuous l₁) (hl₂_cont : Continuous l₂)
    (hl₁_nn : ∀ ξ, 0 ≤ l₁ ξ) (hl₂_nn : ∀ ξ, 0 ≤ l₂ ξ)
    (h₁ : ∀ σ₁ σ₂ ξ, (σ₁ - σ₂) * (f₁ (σ₁, ξ) - f₁ (σ₂, ξ)) ≤ l₁ ξ * (σ₁ - σ₂) ^ 2)
    (h₂ : ∀ σ₁ σ₂ ξ, -(l₂ ξ * (σ₁ - σ₂) ^ 2) ≤ (σ₁ - σ₂) * (f₂ (σ₁, ξ) - f₂ (σ₂, ξ))) :
    HasGlobalDuhemOperator f₁ f₂ := by
  intro u hu y₀
  choose yseq hy0 hy_ac hy_d using fun n : ℕ ↦
    exists_ac_duhem_on_Icc (y₀ := y₀) (T := (n : ℝ) + 1) (by positivity) hf₁ hf₂ hl₁_cont
      hl₂_cont hl₁_nn hl₂_nn h₁ h₂ hu
  have hcompat : ∀ {m n : ℕ}, m ≤ n → EqOn (yseq m) (yseq n) (Icc 0 ((m : ℝ) + 1)) := by
    intro m n hmn
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hsub : Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (uIcc_of_le hm_nn ▸ (hy_ac m).continuousOn)
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((uIcc_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) ▸ (hy_ac n).continuousOn).mono hsub)
    obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hu.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨L₁, hL₁⟩ := hf₁.contDiffOn.exists_lipschitzOnWith one_ne_zero
      ((convex_Icc (-max (max B₁ B₂) 0) (max (max B₁ B₂) 0)).prod
        (convex_Icc (-max Bu 0) (max Bu 0))) (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨L₂, hL₂⟩ := hf₂.contDiffOn.exists_lipschitzOnWith one_ne_zero
      ((convex_Icc (-max (max B₁ B₂) 0) (max (max B₁ B₂) 0)).prod
        (convex_Icc (-max Bu 0) (max Bu 0))) (isCompact_Icc.prod isCompact_Icc)
    exact eqOn_Icc_of_lipschitzOn le_rfl hm_nn hu hL₁ hL₂ (hy_ac m)
      ((hy_ac n).mono (by rw [uIcc_of_le hm_nn, uIcc_of_le (by positivity)]; exact hsub))
      (by rw [hy0 m, hy0 n]) (hy_d m) (ae_restrict_of_ae_restrict_of_subset hsub (hy_d n))
      (fun t ht ↦ ⟨abs_le.mp ((Real.norm_eq_abs _ ▸ hB₁ t ht).trans
        ((le_max_left _ _).trans (le_max_left _ 0))),
        abs_le.mp ((Real.norm_eq_abs _ ▸ hBu t ht).trans (le_max_left _ 0))⟩)
      (fun t ht ↦ ⟨abs_le.mp ((Real.norm_eq_abs _ ▸ hB₂ t ht).trans
        ((le_max_right _ _).trans (le_max_left _ 0))),
        abs_le.mp ((Real.norm_eq_abs _ ▸ hBu t ht).trans (le_max_left _ 0))⟩)
  let y : ℝ → ℝ := fun t ↦ yseq ⌊max 0 t⌋₊ t
  have hy_eq : ∀ n : ℕ, EqOn y (yseq n) (Icc 0 ((n : ℝ) + 1)) := by
    intro n t ht
    set k : ℕ := ⌊max 0 t⌋₊
    rcases le_total k n with hkn | hnk
    · exact hcompat hkn ⟨ht.1, ((le_max_right 0 t).trans_lt (Nat.lt_floor_add_one (max 0 t))).le⟩
    · exact (hcompat hnk ht).symm
  refine ⟨y, fun T hT ↦ ?_, by simp [y, hy0 0], ?_⟩
  · refine ((hy_ac ⌊T⌋₊).mono (by
      rw [uIcc_of_le hT, uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_right (Nat.lt_floor_add_one T).le)).congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    exact (hy_eq ⌊T⌋₊ ⟨ht.1, ht.2.trans (Nat.lt_floor_add_one T).le⟩).symm
  · rw [ae_restrict_iff' measurableSet_Ici]
    have hall : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Icc (0 : ℝ) ((n : ℝ) + 1) →
        HasDerivAt (yseq n) (duhemSlope f₁ f₂ (yseq n t) (u t) (deriv u t)) t :=
      ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp (hy_d n)
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hall, hne0] with t ht ht0 h0
    have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hmem : t ∈ Icc (0 : ℝ) ((⌊t⌋₊ : ℝ) + 1) := ⟨h0, ht_lt.le⟩
    have hd := ht ⌊t⌋₊ hmem
    rw [← hy_eq ⌊t⌋₊ hmem] at hd
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds (lt_of_le_of_ne h0 (Ne.symm ht0)) ht_lt)
      fun s hs ↦ hy_eq ⌊t⌋₊ (Ioo_subset_Icc_self hs))

end DuhemOperator

/-! ### Section 3: Clockwise and counterclockwise input-output dynamics -/

section ClockwiseDynamics

/-- Clockwise (CW) input-output dynamics of `Q` on `U`:
`liminf_{T → ∞} ∫_0^T (Q u)(t) u'(t) dt > -∞` (in `EReal`). -/
def IsClockwiseOn (U : Set (ℝ → ℝ)) (Q : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ u ∈ U, (⊥ : EReal) <
    liminf (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..T, Q u t * deriv u t : ℝ) : EReal)) atTop
theorem isClockwiseOn_def (U : Set (ℝ → ℝ)) (Q : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsClockwiseOn U Q = (∀ u ∈ U, (⊥ : EReal) <
      liminf (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..T, Q u t * deriv u t : ℝ) : EReal)) atTop) := rfl
@[simp, grind =]
theorem isClockwiseOn_iff (U : Set (ℝ → ℝ)) (Q : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsClockwiseOn U Q ↔ ∀ u ∈ U, (⊥ : EReal) <
      liminf (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..T, Q u t * deriv u t : ℝ) : EReal)) atTop := Iff.rfl

/-- Counterclockwise (CCW) input-output dynamics of `Q` on `U`:
`liminf_{T → ∞} ∫_0^T (Q u)'(t) u(t) dt > -∞` (in `EReal`). -/
def IsCounterclockwiseOn (U : Set (ℝ → ℝ)) (Q : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ u ∈ U, (⊥ : EReal) <
    liminf (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..T, deriv (Q u) t * u t : ℝ) : EReal)) atTop
theorem isCounterclockwiseOn_def (U : Set (ℝ → ℝ)) (Q : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsCounterclockwiseOn U Q = (∀ u ∈ U, (⊥ : EReal) <
      liminf (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..T, deriv (Q u) t * u t : ℝ) : EReal)) atTop) := rfl
@[simp, grind =]
theorem isCounterclockwiseOn_iff (U : Set (ℝ → ℝ)) (Q : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsCounterclockwiseOn U Q ↔ ∀ u ∈ U, (⊥ : EReal) <
      liminf (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..T, deriv (Q u) t * u t : ℝ) : EReal)) atTop := Iff.rfl

/-- Clockwise (CW) input-output dynamics for a Duhem operator on `D ⊆ ℝ²`. -/
def IsDuhemClockwiseOn (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D → (⊥ : EReal) <
    liminf (fun T : ℝ ↦
      ((∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t : ℝ) : EReal)) atTop
theorem isDuhemClockwiseOn_def (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsDuhemClockwiseOn D f₁ f₂ = (∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D → (⊥ : EReal) <
      liminf (fun T : ℝ ↦
        ((∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t : ℝ) : EReal)) atTop) := rfl
@[simp, grind =]
theorem isDuhemClockwiseOn_iff (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsDuhemClockwiseOn D f₁ f₂ ↔ ∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D → (⊥ : EReal) <
      liminf (fun T : ℝ ↦
        ((∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t : ℝ) : EReal)) atTop := Iff.rfl

/-- Global clockwise (CW) input-output dynamics for a Duhem operator. -/
def IsDuhemClockwise (f₁ f₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ y₀ : ℝ, IsClockwiseOn {u | IsACOnNonneg u} (fun u ↦ duhemOperator f₁ f₂ u y₀)
theorem isDuhemClockwise_def (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsDuhemClockwise f₁ f₂ =
      (∀ y₀ : ℝ, IsClockwiseOn {u | IsACOnNonneg u} (fun u ↦ duhemOperator f₁ f₂ u y₀)) := rfl
@[simp, grind =]
theorem isDuhemClockwise_iff (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsDuhemClockwise f₁ f₂ ↔
      ∀ y₀ : ℝ, IsClockwiseOn {u | IsACOnNonneg u} (fun u ↦ duhemOperator f₁ f₂ u y₀) := Iff.rfl
/-- Clockwise dynamics on `Set.univ` is equivalent to global clockwise dynamics. -/
theorem isDuhemClockwiseOn_univ_iff (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsDuhemClockwiseOn Set.univ f₁ f₂ ↔ IsDuhemClockwise f₁ f₂ := by
  simp only [isDuhemClockwiseOn_iff, isDuhemClockwise_iff, isClockwiseOn_iff, mem_univ,
    mem_ofPred_eq, forall_true_left]
  exact ⟨fun h y₀ u hu ↦ h u hu y₀, fun h u hu y₀ ↦ h y₀ u hu⟩

/-- In `EReal`, `⊥ < liminf (fun x ↦ (g x : EReal)) l` iff `g` is eventually bounded below by some
real constant along `l`. -/
theorem bot_lt_liminf_ereal_iff_exists_eventually_le {α : Type*} {l : Filter α} {g : α → ℝ} :
    (⊥ : EReal) < liminf (fun x ↦ (g x : EReal)) l ↔ ∃ C : ℝ, ∀ᶠ x in l, C ≤ g x := by
  constructor
  · intro h
    obtain ⟨C, _, hC⟩ := EReal.exists_between_coe_real h
    exact ⟨C, (Filter.eventually_lt_of_lt_liminf hC).mono fun _ hx ↦
      (EReal.coe_lt_coe_iff.mp hx).le⟩
  · rintro ⟨C, hC⟩
    exact (EReal.bot_lt_coe C).trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
      (hC.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx))

/-- Integrating an almost-everywhere differential dissipation inequality for an `AC([0, ∞))`
function yields the corresponding integral dissipation inequality. -/
theorem sub_le_integral_of_isACOnNonneg_ae_deriv_le {g s : ℝ → ℝ}
    (hg : IsACOnNonneg g) (hs : ∀ T ≥ 0, IntervalIntegrable s volume 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Set.Ici 0), deriv g t ≤ s t) :
    ∀ T ≥ 0, g T - g 0 ≤ ∫ t in (0 : ℝ)..T, s t := fun T hT ↦ by
  rw [← hg.integral_deriv_eq_sub le_rfl hT]
  exact intervalIntegral.integral_mono_ae_restrict hT (hg.intervalIntegrable_deriv le_rfl hT)
    (hs T hT) (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hd)

/-- Integrating a pointwise right-derivative dissipation inequality for a continuous function with
continuous supply rate yields the corresponding integral dissipation inequality. -/
theorem sub_le_integral_of_continuousOn_hasDerivWithinAt_Ici_le {g s : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hs : ContinuousOn s (Set.Ici 0))
    (hd : ∀ t ≥ 0, ∃ d, HasDerivWithinAt g d (Set.Ici t) t ∧ d ≤ s t) :
    ∀ T ≥ 0, g T - g 0 ≤ ∫ t in (0 : ℝ)..T, s t := by
  intro T hT
  choose d hd_deriv hd_le using hd
  let B : ℝ → ℝ := fun t ↦ g 0 + ∫ r in (0 : ℝ)..t, s r
  have hB_cont : ContinuousOn B (Icc 0 T) := by
    have hI : IntegrableOn s (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact (hs.mono Icc_subset_Ici_self).integrableOn_Icc
    exact continuousOn_const.add
      (uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval hI)
  have hB_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt B (s t) (Ici t) t := by
    intro t ht
    have hsub : Ioi t ⊆ Ici 0 := Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht.1)
    have hmeas : StronglyMeasurableAtFilter s (𝓝[Ioi t] t) volume :=
      (hs.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t
    have hii : IntervalIntegrable s volume 0 t :=
      (hs.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self)).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivWithinAt_right hii hmeas
      ((hs t ht.1).mono hsub)).const_add (g 0)
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f' := fun t ↦ if ht : 0 ≤ t then d t ht else 0) (hg.mono Icc_subset_Ici_self)
    (fun t ht ↦ by simp only [dite_eq_left ht.1]; exact hd_deriv t ht.1)
    (by simp [B]) hB_cont hB_deriv
    (fun t ht ↦ by simp only [dite_eq_left ht.1]; exact hd_le t ht.1) ⟨hT, le_rfl⟩
  linarith

/-- Storage-function sufficiency for clockwise input-output dynamics. -/
theorem isClockwiseOn_of_storage {U : Set (ℝ → ℝ)} {Q : (ℝ → ℝ) → (ℝ → ℝ)} {H : ℝ × ℝ → ℝ}
    (hH_nonneg : ∀ p, 0 ≤ H p)
    (hdiss : ∀ u ∈ U, ∀ T ≥ 0,
      H (Q u T, u T) - H (Q u 0, u 0) ≤ ∫ t in (0 : ℝ)..T, Q u t * deriv u t) :
    IsClockwiseOn U Q := fun u hu ↦
  bot_lt_liminf_ereal_iff_exists_eventually_le.mpr
    ⟨-H (Q u 0, u 0), eventually_atTop.mpr ⟨0, fun T hT ↦
      by linarith [hH_nonneg (Q u T, u T), hdiss u hu T hT]⟩⟩

/-- Storage-function sufficiency for counterclockwise input-output dynamics. -/
theorem isCounterclockwiseOn_of_storage {U : Set (ℝ → ℝ)} {Q : (ℝ → ℝ) → (ℝ → ℝ)} {H : ℝ × ℝ → ℝ}
    (hH_nonneg : ∀ p, 0 ≤ H p)
    (hdiss : ∀ u ∈ U, ∀ T ≥ 0,
      H (Q u T, u T) - H (Q u 0, u 0) ≤ ∫ t in (0 : ℝ)..T, deriv (Q u) t * u t) :
    IsCounterclockwiseOn U Q := fun u hu ↦
  bot_lt_liminf_ereal_iff_exists_eventually_le.mpr
    ⟨-H (Q u 0, u 0), eventually_atTop.mpr ⟨0, fun T hT ↦
      by linarith [hH_nonneg (Q u T, u T), hdiss u hu T hT]⟩⟩

/-- Storage-function sufficiency for global clockwise dynamics of a Duhem operator. -/
theorem isDuhemClockwise_of_storage {f₁ f₂ : ℝ × ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    (hH_nonneg : ∀ p, 0 ≤ H p)
    (hdiss : ∀ u, IsACOnNonneg u → ∀ y₀, ∀ T ≥ 0,
      H (duhemOperator f₁ f₂ u y₀ T, u T) - H (y₀, u 0) ≤
        ∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t) :
    IsDuhemClockwise f₁ f₂ := fun y₀ ↦
  isClockwiseOn_of_storage hH_nonneg fun u hu T hT ↦ by
    simpa only [duhemOperator_zero] using hdiss u hu y₀ T hT

/-- Storage-function sufficiency for clockwise dynamics of a Duhem operator on `D ⊆ ℝ²`. -/
theorem isDuhemClockwiseOn_of_storage {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    (hH_nonneg : ∀ p ∈ D, 0 ≤ H p)
    (hmem : ∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D →
      ∀ t ≥ 0, (duhemOperator f₁ f₂ u y₀ t, u t) ∈ D)
    (hdiss : ∀ u, IsACOnNonneg u → ∀ y₀, (y₀, u 0) ∈ D → ∀ T ≥ 0,
      H (duhemOperator f₁ f₂ u y₀ T, u T) - H (y₀, u 0) ≤
        ∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t) :
    IsDuhemClockwiseOn D f₁ f₂ := fun u hu y₀ h0 ↦
  bot_lt_liminf_ereal_iff_exists_eventually_le.mpr
    ⟨-H (y₀, u 0), eventually_atTop.mpr ⟨0, fun T hT ↦
      by linarith [hH_nonneg _ (hmem u hu y₀ h0 T hT), hdiss u hu y₀ h0 T hT]⟩⟩

end ClockwiseDynamics

/-! ### Section 4: General Dahl and Bouc–Wen hysteresis models -/

section Models

private lemma abs_rpow_one_mul_sign (x : ℝ) : |x| ^ (1 : ℝ) * Real.sign x = x := by
  rw [Real.rpow_one]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx]; ring
  · simp
  · rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]

private lemma abs_rpow_mul_sign_continuous {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : ℝ ↦ |x| ^ p * Real.sign x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ p * Real.sign t) =ᶠ[𝓝 x] fun t ↦ -((-t) ^ p) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
    exact (((Real.continuous_rpow_const hp.le).comp continuous_neg).neg.continuousAt).congr hev.symm
  · rw [ContinuousAt, abs_zero, Real.sign_zero, mul_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ p) (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
      have hsg : |Real.sign t| ≤ 1 := by rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsg (Real.rpow_nonneg (abs_nonneg t) p)
    · have hc : Tendsto (fun t : ℝ ↦ |t| ^ p) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ p)) :=
        ((Real.continuous_rpow_const hp.le).comp continuous_abs).tendsto 0
      simpa only [abs_zero, Real.zero_rpow hp.ne'] using hc
  · have hev : (fun t : ℝ ↦ |t| ^ p * Real.sign t) =ᶠ[𝓝 x] fun t ↦ t ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]
    exact (Real.continuous_rpow_const hp.le).continuousAt.congr hev.symm

private lemma hasDerivAt_abs_rpow_mul_sign {r : ℝ} (hr : 1 < r) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ r * Real.sign t) (r * |x| ^ (r - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ r * Real.sign t) =ᶠ[𝓝 x] fun t ↦ -((-t) ^ r) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ -((-t) ^ r)) (r * (-x) ^ (r - 1)) x :=
      (((Real.hasDerivAt_rpow_const (x := -x) (p := r)
        (Or.inl (neg_pos.mpr hx).ne')).comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
    rw [abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hr).ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| ^ r * Real.sign (0 + t) -
        |(0 : ℝ)| ^ r * Real.sign 0)) =ᶠ[𝓝[≠] 0] fun t ↦ |t| ^ (r - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, Real.sign_zero, mul_zero, sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne ht with htn | htp
      · rw [Real.sign_of_neg htn, abs_of_neg htn, Real.rpow_sub (neg_pos.mpr htn), Real.rpow_one]
        field_simp [htn.ne]
      · rw [Real.sign_of_pos htp, abs_of_pos htp, Real.rpow_sub htp, Real.rpow_one]
        field_simp [htp.ne']
    have hc : Tendsto (fun t : ℝ ↦ |t| ^ (r - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (r - 1))) :=
      ((Real.continuous_rpow_const (sub_nonneg.mpr hr.le)).comp continuous_abs).tendsto 0
    rw [abs_zero, Real.zero_rpow (sub_pos.mpr hr).ne'] at hc
    exact (hc.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hev : (fun t : ℝ ↦ |t| ^ r * Real.sign t) =ᶠ[𝓝 x] fun t ↦ t ^ r :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]
    rw [abs_of_pos hx]
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hev

private lemma contDiff_abs_rpow_mul_sign {r : ℝ} (hr : 1 ≤ r) :
    ContDiff ℝ 1 (fun x : ℝ ↦ |x| ^ r * Real.sign x) := by
  rcases hr.eq_or_lt with rfl | hr_gt
  · exact (funext abs_rpow_one_mul_sign : (fun x : ℝ ↦ |x| ^ (1 : ℝ) * Real.sign x) = id) ▸
      contDiff_id
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_abs_rpow_mul_sign hr_gt x).differentiableAt, ?_⟩
    rw [show deriv (fun t : ℝ ↦ |t| ^ r * Real.sign t) = fun x ↦ r * |x| ^ (r - 1) from
      funext fun x ↦ (hasDerivAt_abs_rpow_mul_sign hr_gt x).deriv]
    exact continuous_const.mul ((Real.continuous_rpow_const (sub_nonneg.mpr hr_gt.le)).comp
      continuous_abs)

private lemma monotone_abs_rpow_mul_sign {r : ℝ} (hr : 1 ≤ r) :
    Monotone (fun x : ℝ ↦ |x| ^ r * Real.sign x) := by
  rcases hr.eq_or_lt with rfl | hr_gt
  · intro x y hxy; simpa only [abs_rpow_one_mul_sign] using hxy
  · exact monotone_of_hasDerivAt_nonneg (hasDerivAt_abs_rpow_mul_sign hr_gt)
      fun x ↦ mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg x) _)

private lemma hasDerivAt_abs_rpow {n : ℝ} (hn : 1 < n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ n) (n * |x| ^ (n - 1) * Real.sign x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ n) =ᶠ[𝓝 x] fun t ↦ (-t) ^ n :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ n) (n * (-x) ^ (n - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (x := -x) (p := n)
        (Or.inl (neg_pos.mpr hx).ne')).comp x (hasDerivAt_neg x)
    rw [abs_of_neg hx, Real.sign_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.sign_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : |(0 : ℝ)| ^ n = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
    have hev : (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| ^ n - |(0 : ℝ)| ^ n)) =ᶠ[𝓝[≠] 0]
        fun t ↦ |t| ^ (n - 1) * Real.sign t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, h0, sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne ht with htn | htp
      · rw [abs_of_neg htn, Real.sign_of_neg htn, Real.rpow_sub (neg_pos.mpr htn), Real.rpow_one]
        field_simp [htn.ne]
      · rw [abs_of_pos htp, Real.sign_of_pos htp, Real.rpow_sub htp, Real.rpow_one]
        field_simp [htp.ne']
    have hc := (abs_rpow_mul_sign_continuous (sub_pos.mpr hn)).tendsto 0
    rw [abs_zero, Real.sign_zero, mul_zero] at hc
    exact (hc.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hev : (fun t : ℝ ↦ |t| ^ n) =ᶠ[𝓝 x] fun t ↦ t ^ n :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hev

private lemma contDiff_abs_rpow {n : ℝ} (hn : 1 < n) : ContDiff ℝ 1 (fun x : ℝ ↦ |x| ^ n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_abs_rpow hn x).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ ↦ |t| ^ n) = fun x ↦ n * (|x| ^ (n - 1) * Real.sign x) from
    funext fun x ↦ by rw [(hasDerivAt_abs_rpow hn x).deriv]; ring]
  exact continuous_const.mul (abs_rpow_mul_sign_continuous (sub_pos.mpr hn))

/-- First Duhem coefficient `f₁` of the general Dahl friction model (`r ≥ 1`). -/
noncomputable def dahlF1 (ρ Fc r : ℝ) (p : ℝ × ℝ) : ℝ :=
  ρ * |1 - p.1 / Fc| ^ r * Real.sign (1 - p.1 / Fc)
/-- Second Duhem coefficient `f₂` of the general Dahl friction model (`r ≥ 1`). -/
noncomputable def dahlF2 (ρ Fc r : ℝ) (p : ℝ × ℝ) : ℝ :=
  ρ * |1 + p.1 / Fc| ^ r * Real.sign (1 + p.1 / Fc)
theorem dahlF1_def (ρ Fc r : ℝ) (p : ℝ × ℝ) :
    dahlF1 ρ Fc r p = ρ * |1 - p.1 / Fc| ^ r * Real.sign (1 - p.1 / Fc) := rfl
theorem dahlF2_def (ρ Fc r : ℝ) (p : ℝ × ℝ) :
    dahlF2 ρ Fc r p = ρ * |1 + p.1 / Fc| ^ r * Real.sign (1 + p.1 / Fc) := rfl
/-- Simplification of `dahlF1` when `r = 1`: `f₁(σ, ξ) = ρ (1 - σ / F_c)`. -/
theorem dahlF1_one (ρ Fc : ℝ) (p : ℝ × ℝ) : dahlF1 ρ Fc 1 p = ρ * (1 - p.1 / Fc) := by
  rw [dahlF1_def, mul_assoc, abs_rpow_one_mul_sign]
/-- Simplification of `dahlF2` when `r = 1`: `f₂(σ, ξ) = ρ (1 + σ / F_c)`. -/
theorem dahlF2_one (ρ Fc : ℝ) (p : ℝ × ℝ) : dahlF2 ρ Fc 1 p = ρ * (1 + p.1 / Fc) := by
  rw [dahlF2_def, mul_assoc, abs_rpow_one_mul_sign]

/-- Equivalence between the Duhem form and the signum form of the general Dahl model. -/
theorem duhemSlope_dahl_eq (ρ Fc r y u v : ℝ) :
    duhemSlope (dahlF1 ρ Fc r) (dahlF2 ρ Fc r) y u v =
      ρ * |1 - y / Fc * Real.sign v| ^ r * Real.sign (1 - y / Fc * Real.sign v) * v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [duhemSlope_of_nonpos _ _ _ _ hv.le, dahlF2_def, Real.sign_of_neg hv]; simp [sub_eq_add_neg]
  · simp [duhemSlope_zero]
  · rw [duhemSlope_of_nonneg _ _ _ _ hv.le, dahlF1_def, Real.sign_of_pos hv, mul_one]

/-- `C¹` regularity of `dahlF1` for `1 ≤ r`. -/
theorem contDiff_dahlF1 {ρ Fc r : ℝ} (hr : 1 ≤ r) : ContDiff ℝ 1 (dahlF1 ρ Fc r) := by
  rw [show dahlF1 ρ Fc r = fun p : ℝ × ℝ ↦
      ρ * (|1 - p.1 / Fc| ^ r * Real.sign (1 - p.1 / Fc)) from funext fun _ ↦ mul_assoc _ _ _]
  exact contDiff_const.mul ((contDiff_abs_rpow_mul_sign hr).comp
    (contDiff_const.sub (contDiff_fst.div_const Fc)))

/-- `C¹` regularity of `dahlF2` for `1 ≤ r`. -/
theorem contDiff_dahlF2 {ρ Fc r : ℝ} (hr : 1 ≤ r) : ContDiff ℝ 1 (dahlF2 ρ Fc r) := by
  rw [show dahlF2 ρ Fc r = fun p : ℝ × ℝ ↦
      ρ * (|1 + p.1 / Fc| ^ r * Real.sign (1 + p.1 / Fc)) from funext fun _ ↦ mul_assoc _ _ _]
  exact contDiff_const.mul ((contDiff_abs_rpow_mul_sign hr).comp
    (contDiff_const.add (contDiff_fst.div_const Fc)))

/-- Global well-posedness of the general Dahl model (`ρ > 0`, `F_c > 0`, `r ≥ 1`). -/
theorem hasGlobalDuhemOperator_dahl {ρ Fc r : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) (hr : 1 ≤ r) :
    HasGlobalDuhemOperator (dahlF1 ρ Fc r) (dahlF2 ρ Fc r) := by
  refine hasGlobalDuhemOperator_of_oneSidedLipschitz (l₁ := fun _ ↦ 0) (l₂ := fun _ ↦ 0)
    (contDiff_dahlF1 hr) (contDiff_dahlF2 hr) continuous_const continuous_const
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ?_ ?_
  · intro σ₁ σ₂ ξ
    simp only [zero_mul]
    have hanti : Antitone (fun σ : ℝ ↦ dahlF1 ρ Fc r (σ, ξ)) := fun a b hab ↦ by
      have hm := monotone_abs_rpow_mul_sign hr
        (by linarith [div_le_div_of_nonneg_right hab hFc.le] : 1 - b / Fc ≤ 1 - a / Fc)
      simpa only [dahlF1_def, mul_assoc] using mul_le_mul_of_nonneg_left hm hρ.le
    rcases le_total σ₁ σ₂ with hle | hle
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr (hanti hle))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr (hanti hle))
  · intro σ₁ σ₂ ξ
    simp only [zero_mul, neg_zero]
    have hmono : Monotone (fun σ : ℝ ↦ dahlF2 ρ Fc r (σ, ξ)) := fun a b hab ↦ by
      have hm := monotone_abs_rpow_mul_sign hr
        (by linarith [div_le_div_of_nonneg_right hab hFc.le] : 1 + a / Fc ≤ 1 + b / Fc)
      simpa only [dahlF2_def, mul_assoc] using mul_le_mul_of_nonneg_left hm hρ.le
    rcases le_total σ₁ σ₂ with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono hle))

/-- First Duhem coefficient `f₁` of the Bouc–Wen model. -/
noncomputable def boucWenF1 (α β ζ n : ℝ) (p : ℝ × ℝ) : ℝ :=
  α - β * |p.1| ^ n - ζ * p.1 * |p.1| ^ (n - 1)
/-- Second Duhem coefficient `f₂` of the Bouc–Wen model. -/
noncomputable def boucWenF2 (α β ζ n : ℝ) (p : ℝ × ℝ) : ℝ :=
  α - β * |p.1| ^ n + ζ * p.1 * |p.1| ^ (n - 1)
theorem boucWenF1_def (α β ζ n : ℝ) (p : ℝ × ℝ) :
    boucWenF1 α β ζ n p = α - β * |p.1| ^ n - ζ * p.1 * |p.1| ^ (n - 1) := rfl
theorem boucWenF2_def (α β ζ n : ℝ) (p : ℝ × ℝ) :
    boucWenF2 α β ζ n p = α - β * |p.1| ^ n + ζ * p.1 * |p.1| ^ (n - 1) := rfl

/-- Equivalence between the Duhem form and the classical Bouc–Wen differential equation. -/
theorem duhemSlope_boucWen_eq (α β ζ n y u v : ℝ) :
    duhemSlope (boucWenF1 α β ζ n) (boucWenF2 α β ζ n) y u v =
      α * v - β * v * |y| ^ n - ζ * |v| * y * |y| ^ (n - 1) := by
  simp only [duhemSlope_def, boucWenF1_def, boucWenF2_def]
  calc (α - β * |y| ^ n - ζ * y * |y| ^ (n - 1)) * max 0 v +
          (α - β * |y| ^ n + ζ * y * |y| ^ (n - 1)) * min 0 v
      = (α - β * |y| ^ n) * (max 0 v + min 0 v) -
          ζ * y * |y| ^ (n - 1) * (max 0 v - min 0 v) := by ring
    _ = (α - β * |y| ^ n) * v - ζ * y * |y| ^ (n - 1) * |v| := by
        rw [max_zero_add_min_zero, max_zero_sub_min_zero]
    _ = α * v - β * v * |y| ^ n - ζ * |v| * y * |y| ^ (n - 1) := by ring

private lemma mul_abs_rpow_sub_one_eq {n : ℝ} (hn : 1 ≤ n) (x : ℝ) :
    x * |x| ^ (n - 1) = |x| ^ n * Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx, Real.rpow_sub (neg_pos.mpr hx), Real.rpow_one]
    field_simp [hx.ne]
  · simp [Real.zero_rpow (by linarith : n ≠ 0)]
  · rw [abs_of_pos hx, Real.sign_of_pos hx, Real.rpow_sub hx, Real.rpow_one, mul_one]
    field_simp [hx.ne']

/-- `C¹` regularity of `boucWenF1` for `1 < n`. -/
theorem contDiff_boucWenF1 {α β ζ n : ℝ} (hn : 1 < n) : ContDiff ℝ 1 (boucWenF1 α β ζ n) := by
  rw [show boucWenF1 α β ζ n = fun p : ℝ × ℝ ↦
      α - β * |p.1| ^ n - ζ * (|p.1| ^ n * Real.sign p.1) from
    funext fun p ↦ by simp only [boucWenF1_def, mul_assoc, mul_abs_rpow_sub_one_eq hn.le]]
  exact (contDiff_const.sub (contDiff_const.mul ((contDiff_abs_rpow hn).comp contDiff_fst))).sub
    (contDiff_const.mul ((contDiff_abs_rpow_mul_sign hn.le).comp contDiff_fst))

/-- `C¹` regularity of `boucWenF2` for `1 < n`. -/
theorem contDiff_boucWenF2 {α β ζ n : ℝ} (hn : 1 < n) : ContDiff ℝ 1 (boucWenF2 α β ζ n) := by
  rw [show boucWenF2 α β ζ n = fun p : ℝ × ℝ ↦
      α - β * |p.1| ^ n + ζ * (|p.1| ^ n * Real.sign p.1) from
    funext fun p ↦ by simp only [boucWenF2_def, mul_assoc, mul_abs_rpow_sub_one_eq hn.le]]
  exact (contDiff_const.sub (contDiff_const.mul ((contDiff_abs_rpow hn).comp contDiff_fst))).add
    (contDiff_const.mul ((contDiff_abs_rpow_mul_sign hn.le).comp contDiff_fst))

end Models

/-! ### Section 5: Anhysteresis decomposition and clockwise direction sign condition -/

section Anhysteresis

/-- Half-difference component `F = (f₁ - f₂) / 2` in the anhysteresis decomposition. -/
noncomputable def duhemF (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (f₁ p - f₂ p) / 2

/-- Half-sum component `G = (f₁ + f₂) / 2` in the anhysteresis decomposition. -/
noncomputable def duhemG (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (f₁ p + f₂ p) / 2

theorem duhemF_def (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : duhemF f₁ f₂ p = (f₁ p - f₂ p) / 2 := rfl
theorem duhemG_def (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : duhemG f₁ f₂ p = (f₁ p + f₂ p) / 2 := rfl

@[simp, grind =]
theorem duhemF_add_duhemG (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    duhemF f₁ f₂ p + duhemG f₁ f₂ p = f₁ p := by simp only [duhemF_def, duhemG_def]; ring

@[simp, grind =]
theorem neg_duhemF_add_duhemG (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    -duhemF f₁ f₂ p + duhemG f₁ f₂ p = f₂ p := by simp only [duhemF_def, duhemG_def]; ring

/-- Explicit anhysteresis function on `D ⊆ ℝ²` where `F(σ, ξ) = 0 ↔ σ = fAn ξ`. -/
def IsAnhysteresisFunctionOn (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) : Prop :=
  (∀ ξ, (fAn ξ, ξ) ∈ D) ∧ ∀ σ ξ, (σ, ξ) ∈ D → (F (σ, ξ) = 0 ↔ σ = fAn ξ)
theorem isAnhysteresisFunctionOn_def (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    IsAnhysteresisFunctionOn D F fAn =
      ((∀ ξ, (fAn ξ, ξ) ∈ D) ∧ ∀ σ ξ, (σ, ξ) ∈ D → (F (σ, ξ) = 0 ↔ σ = fAn ξ)) := rfl
@[simp, grind =]
theorem isAnhysteresisFunctionOn_iff (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    IsAnhysteresisFunctionOn D F fAn ↔
      (∀ ξ, (fAn ξ, ξ) ∈ D) ∧ ∀ σ ξ, (σ, ξ) ∈ D → (F (σ, ξ) = 0 ↔ σ = fAn ξ) := Iff.rfl

/-- Global anhysteresis function predicate: `F(σ, ξ) = 0 ↔ σ = fAn(ξ)` on `ℝ²`. -/
def IsAnhysteresisFunction (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) : Prop :=
  ∀ σ ξ, F (σ, ξ) = 0 ↔ σ = fAn ξ
theorem isAnhysteresisFunction_def (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    IsAnhysteresisFunction F fAn = ∀ σ ξ, F (σ, ξ) = 0 ↔ σ = fAn ξ := rfl
@[simp, grind =]
theorem isAnhysteresisFunction_iff (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    IsAnhysteresisFunction F fAn ↔ ∀ σ ξ, F (σ, ξ) = 0 ↔ σ = fAn ξ := Iff.rfl
/-- Anhysteresis function on `Set.univ` is equivalent to global anhysteresis function. -/
theorem isAnhysteresisFunctionOn_univ_iff (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    IsAnhysteresisFunctionOn Set.univ F fAn ↔ IsAnhysteresisFunction F fAn := by
  simp [IsAnhysteresisFunctionOn, IsAnhysteresisFunction]

/-- Inverse anhysteresis function predicate: `F(σ, ξ) = 0 ↔ ξ = gAn(σ)` on `ℝ²`. -/
def IsInverseAnhysteresisFunction (F : ℝ × ℝ → ℝ) (gAn : ℝ → ℝ) : Prop :=
  ∀ σ ξ, F (σ, ξ) = 0 ↔ ξ = gAn σ
theorem isInverseAnhysteresisFunction_def (F : ℝ × ℝ → ℝ) (gAn : ℝ → ℝ) :
    IsInverseAnhysteresisFunction F gAn = ∀ σ ξ, F (σ, ξ) = 0 ↔ ξ = gAn σ := rfl
@[simp, grind =]
theorem isInverseAnhysteresisFunction_iff (F : ℝ × ℝ → ℝ) (gAn : ℝ → ℝ) :
    IsInverseAnhysteresisFunction F gAn ↔ ∀ σ ξ, F (σ, ξ) = 0 ↔ ξ = gAn σ := Iff.rfl

/-- Along the anhysteresis curve inside `D`, `f₁(fAn(ξ), ξ) = f₂(fAn(ξ), ξ)`. -/
theorem IsAnhysteresisFunctionOn.f1_eq_f2 {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    (h : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn) (ξ : ℝ) :
    f₁ (fAn ξ, ξ) = f₂ (fAn ξ, ξ) := by
  have hF0 : duhemF f₁ f₂ (fAn ξ, ξ) = 0 := (h.2 (fAn ξ) ξ (h.1 ξ)).mpr rfl
  rw [duhemF_def] at hF0; linarith

/-- Along a global anhysteresis curve, `f₁(fAn(ξ), ξ) = f₂(fAn(ξ), ξ)`. -/
theorem IsAnhysteresisFunction.f1_eq_f2 {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    (h : IsAnhysteresisFunction (duhemF f₁ f₂) fAn) (ξ : ℝ) :
    f₁ (fAn ξ, ξ) = f₂ (fAn ξ, ξ) := ((isAnhysteresisFunctionOn_univ_iff _ _).mpr h).f1_eq_f2 ξ

/-- Clockwise direction sign condition on `D ⊆ ℝ²`: `0 ≤ F(σ, ξ)` for `σ ≤ fAn(ξ)` and `F(σ, ξ) < 0`
for `fAn(ξ) < σ`. -/
def HasClockwiseDirectionSignOn (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) : Prop :=
  ∀ σ ξ, (σ, ξ) ∈ D → (σ ≤ fAn ξ → 0 ≤ F (σ, ξ)) ∧ (fAn ξ < σ → F (σ, ξ) < 0)
theorem hasClockwiseDirectionSignOn_def (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    HasClockwiseDirectionSignOn D F fAn =
      (∀ σ ξ, (σ, ξ) ∈ D → (σ ≤ fAn ξ → 0 ≤ F (σ, ξ)) ∧ (fAn ξ < σ → F (σ, ξ) < 0)) := rfl
@[simp, grind =]
theorem hasClockwiseDirectionSignOn_iff (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    HasClockwiseDirectionSignOn D F fAn ↔
      ∀ σ ξ, (σ, ξ) ∈ D → (σ ≤ fAn ξ → 0 ≤ F (σ, ξ)) ∧ (fAn ξ < σ → F (σ, ξ) < 0) := Iff.rfl

/-- Global clockwise direction sign condition on `ℝ²`: `0 ≤ F(σ, ξ)` for `σ ≤ fAn(ξ)` and
`F(σ, ξ) < 0` for `fAn(ξ) < σ`. -/
def HasClockwiseDirectionSign (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) : Prop :=
  ∀ σ ξ, (σ ≤ fAn ξ → 0 ≤ F (σ, ξ)) ∧ (fAn ξ < σ → F (σ, ξ) < 0)
theorem hasClockwiseDirectionSign_def (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    HasClockwiseDirectionSign F fAn =
      (∀ σ ξ, (σ ≤ fAn ξ → 0 ≤ F (σ, ξ)) ∧ (fAn ξ < σ → F (σ, ξ) < 0)) := rfl
@[simp, grind =]
theorem hasClockwiseDirectionSign_iff (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    HasClockwiseDirectionSign F fAn ↔
      ∀ σ ξ, (σ ≤ fAn ξ → 0 ≤ F (σ, ξ)) ∧ (fAn ξ < σ → F (σ, ξ) < 0) := Iff.rfl
/-- Clockwise direction sign condition on `Set.univ` is equivalent to the global condition. -/
theorem hasClockwiseDirectionSignOn_univ_iff (F : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) :
    HasClockwiseDirectionSignOn Set.univ F fAn ↔ HasClockwiseDirectionSign F fAn := by
  simp [HasClockwiseDirectionSignOn, HasClockwiseDirectionSign]

/-- Under the clockwise direction sign condition on `D`, `f₂(σ, ξ) ≤ f₁(σ, ξ)` below or on the
anhysteresis curve. -/
theorem HasClockwiseDirectionSignOn.f2_le_f1 {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    (h : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn) {σ ξ : ℝ} (hmem : (σ, ξ) ∈ D)
    (hσ : σ ≤ fAn ξ) : f₂ (σ, ξ) ≤ f₁ (σ, ξ) := by
  have hF := (h σ ξ hmem).1 hσ; rw [duhemF_def] at hF; linarith

/-- Under the clockwise direction sign condition on `D`, `f₁(σ, ξ) < f₂(σ, ξ)` strictly above the
anhysteresis curve. -/
theorem HasClockwiseDirectionSignOn.f1_lt_f2 {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    (h : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn) {σ ξ : ℝ} (hmem : (σ, ξ) ∈ D)
    (hσ : fAn ξ < σ) : f₁ (σ, ξ) < f₂ (σ, ξ) := by
  have hF := (h σ ξ hmem).2 hσ; rw [duhemF_def] at hF; linarith

/-- Under the global clockwise direction sign condition, `f₂(σ, ξ) ≤ f₁(σ, ξ)` whenever
`σ ≤ fAn(ξ)`. -/
theorem HasClockwiseDirectionSign.f2_le_f1 {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    (h : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn) {σ ξ : ℝ} (hσ : σ ≤ fAn ξ) :
    f₂ (σ, ξ) ≤ f₁ (σ, ξ) := ((hasClockwiseDirectionSignOn_univ_iff _ _).mpr h).f2_le_f1 trivial hσ

/-- Under the global clockwise direction sign condition, `f₁(σ, ξ) < f₂(σ, ξ)` whenever
`fAn(ξ) < σ`. -/
theorem HasClockwiseDirectionSign.f1_lt_f2 {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    (h : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn) {σ ξ : ℝ} (hσ : fAn ξ < σ) :
    f₁ (σ, ξ) < f₂ (σ, ξ) := ((hasClockwiseDirectionSignOn_univ_iff _ _).mpr h).f1_lt_f2 trivial hσ

end Anhysteresis

end Papers.arxiv_1201_2035

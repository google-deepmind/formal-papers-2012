module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuemei Chen, Yingying Qi, Chunyan Yang,
   "New Existence Theorems about the Solutions of Some Stochastic Integral Equations",
   arXiv:1211.1249, https://arxiv.org/abs/1211.1249. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.TimeMeasure

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Adapted `L²` Process Spaces on `[a, b]`

This module defines the interval time and product measures on `(a, b]` and `(a, b] × Ω` together
with the adapted `L²` Banach spaces corresponding to Notation 2.1 of Xuemei Chen, Yingying Qi,
and Chunyan Yang, *New Existence Theorems about the Solutions of Some Stochastic Integral
Equations* (`arXiv:1211.1249`):
1. `timeIntervalMeasure` and `prodIntervalMeasure` on `(a, b]` and `(a, b] × Ω`.
2. `L2AdaptedSubmodule`, `L2Adapted`, `L2Adapted.rep`, and `L2Adapted.mkOfPredictable`, modeling
   `L²_{ad}([a, b] × Ω)`.
3. `L2ContinuousAdaptedSubmodule`, `L2ContinuousAdapted`, and `L2ContinuousAdapted.constCurve`,
   modeling continuous adapted `L²(P)` curves on `[a, b]`.

## Main declarations

* `Papers.arxiv_1211_1249.timeIntervalMeasure`, `Papers.arxiv_1211_1249.prodIntervalMeasure`
* `Papers.arxiv_1211_1249.L2AdaptedSubmodule`, `Papers.arxiv_1211_1249.L2Adapted`,
  `Papers.arxiv_1211_1249.L2Adapted.rep`, `Papers.arxiv_1211_1249.L2Adapted.mkOfPredictable`
* `Papers.arxiv_1211_1249.L2ContinuousAdaptedSubmodule`,
  `Papers.arxiv_1211_1249.L2ContinuousAdapted`,
  `Papers.arxiv_1211_1249.L2ContinuousAdapted.constCurve`

## Source correspondence

* `main.tex`: Notation 2.1.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

/-! ### Interval time measures on `[a, b]` -/

section Measures

/-- Lebesgue measure restricted to `(a, b]` in `ℝ≥0`. -/
@[expose] noncomputable def timeIntervalMeasure (a b : ℝ≥0) : Measure ℝ≥0 :=
  (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Ioc a b)

/-- Definitional unfolding lemma for `timeIntervalMeasure`. -/
theorem timeIntervalMeasure_def (a b : ℝ≥0) :
    timeIntervalMeasure a b = (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Ioc a b) := rfl

/-- Evaluation of `timeIntervalMeasure a b` on a measurable subset of `ℝ≥0`. -/
theorem timeIntervalMeasure_apply (a b : ℝ≥0) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    timeIntervalMeasure a b s = volume (((↑) : ℝ≥0 → ℝ) '' (s ∩ Set.Ioc a b)) := by
  rw [timeIntervalMeasure_def, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply]

/-- Measure of `(s, t]` under `timeIntervalMeasure a b`. -/
@[simp] theorem timeIntervalMeasure_Ioc (a b s t : ℝ≥0) :
    timeIntervalMeasure a b (Set.Ioc s t) =
      ENNReal.ofReal ((min t b : ℝ≥0) - (max s a : ℝ≥0)) := by
  simp [timeIntervalMeasure_apply a b measurableSet_Ioc, Set.Ioc_inter_Ioc,
    NNReal.image_coe_Ioc, Real.volume_Ioc]

/-- Total mass of `timeIntervalMeasure a b`. -/
@[simp] theorem timeIntervalMeasure_univ (a b : ℝ≥0) :
    timeIntervalMeasure a b Set.univ = ENNReal.ofReal ((b : ℝ≥0) - (a : ℝ≥0)) := by
  calc timeIntervalMeasure a b Set.univ = timeIntervalMeasure a b (Set.Ioc a b) := by
        rw [timeIntervalMeasure_def, Measure.restrict_apply_univ, Measure.restrict_apply_self]
    _ = ENNReal.ofReal ((b : ℝ≥0) - (a : ℝ≥0)) := by simp

/-- `timeIntervalMeasure a b` is a finite measure. -/
instance instIsFiniteMeasureTimeIntervalMeasure (a b : ℝ≥0) :
    IsFiniteMeasure (timeIntervalMeasure a b) := ⟨by simp⟩

/-- `timeIntervalMeasure 0 b` coincides with `TauCeti.Probability.timeMeasure b`. -/
@[simp] theorem timeIntervalMeasure_zero_left (b : ℝ≥0) :
    timeIntervalMeasure 0 b = timeMeasure b := by rw [timeIntervalMeasure_def, timeMeasure_def]

/-- When `b ≤ a`, `timeIntervalMeasure a b` is the zero measure. -/
theorem timeIntervalMeasure_of_le {a b : ℝ≥0} (hab : b ≤ a) : timeIntervalMeasure a b = 0 := by
  rw [timeIntervalMeasure_def, Set.Ioc_eq_empty hab.not_gt, Measure.restrict_empty]

/-- `timeIntervalMeasure a a` is the zero measure. -/
@[simp] theorem timeIntervalMeasure_self (a : ℝ≥0) : timeIntervalMeasure a a = 0 :=
  timeIntervalMeasure_of_le le_rfl

/-- Every singleton has zero mass under `timeIntervalMeasure a b`. -/
@[simp] theorem timeIntervalMeasure_singleton (a b t : ℝ≥0) :
    timeIntervalMeasure a b {t} = 0 := by
  rw [timeIntervalMeasure_apply a b (measurableSet_singleton t)]
  exact measure_mono_null (Set.image_mono Set.inter_subset_left) (by simp)

/-- Real total mass of `timeIntervalMeasure a b` when `a ≤ b`. -/
theorem timeIntervalMeasure_real_univ {a b : ℝ≥0} (hab : a ≤ b) :
    (timeIntervalMeasure a b).real Set.univ = (b : ℝ) - (a : ℝ) := by
  rw [Measure.real_def, timeIntervalMeasure_univ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]

/-- Restricting `timeMeasure t` to `(a, b]` yields `timeIntervalMeasure a t` when `t ≤ b`. -/
theorem timeMeasure_restrict_Ioc {a b t : ℝ≥0} (htb : t ≤ b) :
    (timeMeasure t).restrict (Set.Ioc a b) = timeIntervalMeasure a t := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc,
    max_eq_left (zero_le : (0 : ℝ≥0) ≤ a), min_eq_right htb, timeIntervalMeasure_def]

/-- Monotonicity of `timeIntervalMeasure` in the right endpoint. -/
theorem timeIntervalMeasure_mono_right {a t b : ℝ≥0} (htb : t ≤ b) :
    timeIntervalMeasure a t ≤ timeIntervalMeasure a b :=
  Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right htb)

/-- Monotonicity of `timeIntervalMeasure` in both endpoints. -/
theorem timeIntervalMeasure_mono {a₁ a₂ b₁ b₂ : ℝ≥0} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    timeIntervalMeasure a₁ b₁ ≤ timeIntervalMeasure a₂ b₂ :=
  Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc ha hb)

/-- Additivity of `timeIntervalMeasure` across an intermediate point `t ∈ [a, b]`. -/
theorem timeIntervalMeasure_add_of_le {a t b : ℝ≥0} (hat : a ≤ t) (htb : t ≤ b) :
    timeIntervalMeasure a t + timeIntervalMeasure t b = timeIntervalMeasure a b := by
  have hdisj : Disjoint (Set.Ioc a t) (Set.Ioc t b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  rw [timeIntervalMeasure_def, timeIntervalMeasure_def, timeIntervalMeasure_def,
    ← Measure.restrict_union hdisj measurableSet_Ioc, Set.Ioc_union_Ioc_eq_Ioc hat htb]

/-- Product measure on `(a, b] × Ω` formed from `timeIntervalMeasure a b` and `P`. -/
@[expose] noncomputable def prodIntervalMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a b : ℝ≥0) : Measure (ℝ≥0 × Ω) := (timeIntervalMeasure a b).prod P

/-- Definitional unfolding lemma for `prodIntervalMeasure`. -/
theorem prodIntervalMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ≥0) :
    prodIntervalMeasure P a b = (timeIntervalMeasure a b).prod P := rfl

/-- `prodIntervalMeasure P 0 b` coincides with `(timeMeasure b).prod P`. -/
@[simp] theorem prodIntervalMeasure_zero_left {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (b : ℝ≥0) : prodIntervalMeasure P 0 b = (timeMeasure b).prod P := by
  rw [prodIntervalMeasure_def, timeIntervalMeasure_zero_left]

/-- When `b ≤ a`, `prodIntervalMeasure P a b` is the zero measure. -/
theorem prodIntervalMeasure_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a b : ℝ≥0} (hab : b ≤ a) : prodIntervalMeasure P a b = 0 := by
  rw [prodIntervalMeasure_def, timeIntervalMeasure_of_le hab, Measure.zero_prod]

/-- `prodIntervalMeasure P a a` is the zero measure. -/
@[simp] theorem prodIntervalMeasure_self {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : ℝ≥0) : prodIntervalMeasure P a a = 0 :=
  prodIntervalMeasure_of_le P le_rfl

/-- `prodIntervalMeasure P a b` is finite whenever `P` is finite. -/
instance instIsFiniteMeasureProdIntervalMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (a b : ℝ≥0) :
    IsFiniteMeasure (prodIntervalMeasure P a b) := Measure.prod.instIsFiniteMeasure _ _

/-- Monotonicity of `prodIntervalMeasure` in the right endpoint. -/
theorem prodIntervalMeasure_mono_right {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a t b : ℝ≥0} (htb : t ≤ b) :
    prodIntervalMeasure P a t ≤ prodIntervalMeasure P a b := by
  by_cases hP : SFinite P
  · exact Measure.prod_mono (timeIntervalMeasure_mono_right htb) le_rfl
  · simp [prodIntervalMeasure_def, Measure.prod_eq_zero_of_not_sfinite hP]

/-- Monotonicity of `prodIntervalMeasure` in both time endpoints. -/
theorem prodIntervalMeasure_mono {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a₁ a₂ b₁ b₂ : ℝ≥0} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    prodIntervalMeasure P a₁ b₁ ≤ prodIntervalMeasure P a₂ b₂ := by
  by_cases hP : SFinite P
  · exact Measure.prod_mono (timeIntervalMeasure_mono ha hb) le_rfl
  · simp [prodIntervalMeasure_def, Measure.prod_eq_zero_of_not_sfinite hP]

/-- Additivity of `prodIntervalMeasure` across an intermediate point `t ∈ [a, b]`. -/
theorem prodIntervalMeasure_add_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {a t b : ℝ≥0} (hat : a ≤ t) (htb : t ≤ b) :
    prodIntervalMeasure P a t + prodIntervalMeasure P t b = prodIntervalMeasure P a b := by
  rw [prodIntervalMeasure_def, prodIntervalMeasure_def, prodIntervalMeasure_def,
    ← Measure.add_prod, timeIntervalMeasure_add_of_le hat htb]

end Measures

/-! ### Adapted `L²` spaces on `[a, b]` -/

section AdaptedSpaces

private lemma isClosed_setOf_exists_pred_ae_eq {α : Type*} [MeasurableSpace α]
    (P_meas : (α → ℝ) → Prop) (hP_lim : ∀ f : ℕ → α → ℝ, (∀ k, P_meas (f k)) →
      P_meas (fun x ↦ limUnder atTop (fun k ↦ f k x))) (μ : Measure α) :
    IsClosed {f : Lp ℝ 2 μ | ∃ g : α → ℝ, P_meas g ∧ g =ᵐ[μ] f} := by
  refine IsSeqClosed.isClosed fun f f₀ hf hlim ↦ ?_; choose g hg_meas hg_ae using hf
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨fun x ↦ limUnder atTop (fun k ↦ g (φ k) x),
    hP_lim (fun k ↦ g (φ k)) (fun k ↦ hg_meas (φ k)), ?_⟩
  filter_upwards [ae_all_iff.mpr fun k ↦ hg_ae (φ k), hφ] with x hgx hlimx
  exact (hlimx.congr' (Eventually.of_forall fun k ↦ (hgx k).symm)).limUnder_eq

private lemma ae_eq_add_of_rep {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : Lp ℝ 2 μ} {g₁ g₂ : α → ℝ} (h1 : g₁ =ᵐ[μ] f₁) (h2 : g₂ =ᵐ[μ] f₂) :
    g₁ + g₂ =ᵐ[μ] (f₁ + f₂ : Lp ℝ 2 μ) := by
  filter_upwards [h1, h2, Lp.coeFn_add f₁ f₂] with x hx1 hx2 hadd
  change g₁ x + g₂ x = (f₁ + f₂ : Lp ℝ 2 μ) x; rw [hadd, Pi.add_apply, hx1, hx2]

private lemma ae_eq_smul_of_rep {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) {f : Lp ℝ 2 μ} {g : α → ℝ} (h : g =ᵐ[μ] f) :
    (fun x ↦ c * g x) =ᵐ[μ] (c • f : Lp ℝ 2 μ) := by
  filter_upwards [h, Lp.coeFn_smul c f] with x hx hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hx]

/-- Squared `L²(P)` distance expressed via almost-everywhere representatives. -/
theorem norm_lp_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Lp ℝ 2 P} {u v : Ω → ℝ} (hu : u =ᵐ[P] f) (hv : v =ᵐ[P] g) :
    (∫ ω, (u ω - v ω) ^ 2 ∂P) = ‖f - g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (f - g)]; refine integral_congr_ae ?_
  filter_upwards [hu, hv, Lp.coeFn_sub f g] with ω h1 h2 hsub
  change (u ω - v ω) ^ 2 = ‖(f - g : Lp ℝ 2 P) ω‖ ^ 2
  rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]

/-- Submodule of `Lp ℝ 2 (prodIntervalMeasure P a b)` consisting of classes that admit a strongly
predictable representative relative to `ℱ`. -/
@[expose] def L2AdaptedSubmodule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) :
    Submodule ℝ (Lp ℝ 2 (prodIntervalMeasure P a b)) where
  carrier := {f | ∃ g : ℝ≥0 → Ω → ℝ,
    IsStronglyPredictable ℱ g ∧ Function.uncurry g =ᵐ[prodIntervalMeasure P a b] f}
  zero_mem' := ⟨0, stronglyMeasurable_zero, (Lp.coeFn_zero ℝ 2 (prodIntervalMeasure P a b)).symm⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, h1p, h1⟩ ⟨g₂, h2p, h2⟩
    exact ⟨g₁ + g₂, h1p.add h2p, ae_eq_add_of_rep h1 h2⟩
  smul_mem' := by
    rintro c f ⟨g, hgp, hgae⟩
    exact ⟨fun t ω ↦ c * g t ω, hgp.const_mul c, ae_eq_smul_of_rep c hgae⟩

/-- Membership characterization for `L2AdaptedSubmodule`. -/
@[simp] theorem mem_L2AdaptedSubmodule_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    {f : Lp ℝ 2 (prodIntervalMeasure P a b)} :
    f ∈ L2AdaptedSubmodule ℱ P a b ↔ ∃ g : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ g ∧ Function.uncurry g =ᵐ[prodIntervalMeasure P a b] f := Iff.rfl

/-- `L2AdaptedSubmodule ℱ P a b` is a closed subspace of `Lp ℝ 2 (prodIntervalMeasure P a b)`. -/
theorem isClosed_L2AdaptedSubmodule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) :
    IsClosed (L2AdaptedSubmodule ℱ P a b : Set (Lp ℝ 2 (prodIntervalMeasure P a b))) := by
  have heq : (L2AdaptedSubmodule ℱ P a b : Set (Lp ℝ 2 (prodIntervalMeasure P a b))) =
      {f : Lp ℝ 2 (prodIntervalMeasure P a b) | ∃ g : ℝ≥0 × Ω → ℝ,
        StronglyMeasurable[ℱ.predictable] g ∧ g =ᵐ[prodIntervalMeasure P a b] f} := by
    ext f; simp only [SetLike.mem_coe, mem_L2AdaptedSubmodule_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨g, hgp, hgae⟩ ↦ ⟨Function.uncurry g, hgp, hgae⟩,
      fun ⟨g, hgp, hgae⟩ ↦ ⟨Function.curry g, hgp, hgae⟩⟩
  rw [heq]; exact isClosed_setOf_exists_pred_ae_eq (fun g ↦ StronglyMeasurable[ℱ.predictable] g)
    (fun _ hf ↦ by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact StronglyMeasurable.limUnder hf) (prodIntervalMeasure P a b)

/-- Space of adapted square-integrable processes on `(a, b] × Ω`. -/
abbrev L2Adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (a b : ℝ≥0) : Type _ := ↥(L2AdaptedSubmodule ℱ P a b)

/-- `L2Adapted ℱ P a b` is a complete normed space (Banach space). -/
instance instCompleteSpaceL2Adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) :
    CompleteSpace (L2Adapted ℱ P a b) := (isClosed_L2AdaptedSubmodule ℱ P a b).completeSpace_coe

/-- When `prodIntervalMeasure P a b = 0`, `L2Adapted ℱ P a b` is a subsingleton. -/
theorem subsingleton_L2Adapted_of_measure_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (h0 : prodIntervalMeasure P a b = 0) : Subsingleton (L2Adapted ℱ P a b) := by
  refine ⟨fun X Y ↦ Subtype.ext (Lp.ext ?_)⟩
  have hae : ∀ᵐ p ∂prodIntervalMeasure P a b, False := by rw [h0]; simp
  filter_upwards [hae] with _ hp; exact hp.elim

/-- When `P` is not `SFinite`, `L2Adapted ℱ P a b` is a subsingleton. -/
theorem subsingleton_L2Adapted_of_not_sfinite {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hP : ¬ SFinite P) (a b : ℝ≥0) :
    Subsingleton (L2Adapted ℱ P a b) :=
  subsingleton_L2Adapted_of_measure_zero
    (by rw [prodIntervalMeasure_def, Measure.prod_eq_zero_of_not_sfinite hP])

/-- Canonical strongly predictable representative of `X : L2Adapted ℱ P a b`. -/
@[expose] noncomputable def L2Adapted.rep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (X : L2Adapted ℱ P a b) :
    ℝ≥0 → Ω → ℝ := by
  classical exact if a < b then Classical.choose X.2 else 0

/-- Definitional unfolding lemma for `L2Adapted.rep`. -/
theorem L2Adapted.rep_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (X : L2Adapted ℱ P a b) :
    X.rep = by classical exact if a < b then Classical.choose X.2 else 0 := rfl

/-- `X.rep` is strongly predictable for the filtration `ℱ`. -/
theorem L2Adapted.isStronglyPredictable_rep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (X : L2Adapted ℱ P a b) : IsStronglyPredictable ℱ X.rep := by
  classical rw [L2Adapted.rep_def]; split_ifs with hab
  · exact (Classical.choose_spec X.2).1
  · exact stronglyMeasurable_zero

/-- `Function.uncurry X.rep` agrees `prodIntervalMeasure P a b`-almost everywhere with `X`. -/
theorem L2Adapted.ae_eq_rep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (X : L2Adapted ℱ P a b) :
    Function.uncurry X.rep =ᵐ[prodIntervalMeasure P a b]
      (X : Lp ℝ 2 (prodIntervalMeasure P a b)) := by
  classical rw [L2Adapted.rep_def]; split_ifs with hab
  · exact (Classical.choose_spec X.2).2
  · have hae : ∀ᵐ p ∂prodIntervalMeasure P a b, False := by
      rw [prodIntervalMeasure_of_le P (not_lt.mp hab)]; simp
    filter_upwards [hae] with _ hp; exact hp.elim

/-- `Function.uncurry X.rep` belongs to `L²(prodIntervalMeasure P a b)`. -/
theorem L2Adapted.memLp_rep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (X : L2Adapted ℱ P a b) : MemLp (Function.uncurry X.rep) 2 (prodIntervalMeasure P a b) :=
  (Lp.memLp (X : Lp ℝ 2 (prodIntervalMeasure P a b))).ae_eq X.ae_eq_rep.symm

/-- The squared norm in `L2Adapted ℱ P a b` equals the product integral of `(X.rep p.1 p.2) ^ 2`.
-/
theorem L2Adapted.norm_sq_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (X : L2Adapted ℱ P a b) :
    ‖X‖ ^ 2 = ∫ p, (X.rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a b) := by
  have h1 : ‖(X : Lp ℝ 2 (prodIntervalMeasure P a b))‖ ^ 2 =
      ∫ p, ‖(X : Lp ℝ 2 (prodIntervalMeasure P a b)) p‖ ^ 2 ∂(prodIntervalMeasure P a b) :=
    (Lp.integral_norm_sq_eq_norm_sq (X : Lp ℝ 2 (prodIntervalMeasure P a b))).symm
  have hcoe : ‖(X : Lp ℝ 2 (prodIntervalMeasure P a b))‖ = ‖X‖ := rfl
  rw [hcoe] at h1; rw [h1]; refine integral_congr_ae ?_
  filter_upwards [X.ae_eq_rep] with p hp
  rw [← hp, Function.uncurry_apply_pair, Real.norm_eq_abs, sq_abs]

/-- Construct an element of `L2Adapted ℱ P a b` from a strongly predictable `L²` process. -/
@[expose] noncomputable def L2Adapted.mkOfPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) : L2Adapted ℱ P a b :=
  ⟨hH_mem.toLp (Function.uncurry H), ⟨H, hH_pred, hH_mem.coeFn_toLp.symm⟩⟩

/-- Underlying `Lp` class of `L2Adapted.mkOfPredictable`. -/
@[simp] theorem L2Adapted.coe_mkOfPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) :
    (L2Adapted.mkOfPredictable H hH_pred hH_mem : Lp ℝ 2 (prodIntervalMeasure P a b)) =
      hH_mem.toLp (Function.uncurry H) := rfl

/-- Representative equivalence for `L2Adapted.mkOfPredictable`. -/
theorem L2Adapted.rep_mkOfPredictable_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) :
    Function.uncurry (L2Adapted.mkOfPredictable H hH_pred hH_mem).rep =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry H :=
  (L2Adapted.mkOfPredictable H hH_pred hH_mem).ae_eq_rep.trans hH_mem.coeFn_toLp

/-- Norm squared of `L2Adapted.mkOfPredictable`. -/
theorem L2Adapted.norm_mkOfPredictable_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) :
    ‖L2Adapted.mkOfPredictable H hH_pred hH_mem‖ ^ 2 =
      ∫ p, (H p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a b) := by
  rw [(L2Adapted.mkOfPredictable H hH_pred hH_mem).norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [L2Adapted.rep_mkOfPredictable_ae H hH_pred hH_mem] with p hp
  change (L2Adapted.mkOfPredictable H hH_pred hH_mem).rep p.1 p.2 = H p.1 p.2 at hp; rw [hp]

private def L2AdaptedAtSubmodule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {f | ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧ (f : Ω → ℝ) =ᵐ[P] g}
  zero_mem' := ⟨0, stronglyMeasurable_zero, Lp.coeFn_zero ℝ 2 P⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, h1m, h1⟩ ⟨g₂, h2m, h2⟩
    exact ⟨g₁ + g₂, h1m.add h2m, (ae_eq_add_of_rep h1.symm h2.symm).symm⟩
  smul_mem' := by
    rintro c f ⟨g, hgm, hgae⟩
    exact ⟨fun ω ↦ c * g ω, hgm.const_mul c, (ae_eq_smul_of_rep c hgae.symm).symm⟩

private lemma isClosed_L2AdaptedAtSubmodule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) :
    IsClosed (L2AdaptedAtSubmodule ℱ P t : Set (Lp ℝ 2 P)) := by
  have heq : (L2AdaptedAtSubmodule ℱ P t : Set (Lp ℝ 2 P)) =
      {f : Lp ℝ 2 P | ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧ g =ᵐ[P] f} := by
    ext f; simp only [SetLike.mem_coe, L2AdaptedAtSubmodule, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact exists_congr fun g ↦ and_congr_right fun _ ↦ eventuallyEq_comm
  rw [heq]; exact isClosed_setOf_exists_pred_ae_eq (fun g ↦ StronglyMeasurable[ℱ t] g)
    (fun _ hf ↦ by
      let _ : MeasurableSpace Ω := ℱ t
      exact StronglyMeasurable.limUnder hf) P

/-- Submodule of `C(Set.Icc a b, Lp ℝ 2 P)` consisting of continuous curves whose value at every
`t : Set.Icc a b` admits an `ℱ t.1`-measurable representative. -/
@[expose] def L2ContinuousAdaptedSubmodule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) :
    Submodule ℝ C(Set.Icc a b, Lp ℝ 2 P) where
  carrier := {X | ∀ t : Set.Icc a b,
    ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t.1] g ∧ (X t : Ω → ℝ) =ᵐ[P] g}
  zero_mem' := fun _ ↦ ⟨0, stronglyMeasurable_zero, Lp.coeFn_zero ℝ 2 P⟩
  add_mem' := by
    intro X Y hX hY t; obtain ⟨gX, hgXm, hgXae⟩ := hX t; obtain ⟨gY, hgYm, hgYae⟩ := hY t
    exact ⟨gX + gY, hgXm.add hgYm, (ae_eq_add_of_rep hgXae.symm hgYae.symm).symm⟩
  smul_mem' := by
    intro c X hX t; obtain ⟨gX, hgXm, hgXae⟩ := hX t
    exact ⟨fun ω ↦ c * gX ω, hgXm.const_mul c, (ae_eq_smul_of_rep c hgXae.symm).symm⟩

/-- Membership characterization for `L2ContinuousAdaptedSubmodule`. -/
@[simp] theorem mem_L2ContinuousAdaptedSubmodule_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {X : C(Set.Icc a b, Lp ℝ 2 P)} :
    X ∈ L2ContinuousAdaptedSubmodule ℱ P a b ↔
      ∀ t : Set.Icc a b, ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t.1] g ∧ (X t : Ω → ℝ) =ᵐ[P] g :=
  Iff.rfl

/-- `L2ContinuousAdaptedSubmodule ℱ P a b` is a closed subspace of `C(Set.Icc a b, Lp ℝ 2 P)`. -/
theorem isClosed_L2ContinuousAdaptedSubmodule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) :
    IsClosed (L2ContinuousAdaptedSubmodule ℱ P a b : Set C(Set.Icc a b, Lp ℝ 2 P)) := by
  have heq : (L2ContinuousAdaptedSubmodule ℱ P a b : Set C(Set.Icc a b, Lp ℝ 2 P)) =
      ⋂ t : Set.Icc a b, (fun X : C(Set.Icc a b, Lp ℝ 2 P) ↦ X t) ⁻¹'
        (L2AdaptedAtSubmodule ℱ P t.1 : Set (Lp ℝ 2 P)) := by ext X; simp [L2AdaptedAtSubmodule]
  rw [heq]; exact isClosed_iInter fun t ↦ (isClosed_L2AdaptedAtSubmodule ℱ P t.1).preimage
    ((continuous_apply t).comp continuous_coeFun)

/-- Space of continuous adapted `L²(P)`-valued processes on `Set.Icc a b`. -/
abbrev L2ContinuousAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (a b : ℝ≥0) : Type _ := ↥(L2ContinuousAdaptedSubmodule ℱ P a b)

/-- `L2ContinuousAdapted ℱ P a b` is a complete normed space (Banach space). -/
instance instCompleteSpaceL2ContinuousAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) :
    CompleteSpace (L2ContinuousAdapted ℱ P a b) :=
  (isClosed_L2ContinuousAdaptedSubmodule ℱ P a b).completeSpace_coe

/-- Function coercion for `L2ContinuousAdapted ℱ P a b`, evaluating at `t : Set.Icc a b`. -/
instance instCoeFunL2ContinuousAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} :
    CoeFun (L2ContinuousAdapted ℱ P a b) (fun _ ↦ Set.Icc a b → Lp ℝ 2 P) where
  coe X := (X : C(Set.Icc a b, Lp ℝ 2 P))

/-- Pointwise norm bound from the supremum norm on `L2ContinuousAdapted`. -/
theorem L2ContinuousAdapted.norm_apply_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (X : L2ContinuousAdapted ℱ P a b) (t : Set.Icc a b) : ‖X t‖ ≤ ‖X‖ :=
  ContinuousMap.norm_coe_le_norm (X : C(Set.Icc a b, Lp ℝ 2 P)) t

/-- Supremum norm bound from uniform pointwise norm bounds on `L2ContinuousAdapted`. -/
theorem L2ContinuousAdapted.norm_le_of_forall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    {X : L2ContinuousAdapted ℱ P a b} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : Set.Icc a b, ‖X t‖ ≤ C) : ‖X‖ ≤ C :=
  (ContinuousMap.norm_le (X : C(Set.Icc a b, Lp ℝ 2 P)) hC).mpr h

/-- Constant curve in `L2ContinuousAdapted ℱ P a b` generated by an `ℱ a`-measurable `L²(P)`
random variable `h₀`. -/
@[expose] noncomputable def L2ContinuousAdapted.constCurve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (a b : ℝ≥0) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g) :
    L2ContinuousAdapted ℱ P a b :=
  ⟨ContinuousMap.const (Set.Icc a b) h₀, fun t ↦
    let ⟨g, hgm, hgae⟩ := hh₀
    ⟨g, hgm.mono (ℱ.mono t.2.1), hgae⟩⟩

/-- Evaluation of `L2ContinuousAdapted.constCurve` at any `t : Set.Icc a b`. -/
@[simp] theorem L2ContinuousAdapted.constCurve_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (a b : ℝ≥0) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    (t : Set.Icc a b) :
    L2ContinuousAdapted.constCurve a b h₀ hh₀ t = h₀ := rfl

/-- Norm of `L2ContinuousAdapted.constCurve` when `a ≤ b`. -/
theorem L2ContinuousAdapted.norm_constCurve_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g) :
    ‖L2ContinuousAdapted.constCurve a b h₀ hh₀‖ = ‖h₀‖ := by
  refine le_antisymm (L2ContinuousAdapted.norm_le_of_forall (norm_nonneg h₀) fun _ ↦ le_rfl) ?_
  exact L2ContinuousAdapted.norm_apply_le (L2ContinuousAdapted.constCurve a b h₀ hh₀)
    ⟨a, left_mem_Icc.mpr hab⟩

end AdaptedSpaces

end Papers.arxiv_1211_1249

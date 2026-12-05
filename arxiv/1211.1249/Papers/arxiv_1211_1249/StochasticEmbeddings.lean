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

public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_1211_1249.StochasticSpaces

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuous-to-Predictable `L²` Embedding on `[a, b]`

This module constructs the canonical continuous linear embedding `toL2Adapted` from
`L2ContinuousAdapted ℱ P a b` into `L2Adapted ℱ P a b` via uniform piecewise-constant
left-endpoint step approximations, establishing its operator norm bound `√(b - a)` and its
identification with any pointwise-`a.e.` strongly predictable `L²` representative.

## Main declarations

* `Papers.arxiv_1211_1249.toL2Adapted`: continuous linear map
  `L2ContinuousAdapted ℱ P a b →L[ℝ] L2Adapted ℱ P a b`.
* `Papers.arxiv_1211_1249.norm_toL2Adapted_le`: bound `‖toL2Adapted X‖ ≤ √(b - a) * ‖X‖`.
* `Papers.arxiv_1211_1249.toL2Adapted_eq_mkOfPredictable`: identification of `toL2Adapted X`
  with `L2Adapted.mkOfPredictable H`.

## Source correspondence

* `main.tex`: Notation 2.1 and Sections 3–4 (embedding continuous
  `L²`-adapted curves into `L²_{ad}([a, b] × Ω)`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

section ToL2Adapted

private lemma isStronglyPredictable_indicator_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u v : ℝ≥0} {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ u] g) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Set.Ioc u v then g ω else 0) := by
  let F : ℝ≥0 × Ω → ℝ := fun p ↦ if p.1 ∈ Set.Ioc u v then g p.2 else 0
  change StronglyMeasurable[ℱ.predictable] F
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨fun B hB ↦ ?_, ?_⟩
  · by_cases h0 : (0 : ℝ) ∈ B
    · have hpre : F ⁻¹' B =
          (Set.Ioc u v ×ˢ (g ⁻¹' B)) ∪ (Set.Ioc u v ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext ⟨s, ω⟩
        simp only [F, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
          Set.mem_univ, and_true]
        by_cases hs : s ∈ Set.Ioc u v <;> simp [hs, h0]
      rw [hpre]; exact (measurableSet_predictable_Ioc_prod u v (hg.measurable hB)).union
        (measurableSet_predictable_Ioc_prod u v MeasurableSet.univ).compl
    · have hpre : F ⁻¹' B = Set.Ioc u v ×ˢ (g ⁻¹' B) := by
        ext ⟨s, ω⟩; simp only [F, Set.mem_preimage, Set.mem_prod]
        by_cases hs : s ∈ Set.Ioc u v <;> simp [hs, h0]
      rw [hpre]; exact measurableSet_predictable_Ioc_prod u v (hg.measurable hB)
  · obtain ⟨c, hc_cnt, hc_sub⟩ := hg.isSeparable_range
    refine ⟨insert 0 c, hc_cnt.insert 0, ?_⟩; rintro _ ⟨⟨s, ω⟩, rfl⟩
    by_cases hs : s ∈ Set.Ioc u v
    · simp only [F, hs, ↓reduceIte]
      exact closure_mono (Set.subset_insert 0 c) (hc_sub ⟨ω, rfl⟩)
    · simp only [F, hs, ↓reduceIte]; exact subset_closure (Set.mem_insert 0 c)

private noncomputable def gridTime (a b : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  if k ≤ n then a + (b - a) * (k : ℝ≥0) / (n + 1) else b

private lemma gridTime_succ_self (a b : ℝ≥0) (n : ℕ) : gridTime a b n (n + 1) = b := by
  dsimp [gridTime]; split_ifs with h <;> [exact absurd h (Nat.not_succ_le_self n); rfl]

private lemma gridTime_mem_Icc {a b : ℝ≥0} (hab : a ≤ b) (n k : ℕ) :
    gridTime a b n k ∈ Set.Icc a b := by
  dsimp [gridTime]; split_ifs with hk
  · refine ⟨le_self_add, ?_⟩
    have hk1 : (k : ℝ≥0) / (n + 1) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ_of_le hk) zero_le
    calc a + (b - a) * (k : ℝ≥0) / (n + 1) = a + (b - a) * ((k : ℝ≥0) / (n + 1)) := by
          rw [mul_div_assoc]
      _ ≤ a + (b - a) * 1 := by gcongr
      _ = b := by rw [mul_one, add_tsub_cancel_of_le hab]
  · exact ⟨hab, le_rfl⟩

private lemma gridTime_eq_of_le {a b : ℝ≥0} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ n + 1) :
    gridTime a b n k = a + (b - a) * (k : ℝ≥0) / (n + 1) := by
  dsimp [gridTime]; split_ifs with hkn
  · rfl
  · obtain rfl : k = n + 1 := by omega
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ (Nat.cast_add_one_pos n).ne',
      add_tsub_cancel_of_le hab]

private lemma gridTime_strictMono {a b : ℝ≥0} (hab : a < b) (n : ℕ) :
    StrictMonoOn (gridTime a b n) (Set.Iic (n + 1)) := by
  intro i hi j hj hij; rw [gridTime_eq_of_le hab.le hi, gridTime_eq_of_le hab.le hj]
  exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr hij) (tsub_pos_of_lt hab)) (Nat.cast_add_one_pos n)) a

private lemma gridTime_sub_le {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) {k : ℕ} (hk : k ≤ n)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1))) :
    ((s : ℝ) - (gridTime a b n k : ℝ)) ≤ ((b : ℝ) - (a : ℝ)) / (n + 1) := by
  have hk_mono : gridTime a b n k ≤ gridTime a b n (k + 1) := by
    rw [gridTime_eq_of_le hab (Nat.le_succ_of_le hk),
      gridTime_eq_of_le hab (Nat.succ_le_succ hk)]
    gcongr; exact Nat.le_succ k
  have hdiff : ((gridTime a b n (k + 1) - gridTime a b n k : ℝ≥0) : ℝ) =
      ((b : ℝ) - (a : ℝ)) / (n + 1) := by
    rw [NNReal.coe_sub hk_mono, gridTime_eq_of_le hab (Nat.le_succ_of_le hk),
      gridTime_eq_of_le hab (Nat.succ_le_succ hk)]; push_cast [hab]; ring
  rw [← hdiff, ← NNReal.coe_sub hs.1.le]; exact_mod_cast tsub_le_tsub_right hs.2 _

private lemma exists_le_gridTime (a b : ℝ≥0) (n : ℕ) (s : ℝ≥0) :
    ∃ m, min s b ≤ gridTime a b n (m + 1) :=
  ⟨n, by rw [gridTime_succ_self a b n]; exact min_le_right s b⟩

private noncomputable def gridIdx (a b : ℝ≥0) (n : ℕ) (s : ℝ≥0) : ℕ := by
  classical exact Nat.find (exists_le_gridTime a b n s)

private lemma gridIdx_le (a b : ℝ≥0) (n : ℕ) (s : ℝ≥0) : gridIdx a b n s ≤ n := by
  classical
  exact Nat.find_le (n := n) (by rw [gridTime_succ_self a b n]; exact min_le_right s b)

private lemma mem_gridInterval_gridIdx {a b : ℝ≥0} (_hab : a < b) (n : ℕ)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc a b) :
    s ∈ Set.Ioc (gridTime a b n (gridIdx a b n s)) (gridTime a b n (gridIdx a b n s + 1)) := by
  classical dsimp [gridIdx]
  refine ⟨?_, le_trans (le_min le_rfl hs.2) (Nat.find_spec (exists_le_gridTime a b n s))⟩
  cases hk : Nat.find (exists_le_gridTime a b n s) with
  | zero => simpa [gridTime, hk] using hs.1
  | succ m =>
      have hlt : m < Nat.find (exists_le_gridTime a b n s) := hk.symm ▸ Nat.lt_succ_self m
      exact lt_of_not_ge fun h ↦ Nat.find_min _ hlt (le_trans (min_le_left s b) h)

private lemma gridIdx_eq_iff {a b : ℝ≥0} (hab : a < b) (n : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc a b)
    {k : ℕ} (hk : k ≤ n) :
    gridIdx a b n s = k ↔ s ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) := by
  refine ⟨fun h ↦ h ▸ mem_gridInterval_gridIdx hab n hs, fun hmem ↦ ?_⟩
  have hj := gridIdx_le a b n s; have hjmem := mem_gridInterval_gridIdx hab n hs
  by_contra hne; have hmono := (gridTime_strictMono hab n).monotoneOn
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact absurd (hjmem.2.trans (hmono (Nat.succ_le_succ hj) (Nat.le_succ_of_le hk) hjk))
      hmem.1.not_ge
  · exact absurd (hmem.2.trans (hmono (Nat.succ_le_succ hk) (Nat.le_succ_of_le hj) hkj))
      hjmem.1.not_ge

private noncomputable def stepApproxFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ∈ Set.Ioc a b then Classical.choose
    (X.2 ⟨gridTime a b n (gridIdx a b n s), gridTime_mem_Icc hab n (gridIdx a b n s)⟩) ω
  else 0

private lemma stepApproxFun_eq_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a < b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    stepApproxFun hab.le X n s ω = ∑ k ∈ Finset.range (n + 1),
      if s ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
        Classical.choose (X.2 ⟨gridTime a b n k, gridTime_mem_Icc hab.le n k⟩) ω else 0 := by
  dsimp [stepApproxFun]; split_ifs with hs
  · let k := gridIdx a b n s
    have hk_mem : k ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (gridIdx_le a b n s))
    symm; rw [Finset.sum_eq_single k]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_gridInterval_gridIdx hab n hs) h
    · intro j hj hjk; exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hjk
        ((gridIdx_eq_iff hab n hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mpr hmem).symm)
    · exact fun hk' ↦ absurd hk_mem hk'
  · symm; refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hmem ↦ False.elim (hs
      ⟨(gridTime_mem_Icc hab.le n k).1.trans_lt hmem.1,
        hmem.2.trans (gridTime_mem_Icc hab.le n (k + 1)).2⟩)

private lemma isStronglyPredictable_stepApproxFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) :
    IsStronglyPredictable ℱ (stepApproxFun hab X n) := by
  classical by_cases hlt : a < b
  · rw [show stepApproxFun hab X n = fun s ω ↦ ∑ k ∈ Finset.range (n + 1),
        if s ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
          Classical.choose (X.2 ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩) ω else 0 from
      funext fun s ↦ funext fun ω ↦ stepApproxFun_eq_sum hlt X n s ω]
    have hrec : ∀ s : Finset ℕ, (∀ k ∈ s, IsStronglyPredictable ℱ
        (fun u ω ↦ if u ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
          Classical.choose (X.2 ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩) ω else 0)) →
        IsStronglyPredictable ℱ (fun u ω ↦ ∑ k ∈ s,
          if u ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
            Classical.choose (X.2 ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩) ω else 0) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
          intro _
          exact (stronglyMeasurable_zero : StronglyMeasurable[ℱ.predictable] (0 : ℝ≥0 × Ω → ℝ))
      | insert k s hks ih =>
          intro hs; simpa [Finset.sum_insert hks] using
            (hs k (Finset.mem_insert_self k s)).add
              (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    exact hrec (Finset.range (n + 1)) fun k _ ↦ isStronglyPredictable_indicator_Ioc
      (Classical.choose_spec (X.2 ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩)).1
  · rw [show stepApproxFun hab X n = 0 from funext fun s ↦ funext fun ω ↦ by
      dsimp [stepApproxFun]; split_ifs with hs <;> [exact absurd (hs.1.trans_le hs.2) hlt; rfl]]
    exact (stronglyMeasurable_zero : StronglyMeasurable[ℱ.predictable] (0 : ℝ≥0 × Ω → ℝ))

private lemma memLp_stepApproxFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) :
    MemLp (Function.uncurry (stepApproxFun hab X n)) 2 (prodIntervalMeasure P a b) := by
  by_cases hP : SFinite P
  · by_cases hlt : a < b
    · have hterm : ∀ k ∈ Finset.range (n + 1), MemLp (fun p : ℝ≥0 × Ω ↦
          if p.1 ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
            Classical.choose (X.2 ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩) p.2
          else 0) 2 (prodIntervalMeasure P a b) := fun k _ ↦ by
        let pt : Set.Icc a b := ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩
        have hg_mem : MemLp (Classical.choose (X.2 pt)) 2 P :=
          (Lp.memLp (X pt)).ae_eq (Classical.choose_spec (X.2 pt)).2
        rw [show (fun p : ℝ≥0 × Ω ↦
            if p.1 ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
              Classical.choose (X.2 pt) p.2 else 0) =
            (Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) ×ˢ (Set.univ : Set Ω)).indicator
              (fun p : ℝ≥0 × Ω ↦ Classical.choose (X.2 pt) p.2) from by
          ext ⟨s, ω⟩
          by_cases hs : s ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) <;> simp [hs]]
        exact (hg_mem.comp_snd (timeIntervalMeasure a b)).indicator
          (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet
      rw [show Function.uncurry (stepApproxFun hab X n) = fun p : ℝ≥0 × Ω ↦
          ∑ k ∈ Finset.range (n + 1),
            if p.1 ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
              Classical.choose (X.2 ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩) p.2
            else 0 from by ext ⟨s, ω⟩; exact stepApproxFun_eq_sum hlt X n s ω]
      exact memLp_finsetSum _ hterm
    · rw [prodIntervalMeasure_of_le P (not_lt.mp hlt)]; exact memLp_measure_zero
  · rw [prodIntervalMeasure_def, Measure.prod_eq_zero_of_not_sfinite hP]; exact memLp_measure_zero

private noncomputable def stepApproxL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) : L2Adapted ℱ P a b :=
  L2Adapted.mkOfPredictable (stepApproxFun hab X n)
    (isStronglyPredictable_stepApproxFun hab X n) (memLp_stepApproxFun hab X n)

private lemma stepApproxFun_eval_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc a b) :
    stepApproxFun hab X n s =ᵐ[P] (X ⟨gridTime a b n (gridIdx a b n s),
      gridTime_mem_Icc hab n (gridIdx a b n s)⟩ : Ω → ℝ) := by
  rw [show stepApproxFun hab X n s = Classical.choose (X.2 ⟨gridTime a b n (gridIdx a b n s),
      gridTime_mem_Icc hab n (gridIdx a b n s)⟩) from
    funext fun ω ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
  exact (Classical.choose_spec (X.2 ⟨gridTime a b n (gridIdx a b n s),
    gridTime_mem_Icc hab n (gridIdx a b n s)⟩)).2.symm

private lemma norm_stepApproxL2_sub_mkOfPredictable_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) {c : ℝ}
    (hc : ∀ s ∈ Set.Ioc a b,
      (X ⟨gridTime a b n (gridIdx a b n s),
        gridTime_mem_Icc hab n (gridIdx a b n s)⟩ : Ω → ℝ) =ᵐ[P] stepApproxFun hab X n s →
      ∫ ω, (stepApproxFun hab X n s ω - H s ω) ^ 2 ∂P ≤ c ^ 2) :
    ‖stepApproxL2 hab X n - L2Adapted.mkOfPredictable H hH_pred hH_mem‖ ≤
      Real.sqrt ((b : ℝ) - (a : ℝ)) * |c| := by
  have hsp : IsStronglyPredictable ℱ (fun s ω ↦ stepApproxFun hab X n s ω - H s ω) :=
    (isStronglyPredictable_stepApproxFun hab X n).sub hH_pred
  have hmem : MemLp (Function.uncurry fun s ω ↦ stepApproxFun hab X n s ω - H s ω) 2
      (prodIntervalMeasure P a b) := (memLp_stepApproxFun hab X n).sub hH_mem
  have hsub : stepApproxL2 hab X n - L2Adapted.mkOfPredictable H hH_pred hH_mem =
      L2Adapted.mkOfPredictable (fun s ω ↦ stepApproxFun hab X n s ω - H s ω) hsp hmem :=
    Subtype.ext (Lp.ext ((Lp.coeFn_sub _ _).trans (((memLp_stepApproxFun hab X n).coeFn_toLp.sub
      hH_mem.coeFn_toLp).trans hmem.coeFn_toLp.symm)))
  have hae_le : ∀ᵐ s ∂timeIntervalMeasure a b,
      (∫ ω, (stepApproxFun hab X n s ω - H s ω) ^ 2 ∂P) ≤ c ^ 2 := by
    rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs ↦ hc s hs (stepApproxFun_eval_ae hab X n hs).symm
  have hsq : ‖stepApproxL2 hab X n - L2Adapted.mkOfPredictable H hH_pred hH_mem‖ ^ 2 ≤
      ((b : ℝ) - (a : ℝ)) * c ^ 2 := by
    rw [hsub, L2Adapted.norm_mkOfPredictable_sq, prodIntervalMeasure_def,
      integral_prod (fun p : ℝ≥0 × Ω ↦ (stepApproxFun hab X n p.1 p.2 - H p.1 p.2) ^ 2)
        hmem.integrable_sq]
    exact (integral_mono_ae hmem.integrable_sq.integral_prod_left
      (integrable_const _) hae_le).trans_eq
      (by rw [integral_const, smul_eq_mul, timeIntervalMeasure_real_univ hab, mul_comm])
  calc ‖stepApproxL2 hab X n - L2Adapted.mkOfPredictable H hH_pred hH_mem‖
      = Real.sqrt (‖stepApproxL2 hab X n - L2Adapted.mkOfPredictable H hH_pred hH_mem‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((b : ℝ) - (a : ℝ)) * c ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((b : ℝ) - (a : ℝ)) * |c| := by
        rw [Real.sqrt_mul (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), Real.sqrt_sq_eq_abs]

private lemma stepApproxL2_sub_lt_of_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0} (hab : a < b)
    (X : L2ContinuousAdapted ℱ P a b) (n : ℕ) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ s ∈ Set.Ioc a b,
      (X ⟨gridTime a b n (gridIdx a b n s),
        gridTime_mem_Icc hab.le n (gridIdx a b n s)⟩ : Ω → ℝ) =ᵐ[P] stepApproxFun hab.le X n s →
      ∫ ω, (stepApproxFun hab.le X n s ω - H s ω) ^ 2 ∂P ≤
        (ε / (2 * Real.sqrt ((b : ℝ) - (a : ℝ)))) ^ 2) :
    ‖stepApproxL2 hab.le X n - L2Adapted.mkOfPredictable H hH_pred hH_mem‖ < ε := by
  have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
  have hε₁ : 0 < ε / (2 * Real.sqrt ((b : ℝ) - (a : ℝ))) := by positivity
  have hmul :
      Real.sqrt ((b : ℝ) - (a : ℝ)) * |ε / (2 * Real.sqrt ((b : ℝ) - (a : ℝ)))| = ε / 2 := by
    rw [abs_of_pos hε₁]; field_simp
  exact (norm_stepApproxL2_sub_mkOfPredictable_le hab.le X n hH_pred hH_mem hc).trans_lt
    (hmul.symm ▸ half_lt_self hε)

private lemma exists_nat_sub_div_lt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (b - a) / (n + 1) < δ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / (b - a) by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
  have h1 : (1 : ℝ) / (n + 1) < δ / (b - a) := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos N)
      (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
  rw [one_div, inv_lt_comm₀ hpos (by positivity), inv_div] at h1
  exact (div_lt_comm₀ hδ hpos).mp h1

private lemma dist_gridTime_gridIdx_lt {a b : ℝ≥0} (hab : a < b) (n : ℕ) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc a b) {δ : ℝ} (hδ : ((b : ℝ) - (a : ℝ)) / (n + 1) < δ) :
    dist (⟨gridTime a b n (gridIdx a b n s),
      gridTime_mem_Icc hab.le n (gridIdx a b n s)⟩ : Set.Icc a b) ⟨s, ⟨hs.1.le, hs.2⟩⟩ < δ := by
  have hmem := mem_gridInterval_gridIdx hab n hs
  have hsub : dist (⟨gridTime a b n (gridIdx a b n s),
      gridTime_mem_Icc hab.le n (gridIdx a b n s)⟩ : Set.Icc a b) ⟨s, ⟨hs.1.le, hs.2⟩⟩ =
      ((s : ℝ) - (gridTime a b n (gridIdx a b n s) : ℝ)) := by
    rw [Subtype.dist_eq, NNReal.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hmem.1.le))]
  exact hsub ▸ (gridTime_sub_le hab.le n (gridIdx_le a b n s) hmem).trans_lt hδ

private lemma exists_stepApprox_modulus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hlt : a < b)
    (X : L2ContinuousAdapted ℱ P a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {s : ℝ≥0} (hs : s ∈ Set.Ioc a b),
      ‖X ⟨gridTime a b n (gridIdx a b n s), gridTime_mem_Icc hlt.le n (gridIdx a b n s)⟩ -
        X ⟨s, ⟨hs.1.le, hs.2⟩⟩‖ ≤ ε / (2 * Real.sqrt ((b : ℝ) - (a : ℝ))) := by
  have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hlt
  have hε₁ : 0 < ε / (2 * Real.sqrt ((b : ℝ) - (a : ℝ))) := by positivity
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (X : C(Set.Icc a b, Lp ℝ 2 P)).continuous) _ hε₁
  obtain ⟨N, hN⟩ := exists_nat_sub_div_lt (NNReal.coe_lt_coe.mpr hlt) hδ
  refine ⟨N, fun n hn s hs ↦ ?_⟩
  simpa [dist_eq_norm] using (hdist (dist_gridTime_gridIdx_lt hlt n hs (hN n hn))).le

private lemma cauchySeq_stepApproxL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) : CauchySeq (stepApproxL2 hab X) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  by_cases hP : SFinite P
  · by_cases hlt : a < b
    · have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hlt
      obtain ⟨N, hN⟩ := exists_stepApprox_modulus hlt X (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      refine stepApproxL2_sub_lt_of_unif hlt X m (isStronglyPredictable_stepApproxFun hab X n)
        (memLp_stepApproxFun hab X n) hε fun s hs hae_m ↦ ?_
      let pm : Set.Icc a b :=
        ⟨gridTime a b m (gridIdx a b m s), gridTime_mem_Icc hab m (gridIdx a b m s)⟩
      let pn : Set.Icc a b :=
        ⟨gridTime a b n (gridIdx a b n s), gridTime_mem_Icc hab n (gridIdx a b n s)⟩
      let ps : Set.Icc a b := ⟨s, ⟨hs.1.le, hs.2⟩⟩
      rw [norm_lp_sub_sq_eq hae_m.symm (stepApproxFun_eval_ae hab X n hs)]
      have hle : ‖X pm - X pn‖ ≤ ε / (2 * Real.sqrt ((b : ℝ) - (a : ℝ))) := calc
        ‖X pm - X pn‖ ≤ ‖X pm - X ps‖ + ‖X pn - X ps‖ := by
          rw [norm_sub_rev (X pn) (X ps)]
          exact norm_sub_le_norm_sub_add_norm_sub (X pm) (X ps) (X pn)
        _ ≤ (ε / 2) / (2 * Real.sqrt ((b : ℝ) - (a : ℝ))) +
            (ε / 2) / (2 * Real.sqrt ((b : ℝ) - (a : ℝ))) := add_le_add (hN m hm hs) (hN n hn hs)
        _ = ε / (2 * Real.sqrt ((b : ℝ) - (a : ℝ))) := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · exact ⟨0, fun m _ n _ ↦ by
        simpa [@Subsingleton.elim _ (subsingleton_L2Adapted_of_measure_zero
          (prodIntervalMeasure_of_le P (not_lt.mp hlt))) (stepApproxL2 hab X m)
          (stepApproxL2 hab X n)] using hε⟩
  · exact ⟨0, fun m _ n _ ↦ by
      simpa [@Subsingleton.elim _ (subsingleton_L2Adapted_of_not_sfinite hP a b)
        (stepApproxL2 hab X m) (stepApproxL2 hab X n)] using hε⟩

private noncomputable def toL2AdaptedFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (X : L2ContinuousAdapted ℱ P a b) : L2Adapted ℱ P a b := by
  classical exact if hab : a ≤ b then limUnder atTop (stepApproxL2 hab X) else 0

private lemma toL2AdaptedFun_of_not_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : ¬ a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) : toL2AdaptedFun X = 0 := by
  classical dsimp [toL2AdaptedFun]; split_ifs; rfl

private lemma tendsto_stepApproxL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) :
    Tendsto (stepApproxL2 hab X) atTop (𝓝 (toL2AdaptedFun X)) := by
  classical
  rw [show toL2AdaptedFun X = limUnder atTop (stepApproxL2 hab X) from by
    dsimp [toL2AdaptedFun]; split_ifs; rfl]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_stepApproxL2 hab X))

private lemma stepApproxL2_eq_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0} (hab : a ≤ b)
    (Z : L2ContinuousAdapted ℱ P a b) (n : ℕ)
    {f : Lp ℝ 2 (prodIntervalMeasure P a b)} {g : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g)
    (hg_ae : Function.uncurry g =ᵐ[prodIntervalMeasure P a b] f)
    (hZ : ∀ s ∈ Set.Ioc a b,
      (Z ⟨gridTime a b n (gridIdx a b n s),
        gridTime_mem_Icc hab n (gridIdx a b n s)⟩ : Ω → ℝ) =ᵐ[P] g s) :
    (stepApproxL2 hab Z n : Lp ℝ 2 (prodIntervalMeasure P a b)) = f := by
  apply Lp.ext
  refine (memLp_stepApproxFun hab Z n).coeFn_toLp.trans (EventuallyEq.trans ?_ hg_ae)
  have hset : MeasurableSet {p : ℝ≥0 × Ω |
      Function.uncurry (stepApproxFun hab Z n) p = Function.uncurry g p} :=
    measurableSet_eq_fun ((isStronglyPredictable_stepApproxFun hab Z n).measurable.mono
      ℱ.predictable_le_prod le_rfl) (hg_pred.measurable.mono ℱ.predictable_le_prod le_rfl)
  change ∀ᵐ p ∂(timeIntervalMeasure a b).prod P,
    Function.uncurry (stepApproxFun hab Z n) p = Function.uncurry g p
  rw [Measure.ae_prod_iff_ae_ae hset, timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun s hs ↦ (stepApproxFun_eval_ae hab Z n hs).trans (hZ s hs)

/-- Continuous linear embedding of `L2ContinuousAdapted ℱ P a b` into `L2Adapted ℱ P a b`. -/
noncomputable def toL2Adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} :
    L2ContinuousAdapted ℱ P a b →L[ℝ] L2Adapted ℱ P a b := by
  refine LinearMap.mkContinuous { toFun := toL2AdaptedFun, map_add' := ?_, map_smul' := ?_ }
    (Real.sqrt ((b : ℝ) - (a : ℝ))) ?_
  · intro X Y; by_cases hab : a ≤ b
    · have hadd : ∀ n,
          stepApproxL2 hab (X + Y) n = stepApproxL2 hab X n + stepApproxL2 hab Y n := fun n ↦ by
        by_cases hP : SFinite P
        · apply Subtype.ext; refine stepApproxL2_eq_of_ae hab (X + Y) n
            ((isStronglyPredictable_stepApproxFun hab X n).add
              (isStronglyPredictable_stepApproxFun hab Y n))
            ((Lp.coeFn_add (stepApproxL2 hab X n : Lp ℝ 2 (prodIntervalMeasure P a b))
              (stepApproxL2 hab Y n : Lp ℝ 2 (prodIntervalMeasure P a b))).trans
              ((memLp_stepApproxFun hab X n).coeFn_toLp.add
                (memLp_stepApproxFun hab Y n).coeFn_toLp)).symm fun s hs ↦ ?_
          let pt : Set.Icc a b :=
            ⟨gridTime a b n (gridIdx a b n s), gridTime_mem_Icc hab n (gridIdx a b n s)⟩
          filter_upwards [stepApproxFun_eval_ae hab X n hs,
            stepApproxFun_eval_ae hab Y n hs, Lp.coeFn_add (X pt) (Y pt)] with ω hx hy hadd
          have hpt : ((X + Y : L2ContinuousAdapted ℱ P a b) pt) = X pt + Y pt := rfl
          rw [hpt, hadd, Pi.add_apply, hx, hy]
        · exact @Subsingleton.elim _ (subsingleton_L2Adapted_of_not_sfinite hP a b) _ _
      exact tendsto_nhds_unique
        (show Tendsto (fun n ↦ stepApproxL2 hab X n + stepApproxL2 hab Y n) atTop
          (𝓝 (toL2AdaptedFun (X + Y))) from (funext hadd) ▸ tendsto_stepApproxL2 hab (X + Y))
        ((tendsto_stepApproxL2 hab X).add (tendsto_stepApproxL2 hab Y))
    · rw [toL2AdaptedFun_of_not_le hab, toL2AdaptedFun_of_not_le hab,
        toL2AdaptedFun_of_not_le hab, add_zero]
  · intro c X; by_cases hab : a ≤ b
    · have hsmul : ∀ n, stepApproxL2 hab (c • X) n = c • stepApproxL2 hab X n := fun n ↦ by
        by_cases hP : SFinite P
        · have hae_c : (fun p : ℝ≥0 × Ω ↦
              c * (stepApproxL2 hab X n : Lp ℝ 2 (prodIntervalMeasure P a b)) p) =ᵐ[
              prodIntervalMeasure P a b]
              Function.uncurry (fun t ω ↦ c * stepApproxFun hab X n t ω) := by
            filter_upwards [(memLp_stepApproxFun hab X n).coeFn_toLp] with ⟨t, ω⟩ h
            change c * ((memLp_stepApproxFun hab X n).toLp
              (Function.uncurry (stepApproxFun hab X n)) (t, ω)) = c * stepApproxFun hab X n t ω
            rw [h, Function.uncurry_apply_pair]
          apply Subtype.ext; refine stepApproxL2_eq_of_ae hab (c • X) n
            ((isStronglyPredictable_stepApproxFun hab X n).const_mul c)
            ((Lp.coeFn_smul c (stepApproxL2 hab X n : Lp ℝ 2 (prodIntervalMeasure P a b))).trans
              hae_c).symm fun s hs ↦ ?_
          let pt : Set.Icc a b :=
            ⟨gridTime a b n (gridIdx a b n s), gridTime_mem_Icc hab n (gridIdx a b n s)⟩
          filter_upwards [stepApproxFun_eval_ae hab X n hs,
            Lp.coeFn_smul c (X pt)] with ω hx hsmul
          have hpt : ((c • X : L2ContinuousAdapted ℱ P a b) pt) = c • X pt := rfl
          rw [hpt, hsmul, Pi.smul_apply, smul_eq_mul, hx]
        · exact @Subsingleton.elim _ (subsingleton_L2Adapted_of_not_sfinite hP a b) _ _
      exact tendsto_nhds_unique
        (show Tendsto (fun n ↦ c • stepApproxL2 hab X n) atTop
          (𝓝 (toL2AdaptedFun (c • X))) from (funext hsmul) ▸ tendsto_stepApproxL2 hab (c • X))
        ((tendsto_stepApproxL2 hab X).const_smul c)
    · rw [toL2AdaptedFun_of_not_le hab, toL2AdaptedFun_of_not_le hab, smul_zero]
  · intro X; by_cases hab : a ≤ b
    · have hstep_le : ∀ n, ‖stepApproxL2 hab X n‖ ≤ Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖X‖ := by
        intro n; by_cases hP : SFinite P
        · have h0p : IsStronglyPredictable ℱ (0 : ℝ≥0 → Ω → ℝ) :=
            (stronglyMeasurable_zero : StronglyMeasurable[ℱ.predictable] (0 : ℝ≥0 × Ω → ℝ))
          have h0 : L2Adapted.mkOfPredictable (0 : ℝ≥0 → Ω → ℝ) h0p MemLp.zero = 0 :=
            Subtype.ext (Lp.ext (MemLp.zero.coeFn_toLp.trans
              (Lp.coeFn_zero ℝ 2 (prodIntervalMeasure P a b)).symm))
          have hle := norm_stepApproxL2_sub_mkOfPredictable_le hab X n h0p MemLp.zero (c := ‖X‖)
            fun s _ hae ↦ by
              let pt : Set.Icc a b :=
                ⟨gridTime a b n (gridIdx a b n s), gridTime_mem_Icc hab n (gridIdx a b n s)⟩
              have heq : (∫ ω, (stepApproxFun hab X n s ω -
                  (0 : ℝ≥0 → Ω → ℝ) s ω) ^ 2 ∂P) = ‖X pt‖ ^ 2 := by
                rw [← Lp.integral_norm_sq_eq_norm_sq (X pt)]
                refine integral_congr_ae (hae.mono fun ω hω ↦ ?_)
                change (stepApproxFun hab X n s ω - 0) ^ 2 = ‖(X pt : Lp ℝ 2 P) ω‖ ^ 2
                rw [sub_zero, ← hω, Real.norm_eq_abs, sq_abs]
              rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (X.norm_apply_le pt) 2
          rwa [h0, sub_zero, abs_of_nonneg (norm_nonneg _)] at hle
        · have h0 : stepApproxL2 hab X n = 0 :=
            @Subsingleton.elim _ (subsingleton_L2Adapted_of_not_sfinite hP a b) _ _
          simp only [h0, norm_zero]; positivity
      exact le_of_tendsto (tendsto_stepApproxL2 hab X).norm (Eventually.of_forall hstep_le)
    · change ‖toL2AdaptedFun X‖ ≤ _; rw [toL2AdaptedFun_of_not_le hab, norm_zero]; positivity

/-- Norm bound for `toL2Adapted X` when `a ≤ b`. -/
theorem norm_toL2Adapted_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} (_hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) :
    ‖toL2Adapted X‖ ≤ Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖X‖ :=
  (toL2Adapted.le_opNorm X).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg _))

/-- Identification of `toL2Adapted X` with `L2Adapted.mkOfPredictable H` when `H` is a strongly
predictable `L²` process agreeing `P`-a.e. with `X t` for every `t ∈ (a, b]`. -/
theorem toL2Adapted_eq_mkOfPredictable_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (X : L2ContinuousAdapted ℱ P a b) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b))
    (hH_ae : ∀ t : Set.Icc a b, t.1 ∈ Set.Ioc a b → (X t : Ω → ℝ) =ᵐ[P] H t.1) :
    toL2Adapted X = L2Adapted.mkOfPredictable H hH_pred hH_mem := by
  change toL2AdaptedFun X = _
  by_cases hab : a ≤ b
  · by_cases hP : SFinite P
    · by_cases hlt : a < b
      · refine tendsto_nhds_unique (tendsto_stepApproxL2 hab X) ?_
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_stepApprox_modulus hlt X hε
        refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
        refine stepApproxL2_sub_lt_of_unif hlt X n hH_pred hH_mem hε fun s hs hae ↦ ?_
        rw [norm_lp_sub_sq_eq hae.symm (hH_ae ⟨s, ⟨hs.1.le, hs.2⟩⟩ hs).symm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hN n hn hs) 2
      · exact @Subsingleton.elim _ (subsingleton_L2Adapted_of_measure_zero
          (prodIntervalMeasure_of_le P (not_lt.mp hlt))) _ _
    · exact @Subsingleton.elim _ (subsingleton_L2Adapted_of_not_sfinite hP a b) _ _
  · exact @Subsingleton.elim _ (subsingleton_L2Adapted_of_measure_zero
      (prodIntervalMeasure_of_le P (not_le.mp hab).le)) _ _

/-- Identification of `toL2Adapted X` with `L2Adapted.mkOfPredictable H` when `H` is a strongly
predictable `L²` process agreeing `P`-a.e. with `X t` for every `t : Set.Icc a b`. -/
theorem toL2Adapted_eq_mkOfPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (X : L2ContinuousAdapted ℱ P a b) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b))
    (hH_ae : ∀ t : Set.Icc a b, (X t : Ω → ℝ) =ᵐ[P] H t.1) :
    toL2Adapted X = L2Adapted.mkOfPredictable H hH_pred hH_mem :=
  toL2Adapted_eq_mkOfPredictable_Ioc X hH_pred hH_mem fun t _ ↦ hH_ae t

/-- Weighted time-integral identity for `toL2Adapted X` over `(a, t] × Ω`: for any bounded
measurable weight `w : ℝ≥0 → ℝ` and `t ∈ [a, b]`, the `(a, t] × Ω` product integral of
`w s * ((toL2Adapted X).rep s ω) ^ 2` equals
`∫ s, w s * ‖X (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t)`. -/
theorem integral_mul_sq_toL2Adapted_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) {t : Set.Icc a b} {w : ℝ≥0 → ℝ}
    (hw_meas : Measurable w) {M : ℝ} (hw_bdd : ∀ s, |w s| ≤ M) :
    (∫ p : ℝ≥0 × Ω, w p.1 * ((toL2Adapted X).rep p.1 p.2) ^ 2
        ∂(prodIntervalMeasure P a t.1)) =
      ∫ s : ℝ≥0, w s * ‖X (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1) := by
  by_cases hlt : a < b
  · have hM : 0 ≤ M := (abs_nonneg _).trans (hw_bdd a)
    let μ := prodIntervalMeasure P a b
    let μt := prodIntervalMeasure P a t.1
    let indT : ℝ≥0 × Ω → ℝ := (Set.Ioc a t.1 ×ˢ (Set.univ : Set Ω)).indicator (fun p ↦ w p.1)
    have hind_meas : Measurable indT :=
      (hw_meas.comp measurable_fst).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    have hind_bdd : ∀ p, |indT p| ≤ M := fun ⟨s, ω⟩ ↦ by
      by_cases hs : s ∈ Set.Ioc a t.1 <;> simp [indT, hs, hw_bdd s, hM]
    have hprod_eq : ∀ H : ℝ≥0 → Ω → ℝ,
        ((_H_mem : MemLp (Function.uncurry H) 2 μ) →
          (∫ p : ℝ≥0 × Ω, w p.1 * (H p.1 p.2) ^ 2 ∂μt) =
            ∫ p : ℝ≥0 × Ω, indT p * (H p.1 p.2) ^ 2 ∂μ) := fun H _ ↦ by
      have hind2 : (fun p : ℝ≥0 × Ω ↦ indT p * (H p.1 p.2) ^ 2) =
          (Set.Ioc a t.1 ×ˢ (Set.univ : Set Ω)).indicator (fun p ↦ w p.1 * (H p.1 p.2) ^ 2) := by
        ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc a t.1 <;> simp [indT, hs]
      dsimp only [μ, μt]
      rw [hind2, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
        prodIntervalMeasure_def P a b, prodIntervalMeasure_def P a t.1,
        ← Measure.restrict_prod_eq_prod_univ, timeIntervalMeasure_def a b,
        Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc, max_eq_left le_rfl,
        min_eq_left t.2.2, ← timeIntervalMeasure_def]
    have hlim_step : Tendsto (fun n ↦ ∫ p : ℝ≥0 × Ω,
        w p.1 * ((stepApproxFun hab X n p.1 p.2) ^ 2) ∂μt) atTop
        (𝓝 (∫ p : ℝ≥0 × Ω, w p.1 * ((toL2Adapted X).rep p.1 p.2) ^ 2 ∂μt)) := by
      have hLHS : ∀ n, (∫ p : ℝ≥0 × Ω, w p.1 * ((stepApproxFun hab X n p.1 p.2) ^ 2) ∂μt) =
          ∫ p : ℝ≥0 × Ω, indT p * ((stepApproxFun hab X n p.1 p.2) ^ 2) ∂μ :=
        fun n ↦ hprod_eq _ (memLp_stepApproxFun hab X n)
      have hRHS : (∫ p : ℝ≥0 × Ω, w p.1 * ((toL2Adapted X).rep p.1 p.2) ^ 2 ∂μt) =
          ∫ p : ℝ≥0 × Ω, indT p * ((toL2Adapted X).rep p.1 p.2) ^ 2 ∂μ :=
        hprod_eq _ (toL2Adapted X).memLp_rep
      simp_rw [hLHS, hRHS]
      have htend : Tendsto (stepApproxL2 hab X) atTop (𝓝 (toL2Adapted X)) :=
        tendsto_stepApproxL2 hab X
      have hbound_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
          ‖(stepApproxL2 hab X n : Lp ℝ 2 μ) + (toL2Adapted X : Lp ℝ 2 μ)‖ ≤ C := by
        obtain ⟨C₀, hC₀⟩ := htend.norm.bddAbove_range
        have hC₀_n : ∀ n, ‖stepApproxL2 hab X n‖ ≤ C₀ := fun n ↦ hC₀ (Set.mem_range_self n)
        refine ⟨C₀ + ‖(toL2Adapted X : Lp ℝ 2 μ)‖ + 1, by
          linarith [norm_nonneg (stepApproxL2 hab X 0), hC₀_n 0,
            norm_nonneg (toL2Adapted X : Lp ℝ 2 μ)], fun n ↦ ?_⟩
        calc ‖(stepApproxL2 hab X n : Lp ℝ 2 μ) + (toL2Adapted X : Lp ℝ 2 μ)‖
            ≤ ‖(stepApproxL2 hab X n : Lp ℝ 2 μ)‖ + ‖(toL2Adapted X : Lp ℝ 2 μ)‖ :=
              norm_add_le _ _
          _ ≤ C₀ + ‖(toL2Adapted X : Lp ℝ 2 μ)‖ + 1 := by
              have hle : ‖(stepApproxL2 hab X n : Lp ℝ 2 μ)‖ ≤ C₀ := hC₀_n n
              linarith
      obtain ⟨C, hC0, hC⟩ := hbound_norm
      have hdiff_bound : ∀ n, ‖(∫ p, indT p * (stepApproxFun hab X n p.1 p.2) ^ 2 ∂μ) -
          ∫ p, indT p * ((toL2Adapted X).rep p.1 p.2) ^ 2 ∂μ‖ ≤
          M * C * ‖stepApproxL2 hab X n - toL2Adapted X‖ := fun n ↦ by
        let fn : Lp ℝ 2 μ := stepApproxL2 hab X n
        let f : Lp ℝ 2 μ := toL2Adapted X
        have hmul_int : ∀ (g : Lp ℝ 2 μ) (H : ℝ≥0 → Ω → ℝ),
            Function.uncurry H =ᵐ[μ] (g : Lp ℝ 2 μ) →
            MemLp (Function.uncurry H) 2 μ →
            Integrable (fun p ↦ indT p * (H p.1 p.2) ^ 2) μ := fun _ _ _ hHm ↦
          hHm.integrable_sq.bdd_mul hind_meas.aestronglyMeasurable
            (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hind_bdd p)
        have hi1 := hmul_int fn (stepApproxFun hab X n)
          (memLp_stepApproxFun hab X n).coeFn_toLp.symm (memLp_stepApproxFun hab X n)
        have hi2 := hmul_int f (toL2Adapted X).rep (toL2Adapted X).ae_eq_rep
          (toL2Adapted X).memLp_rep
        rw [← integral_sub hi1 hi2]
        have hae_sub : (fun p : ℝ≥0 × Ω ↦ indT p * (stepApproxFun hab X n p.1 p.2) ^ 2 -
            indT p * ((toL2Adapted X).rep p.1 p.2) ^ 2) =ᵐ[μ] fun p ↦
            indT p * (((fn - f : Lp ℝ 2 μ) p) * ((fn + f : Lp ℝ 2 μ) p)) := by
          filter_upwards [(memLp_stepApproxFun hab X n).coeFn_toLp, (toL2Adapted X).ae_eq_rep,
            Lp.coeFn_sub fn f, Lp.coeFn_add fn f] with p h1 h2 hsub hadd
          have hfn' : stepApproxFun hab X n p.1 p.2 = (fn : Lp ℝ 2 μ) p := h1.symm
          have hf' : (toL2Adapted X).rep p.1 p.2 = (f : Lp ℝ 2 μ) p := h2
          rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, hfn', hf']; ring
        rw [integral_congr_ae hae_sub]
        have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦
            ‖(fn - f : Lp ℝ 2 μ) p‖ * ‖(fn + f : Lp ℝ 2 μ) p‖) μ :=
          ((Lp.memLp (fn - f)).norm).integrable_mul ((Lp.memLp (fn + f)).norm)
        have hcs : ∫ p, ‖(fn - f : Lp ℝ 2 μ) p‖ * ‖(fn + f : Lp ℝ 2 μ) p‖ ∂μ ≤
            ‖fn - f‖ * ‖fn + f‖ := by
          have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
            ((Lp.memLp (fn - f)).norm) ((Lp.memLp (fn + f)).norm)
          have hl1 : ∫ p, ‖(fn - f : Lp ℝ 2 μ) p‖ ^ 2 ∂μ = ‖fn - f‖ ^ 2 := by
            simpa using Lp.integral_norm_sq_eq_norm_sq (fn - f)
          have hl2 : ∫ p, ‖(fn + f : Lp ℝ 2 μ) p‖ ^ 2 ∂μ = ‖fn + f‖ ^ 2 := by
            simpa using Lp.integral_norm_sq_eq_norm_sq (fn + f)
          rw [hl1, hl2] at hcs_sq
          have hnn : 0 ≤ ∫ p, ‖(fn - f : Lp ℝ 2 μ) p‖ * ‖(fn + f : Lp ℝ 2 μ) p‖ ∂μ :=
            integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
          rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_pow]
          exact Real.sqrt_le_sqrt hcs_sq
        calc ‖∫ p, indT p * (((fn - f : Lp ℝ 2 μ) p) * ((fn + f : Lp ℝ 2 μ) p)) ∂μ‖
            ≤ ∫ p, ‖indT p * (((fn - f : Lp ℝ 2 μ) p) * ((fn + f : Lp ℝ 2 μ) p))‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ p, M * (‖(fn - f : Lp ℝ 2 μ) p‖ * ‖(fn + f : Lp ℝ 2 μ) p‖) ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hprod_int.const_mul M) (Eventually.of_forall fun p ↦ ?_)
              dsimp only; rw [norm_mul, norm_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hind_bdd p)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = M * ∫ p, ‖(fn - f : Lp ℝ 2 μ) p‖ * ‖(fn + f : Lp ℝ 2 μ) p‖ ∂μ :=
              integral_const_mul _ _
          _ ≤ M * (‖fn - f‖ * ‖fn + f‖) := mul_le_mul_of_nonneg_left hcs hM
          _ ≤ M * (‖fn - f‖ * C) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)) hM
          _ = M * C * ‖stepApproxL2 hab X n - toL2Adapted X‖ := by
              rw [show ‖fn - f‖ = ‖stepApproxL2 hab X n - toL2Adapted X‖ from rfl]; ring
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        hdiff_bound ?_)
      have h0 : Tendsto (fun n ↦ ‖stepApproxL2 hab X n - toL2Adapted X‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp htend
      simpa using h0.const_mul (M * C)
    have hstep_val : ∀ n, (∫ p : ℝ≥0 × Ω, w p.1 * ((stepApproxFun hab X n p.1 p.2) ^ 2) ∂μt) =
        ∫ s : ℝ≥0, w s * ‖X ⟨gridTime a b n (gridIdx a b n s),
          gridTime_mem_Icc hab n (gridIdx a b n s)⟩‖ ^ 2 ∂(timeIntervalMeasure a t.1) := fun n ↦ by
      have hmem_t : MemLp (Function.uncurry (stepApproxFun hab X n)) 2 μt :=
        (memLp_stepApproxFun hab X n).mono_measure (prodIntervalMeasure_mono_right P t.2.2)
      have hint_mul : Integrable (fun p : ℝ≥0 × Ω ↦
          w p.1 * ((stepApproxFun hab X n p.1 p.2) ^ 2)) μt :=
        hmem_t.integrable_sq.bdd_mul (hw_meas.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hw_bdd p.1)
      dsimp only [μt] at hint_mul ⊢
      rw [prodIntervalMeasure_def, integral_prod _ hint_mul]
      refine integral_congr_ae ?_
      rw [EventuallyEq, timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hsab : s ∈ Set.Ioc a b := ⟨hs.1, hs.2.trans t.2.2⟩
      dsimp only; rw [integral_const_mul]
      congr 1
      let pt : Set.Icc a b :=
        ⟨gridTime a b n (gridIdx a b n s), gridTime_mem_Icc hab n (gridIdx a b n s)⟩
      rw [← Lp.integral_norm_sq_eq_norm_sq (X pt)]
      refine integral_congr_ae ((stepApproxFun_eval_ae hab X n hsab).mono fun ω hω ↦ ?_)
      dsimp only at hω ⊢; rw [hω, Real.norm_eq_abs, sq_abs]
    have hcont_norm : Continuous (fun u : Set.Icc a b ↦ ‖X u‖ ^ 2) :=
      (continuous_norm.comp X.1.continuous).pow 2
    have hlim_rhs : Tendsto (fun n ↦ ∫ s : ℝ≥0, w s * ‖X ⟨gridTime a b n (gridIdx a b n s),
          gridTime_mem_Icc hab n (gridIdx a b n s)⟩‖ ^ 2 ∂(timeIntervalMeasure a t.1)) atTop
        (𝓝 (∫ s : ℝ≥0, w s * ‖X (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1))) := by
      have hdom_int : Integrable (fun _ : ℝ≥0 ↦ M * ‖X‖ ^ 2) (timeIntervalMeasure a t.1) :=
        integrable_const _
      have hae_meas_Ioc : ∀ᵐ s ∂(timeIntervalMeasure a t.1), s ∈ Set.Ioc a b := by
        rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans t.2.2⟩
      have hmeas_n : ∀ n, AEStronglyMeasurable (fun s : ℝ≥0 ↦ w s * ‖X ⟨gridTime a b n
          (gridIdx a b n s), gridTime_mem_Icc hab n (gridIdx a b n s)⟩‖ ^ 2)
          (timeIntervalMeasure a t.1) := fun n ↦ by
        let g_step : ℝ≥0 → ℝ := fun s ↦ ∑ k ∈ Finset.range (n + 1),
          if s ∈ Set.Ioc (gridTime a b n k) (gridTime a b n (k + 1)) then
            ‖X ⟨gridTime a b n k, gridTime_mem_Icc hab n k⟩‖ ^ 2 else 0
        have hg_meas : Measurable g_step := Finset.measurable_sum _ fun k _ ↦
          Measurable.ite measurableSet_Ioc measurable_const measurable_const
        refine ((hw_meas.mul hg_meas).aestronglyMeasurable).congr ?_
        filter_upwards [hae_meas_Ioc] with s hs
        change w s * g_step s = w s * ‖X ⟨gridTime a b n (gridIdx a b n s),
          gridTime_mem_Icc hab n (gridIdx a b n s)⟩‖ ^ 2
        congr 1; dsimp only [g_step]
        refine (Finset.sum_eq_single (gridIdx a b n s) ?_ ?_).trans (ite_eq_left_iff.mpr fun h ↦
          absurd (mem_gridInterval_gridIdx hlt n hs) h)
        · intro j hj hjk; exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hjk
            ((gridIdx_eq_iff hlt n hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mpr hmem).symm)
        · intro hk'; exact False.elim (hk' (Finset.mem_range.mpr
            (Nat.lt_succ_of_le (gridIdx_le a b n s))))
      have hbound_n : ∀ n, ∀ᵐ s ∂(timeIntervalMeasure a t.1),
          ‖w s * ‖X ⟨gridTime a b n (gridIdx a b n s),
            gridTime_mem_Icc hab n (gridIdx a b n s)⟩‖ ^ 2‖ ≤ M * ‖X‖ ^ 2 := fun n ↦
        Eventually.of_forall fun s ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul (hw_bdd s) (pow_le_pow_left₀ (norm_nonneg _)
            (X.norm_apply_le _) 2) (sq_nonneg _) hM
      have hlim_ae : ∀ᵐ s ∂(timeIntervalMeasure a t.1),
          Tendsto (fun n ↦ w s * ‖X ⟨gridTime a b n (gridIdx a b n s),
            gridTime_mem_Icc hab n (gridIdx a b n s)⟩‖ ^ 2) atTop
            (𝓝 (w s * ‖X (Set.projIcc a b hab s)‖ ^ 2)) := by
        filter_upwards [hae_meas_Ioc] with s hs
        have hgrid_tendsto : Tendsto (fun n ↦ (⟨gridTime a b n (gridIdx a b n s),
            gridTime_mem_Icc hab n (gridIdx a b n s)⟩ : Set.Icc a b)) atTop
            (𝓝 (Set.projIcc a b hab s)) := by
          have hsub : ∀ n, dist (⟨gridTime a b n (gridIdx a b n s),
              gridTime_mem_Icc hab n (gridIdx a b n s)⟩ : Set.Icc a b)
              (Set.projIcc a b hab s) ≤ ((b : ℝ) - (a : ℝ)) / (n + 1) := fun n ↦ by
            have hproj : Set.projIcc a b hab s = ⟨s, ⟨hs.1.le, hs.2⟩⟩ :=
              Set.projIcc_of_mem hab ⟨hs.1.le, hs.2⟩
            rw [hproj, Subtype.dist_eq, NNReal.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr
                (NNReal.coe_le_coe.mpr (mem_gridInterval_gridIdx hlt n hs).1.le))]
            exact gridTime_sub_le hab n (gridIdx_le a b n s) (mem_gridInterval_gridIdx hlt n hs)
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_sub_div_lt (NNReal.coe_lt_coe.mpr hlt) hε
          exact ⟨N, fun n hn ↦ (hsub n).trans_lt (hN n hn)⟩
        exact tendsto_const_nhds.mul ((hcont_norm.continuousAt.tendsto).comp hgrid_tendsto)
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ M * ‖X‖ ^ 2)
        hmeas_n hdom_int hbound_n hlim_ae
    exact tendsto_nhds_unique hlim_step (by simpa [hstep_val] using hlim_rhs)
  · have h0 : prodIntervalMeasure P a t.1 = 0 :=
      prodIntervalMeasure_of_le P (t.2.2.trans (not_lt.mp hlt))
    have h0' : timeIntervalMeasure a t.1 = 0 :=
      timeIntervalMeasure_of_le (t.2.2.trans (not_lt.mp hlt))
    simp [h0, h0']

/-- Unweighted slice identity for `toL2Adapted X` over `(a, t] × Ω`. -/
theorem integral_sq_toL2Adapted_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ≥0} (hab : a ≤ b)
    (X : L2ContinuousAdapted ℱ P a b) (t : Set.Icc a b) :
    (∫ p : ℝ≥0 × Ω, ((toL2Adapted X).rep p.1 p.2) ^ 2 ∂(prodIntervalMeasure P a t.1)) =
      ∫ s : ℝ≥0, ‖X (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1) := by
  simpa using integral_mul_sq_toL2Adapted_eq hab X (w := fun _ ↦ (1 : ℝ)) measurable_const
    (M := 1) fun _ ↦ by norm_num

end ToL2Adapted

end Papers.arxiv_1211_1249

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Fagnani, Sophie M. Fosson, Chiara
   Ravazzi, "A distributed classification/estimation algorithm for sensor networks",
   arXiv:1206.3793 (v1), https://arxiv.org/abs/1206.3793. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1206_3793.Model

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Profile Log-Likelihood, Global ML Attainment, and Local Maxima Characterization

Formalizes the profile log-likelihood `L_N(θ, ω̂(θ))` from Section 3.2 and Appendix B of Fagnani,
Fosson, and Ravazzi (`arXiv:1206.3793v1`), including global ML attainment, the piecewise derivative
formula, characterization of the local maxima set `S_N`, and the uniform stationary-point bound.

## Main declarations

* `profileLogLikelihood`, `profileLogLikelihood_eq_sup`, `continuous_profileLogLikelihood`:
  concentrated log-likelihood `L_N(θ, ω̂(θ))` and continuity.
* `exists_mlOptimal`: attainment of the global ML/MAP solution `θML`.
* `hasDerivAt_profileLogLikelihood`: exact derivative off the finite kink locus `{y_i ± δ}`.
* `mlLocalMaxSet`, `stationaryThetaSet`, `mlLocalMaxSet_subset_stationaryThetaSet`,
  `stationaryThetaSet_nonempty`, `stationaryThetaSet_finite`,
  `abs_sub_sampleMean_le_of_mem_stationaryThetaSet`: inclusion `S_N ⊆ {θ̂(ω) | θ̂(ω) ∈ Θ_ω}`
  and the uniform bound `|ξ - ȳ_N| ≤ (β^2 / α^2 - 1) * δ`.

## Source correspondence (`IDCAforARXIV.tex`, `arXiv:1206.3793v1`)

* Section 3.2 (Eq. (9)): `profileLogLikelihood`, `exists_mlOptimal`.
* Section 3.2 (Eqs. (10)–(11)): `hasDerivAt_profileLogLikelihood`.
* Appendix B (Eq. (39)): `mlLocalMaxSet`, `stationaryThetaSet`,
  `mlLocalMaxSet_subset_stationaryThetaSet`.
* Appendix B (Eq. (46)): `abs_sub_sampleMean_le_of_mem_stationaryThetaSet`.

## Formalization notes

None beyond those noted in `Papers/arxiv_1206_3793/Model.lean`.
-/

public section

namespace Papers.arxiv_1206_3793

open Finset ProbabilityTheory Real

/-- Concentrated log-likelihood `θ ↦ L_N(θ, ω̂(θ))`. -/
noncomputable def profileLogLikelihood {V : Type*} [Fintype V] (y : V → ℝ)
    (α β p : ℝ) (θ : ℝ) : ℝ :=
  scaledLogLikelihood y α β p θ (omegaHat y α β (thresholdDelta α β p) θ)

/-- Definitional expansion of `profileLogLikelihood`. -/
theorem profileLogLikelihood_def {V : Type*} [Fintype V] (y : V → ℝ) (α β p θ : ℝ) :
    profileLogLikelihood y α β p θ =
      scaledLogLikelihood y α β p θ (omegaHat y α β (thresholdDelta α β p) θ) := by rfl

theorem profileLogLikelihood_eq_sup {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (y : V → ℝ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (θ : ℝ) :
    profileLogLikelihood y α β p θ =
      (Finset.univ : Finset (V → Fin 2)).sup' Finset.univ_nonempty
        (fun e ↦ scaledLogLikelihood y α β p θ (fun j ↦ if e j = 0 then α else β)) := by
  refine le_antisymm ?_ ?_
  · let e₀ : V → Fin 2 := fun j ↦ if |y j - θ| < thresholdDelta α β p then 0 else 1
    have he₀ : (fun j ↦ if e₀ j = 0 then α else β) = omegaHat y α β (thresholdDelta α β p) θ := by
      ext j
      rw [omegaHat_apply]
      dsimp only [e₀]
      split_ifs <;> simp_all
    rw [profileLogLikelihood_def, ← he₀]
    exact Finset.le_sup' (fun e : V → Fin 2 ↦
      scaledLogLikelihood y α β p θ (fun j ↦ if e j = 0 then α else β)) (Finset.mem_univ e₀)
  · refine Finset.sup'_le _ _ fun e _ ↦ ?_
    rw [profileLogLikelihood_def]
    exact omegaHat_isMaxOn y hα hαβ hp0 hp1 hp_thresh θ fun j ↦ by
      by_cases h : e j = 0 <;> simp [h]

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht fun i ↦ f i x) := by
        ext x
        refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (max_le ?_ ?_)
        · rcases Finset.mem_insert.mp hi with rfl | hit
          · exact le_max_left _ _
          · exact le_max_of_le_right (Finset.le_sup' (fun k ↦ f k x) hit)
        · exact Finset.le_sup' (fun k ↦ f k x) (Finset.mem_insert_self a t)
        · exact Finset.sup'_le _ _ fun i hit ↦
            Finset.le_sup' (fun k ↦ f k x) (Finset.mem_insert_of_mem hit)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht
      simpa using hf a (Finset.mem_insert_self a ∅)

theorem continuous_profileLogLikelihood {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    Continuous (profileLogLikelihood y α β p) := by
  classical
  simp_rw [funext (profileLogLikelihood_eq_sup y hα hαβ hp0 hp1 hp_thresh)]
  refine continuous_finset_sup' _ _ _ fun e _ ↦ ?_
  have hω : ∀ j : V, (if e j = 0 then α else β) = α ∨ (if e j = 0 then α else β) = β :=
    fun j ↦ by by_cases h : e j = 0 <;> simp [h]
  have hfun : (fun θ ↦ scaledLogLikelihood y α β p θ (fun j ↦ if e j = 0 then α else β)) =
      fun θ ↦ -(Fintype.card V : ℝ)⁻¹ * ∑ j : V,
        ((y j - θ) ^ 2 / (2 * β ^ 2) +
          (if (if e j = 0 then α else β) = α then (1 : ℝ) else 0) *
            ((y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α)))) +
        Real.log (p / (β * Real.sqrt (2 * Real.pi))) := by
    ext θ
    rw [scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ hω]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : (if e j = 0 then α else β) = α <;> simp [h]
  rw [hfun]
  fun_prop

/-- Attainment of the global maximum of `L_N(θ, ω̂(θ))` (equation `ML sol`). -/
theorem exists_mlOptimal {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    ∃ θML : ℝ, IsMaxOn (profileLogLikelihood y α β p) Set.univ θML := by
  have hcont := continuous_profileLogLikelihood y hα hαβ hp0 hp1 hp_thresh
  have hβ : 0 < β := hα.trans hαβ
  have hdiff : 0 ≤ α⁻¹ ^ 2 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ < α⁻¹ := inv_strictAnti₀ hα hαβ
    nlinarith [inv_pos.mpr hβ]
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|)
  set C₀ := Real.log (p / (β * Real.sqrt (2 * Real.pi))) + Real.log ((1 - p) / p * (β / α))
  set L₀ := profileLogLikelihood y α β p 0
  set R : ℝ := M + Real.sqrt (max 0 (2 * β ^ 2 * (C₀ - L₀ + 1)))
  have hR_nonneg : 0 ≤ R :=
    add_nonneg ((abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |y j|)
      (Finset.mem_univ (Classical.arbitrary V)))) (Real.sqrt_nonneg _)
  obtain ⟨θML, _, hθML_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hcont.continuousOn
  refine ⟨θML, fun θ _ ↦ ?_⟩
  by_cases hθ : θ ∈ Set.Icc (-R) R
  · exact hθML_max hθ
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR_nonneg⟩
    have hge_L0 : L₀ ≤ profileLogLikelihood y α β p θML := hθML_max h0_mem
    have hle_L0 : profileLogLikelihood y α β p θ ≤ L₀ := by
      have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [profileLogLikelihood_def,
        scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ (omegaHat_mem _ _ _ _ _)]
      have hfar : R < |θ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hθ
        rcases hθ with hlt | hgt
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs θ)
        · exact lt_of_lt_of_le hgt (le_abs_self θ)
      have hj_dist (j : V) : Real.sqrt (max 0 (2 * β ^ 2 * (C₀ - L₀ + 1))) < |y j - θ| := by
        have hyj : |y j| ≤ M := Finset.le_sup' (fun k ↦ |y k|) (Finset.mem_univ j)
        have htri : |θ| - |y j| ≤ |y j - θ| := by
          have := abs_sub_abs_le_abs_sub θ (y j)
          rwa [abs_sub_comm] at this
        linarith
      have hsq_dist (j : V) : 2 * β ^ 2 * (C₀ - L₀ + 1) ≤ (y j - θ) ^ 2 := by
        have h1 : Real.sqrt (max 0 (2 * β ^ 2 * (C₀ - L₀ + 1))) ^ 2 ≤ (y j - θ) ^ 2 := by
          rw [← sq_abs (y j - θ)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hj_dist j).le 2
        rw [Real.sq_sqrt (le_max_left _ _)] at h1
        exact (le_max_right _ _).trans h1
      have hterm (j : V) :
          (C₀ - L₀ + 1) - Real.log ((1 - p) / p * (β / α)) ≤
            (y j - θ) ^ 2 / (2 * β ^ 2) +
              (if omegaHat y α β (thresholdDelta α β p) θ j = α then
                (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
              else 0) := by
        have hq : C₀ - L₀ + 1 ≤ (y j - θ) ^ 2 / (2 * β ^ 2) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith [hsq_dist j])
        have hif : -Real.log ((1 - p) / p * (β / α)) ≤
            (if omegaHat y α β (thresholdDelta α β p) θ j = α then
              (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
            else 0) := by
          by_cases hj : omegaHat y α β (thresholdDelta α β p) θ j = α
          · simp only [hj, ↓reduceIte]
            linarith [mul_nonneg (div_nonneg (sq_nonneg (y j - θ)) zero_le_two) hdiff]
          · simp only [hj, ↓reduceIte]
            linarith [Real.log_pos hp_thresh]
        linarith
      have hsum :
          (Fintype.card V : ℝ) * ((C₀ - L₀ + 1) - Real.log ((1 - p) / p * (β / α))) ≤
            ∑ j : V, ((y j - θ) ^ 2 / (2 * β ^ 2) +
              (if omegaHat y α β (thresholdDelta α β p) θ j = α then
                (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
              else 0)) := by
        have hsum0 := Finset.sum_le_sum fun (j : V) (_ : j ∈ (Finset.univ : Finset V)) ↦ hterm j
        rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum0
      have hdiv :
          (C₀ - L₀ + 1) - Real.log ((1 - p) / p * (β / α)) ≤
            (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ((y j - θ) ^ 2 / (2 * β ^ 2) +
              (if omegaHat y α β (thresholdDelta α β p) θ j = α then
                (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
              else 0)) := by
        rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
        linarith
      dsimp only [C₀] at hdiv
      linarith
    exact hle_L0.trans hge_L0

private lemma hasDerivAt_branch_likelihood {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    {ω : V → ℝ} (hω : ∀ j, ω j = α ∨ ω j = β) (θ : ℝ) :
    HasDerivAt (fun x ↦ scaledLogLikelihood y α β p x ω)
      ((β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
        (∑ j : V, (if ω j = α then θ - y j else 0)) - β⁻¹ ^ 2 * (θ - sampleMean y)) θ := by
  have heq_f : (fun x ↦ scaledLogLikelihood y α β p x ω) = fun x ↦
      -(Fintype.card V : ℝ)⁻¹ * ∑ j : V,
        ((y j - x) ^ 2 / (2 * β ^ 2) +
          (if ω j = α then
            (y j - x) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
          else 0)) + Real.log (p / (β * Real.sqrt (2 * Real.pi))) :=
    funext fun x ↦ scaledLogLikelihood_eq y hα hαβ hp0 hp1 x hω
  rw [heq_f]
  have hderiv_j (j : V) :
      HasDerivAt (fun x ↦ (y j - x) ^ 2 / (2 * β ^ 2) +
        (if ω j = α then
          (y j - x) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
        else 0))
        ((θ - y j) / β ^ 2 +
          (if ω j = α then (θ - y j) * (α⁻¹ ^ 2 - β⁻¹ ^ 2) else 0)) θ := by
    have hsq : HasDerivAt (fun x ↦ (y j - x) ^ 2) (2 * (y j - θ) * (-1)) θ := by
      simpa using ((hasDerivAt_id θ).const_sub (y j)).fun_pow 2
    have h1 : HasDerivAt (fun x ↦ (y j - x) ^ 2 / (2 * β ^ 2)) ((θ - y j) / β ^ 2) θ := by
      convert hsq.div_const (2 * β ^ 2) using 1
      field_simp [(hα.trans hαβ).ne']; ring
    by_cases hj : ω j = α
    · simp only [hj, ↓reduceIte]
      have h2 : HasDerivAt (fun x ↦ (y j - x) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) -
          Real.log ((1 - p) / p * (β / α))) ((θ - y j) * (α⁻¹ ^ 2 - β⁻¹ ^ 2)) θ := by
        convert ((hsq.div_const 2).mul_const (α⁻¹ ^ 2 - β⁻¹ ^ 2)).sub_const _ using 1
        ring
      exact h1.add h2
    · simp only [hj, ↓reduceIte]
      simpa using h1.add_const (0 : ℝ)
  have hsum_deriv :
      HasDerivAt (fun x ↦ -(Fintype.card V : ℝ)⁻¹ * ∑ j : V,
        ((y j - x) ^ 2 / (2 * β ^ 2) +
          (if ω j = α then
            (y j - x) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
          else 0)) + Real.log (p / (β * Real.sqrt (2 * Real.pi))))
        (-(Fintype.card V : ℝ)⁻¹ * ∑ j : V, ((θ - y j) / β ^ 2 +
          (if ω j = α then (θ - y j) * (α⁻¹ ^ 2 - β⁻¹ ^ 2) else 0))) θ :=
    ((HasDerivAt.fun_sum fun j _ ↦ hderiv_j j).const_mul _).add_const _
  refine hsum_deriv.congr_deriv ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [show (∑ j : V, (if ω j = α then (θ - y j) * (α⁻¹ ^ 2 - β⁻¹ ^ 2) else 0)) =
      (∑ j : V, (if ω j = α then θ - y j else 0)) * (α⁻¹ ^ 2 - β⁻¹ ^ 2) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
  have hsum_sub : ∑ j : V, (θ - y j) = (Fintype.card V : ℝ) * (θ - sampleMean y) := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sampleMean_apply, mul_sub, mul_div_cancel₀ _ hcard]
  rw [hsum_sub]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard, (hα.trans hαβ).ne']; ring

/-- Derivative of `L_N(θ, ω̂(θ))` at any non-boundary point `θ` where `|y_i - θ| ≠ δ` for all `i`
(equation `derivative`). -/
theorem hasDerivAt_profileLogLikelihood {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    {θ : ℝ} (hne : ∀ i : V, |y i - θ| ≠ thresholdDelta α β p) :
    HasDerivAt (profileLogLikelihood y α β p)
      ((β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
        ∑ i : V, (if |y i - θ| < thresholdDelta α β p then θ - y i else 0) -
        β⁻¹ ^ 2 * (θ - sampleMean y)) θ := by
  set δ := thresholdDelta α β p
  let ω₀ := omegaHat y α β δ θ
  have hω_const : ∀ᶠ x in nhds θ, omegaHat y α β δ x = ω₀ := by
    have h_open (i : V) : ∀ᶠ x in nhds θ, omegaHat y α β δ x i = ω₀ i := by
      rcases lt_or_gt_of_ne (hne i) with hlt | hgt
      · have hcont : Continuous (fun x : ℝ ↦ |y i - x|) := by fun_prop
        have hnhds : ∀ᶠ x in nhds θ, |y i - x| < δ :=
          hcont.continuousAt.eventually (isOpen_Iio.mem_nhds hlt)
        filter_upwards [hnhds] with x hx
        simp [ω₀, omegaHat_apply, hx, hlt]
      · have hcont : Continuous (fun x : ℝ ↦ |y i - x|) := by fun_prop
        have hnhds : ∀ᶠ x in nhds θ, δ < |y i - x| :=
          hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)
        filter_upwards [hnhds] with x hx
        simp [ω₀, omegaHat_apply, hx.not_gt, hgt.not_gt]
    rw [← Filter.eventually_all] at h_open
    filter_upwards [h_open] with x hx
    exact funext hx
  have heq : profileLogLikelihood y α β p =ᶠ[nhds θ]
      fun x ↦ scaledLogLikelihood y α β p x ω₀ := by
    filter_upwards [hω_const] with x hx
    rw [profileLogLikelihood_def, hx]
  refine ((hasDerivAt_branch_likelihood y hα hαβ hp0 hp1
    (omegaHat_mem y α β δ θ) θ).congr_of_eventuallyEq heq).congr_deriv ?_
  have hif_eq : ∑ j : V, (if ω₀ j = α then θ - y j else 0) =
      ∑ j : V, (if |y j - θ| < δ then θ - y j else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : |y j - θ| < δ
      · simp [ω₀, omegaHat_apply, h]
      · simp [ω₀, omegaHat_apply, h, hαβ.ne']
  rw [hif_eq]

/-- The set `S_N` of local maxima of `L_N(θ, ω̂(θ))`. -/
def mlLocalMaxSet {V : Type*} [Fintype V] (y : V → ℝ) (α β p : ℝ) : Set ℝ :=
  {θ : ℝ | IsLocalMax (profileLogLikelihood y α β p) θ}

theorem mlLocalMaxSet_def {V : Type*} [Fintype V] (y : V → ℝ) (α β p : ℝ) :
    mlLocalMaxSet y α β p = {θ : ℝ | IsLocalMax (profileLogLikelihood y α β p) θ} := by rfl

/-- The stationary parameter set `{θ̂(ω) | ω ∈ {α, β}^V, θ̂(ω) ∈ Θ_ω}` from equation
`stationary2` (line 1327). -/
def stationaryThetaSet {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) : Set ℝ :=
  {θ : ℝ | ∃ ω : V → ℝ, (∀ i, ω i = α ∨ ω i = β) ∧
    θ = thetaHat y ω ∧ (∀ i, |y i - θ| < δ ↔ ω i = α)}

theorem stationaryThetaSet_def {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) :
    stationaryThetaSet y α β δ =
      {θ : ℝ | ∃ ω : V → ℝ, (∀ i, ω i = α ∨ ω i = β) ∧
        θ = thetaHat y ω ∧ (∀ i, |y i - θ| < δ ↔ ω i = α)} := by rfl

theorem mem_stationaryThetaSet_iff_fixed {V : Type*} [Fintype V] (y : V → ℝ)
    {α β δ θ : ℝ} (hαβ : α < β) :
    θ ∈ stationaryThetaSet y α β δ ↔ θ = thetaHat y (omegaHat y α β δ θ) := by
  rw [stationaryThetaSet_def]
  constructor
  · rintro ⟨ω, hω, rfl, hmem⟩
    refine congrArg (thetaHat y) (funext fun i ↦ ?_)
    rw [omegaHat_apply]
    by_cases hlt : |y i - thetaHat y ω| < δ
    · simp [hlt, ((hmem i).mp hlt).symm]
    · simp only [hlt, ↓reduceIte]
      rcases hω i with h | h
      · exact absurd ((hmem i).mpr h) hlt
      · exact h
  · intro h
    refine ⟨omegaHat y α β δ θ, omegaHat_mem y α β δ θ, h, fun i ↦ ?_⟩
    rw [omegaHat_apply]
    split_ifs with hlt
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hlt⟩
    · exact ⟨fun h0 ↦ absurd h0 hlt, fun hba ↦ absurd hba.symm hαβ.ne⟩

private lemma eventually_finset_forall {ι α : Type*} (s : Finset ι) {l : Filter α}
    {P : ι → α → Prop} (h : ∀ i ∈ s, ∀ᶠ x in l, P i x) :
    ∀ᶠ x in l, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    have ha : ∀ᶠ x in l, P a x := h a (Finset.mem_insert_self a t)
    have ht : ∀ᶠ x in l, ∀ i ∈ t, P i x := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    filter_upwards [ha, ht] with x hax htx i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hax
    · exact htx i hit

/-- Every local maximum of `L_N(θ, ω̂(θ))` belongs to `stationaryThetaSet` (`S_N` in equation
`stationary2`). No kink `|y_i - θ| = δ` can be a local maximum because the right slope strictly
exceeds the left slope at every kink. -/
theorem mlLocalMaxSet_subset_stationaryThetaSet {V : Type*} [Fintype V] [Nonempty V]
    (y : V → ℝ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    mlLocalMaxSet y α β p ⊆ stationaryThetaSet y α β (thresholdDelta α β p) := by
  classical
  intro θ hθ
  rw [mlLocalMaxSet_def] at hθ
  set δ := thresholdDelta α β p
  have hδ : 0 < δ := thresholdDelta_pos hα hαβ hp_thresh
  have hdiff : 0 < α⁻¹ ^ 2 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ < α⁻¹ := inv_strictAnti₀ hα hαβ
    nlinarith [inv_pos.mpr (hα.trans hαβ)]
  have hne : ∀ i : V, |y i - θ| ≠ δ := by
    intro i heq
    let S₁ : Finset V := Finset.univ.filter fun j ↦ |y j - θ| < δ
    let S₂ : Finset V := Finset.univ.filter fun j ↦ |y j - θ| = δ
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
    have hmem_S₂ : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
    have hcont (j : V) : Continuous (fun x : ℝ ↦ |y j - x|) :=
      Continuous.abs (continuous_const.sub continuous_id)
    have h1 : ∀ j ∈ S₁, ∀ᶠ x in nhds θ, |y j - x| < δ := fun j hj ↦
      (hcont j).continuousAt.eventually (isOpen_Iio.mem_nhds (Finset.mem_filter.mp hj).2)
    have h3 : ∀ j ∈ (Finset.univ \ (S₁ ∪ S₂)), ∀ᶠ x in nhds θ, δ < |y j - x| := fun j hj ↦ by
      have hnot : j ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp hj).2
      have hgt : δ < |y j - θ| := by
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hnot
        exact lt_of_le_of_ne (not_lt.mp hnot.1) (Ne.symm hnot.2)
      exact (hcont j).continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)
    have h_event_L : ∀ᶠ x in nhdsWithin θ (Set.Iio θ),
        (∀ j ∈ S₁, |y j - x| < δ) ∧
        (∀ j ∈ S₂, |y j - x| < δ ↔ y j < θ) ∧
        (∀ j ∈ (Finset.univ \ (S₁ ∪ S₂)), δ < |y j - x|) := by
      have h2_lt : ∀ j ∈ S₂, ∀ᶠ x in nhdsWithin θ (Set.Iio θ),
          (|y j - x| < δ ↔ y j < θ) := fun j hj ↦ by
        have hjeq := (Finset.mem_filter.mp hj).2
        have hjne : y j ≠ θ := fun h0 ↦ by simp [h0] at hjeq; linarith
        rcases lt_or_gt_of_ne hjne with hjlt | hjgt
        · have hsub : y j = θ - δ := by
            have := abs_of_neg (sub_neg.mpr hjlt); linarith
          have hIoo : Set.Ioo (θ - 2 * δ) θ ∈ nhdsWithin θ (Set.Iio θ) := by
            refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iio θ)
              (isOpen_Ioo.mem_nhds (s := Set.Ioo (θ - 2 * δ) (θ + δ))
                ⟨by linarith, by linarith⟩)) ?_
            intro x ⟨hxlt, hx⟩; exact ⟨hx.1, Set.mem_Iio.mp hxlt⟩
          filter_upwards [hIoo] with x ⟨hx1, hx2⟩
          exact ⟨fun _ ↦ hjlt, fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · have hadd : y j = θ + δ := by
            have := abs_of_pos (sub_pos.mpr hjgt); linarith
          filter_upwards [self_mem_nhdsWithin] with x hxlt
          have hx : x < θ := Set.mem_Iio.mp hxlt
          have hge : δ < |y j - x| := (show δ < y j - x by linarith).trans_le (le_abs_self _)
          exact ⟨fun hlt ↦ absurd hlt hge.not_gt, fun h0 ↦ absurd h0 hjgt.not_gt⟩
      filter_upwards [eventually_finset_forall S₁ fun j hj ↦ nhdsWithin_le_nhds (h1 j hj),
        eventually_finset_forall S₂ h2_lt,
        eventually_finset_forall (Finset.univ \ (S₁ ∪ S₂))
          fun j hj ↦ nhdsWithin_le_nhds (h3 j hj)] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    have h_event_R : ∀ᶠ x in nhdsWithin θ (Set.Ioi θ),
        (∀ j ∈ S₁, |y j - x| < δ) ∧
        (∀ j ∈ S₂, |y j - x| < δ ↔ θ < y j) ∧
        (∀ j ∈ (Finset.univ \ (S₁ ∪ S₂)), δ < |y j - x|) := by
      have h2_gt : ∀ j ∈ S₂, ∀ᶠ x in nhdsWithin θ (Set.Ioi θ),
          (|y j - x| < δ ↔ θ < y j) := fun j hj ↦ by
        have hjeq := (Finset.mem_filter.mp hj).2
        have hjne : y j ≠ θ := fun h0 ↦ by simp [h0] at hjeq; linarith
        rcases lt_or_gt_of_ne hjne with hjlt | hjgt
        · have hsub : y j = θ - δ := by
            have := abs_of_neg (sub_neg.mpr hjlt); linarith
          filter_upwards [self_mem_nhdsWithin] with x hxgt
          have hx : θ < x := Set.mem_Ioi.mp hxgt
          have hge : δ < |y j - x| :=
            (show δ < -(y j - x) by linarith).trans_le (neg_le_abs _)
          exact ⟨fun hlt ↦ absurd hlt hge.not_gt, fun h0 ↦ absurd h0 hjlt.not_gt⟩
        · have hadd : y j = θ + δ := by
            have := abs_of_pos (sub_pos.mpr hjgt); linarith
          have hIoo : Set.Ioo θ (θ + 2 * δ) ∈ nhdsWithin θ (Set.Ioi θ) := by
            refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi θ)
              (isOpen_Ioo.mem_nhds (s := Set.Ioo (θ - δ) (θ + 2 * δ))
                ⟨by linarith, by linarith⟩)) ?_
            intro x ⟨hxgt, hx⟩; exact ⟨Set.mem_Ioi.mp hxgt, hx.2⟩
          filter_upwards [hIoo] with x ⟨hx1, hx2⟩
          exact ⟨fun _ ↦ hjgt, fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      filter_upwards [eventually_finset_forall S₁ fun j hj ↦ nhdsWithin_le_nhds (h1 j hj),
        eventually_finset_forall S₂ h2_gt,
        eventually_finset_forall (Finset.univ \ (S₁ ∪ S₂))
          fun j hj ↦ nhdsWithin_le_nhds (h3 j hj)] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    let ωL : V → ℝ := fun j ↦ if j ∈ S₁ ∨ (j ∈ S₂ ∧ y j < θ) then α else β
    let ωR : V → ℝ := fun j ↦ if j ∈ S₁ ∨ (j ∈ S₂ ∧ θ < y j) then α else β
    have hωL_mem (j : V) : ωL j = α ∨ ωL j = β := by dsimp [ωL]; split_ifs <;> simp
    have hωR_mem (j : V) : ωR j = α ∨ ωR j = β := by dsimp [ωR]; split_ifs <;> simp
    have hprof_branch (P : V → Prop) [DecidablePred P] (x : ℝ)
        (hx1 : ∀ j ∈ S₁, |y j - x| < δ) (hx2 : ∀ j ∈ S₂, |y j - x| < δ ↔ P j)
        (hx3 : ∀ j ∈ (Finset.univ \ (S₁ ∪ S₂)), δ < |y j - x|) :
        profileLogLikelihood y α β p x =
          scaledLogLikelihood y α β p x (fun j ↦ if j ∈ S₁ ∨ (j ∈ S₂ ∧ P j) then α else β) := by
      rw [profileLogLikelihood_def]
      refine congrArg (scaledLogLikelihood y α β p x) (funext fun j ↦ ?_)
      rw [omegaHat_apply]
      by_cases hj1 : j ∈ S₁
      · simp [hj1, show |y j - x| < thresholdDelta α β p from hx1 j hj1]
      · by_cases hj2 : j ∈ S₂
        · have hax : |y j - x| < thresholdDelta α β p ↔ P j := hx2 j hj2
          by_cases hPj : P j
          · simp [hj1, hj2, hPj, hax.mpr hPj]
          · simp [hj1, hj2, hPj, mt hax.mp hPj]
        · have hj3 : j ∈ Finset.univ \ (S₁ ∪ S₂) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_union.mpr ⟨hj1, hj2⟩⟩
          simp [hj1, hj2, show ¬ |y j - x| < thresholdDelta α β p from (hx3 j hj3).not_gt]
    have hprof_L : ∀ᶠ x in nhdsWithin θ (Set.Iio θ),
        profileLogLikelihood y α β p x = scaledLogLikelihood y α β p x ωL := by
      filter_upwards [h_event_L] with x ⟨hx1, hx2, hx3⟩
      exact hprof_branch (fun j ↦ y j < θ) x hx1 hx2 hx3
    have hprof_R : ∀ᶠ x in nhdsWithin θ (Set.Ioi θ),
        profileLogLikelihood y α β p x = scaledLogLikelihood y α β p x ωR := by
      filter_upwards [h_event_R] with x ⟨hx1, hx2, hx3⟩
      exact hprof_branch (fun j ↦ θ < y j) x hx1 hx2 hx3
    have hsq_eq_zero (j : V) (hj2 : j ∈ S₂) :
        (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α)) = 0 := by
      have habs : (y j - θ) ^ 2 = δ ^ 2 := by
        rw [← sq_abs (y j - θ), (Finset.mem_filter.mp hj2).2]
      have hlog : Real.log ((1 - p) / p * (β / α)) = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * δ ^ 2 := by
        calc Real.log ((1 - p) / p * (β / α))
          _ = ((α⁻¹ ^ 2 - β⁻¹ ^ 2) / (α⁻¹ ^ 2 - β⁻¹ ^ 2)) * Real.log ((1 - p) / p * (β / α)) := by
              rw [div_self hdiff.ne', one_mul]
          _ = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 *
                (2 * Real.log ((1 - p) / p * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2)) := by ring
          _ = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * δ ^ 2 := by rw [← sq_thresholdDelta hα hαβ hp_thresh]
      rw [habs, hlog]; ring
    have hprof_at_eq (ω : V → ℝ) (hω : ∀ j, ω j = α ∨ ω j = β)
        (hagree1 : ∀ j ∈ S₁, ω j = α)
        (hagree3 : ∀ j ∉ S₁ ∪ S₂, ω j = β) :
        profileLogLikelihood y α β p θ = scaledLogLikelihood y α β p θ ω := by
      rw [profileLogLikelihood_def,
        scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ (omegaHat_mem y α β δ θ),
        scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ hω]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj2 : j ∈ S₂
      · have hz := hsq_eq_zero j hj2
        change (y j - θ) ^ 2 / (2 * β ^ 2) +
            (if omegaHat y α β (thresholdDelta α β p) θ j = α then
              (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
            else 0) =
          (y j - θ) ^ 2 / (2 * β ^ 2) +
            (if ω j = α then
              (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
            else 0)
        rw [hz]
        simp
      · by_cases hj1 : j ∈ S₁
        · have hlt : |y j - θ| < δ := (Finset.mem_filter.mp hj1).2
          have h1 : omegaHat y α β δ θ j = α := by simp [omegaHat_apply, hlt]
          rw [h1, hagree1 j hj1]
        · have hj3 : j ∉ S₁ ∪ S₂ := Finset.notMem_union.mpr ⟨hj1, hj2⟩
          have hnot : ¬ |y j - θ| < δ := fun h ↦ hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have h1 : omegaHat y α β δ θ j = β := by simp [omegaHat_apply, hnot]
          rw [h1, hagree3 j hj3]
    have hprof_at_L : profileLogLikelihood y α β p θ = scaledLogLikelihood y α β p θ ωL :=
      hprof_at_eq ωL hωL_mem (fun j hj ↦ by simp [ωL, hj])
        (fun j hj ↦ by
          obtain ⟨h1, h2⟩ := Finset.notMem_union.mp hj
          simp [ωL, h1, h2])
    have hprof_at_R : profileLogLikelihood y α β p θ = scaledLogLikelihood y α β p θ ωR :=
      hprof_at_eq ωR hωR_mem (fun j hj ↦ by simp [ωR, hj])
        (fun j hj ↦ by
          obtain ⟨h1, h2⟩ := Finset.notMem_union.mp hj
          simp [ωR, h1, h2])
    set dL := (β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
      (∑ j : V, (if ωL j = α then θ - y j else 0)) - β⁻¹ ^ 2 * (θ - sampleMean y)
    set dR := (β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
      (∑ j : V, (if ωR j = α then θ - y j else 0)) - β⁻¹ ^ 2 * (θ - sampleMean y)
    have hL_nonneg : 0 ≤ dL := by
      have htend : Filter.Tendsto (fun x ↦ slope (fun z ↦ scaledLogLikelihood y α β p z ωL) θ x)
          (nhdsWithin θ (Set.Iio θ)) (nhds dL) :=
        (hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_branch_likelihood y hα hαβ hp0 hp1 hωL_mem θ)).mono_left
          (nhdsWithin_mono θ fun _ h ↦ ne_of_lt h)
      have hge : ∀ᶠ x in nhdsWithin θ (Set.Iio θ),
          0 ≤ slope (fun z ↦ scaledLogLikelihood y α β p z ωL) θ x := by
        filter_upwards [hprof_L, nhdsWithin_le_nhds hθ, self_mem_nhdsWithin] with
          x hx_eq hx_le hx_lt
        rw [slope_def_field, ← hx_eq, ← hprof_at_L]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hx_le) (sub_nonpos.mpr hx_lt.le)
      exact ge_of_tendsto htend hge
    have hR_nonpos : dR ≤ 0 := by
      have htend : Filter.Tendsto (fun x ↦ slope (fun z ↦ scaledLogLikelihood y α β p z ωR) θ x)
          (nhdsWithin θ (Set.Ioi θ)) (nhds dR) :=
        (hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_branch_likelihood y hα hαβ hp0 hp1 hωR_mem θ)).mono_left
          (nhdsWithin_mono θ fun _ h ↦ ne_of_gt h)
      have hle : ∀ᶠ x in nhdsWithin θ (Set.Ioi θ),
          slope (fun z ↦ scaledLogLikelihood y α β p z ωR) θ x ≤ 0 := by
        filter_upwards [hprof_R, nhdsWithin_le_nhds hθ, self_mem_nhdsWithin] with
          x hx_eq hx_le hx_gt
        rw [slope_def_field, ← hx_eq, ← hprof_at_R]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx_le) (sub_nonneg.mpr hx_gt.le)
      exact le_of_tendsto htend hle
    have hgap_pos : 0 < dR - dL := by
      have hsum_diff :
          (∑ j : V, (if ωR j = α then θ - y j else 0)) -
            (∑ j : V, (if ωL j = α then θ - y j else 0)) = -∑ _j ∈ S₂, δ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S₂)]
        have hnot : ∑ j ∈ Finset.univ.filter (· ∉ S₂),
            ((if ωR j = α then θ - y j else 0) - (if ωL j = α then θ - y j else 0)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj2 : j ∉ S₂ := (Finset.mem_filter.mp hj).2
            by_cases hj1 : j ∈ S₁
            · have hL : ωL j = α := by simp [ωL, hj1]
              have hR : ωR j = α := by simp [ωR, hj1]
              simp [hL, hR]
            · have hL : ωL j = β := by simp [ωL, hj1, hj2]
              have hR : ωR j = β := by simp [ωR, hj1, hj2]
              simp [hL, hR, hαβ.ne']
        have hmem : ∑ j ∈ Finset.univ.filter (· ∈ S₂),
            ((if ωR j = α then θ - y j else 0) - (if ωL j = α then θ - y j else 0)) =
            -∑ _j ∈ S₂, δ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr (by ext j; simp) fun j hj ↦ ?_
          have hj2 : j ∈ S₂ := by simpa using hj
          have hj1 : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj2
          have hjeq : |y j - θ| = δ := (Finset.mem_filter.mp hj2).2
          have hjne : y j ≠ θ := fun h0 ↦ by simp [h0] at hjeq; linarith
          rcases lt_or_gt_of_ne hjne with hjlt | hjgt
          · have hL : ωL j = α := by simp [ωL, hj2, hjlt]
            have hR : ωR j = β := by simp [ωR, hj1, hjlt.not_gt]
            have hval : θ - y j = δ := by
              have := abs_of_neg (sub_neg.mpr hjlt); linarith
            simp [hL, hR, hαβ.ne', hval]
          · have hL : ωL j = β := by simp [ωL, hj1, hjgt.not_gt]
            have hR : ωR j = α := by simp [ωR, hj2, hjgt]
            have hval : θ - y j = -δ := by
              have := abs_of_pos (sub_pos.mpr hjgt); linarith
            simp [hL, hR, hαβ.ne', hval]
        rw [hnot, add_zero, hmem]
      have hdiff_eq : dR - dL =
          (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ * ∑ _j ∈ S₂, δ := by
        dsimp only [dR, dL]
        calc ((β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
              ∑ j : V, (if ωR j = α then θ - y j else 0) - β⁻¹ ^ 2 * (θ - sampleMean y)) -
              ((β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
              ∑ j : V, (if ωL j = α then θ - y j else 0) - β⁻¹ ^ 2 * (θ - sampleMean y))
          _ = (β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
              ((∑ j : V, (if ωR j = α then θ - y j else 0)) -
               (∑ j : V, (if ωL j = α then θ - y j else 0))) := by ring
          _ = (β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ * (-∑ _j ∈ S₂, δ) := by
              rw [hsum_diff]
          _ = (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ * ∑ _j ∈ S₂, δ := by ring
      rw [hdiff_eq]
      have hcard_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_pos : 0 < ∑ _j ∈ S₂, δ := Finset.sum_pos (fun _ _ ↦ hδ) ⟨i, hmem_S₂⟩
      exact mul_pos (mul_pos hdiff (inv_pos.mpr hcard_pos)) hsum_pos
    linarith
  have hzero : (β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, (if |y i - θ| < δ then θ - y i else 0) - β⁻¹ ^ 2 * (θ - sampleMean y) = 0 :=
    (hasDerivAt_profileLogLikelihood y hα hαβ hp0 hp1 hne).deriv ▸ hθ.deriv_eq_zero
  rw [mem_stationaryThetaSet_iff_fixed y hαβ]
  set ω := omegaHat y α β δ θ
  have hω_pos (i : V) : ω i ≠ 0 := by
    rcases omegaHat_mem y α β δ θ i with h | h <;> linarith [hα.trans hαβ]
  have hW : 0 < ∑ i : V, 1 / ω i ^ 2 :=
    Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (sq_pos_of_ne_zero (hω_pos i))) Finset.univ_nonempty
  rw [thetaHat_def, eq_div_iff hW.ne']
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_ω : ∑ i : V, (θ - y i) / ω i ^ 2 = 0 := by
    have hterm (i : V) : (θ - y i) / ω i ^ 2 =
        (θ - y i) * β⁻¹ ^ 2 + (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (if |y i - θ| < δ then θ - y i else 0) := by
      dsimp only [ω]; rw [omegaHat_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [sampleMean_apply, div_eq_inv_mul] at hzero
    have hmul := congrArg (fun z ↦ (Fintype.card V : ℝ) * z) hzero
    simp only [mul_zero] at hmul
    have hclear : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, y i) =
        ∑ i : V, y i := by
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    have hclear2 : (Fintype.card V : ℝ) * ((β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
        ∑ i : V, (if |y i - θ| < δ then θ - y i else 0)) =
        (β⁻¹ ^ 2 - α⁻¹ ^ 2) * ∑ i : V, (if |y i - θ| < δ then θ - y i else 0) := by
      have : (Fintype.card V : ℝ) * ((β⁻¹ ^ 2 - α⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹) =
          β⁻¹ ^ 2 - α⁻¹ ^ 2 := by
        rw [mul_left_comm, mul_inv_cancel₀ hcard, mul_one]
      rw [← mul_assoc, this]
    rw [mul_sub, hclear2] at hmul
    have hclear3 : (Fintype.card V : ℝ) * (β⁻¹ ^ 2 * (θ - (Fintype.card V : ℝ)⁻¹ * ∑ i : V, y i)) =
        β⁻¹ ^ 2 * ((Fintype.card V : ℝ) * θ - ∑ i : V, y i) := by
      rw [mul_left_comm, mul_sub, hclear]
    rw [hclear3] at hmul
    linarith
  have hsplit : ∑ i : V, (θ - y i) / ω i ^ 2 =
      θ * ∑ i : V, 1 / ω i ^ 2 - ∑ i : V, y i / ω i ^ 2 := by
    simp_rw [sub_div, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Any stationary point `θ ∈ stationaryThetaSet` whose distance to every observation differs from
`δ` is a local maximum of `L_N(θ, ω̂(θ))` (line 355). -/
theorem mem_mlLocalMaxSet_of_stationary_nonboundary {V : Type*} [Fintype V] [Nonempty V]
    (y : V → ℝ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    {θ : ℝ} (hstat : θ ∈ stationaryThetaSet y α β (thresholdDelta α β p))
    (hne : ∀ i : V, |y i - θ| ≠ thresholdDelta α β p) :
    θ ∈ mlLocalMaxSet y α β p := by
  set δ := thresholdDelta α β p
  have hfix : θ = thetaHat y (omegaHat y α β δ θ) :=
    (mem_stationaryThetaSet_iff_fixed y hαβ).mp hstat
  have hω_const : ∀ᶠ x in nhds θ, omegaHat y α β δ x = omegaHat y α β δ θ := by
    have h_open (i : V) : ∀ᶠ x in nhds θ, omegaHat y α β δ x i = omegaHat y α β δ θ i := by
      rcases lt_or_gt_of_ne (hne i) with hlt | hgt
      · have hnhds : ∀ᶠ x in nhds θ, |y i - x| < δ :=
          (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.eventually
            (isOpen_Iio.mem_nhds hlt)
        filter_upwards [hnhds] with x hx
        simp [omegaHat_apply, hx, hlt]
      · have hnhds : ∀ᶠ x in nhds θ, δ < |y i - x| :=
          (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.eventually
            (isOpen_Ioi.mem_nhds hgt)
        filter_upwards [hnhds] with x hx
        simp [omegaHat_apply, hx.not_gt, hgt.not_gt]
    rw [← Filter.eventually_all] at h_open
    filter_upwards [h_open] with x hx
    exact funext hx
  rw [mlLocalMaxSet_def]
  filter_upwards [hω_const] with x hx
  calc profileLogLikelihood y α β p x
    _ = scaledLogLikelihood y α β p x (omegaHat y α β δ θ) := by
        rw [profileLogLikelihood_def, hx]
    _ ≤ scaledLogLikelihood y α β p (thetaHat y (omegaHat y α β δ θ)) (omegaHat y α β δ θ) :=
        thetaHat_isMaxOn y hα hαβ hp0 hp1 (omegaHat_mem y α β δ θ) x
    _ = profileLogLikelihood y α β p θ := by
        rw [profileLogLikelihood_def]
        exact congrArg (fun z ↦ scaledLogLikelihood y α β p z (omegaHat y α β δ θ)) hfix.symm

theorem stationaryThetaSet_nonempty {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    (mlLocalMaxSet y α β p).Nonempty ∧
      (stationaryThetaSet y α β (thresholdDelta α β p)).Nonempty := by
  obtain ⟨θML, hML⟩ := exists_mlOptimal y hα hαβ hp0 hp1 hp_thresh
  have hloc : θML ∈ mlLocalMaxSet y α β p := by
    rw [mlLocalMaxSet_def]; exact hML.isLocalMax Filter.univ_mem
  exact ⟨⟨θML, hloc⟩,
    ⟨θML, mlLocalMaxSet_subset_stationaryThetaSet y hα hαβ hp0 hp1 hp_thresh hloc⟩⟩

theorem stationaryThetaSet_finite {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) :
    (stationaryThetaSet y α β δ).Finite := by
  classical
  refine (Set.finite_univ.image
    fun e : V → Fin 2 ↦ thetaHat y (fun i ↦ if e i = 0 then α else β)).subset ?_
  rintro θ ⟨ω, hω, rfl, _⟩
  refine ⟨fun i ↦ if ω i = α then 0 else 1, Set.mem_univ _, ?_⟩
  refine congrArg (thetaHat y) (funext fun i ↦ ?_)
  rcases hω i with h | h
  · simp [h]
  · by_cases hba : β = α <;> simp [h, hba]

/-- Uniform bound `|ξ - ȳ_N| ≤ (β^2 / α^2 - 1) * δ` for every stationary point
`ξ ∈ S_N` (used in Appendix B for mean-square convergence). -/
theorem abs_sub_sampleMean_le_of_mem_stationaryThetaSet {V : Type*} [Fintype V] [Nonempty V]
    (y : V → ℝ) {α β δ : ℝ} (hα : 0 < α) (hαβ : α < β) (hδ : 0 ≤ δ) {ξ : ℝ}
    (hξ : ξ ∈ stationaryThetaSet y α β δ) :
    |ξ - sampleMean y| ≤ (β ^ 2 / α ^ 2 - 1) * δ := by
  rw [stationaryThetaSet_def] at hξ
  rcases hξ with ⟨ω, hω, rfl, hmem⟩
  have hβ : 0 < β := hα.trans hαβ
  have hω_pos (i : V) : ω i ≠ 0 := by rcases hω i with h | h <;> linarith
  have hW : 0 < ∑ i : V, 1 / ω i ^ 2 :=
    Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (sq_pos_of_ne_zero (hω_pos i))) Finset.univ_nonempty
  have hstat : ∑ i : V, (thetaHat y ω - y i) / ω i ^ 2 = 0 := by
    simp_rw [sub_div, Finset.sum_sub_distrib]
    have hmul_W : ∑ j : V, thetaHat y ω / ω j ^ 2 =
        thetaHat y ω * ∑ j : V, 1 / ω j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_W, thetaHat_def, div_mul_cancel₀ _ hW.ne', sub_self]
  have hdecomp : ∑ i : V, (thetaHat y ω - y i) / ω i ^ 2 =
      β⁻¹ ^ 2 * ∑ i : V, (thetaHat y ω - y i) +
        (α⁻¹ ^ 2 - β⁻¹ ^ 2) * ∑ i : V, (if ω i = α then thetaHat y ω - y i else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hω i with h | h
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, hαβ.ne', ↓reduceIte]; ring
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean_sum : ∑ i : V, (thetaHat y ω - y i) =
      (Fintype.card V : ℝ) * (thetaHat y ω - sampleMean y) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sampleMean_apply, mul_sub, mul_div_cancel₀ _ hcard]
  have heq : thetaHat y ω - sampleMean y =
      β ^ 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
        ∑ i : V, (if ω i = α then y i - thetaHat y ω else 0) := by
    have h0 : β⁻¹ ^ 2 * ((Fintype.card V : ℝ) * (thetaHat y ω - sampleMean y)) =
        (α⁻¹ ^ 2 - β⁻¹ ^ 2) * ∑ i : V, (if ω i = α then y i - thetaHat y ω else 0) := by
      have hneg : ∑ i : V, (if ω i = α then y i - thetaHat y ω else 0) =
          -∑ i : V, (if ω i = α then thetaHat y ω - y i else 0) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hneg, ← hmean_sum]
      linarith [hstat, hdecomp]
    have hmul := congrArg (fun z ↦ β ^ 2 * (Fintype.card V : ℝ)⁻¹ * z) h0
    have hlhs : β ^ 2 * (Fintype.card V : ℝ)⁻¹ *
        (β⁻¹ ^ 2 * ((Fintype.card V : ℝ) * (thetaHat y ω - sampleMean y))) =
        thetaHat y ω - sampleMean y := by
      field_simp [hβ.ne', hcard]
    rw [hlhs] at hmul
    convert hmul using 1
    ring
  rw [heq, abs_mul, abs_mul, abs_mul]
  have hdiff_nonneg : 0 ≤ α⁻¹ ^ 2 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ < α⁻¹ := inv_strictAnti₀ hα hαβ
    nlinarith [inv_pos.mpr hβ]
  have hcoef_nonneg : 0 ≤ β ^ 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ := by positivity
  have hsum_le : |∑ i : V, (if ω i = α then y i - thetaHat y ω else 0)| ≤
      (Fintype.card V : ℝ) * δ := by
    calc |∑ i : V, (if ω i = α then y i - thetaHat y ω else 0)|
      _ ≤ ∑ i : V, |if ω i = α then y i - thetaHat y ω else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : V, δ := Finset.sum_le_sum fun i _ ↦ by
          by_cases hi : ω i = α
          · simp only [hi, ↓reduceIte]; exact ((hmem i).mpr hi).le
          · simp only [hi, ↓reduceIte, abs_zero]; exact hδ
      _ = (Fintype.card V : ℝ) * δ := by simp [nsmul_eq_mul]
  calc |β ^ 2| * |α⁻¹ ^ 2 - β⁻¹ ^ 2| * |(Fintype.card V : ℝ)⁻¹| *
        |∑ i : V, (if ω i = α then y i - thetaHat y ω else 0)|
    _ = β ^ 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ *
        |∑ i : V, (if ω i = α then y i - thetaHat y ω else 0)| := by
        rw [abs_of_nonneg (sq_nonneg β), abs_of_nonneg hdiff_nonneg,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ ≤ β ^ 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
    _ = (β ^ 2 / α ^ 2 - 1) * δ := by
        field_simp [hα.ne', hβ.ne', hcard]

end Papers.arxiv_1206_3793

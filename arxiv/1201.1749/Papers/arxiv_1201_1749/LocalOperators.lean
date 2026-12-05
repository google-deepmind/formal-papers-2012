module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1749.LocalOperatorsDefs
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

/-!
# Classic Localization Technique on `Lᵖ`

This module formalizes the first part of the classical localization machinery of I. B. Simonenko
as presented in Section 2.1 (`\label{sec:class-local-techn}`, lines 145–187) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`): disjoint-sum `Lᵖ`
estimates, finite inclusion-exclusion decompositions, and permanence properties of `IsLocalType`.
Local equivalence, envelope approximation, and `L²(ℝ)` witnesses live in
`Papers.«arxiv-1201.1749».LocalOperatorsEnvelope`.

## Main declarations

* `Papers.«arxiv-1201.1749».SimonenkoLocal.norm_rpow_sum_indicatorProjLp`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.norm_sum_indicatorProjLp_comp_le`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.essentialNorm_sum_indicatorProjLp_comp_le`:
  disjoint-sum `Lᵖ` additivity, operator-norm bounds, and essential-norm bounds.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.indicatorProjLp_eq_sum_powerset_of_subset`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.indicatorProjLp_biInter_eq_comp_erase`:
  finite inclusion-exclusion identities for indicator projections.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.isLocalType_comp`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.isLocalType_mulLp`: permanence of `IsLocalType`.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:class-local-techn}`,
  `arXiv:1201.1749v1`): Simonenko 1965a `\S~I.1` (lines 170–173) and Definition
  `\label{de:local-equiv}` (lines 175–183).

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_1201_1749.SimonenkoLocal

/-! ### Disjoint-sum estimates and compact propagation helpers -/

section DisjointSum

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma ae_forall_mem_finset {ι : Type*} (s : Finset ι) (P : ι → α → Prop)
    (hP : ∀ i ∈ s, ∀ᵐ x ∂μ, P i x) : ∀ᵐ x ∂μ, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)
  | @insert a s _ ih =>
      filter_upwards [hP a (Finset.mem_insert_self a s),
        ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)] with x hxa hxs i hi
      rcases Finset.mem_insert.mp hi with rfl | his <;> [exact hxa; exact hxs i his]

private lemma isCompactOperator_clm_zero : IsCompactOperator (0 : Lp E p μ →L[𝕜] Lp E p μ) := by
  change IsCompactOperator (0 : Lp E p μ → Lp E p μ); convert isCompactOperator_zero
private lemma isCompactOperator_clm_add {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) : IsCompactOperator (A + B) := by
  convert hA.add hB
private lemma isCompactOperator_clm_neg {A : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) : IsCompactOperator (-A) := by convert hA.neg
private lemma isCompactOperator_clm_smul {A : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) (c : 𝕜) : IsCompactOperator (c • A) := by convert hA.smul c
private lemma isCompactOperator_clm_comp {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) : IsCompactOperator (B.comp A) := by convert hA.clm_comp B; rfl
private lemma isCompactOperator_comp_clm {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) : IsCompactOperator (A.comp B) := by convert hA.comp_clm B; rfl

private lemma isCompactOperator_sum {ι : Type*} {s : Finset ι}
    (T : ι → Lp E p μ →L[𝕜] Lp E p μ) (hT : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator ((∑ i ∈ s, T i : Lp E p μ →L[𝕜] Lp E p μ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_clm_zero (𝕜 := 𝕜)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isCompactOperator_clm_add (hT a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private lemma essentialNorm_eq_zero_of_compact {T : Lp E p μ →L[𝕜] Lp E p μ}
    (hT : IsCompactOperator T) : T.essentialNorm = 0 :=
  ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator (by convert hT)

private lemma essentialNorm_add_of_compact (T : Lp E p μ →L[𝕜] Lp E p μ)
    {K : Lp E p μ →L[𝕜] Lp E p μ} (hK : IsCompactOperator K) :
    (T + K).essentialNorm = T.essentialNorm :=
  ContinuousLinearMap.essentialNorm_add_of_isCompactOperator T (by convert hK)

/-- Right-compression by a smaller indicator projection decreases essential norm when `v ⊆ u`. -/
theorem essentialNorm_comp_indicatorProjLp_mono (T : Lp E p μ →L[𝕜] Lp E p μ)
    {v u : Set α} (hvu : v ⊆ u) (hv : MeasurableSet v) (hu : MeasurableSet u) :
    (T.comp (indicatorProjLp μ p 𝕜 v hv)).essentialNorm ≤
      (T.comp (indicatorProjLp μ p 𝕜 u hu)).essentialNorm := by
  rw [← indicatorProjLp_comp_of_subset_right hvu hv hu, ← ContinuousLinearMap.comp_assoc]
  exact (ContinuousLinearMap.essentialNorm_comp_le_right _ _).trans
    (mul_le_of_le_one_right (ContinuousLinearMap.essentialNorm_nonneg _)
      (opNorm_indicatorProjLp_le hv))

/-- Left-compression by a smaller indicator projection decreases essential norm when `v ⊆ u`. -/
theorem essentialNorm_indicatorProjLp_comp_mono (T : Lp E p μ →L[𝕜] Lp E p μ)
    {v u : Set α} (hvu : v ⊆ u) (hv : MeasurableSet v) (hu : MeasurableSet u) :
    ((indicatorProjLp μ p 𝕜 v hv).comp T).essentialNorm ≤
      ((indicatorProjLp μ p 𝕜 u hu).comp T).essentialNorm := by
  rw [← indicatorProjLp_comp_of_subset hvu hv hu, ContinuousLinearMap.comp_assoc]
  exact (ContinuousLinearMap.essentialNorm_comp_le_left _ _).trans
    (mul_le_of_le_one_left (ContinuousLinearMap.essentialNorm_nonneg _)
      (opNorm_indicatorProjLp_le hv))

/-- Compression of an operator `A` on both sides by indicator projections has norm at most
`‖A‖`. -/
theorem opNorm_indicatorProjLp_comp_le {u v : Set α} (hu : MeasurableSet u)
    (hv : MeasurableSet v) (A : Lp E p μ →L[𝕜] Lp E p μ) :
    ‖(indicatorProjLp μ p 𝕜 u hu).comp (A.comp (indicatorProjLp μ p 𝕜 v hv))‖ ≤ ‖A‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    calc ‖indicatorProjLp (E := E) μ p 𝕜 u hu‖ * ‖A.comp (indicatorProjLp μ p 𝕜 v hv)‖
      _ ≤ 1 * (‖A‖ * ‖indicatorProjLp (E := E) μ p 𝕜 v hv‖) :=
          mul_le_mul (opNorm_indicatorProjLp_le hu) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖A‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (opNorm_indicatorProjLp_le hv) (norm_nonneg A)) zero_le_one
      _ = ‖A‖ := by ring

/-- For `1 ≤ p < ∞`, the `p`-th power of the norm of a finite sum of vectors supported on pairwise
disjoint measurable sets equals the sum of the `p`-th powers of their norms. -/
theorem norm_rpow_sum_indicatorProjLp {ι : Type*} (hp : p ≠ ∞) (s : Finset ι)
    (v : ι → Set α) (hv : ∀ i, MeasurableSet (v i))
    (hdisj : (s : Set ι).Pairwise (Disjoint on v)) (g : ι → Lp E p μ) :
    ‖∑ i ∈ s, indicatorProjLp μ p 𝕜 (v i) (hv i) (g i)‖ ^ p.toReal =
      ∑ i ∈ s, ‖indicatorProjLp μ p 𝕜 (v i) (hv i) (g i)‖ ^ p.toReal := by
  let f : ι → Lp E p μ := fun i ↦ indicatorProjLp μ p 𝕜 (v i) (hv i) (g i)
  let S : Lp E p μ := ∑ i ∈ s, f i
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have eLp_rpow : ∀ h : Lp E p μ,
      eLpNorm h p μ ^ p.toReal = ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ := fun h ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable h),
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have h_ae_eq : (fun x ↦ ‖S x‖ₑ ^ p.toReal) =ᵐ[μ] fun x ↦ ∑ i ∈ s, ‖f i x‖ₑ ^ p.toReal := by
    have hf_ae := ae_forall_mem_finset s (fun i x ↦ f i x = (v i).indicator (g i) x)
      fun i _ ↦ coeFn_indicatorProjLp (hv i) (g i)
    filter_upwards [Lp.coeFn_fun_finsetSum s f, hf_ae] with x hx hfx
    change ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal = _; rw [hx]
    by_cases hex : ∃ k ∈ s, x ∈ v k
    · obtain ⟨k, hks, hxk⟩ := hex
      have hz : ∀ i ∈ s, i ≠ k → (v i).indicator (g i) x = 0 := fun i hi hik ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hks hi hik.symm) hxk) _
      rw [Finset.sum_eq_single k (fun i hi hik ↦ by rw [hfx i hi, hz i hi hik])
          (fun hk ↦ False.elim (hk hks)),
        hfx k hks, Set.indicator_of_mem hxk, Finset.sum_eq_single k (fun i hi hik ↦ by
          rw [hfx i hi, hz i hi hik, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos])
          (fun hk ↦ False.elim (hk hks)),
        hfx k hks, Set.indicator_of_mem hxk]
    · push Not at hex
      have h0 : ∀ i ∈ s, f i x = 0 := fun i hi ↦ by
        rw [hfx i hi, Set.indicator_of_notMem (hex i hi)]
      simp only [Finset.sum_eq_zero h0, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
      exact (Finset.sum_eq_zero fun i hi ↦ by
        rw [h0 i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]).symm
  have h_enn : eLpNorm S p μ ^ p.toReal = ∑ i ∈ s, eLpNorm (f i) p μ ^ p.toReal := by
    rw [eLp_rpow S, lintegral_congr_ae h_ae_eq,
      lintegral_finsetSum' s fun i _ ↦ (Lp.aestronglyMeasurable (f i)).eNorm.pow_const p.toReal]
    exact Finset.sum_congr rfl fun i _ ↦ (eLp_rpow (f i)).symm
  have hreal := congrArg ENNReal.toReal h_enn
  rw [ENNReal.toReal_sum fun i _ ↦
    (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (Lp.eLpNorm_ne_top (f i))).ne] at hreal
  simpa only [S, Lp.norm_def, ← ENNReal.toReal_rpow] using hreal

private lemma ae_norm_le_norm_top (u : Lp E ∞ μ) : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖u‖ := by
  have h_ess : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ eLpNorm u ∞ μ := by
    simpa only [eLpNorm_exponent_top (Lp.aestronglyMeasurable u),
      eLpNormEssSup_eq_essSup_eNorm] using
      ae_le_essSup (μ := μ) (f := fun x ↦ ‖u x‖ₑ)
  filter_upwards [h_ess] with x hx
  simpa only [Lp.norm_def, toReal_eNorm] using
    ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hx

private lemma norm_finsetSum_top_le_of_disjoint_indicator {ι : Type*} (s : Finset ι)
    (v : ι → Set α) (hdisj_v : (s : Set ι).Pairwise (Disjoint on v))
    (h : ι → Lp E ∞ μ) {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ i ∈ s, ∀ᵐ x ∂μ, h i x = (v i).indicator (h i) x)
    (hnorm : ∀ i ∈ s, ‖h i‖ ≤ M) :
    ‖∑ i ∈ s, h i‖ ≤ M := by
  have h_ae : ∀ᵐ x ∂μ, ∀ i ∈ s, h i x = (v i).indicator (h i) x ∧ ‖h i x‖ ≤ M := by
    refine ae_forall_mem_finset s _ fun i hi ↦ ?_
    filter_upwards [hsupp i hi, ae_norm_le_norm_top (h i)] with x hx1 hx2
    exact ⟨hx1, hx2.trans (hnorm i hi)⟩
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal hM (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [Lp.coeFn_fun_finsetSum s h, h_ae] with x hx hT
  rw [hx]
  by_cases hex : ∃ k ∈ s, x ∈ v k
  · obtain ⟨k, hks, hxk⟩ := hex
    rw [Finset.sum_eq_single k (fun i hi hik ↦ by
      rw [(hT i hi).1, Set.indicator_of_notMem
        (Set.disjoint_left.mp (hdisj_v hks hi hik.symm) hxk)])
      (fun hk ↦ False.elim (hk hks))]
    exact (hT k hks).2
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [(hT i hi).1, Set.indicator_of_notMem (hex i hi)], norm_zero]
    exact hM

private lemma indicatorProjLp_idem (v : Set α) (hv : MeasurableSet v) (g : Lp E p μ) :
    indicatorProjLp μ p 𝕜 v hv (indicatorProjLp μ p 𝕜 v hv g) =
      indicatorProjLp μ p 𝕜 v hv g := by
  have h := congrArg (fun L : Lp E p μ →L[𝕜] Lp E p μ ↦ L g)
    (indicatorProjLp_comp_self (μ := μ) (p := p) (𝕜 := 𝕜) (E := E) hv)
  simpa only [ContinuousLinearMap.comp_apply] using h

private lemma norm_sum_indicatorProjLp_comp_le_top {ι : Type*} (s : Finset ι)
    (v w : ι → Set α) (hv : ∀ i, MeasurableSet (v i)) (hw : ∀ i, MeasurableSet (w i))
    (hdisj_v : (s : Set ι).Pairwise (Disjoint on v))
    (B : ι → (Lp E ∞ μ →L[𝕜] Lp E ∞ μ)) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i ∈ s, ‖(indicatorProjLp μ ∞ 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ ∞ 𝕜 (w i) (hw i)))‖ ≤ C) :
    ‖∑ i ∈ s, (indicatorProjLp μ ∞ 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ ∞ 𝕜 (w i) (hw i)))‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  rw [sum_apply]
  refine norm_finsetSum_top_le_of_disjoint_indicator s v hdisj_v
    (fun i ↦ ((indicatorProjLp μ ∞ 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ ∞ 𝕜 (w i) (hw i)))) f)
    (mul_nonneg hC (norm_nonneg f)) (fun i _ ↦ ?_) (fun i hi ↦ ?_)
  · have hproj : indicatorProjLp μ ∞ 𝕜 (v i) (hv i)
        (((indicatorProjLp μ ∞ 𝕜 (v i) (hv i)).comp
          ((B i).comp (indicatorProjLp μ ∞ 𝕜 (w i) (hw i)))) f) =
        ((indicatorProjLp μ ∞ 𝕜 (v i) (hv i)).comp
          ((B i).comp (indicatorProjLp μ ∞ 𝕜 (w i) (hw i)))) f := by
      simp only [ContinuousLinearMap.comp_apply, indicatorProjLp_idem]
    have h := coeFn_indicatorProjLp (𝕜 := 𝕜) (hv i)
      (((indicatorProjLp μ ∞ 𝕜 (v i) (hv i)).comp
        ((B i).comp (indicatorProjLp μ ∞ 𝕜 (w i) (hw i)))) f)
    rwa [hproj] at h
  · exact (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (hB i hi) (norm_nonneg f))

private lemma norm_sum_indicatorProjLp_comp_le_of_ne_top {ι : Type*} (hp : p ≠ ∞) (s : Finset ι)
    (v w : ι → Set α) (hv : ∀ i, MeasurableSet (v i)) (hw : ∀ i, MeasurableSet (w i))
    (hdisj_v : (s : Set ι).Pairwise (Disjoint on v))
    (hdisj_w : (s : Set ι).Pairwise (Disjoint on w))
    (B : ι → (Lp E p μ →L[𝕜] Lp E p μ)) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i ∈ s, ‖(indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))‖ ≤ C) :
    ‖∑ i ∈ s, (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  let T : ι → Lp E p μ →L[𝕜] Lp E p μ := fun i ↦
    (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))
  have hsum_apply : (∑ i ∈ s, T i) f = ∑ i ∈ s, T i f := sum_apply s T f
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have h_each : ∀ i ∈ s, ‖T i f‖ ^ p.toReal ≤
      C ^ p.toReal * ‖indicatorProjLp μ p 𝕜 (w i) (hw i) f‖ ^ p.toReal := fun i hi ↦ by
    have hcomp : T i (indicatorProjLp μ p 𝕜 (w i) (hw i) f) = T i f := by
      change (T i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)) f = T i f
      simp only [T, ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_self]
    have hTi : ‖T i f‖ ≤ C * ‖indicatorProjLp μ p 𝕜 (w i) (hw i) f‖ := by
      rw [← hcomp]
      exact ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB i hi) (norm_nonneg _))
    exact (Real.rpow_le_rpow (norm_nonneg _) hTi hp_pos.le).trans_eq
      (Real.mul_rpow hC (norm_nonneg _))
  have hw_sum : ‖∑ i ∈ s, indicatorProjLp μ p 𝕜 (w i) (hw i) f‖ ≤ ‖f‖ := by
    have hsw : (∑ i ∈ s, indicatorProjLp μ p 𝕜 (w i) (hw i)) f =
        ∑ i ∈ s, indicatorProjLp μ p 𝕜 (w i) (hw i) f :=
      sum_apply s _ f
    rw [← hsw, ← indicatorProjLp_biUnion_of_disjoint s w hw hdisj_w]
    exact norm_indicatorProjLp_le _ f
  have hpow_le : ‖(∑ i ∈ s, T i) f‖ ^ p.toReal ≤ (C * ‖f‖) ^ p.toReal := by
    calc ‖(∑ i ∈ s, T i) f‖ ^ p.toReal
      _ = ∑ i ∈ s, ‖T i f‖ ^ p.toReal := by
          rw [hsum_apply]
          simpa only [T, ContinuousLinearMap.comp_apply] using
            norm_rpow_sum_indicatorProjLp hp s v hv hdisj_v
              (fun i ↦ B i (indicatorProjLp μ p 𝕜 (w i) (hw i) f))
      _ ≤ ∑ i ∈ s, C ^ p.toReal * ‖indicatorProjLp μ p 𝕜 (w i) (hw i) f‖ ^ p.toReal :=
          Finset.sum_le_sum h_each
      _ = C ^ p.toReal * ‖∑ i ∈ s, indicatorProjLp μ p 𝕜 (w i) (hw i) f‖ ^ p.toReal := by
          rw [← Finset.mul_sum, norm_rpow_sum_indicatorProjLp hp s w hw hdisj_w (fun _ ↦ f)]
      _ ≤ C ^ p.toReal * ‖f‖ ^ p.toReal := by gcongr
      _ = (C * ‖f‖) ^ p.toReal := (Real.mul_rpow hC (norm_nonneg _)).symm
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) hp_pos).mp hpow_le

/-- Operator-norm bound for a finite sum of operators sandwiched between pairwise disjoint
indicator projections: if each term `P_{v i} ∘L B i ∘L P_{w i}` has norm at most `C`, so does
their sum. -/
theorem norm_sum_indicatorProjLp_comp_le {ι : Type*} (s : Finset ι)
    (v w : ι → Set α) (hv : ∀ i, MeasurableSet (v i)) (hw : ∀ i, MeasurableSet (w i))
    (hdisj_v : (s : Set ι).Pairwise (Disjoint on v))
    (hdisj_w : (s : Set ι).Pairwise (Disjoint on w))
    (B : ι → (Lp E p μ →L[𝕜] Lp E p μ)) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i ∈ s, ‖(indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))‖ ≤ C) :
    ‖∑ i ∈ s, (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))‖ ≤ C := by
  by_cases hp : p = ∞
  · subst hp
    exact norm_sum_indicatorProjLp_comp_le_top s v w hv hw hdisj_v B hC hB
  · exact norm_sum_indicatorProjLp_comp_le_of_ne_top hp s v w hv hw hdisj_v hdisj_w B hC hB

/-- Essential-norm bound for a finite sum of operators sandwiched between pairwise disjoint
indicator projections: if each term `P_{v i} ∘L B i ∘L P_{w i}` has essential norm at most `C`,
so does their sum. -/
theorem essentialNorm_sum_indicatorProjLp_comp_le {ι : Type*} (s : Finset ι)
    (v w : ι → Set α) (hv : ∀ i, MeasurableSet (v i)) (hw : ∀ i, MeasurableSet (w i))
    (hdisj_v : (s : Set ι).Pairwise (Disjoint on v))
    (hdisj_w : (s : Set ι).Pairwise (Disjoint on w))
    (B : ι → (Lp E p μ →L[𝕜] Lp E p μ)) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i ∈ s, ((indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))).essentialNorm ≤ C) :
    (∑ i ∈ s, (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
      ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))).essentialNorm ≤ C := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∀ i, ∃ K : Lp E p μ →L[𝕜] Lp E p μ, IsCompactOperator K ∧
      (i ∈ s → ‖(indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
        ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i))) - K‖ < C + ε) := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨K, hK_cpt, hK_lt⟩ := ContinuousLinearMap.essentialNorm_lt_iff.mp
        ((hB i hi).trans_lt (lt_add_of_pos_right C hε))
      exact ⟨K, hK_cpt, fun _ ↦ hK_lt⟩
    · exact ⟨0, isCompactOperator_clm_zero (𝕜 := 𝕜), fun h ↦ False.elim (hi h)⟩
  choose K hK_cpt hK_norm using hex
  let Ksum : Lp E p μ →L[𝕜] Lp E p μ := ∑ i ∈ s,
    (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp ((K i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))
  have hKsum_cpt : IsCompactOperator Ksum := isCompactOperator_sum _ fun i _ ↦
    isCompactOperator_clm_comp (isCompactOperator_comp_clm (hK_cpt i))
  have hsub_eq : (∑ i ∈ s, (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
        ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i)))) - Ksum =
      ∑ i ∈ s, (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
        ((B i - K i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i))) := by
    simp only [Ksum, ← Finset.sum_sub_distrib, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.essentialNorm_le_norm_sub _ (by convert hKsum_cpt)).trans ?_
  rw [hsub_eq]
  refine norm_sum_indicatorProjLp_comp_le s v w hv hw hdisj_v hdisj_w (fun i ↦ B i - K i)
    (by linarith) fun i hi ↦ ?_
  have hid : (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
      ((B i - K i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i))) =
      (indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
        (((indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
          ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i))) - K i).comp
          (indicatorProjLp μ p 𝕜 (w i) (hw i))) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_self]
    simp only [← ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_self]
  rw [hid]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖indicatorProjLp (E := E) μ p 𝕜 (v i) (hv i)‖ *
        ‖((indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
          ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i))) - K i).comp
          (indicatorProjLp μ p 𝕜 (w i) (hw i))‖
    _ ≤ 1 * (‖(indicatorProjLp μ p 𝕜 (v i) (hv i)).comp
          ((B i).comp (indicatorProjLp μ p 𝕜 (w i) (hw i))) - K i‖ *
          ‖indicatorProjLp (E := E) μ p 𝕜 (w i) (hw i)‖) := by
        refine mul_le_mul (opNorm_indicatorProjLp_le (hv i))
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((C + ε) * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hK_norm i hi).le
          (opNorm_indicatorProjLp_le (hw i)) (norm_nonneg _) (by linarith)) zero_le_one
    _ = C + ε := by ring

end DisjointSum

/-! ### Finite inclusion-exclusion decomposition -/

section InclusionExclusion

private lemma coeFn_zsmul {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup E] (k : ℤ) (g : Lp E p μ) : ⇑(k • g) =ᵐ[μ] fun x ↦ k • g x := by
  have hnat : ∀ n : ℕ, ⇑((n : ℤ) • g) =ᵐ[μ] fun x ↦ (n : ℤ) • g x := fun n ↦ by
    induction n with
    | zero =>
        filter_upwards [Lp.coeFn_zero E p μ] with x hx
        rw [Nat.cast_zero, zero_smul, hx, Pi.zero_apply, zero_smul]
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
        filter_upwards [Lp.coeFn_add ((n : ℤ) • g) g, ih] with x hx hih
        rw [hx, Pi.add_apply, hih, add_zsmul, one_zsmul]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · filter_upwards [Lp.coeFn_neg ((n : ℤ) • g), hnat n] with x hneg hn
    rw [neg_smul, hneg, Pi.neg_apply, hn, neg_smul]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma comp_zsmul (T : Lp E p μ →L[𝕜] Lp E p μ) (k : ℤ) (S : Lp E p μ →L[𝕜] Lp E p μ) :
    T.comp (k • S) = k • (T.comp S) := by ext1 f; simp [ContinuousLinearMap.comp_apply, map_zsmul]
private lemma zsmul_comp (k : ℤ) (T S : Lp E p μ →L[𝕜] Lp E p μ) :
    (k • T).comp S = k • (T.comp S) := by ext1 f; simp [ContinuousLinearMap.comp_apply]

/-- Inclusion-exclusion decomposition for the indicator projection onto a finite union of
measurable sets. -/
theorem indicatorProjLp_biUnion_eq_sum_powerset {ι : Type*} (s : Finset ι) (u : ι → Set α)
    (hu : ∀ i, MeasurableSet (u i)) :
    indicatorProjLp (E := E) μ p 𝕜 (⋃ i ∈ s, u i)
        (MeasurableSet.biUnion s.countable_toSet fun i _ ↦ hu i) =
      ∑ J ∈ s.powerset.filter Finset.Nonempty, ((-1 : ℤ) ^ (J.card - 1)) •
        indicatorProjLp (E := E) μ p 𝕜 (⋂ i ∈ J, u i)
          (MeasurableSet.biInter J.countable_toSet fun i _ ↦ hu i) := by
  classical
  let sP := s.powerset.filter Finset.Nonempty
  let T : Finset ι → Lp E p μ →L[𝕜] Lp E p μ := fun J ↦ ((-1 : ℤ) ^ (J.card - 1)) •
    indicatorProjLp μ p 𝕜 (⋂ i ∈ J, u i) (MeasurableSet.biInter J.countable_toSet fun i _ ↦ hu i)
  ext1 f; rw [sum_apply, indicatorProjLp_eq_iff]
  have hT_ae : ∀ᵐ x ∂μ, ∀ J ∈ sP, (T J f) x =
      ((-1 : ℤ) ^ (J.card + 1)) • Set.indicator (⋂ i ∈ J, u i) f x := by
    refine ae_forall_mem_finset sP _ fun J hJ ↦ ?_
    have hpow : (-1 : ℤ) ^ (J.card + 1) = (-1 : ℤ) ^ (J.card - 1) := by
      have hpos : 1 ≤ J.card := (Finset.mem_filter.mp hJ).2.card_pos
      rw [show J.card + 1 = (J.card - 1) + 2 by omega, pow_add]; norm_num
    have hsmul : ⇑(T J f) =ᵐ[μ] fun x ↦ ((-1 : ℤ) ^ (J.card - 1)) •
        (indicatorProjLp μ p 𝕜 (⋂ i ∈ J, u i)
          (MeasurableSet.biInter J.countable_toSet fun i _ ↦ hu i) f) x := by
      simpa only [T, smul_apply] using coeFn_zsmul ((-1 : ℤ) ^ (J.card - 1)) _
    filter_upwards [hsmul, coeFn_indicatorProjLp (𝕜 := 𝕜)
      (MeasurableSet.biInter J.countable_toSet fun i _ ↦ hu i) f] with x hx1 hx2
    rw [hx1, hpow]; exact congrArg (_ • ·) hx2
  filter_upwards [Lp.coeFn_fun_finsetSum sP (fun J ↦ T J f), hT_ae] with x hx_sum hTx
  rw [hx_sum, Finset.indicator_biUnion_eq_sum_powerset s u f x]
  exact Finset.sum_congr rfl fun J hJ ↦ (hTx J hJ).symm

/-- Inclusion-exclusion decomposition for `P_F` when `F ⊆ ⋃ i ∈ s, u i` (`P_F` on the left). -/
theorem indicatorProjLp_eq_sum_powerset_of_subset {ι : Type*} {F : Set α} (hF : MeasurableSet F)
    (s : Finset ι) (u : ι → Set α) (hu : ∀ i, MeasurableSet (u i)) (hsub : F ⊆ ⋃ i ∈ s, u i) :
    indicatorProjLp (E := E) μ p 𝕜 F hF =
      ∑ J ∈ s.powerset.filter Finset.Nonempty, ((-1 : ℤ) ^ (J.card - 1)) •
        ((indicatorProjLp μ p 𝕜 F hF).comp
          (indicatorProjLp μ p 𝕜 (⋂ i ∈ J, u i)
            (MeasurableSet.biInter J.countable_toSet fun i _ ↦ hu i))) := by
  have hU := MeasurableSet.biUnion s.countable_toSet fun i _ ↦ hu i
  conv_lhs =>
    rw [← indicatorProjLp_comp_of_subset hsub hF hU, indicatorProjLp_biUnion_eq_sum_powerset s u hu,
      ContinuousLinearMap.comp_finsetSum]
  exact Finset.sum_congr rfl fun J _ ↦ comp_zsmul _ _ _

/-- Inclusion-exclusion decomposition for `P_F` when `F ⊆ ⋃ i ∈ s, u i` (`P_F` on the right). -/
theorem indicatorProjLp_eq_sum_powerset_of_subset_right {ι : Type*} {F : Set α}
    (hF : MeasurableSet F) (s : Finset ι) (u : ι → Set α) (hu : ∀ i, MeasurableSet (u i))
    (hsub : F ⊆ ⋃ i ∈ s, u i) :
    indicatorProjLp (E := E) μ p 𝕜 F hF =
      ∑ J ∈ s.powerset.filter Finset.Nonempty, ((-1 : ℤ) ^ (J.card - 1)) •
        ((indicatorProjLp μ p 𝕜 (⋂ i ∈ J, u i)
            (MeasurableSet.biInter J.countable_toSet fun i _ ↦ hu i)).comp
          (indicatorProjLp μ p 𝕜 F hF)) := by
  have hU := MeasurableSet.biUnion s.countable_toSet fun i _ ↦ hu i
  conv_lhs =>
    rw [← indicatorProjLp_comp_of_subset_right hsub hF hU,
      indicatorProjLp_biUnion_eq_sum_powerset s u hu, ContinuousLinearMap.finsetSum_comp]
  exact Finset.sum_congr rfl fun J _ ↦ zsmul_comp _ _ _

/-- Factoring the projection onto a finite intersection by splitting off one member `i₀ ∈ J`. -/
theorem indicatorProjLp_biInter_eq_comp_erase {ι : Type*} [DecidableEq ι] (J : Finset ι)
    {i₀ : ι} (hi₀ : i₀ ∈ J) (u : ι → Set α) (hu : ∀ i, MeasurableSet (u i)) :
    indicatorProjLp (E := E) μ p 𝕜 (⋂ i ∈ J, u i)
        (MeasurableSet.biInter J.countable_toSet fun i _ ↦ hu i) =
      (indicatorProjLp μ p 𝕜 (u i₀) (hu i₀)).comp
        (indicatorProjLp μ p 𝕜 (⋂ i ∈ J.erase i₀, u i)
          (MeasurableSet.biInter (J.erase i₀).countable_toSet fun i _ ↦ hu i)) := by
  rw [indicatorProjLp_comp_indicatorProjLp]; refine indicatorProjLp_congr ?_ _ _; ext x
  simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_erase]
  exact ⟨fun hx ↦ ⟨hx i₀ hi₀, fun i ⟨_, hi⟩ ↦ hx i hi⟩,
    fun ⟨hx0, hxrest⟩ i hi ↦ if h : i = i₀ then h ▸ hx0 else hxrest i ⟨h, hi⟩⟩

end InclusionExclusion

/-! ### Operators of local type -/

section LocalType

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The zero operator is of local type. -/
@[simp]
theorem isLocalType_zero : IsLocalType (0 : Lp E p μ →L[𝕜] Lp E p μ) := fun _ _ _ _ _ _ _ ↦ by
  rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  exact isCompactOperator_clm_zero (𝕜 := 𝕜)

/-- The identity operator `ContinuousLinearMap.id` is of local type. -/
@[simp]
theorem isLocalType_id : IsLocalType (ContinuousLinearMap.id 𝕜 (Lp E p μ)) :=
  fun _ _ _ _ hd h₁ h₂ ↦ by
    rw [ContinuousLinearMap.id_comp, indicatorProjLp_comp_of_disjoint hd h₁ h₂]
    exact isCompactOperator_clm_zero (𝕜 := 𝕜)

/-- The unit operator `1` is of local type. -/
@[simp]
theorem isLocalType_one : IsLocalType (1 : Lp E p μ →L[𝕜] Lp E p μ) := isLocalType_id

/-- Sums of operators of local type are of local type. -/
theorem isLocalType_add {A B : Lp E p μ →L[𝕜] Lp E p μ} (hA : IsLocalType A)
    (hB : IsLocalType B) : IsLocalType (A + B) := fun F₁ F₂ h1 h2 hd hF₁ hF₂ ↦ by
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  exact isCompactOperator_clm_add (hA F₁ F₂ h1 h2 hd hF₁ hF₂) (hB F₁ F₂ h1 h2 hd hF₁ hF₂)

/-- Negations of operators of local type are of local type. -/
theorem isLocalType_neg {A : Lp E p μ →L[𝕜] Lp E p μ} (hA : IsLocalType A) : IsLocalType (-A) :=
  fun F₁ F₂ h1 h2 hd hF₁ hF₂ ↦ by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
    exact isCompactOperator_clm_neg (hA F₁ F₂ h1 h2 hd hF₁ hF₂)

/-- Differences of operators of local type are of local type. -/
theorem isLocalType_sub {A B : Lp E p μ →L[𝕜] Lp E p μ} (hA : IsLocalType A)
    (hB : IsLocalType B) : IsLocalType (A - B) := by
  simpa only [sub_eq_add_neg] using isLocalType_add hA (isLocalType_neg hB)

/-- Scalar multiples of operators of local type are of local type. -/
theorem isLocalType_smul {A : Lp E p μ →L[𝕜] Lp E p μ} (hA : IsLocalType A) (c : 𝕜) :
    IsLocalType (c • A) := fun F₁ F₂ h1 h2 hd hF₁ hF₂ ↦ by
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact isCompactOperator_clm_smul (hA F₁ F₂ h1 h2 hd hF₁ hF₂) c

/-- Every compact operator is of local type. -/
theorem isLocalType_of_isCompactOperator {A : Lp E p μ →L[𝕜] Lp E p μ} (hA : IsCompactOperator A) :
    IsLocalType A := fun F₁ F₂ _ _ _ hF₁ hF₂ ↦
  isCompactOperator_clm_comp (B := indicatorProjLp μ p 𝕜 F₁ hF₁)
    (isCompactOperator_comp_clm (B := indicatorProjLp μ p 𝕜 F₂ hF₂) hA)

/-- Every indicator projection is of local type. -/
@[simp]
theorem isLocalType_indicatorProjLp (F : Set α) (hF : MeasurableSet F) :
    IsLocalType (indicatorProjLp (E := E) μ p 𝕜 F hF) := fun F₁ F₂ _ _ hdisj hF₁ hF₂ ↦ by
  rw [indicatorProjLp_comp_indicatorProjLp, indicatorProjLp_comp_indicatorProjLp,
    indicatorProjLp_congr (by rw [← Set.inter_assoc, Set.inter_comm F₁ F, Set.inter_assoc,
      hdisj.inter_eq, Set.inter_empty]) _ MeasurableSet.empty, indicatorProjLp_empty]
  exact isCompactOperator_clm_zero (𝕜 := 𝕜)

section OpensMeasurable

variable [OpensMeasurableSpace α]

/-- If `A` is of local type, `K` is closed and `K ⊆ interior K'`, and `P_{K'} ∘L A ∘L P_{K'}`
is compact, then `P_K ∘L A` is compact. -/
theorem IsLocalType.isCompactOperator_indicatorProjLp_comp {A : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsLocalType A) {K K' : Set α} (hKc : IsClosed K) (hK : MeasurableSet K)
    (hKK' : K ⊆ interior K') {hK' : MeasurableSet K'}
    (hcomp : IsCompactOperator ((indicatorProjLp μ p 𝕜 K' hK').comp
      (A.comp (indicatorProjLp μ p 𝕜 K' hK')))) :
    IsCompactOperator ((indicatorProjLp μ p 𝕜 K hK).comp A) := by
  have hint : MeasurableSet (interior K') := isOpen_interior.measurableSet
  have heq : (indicatorProjLp μ p 𝕜 K hK).comp (A.comp (indicatorProjLp μ p 𝕜 (interior K') hint)) =
      (indicatorProjLp μ p 𝕜 K hK).comp
        (((indicatorProjLp μ p 𝕜 K' hK').comp (A.comp (indicatorProjLp μ p 𝕜 K' hK'))).comp
          (indicatorProjLp μ p 𝕜 (interior K') hint)) := by
    simp only [ContinuousLinearMap.comp_assoc,
      indicatorProjLp_comp_of_subset_right interior_subset hint hK']
    simp only [← ContinuousLinearMap.comp_assoc,
      indicatorProjLp_comp_of_subset (hKK'.trans interior_subset) hK hK']
  rw [← ContinuousLinearMap.comp_id ((indicatorProjLp μ p 𝕜 K hK).comp A),
    ← ContinuousLinearMap.one_def, ← indicatorProjLp_add_compl hint, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_assoc, heq]
  exact isCompactOperator_clm_add (isCompactOperator_clm_comp (isCompactOperator_comp_clm hcomp))
    (hA K (interior K')ᶜ hKc isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hKK') hK hint.compl)

/-- If `A` is of local type, `K` is closed and `K ⊆ interior K'`, and `P_{K'} ∘L A ∘L P_{K'}`
is compact, then `A ∘L P_K` is compact. -/
theorem IsLocalType.isCompactOperator_comp_indicatorProjLp {A : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsLocalType A) {K K' : Set α} (hKc : IsClosed K) (hK : MeasurableSet K)
    (hKK' : K ⊆ interior K') {hK' : MeasurableSet K'}
    (hcomp : IsCompactOperator ((indicatorProjLp μ p 𝕜 K' hK').comp
      (A.comp (indicatorProjLp μ p 𝕜 K' hK')))) :
    IsCompactOperator (A.comp (indicatorProjLp μ p 𝕜 K hK)) := by
  have hint : MeasurableSet (interior K') := isOpen_interior.measurableSet
  have heq : (indicatorProjLp μ p 𝕜 (interior K') hint).comp
        (A.comp (indicatorProjLp μ p 𝕜 K hK)) =
      (indicatorProjLp μ p 𝕜 (interior K') hint).comp
        (((indicatorProjLp μ p 𝕜 K' hK').comp (A.comp (indicatorProjLp μ p 𝕜 K' hK'))).comp
          (indicatorProjLp μ p 𝕜 K hK)) := by
    simp only [ContinuousLinearMap.comp_assoc,
      indicatorProjLp_comp_of_subset_right (hKK'.trans interior_subset) hK hK']
    simp only [← ContinuousLinearMap.comp_assoc,
      indicatorProjLp_comp_of_subset interior_subset hint hK']
  rw [← ContinuousLinearMap.id_comp (A.comp (indicatorProjLp μ p 𝕜 K hK)),
    ← ContinuousLinearMap.one_def, ← indicatorProjLp_add_compl hint, ContinuousLinearMap.add_comp,
    heq]
  exact isCompactOperator_clm_add (isCompactOperator_clm_comp (isCompactOperator_comp_clm hcomp))
    (hA (interior K')ᶜ K isOpen_interior.isClosed_compl hKc
      (Set.disjoint_compl_left_iff_subset.mpr hKK') hint.compl hK)

/-- In a normal opens-measurable space, compositions of operators of local type are of local
type. -/
theorem isLocalType_comp [NormalSpace α] {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsLocalType A) (hB : IsLocalType B) : IsLocalType (A.comp B) := by
  intro F₁ F₂ hF₁c hF₂c hdisj hF₁ hF₂
  obtain ⟨U, hU_open, hF₁U, hUbar_F₂⟩ :=
    normal_exists_closure_subset hF₁c hF₂c.isOpen_compl hdisj.subset_compl_right
  have hU : MeasurableSet U := hU_open.measurableSet
  have hUbar : MeasurableSet (closure U) := isClosed_closure.measurableSet
  have hsplit : (indicatorProjLp μ p 𝕜 F₁ hF₁).comp
        ((A.comp B).comp (indicatorProjLp μ p 𝕜 F₂ hF₂)) =
      ((indicatorProjLp μ p 𝕜 F₁ hF₁).comp (A.comp (indicatorProjLp μ p 𝕜 U hU))).comp
          ((indicatorProjLp μ p 𝕜 (closure U) hUbar).comp
            (B.comp (indicatorProjLp μ p 𝕜 F₂ hF₂))) +
        ((indicatorProjLp μ p 𝕜 F₁ hF₁).comp (A.comp (indicatorProjLp μ p 𝕜 Uᶜ hU.compl))).comp
          (B.comp (indicatorProjLp μ p 𝕜 F₂ hF₂)) := by
    conv_lhs =>
      rw [ContinuousLinearMap.comp_assoc A B, ← ContinuousLinearMap.id_comp (B.comp _),
        ← ContinuousLinearMap.one_def, ← indicatorProjLp_add_compl hU]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_assoc]
    congr 1
    conv_lhs => rw [(indicatorProjLp_comp_of_subset (E := E) subset_closure hU hUbar).symm]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hsplit]
  exact isCompactOperator_clm_add
    (isCompactOperator_clm_comp (hB (closure U) F₂ isClosed_closure hF₂c
      (Set.subset_compl_iff_disjoint_right.mp hUbar_F₂) hUbar hF₂))
    (isCompactOperator_comp_clm (hA F₁ Uᶜ hF₁c hU_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hF₁U) hF₁ hU.compl))

end OpensMeasurable

section MulLp

variable [R1Space α] [BorelSpace α] [μ.InnerRegularCompactLTTop]

/-- Every indicator projection commutes with `BoundedContinuousFunction.mulLp`. -/
theorem indicatorProjLp_comp_mulLp (hp : p ≠ ∞) (F : α →ᵇ (E →L[𝕜] E)) {G : Set α}
    (hG : MeasurableSet G) :
    (indicatorProjLp μ p 𝕜 G hG).comp (F.mulLp μ p hp) =
      (F.mulLp μ p hp).comp (indicatorProjLp μ p 𝕜 G hG) := by
  ext1 f; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eq_comm,
    BoundedContinuousFunction.mulLp_eq_iff]
  filter_upwards [coeFn_indicatorProjLp (𝕜 := 𝕜) hG (F.mulLp μ p hp f), F.coeFn_mulLp hp f,
    coeFn_indicatorProjLp (𝕜 := 𝕜) hG f] with x hx1 hx2 hx3
  rw [hx1, hx3]; by_cases hx : x ∈ G <;> simp [hx, hx2]

/-- Multiplication operators `BoundedContinuousFunction.mulLp` are of local type. -/
theorem isLocalType_mulLp (hp : p ≠ ∞) (F : α →ᵇ (E →L[𝕜] E)) :
    IsLocalType (F.mulLp μ p hp) := by
  intro F₁ F₂ _ _ hdisj hF₁ hF₂
  rw [← ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_mulLp hp F hF₁,
    ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_of_disjoint hdisj hF₁ hF₂,
    ContinuousLinearMap.comp_zero]
  exact isCompactOperator_clm_zero (𝕜 := 𝕜)

end MulLp

end LocalType

end Papers.arxiv_1201_1749.SimonenkoLocal

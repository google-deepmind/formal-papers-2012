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

public import Papers.arxiv_1201_1749.LocalOperators

/-!
# Local Equivalence, Envelopes, and Concrete `L²(ℝ)` Witnesses

Continuation of Section 2.1 (`\label{sec:class-local-techn}`, lines 175–202) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`): permanence of
`LocallyEquivAt` under operations and composition, Simonenko's envelope calculus and
`envelopeApprox` essential-norm approximation, and positive/negative separation witnesses on
`L²(ℝ)`.

## Main declarations

* `Papers.«arxiv-1201.1749».SimonenkoLocal.locallyEquivAt_comp`: composition invariance of
  `LocallyEquivAt` in regular opens-measurable spaces.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.envelopeApprox_const_sub_proj_of_isLocalType`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.envelopeApprox_sub_diag_proj_essentialNorm_le`,
  `envelopeApprox_sub_diag_essentialNorm_le_of_pairwise_compact`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.exists_envelopeApprox_mulLp_sub_norm_lt`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.locallyEquivAt_envelopeApprox_of_mem_interior`:
  envelope reconstruction, essential-norm stability under piecewise local approximation, and
  interior local equivalence.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.mulLp_isLocalType_and_locallyEquivAt_real`,
  `Papers.«arxiv-1201.1749».SimonenkoLocal.not_isLocalType_translate_real`: positive and
  negative witnesses on `Lp ℂ 2 (volume : Measure ℝ)`.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:class-local-techn}`,
  `arXiv:1201.1749v1`): Definition `\label{de:local-equiv}` (lines 175–183;
  `locallyEquivAt_comp` assumes `[RegularSpace α] [OpensMeasurableSpace α]`),
  Simonenko 1965a `\S~I.5` and Eq. `\label{eq:envelope-approx}` (lines 188–201).

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_1201_1749.SimonenkoLocal

/-! ### Local equivalence properties and composition -/

section LocallyEquivAtProps

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma clm_isCompactOperator_zero : IsCompactOperator (0 : Lp E p μ →L[𝕜] Lp E p μ) := by
  change IsCompactOperator (0 : Lp E p μ → Lp E p μ); convert isCompactOperator_zero
private lemma clm_isCompactOperator_add {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) : IsCompactOperator (A + B) := by
  convert hA.add hB
private lemma clm_isCompactOperator_neg {A : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) : IsCompactOperator (-A) := by convert hA.neg
private lemma clm_isCompactOperator_comp {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) : IsCompactOperator (B.comp A) := by convert hA.clm_comp B; rfl
private lemma clm_isCompactOperator_comp_right {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsCompactOperator A) : IsCompactOperator (A.comp B) := by convert hA.comp_clm B; rfl

private lemma clm_isCompactOperator_sum {ι : Type*} {s : Finset ι}
    (T : ι → Lp E p μ →L[𝕜] Lp E p μ) (hT : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator ((∑ i ∈ s, T i : Lp E p μ →L[𝕜] Lp E p μ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact clm_isCompactOperator_zero (𝕜 := 𝕜)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact clm_isCompactOperator_add (hT a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private lemma clm_essentialNorm_eq_zero_of_compact {T : Lp E p μ →L[𝕜] Lp E p μ}
    (hT : IsCompactOperator T) : T.essentialNorm = 0 :=
  ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator (by convert hT)

private lemma clm_essentialNorm_add_of_compact (T : Lp E p μ →L[𝕜] Lp E p μ)
    {K : Lp E p μ →L[𝕜] Lp E p μ} (hK : IsCompactOperator K) :
    (T + K).essentialNorm = T.essentialNorm :=
  ContinuousLinearMap.essentialNorm_add_of_isCompactOperator T (by convert hK)

private lemma mul_div_add_one_lt {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    a * (ε / (a + 1)) < ε := by
  have ha1 : a + 1 ≠ 0 := by positivity
  calc a * (ε / (a + 1)) < (a + 1) * (ε / (a + 1)) := by gcongr; exact lt_add_one a
    _ = ε := by field_simp [ha1]

variable [TopologicalSpace α]

private lemma locallyEquivAt_add_of_sub {T₁ T₂ D : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (hD : D = T₁ + T₂)
    (h₁ : ∀ ε > 0, ∃ u ∈ 𝓝 x₀, ∃ hu : MeasurableSet u,
      (T₁.comp (indicatorProjLp μ p 𝕜 u hu)).essentialNorm < ε ∧
        ((indicatorProjLp μ p 𝕜 u hu).comp T₁).essentialNorm < ε)
    (h₂ : ∀ ε > 0, ∃ u ∈ 𝓝 x₀, ∃ hu : MeasurableSet u,
      (T₂.comp (indicatorProjLp μ p 𝕜 u hu)).essentialNorm < ε ∧
        ((indicatorProjLp μ p 𝕜 u hu).comp T₂).essentialNorm < ε) :
    ∀ ε > 0, ∃ u ∈ 𝓝 x₀, ∃ hu : MeasurableSet u,
      (D.comp (indicatorProjLp μ p 𝕜 u hu)).essentialNorm < ε ∧
        ((indicatorProjLp μ p 𝕜 u hu).comp D).essentialNorm < ε := fun ε hε ↦ by
  obtain ⟨u₁, hu₁_nhds, hu₁, hR₁, hL₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨u₂, hu₂_nhds, hu₂, hR₂, hL₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨u₁ ∩ u₂, Filter.inter_mem hu₁_nhds hu₂_nhds, hu₁.inter hu₂, ?_, ?_⟩
  · rw [hD, ContinuousLinearMap.add_comp]
    refine (ContinuousLinearMap.essentialNorm_add_le _ _).trans_lt ?_
    linarith [(essentialNorm_comp_indicatorProjLp_mono T₁
      Set.inter_subset_left (hu₁.inter hu₂) hu₁).trans_lt hR₁,
      (essentialNorm_comp_indicatorProjLp_mono T₂
      Set.inter_subset_right (hu₁.inter hu₂) hu₂).trans_lt hR₂]
  · rw [hD, ContinuousLinearMap.comp_add]
    refine (ContinuousLinearMap.essentialNorm_add_le _ _).trans_lt ?_
    linarith [(essentialNorm_indicatorProjLp_comp_mono T₁
      Set.inter_subset_left (hu₁.inter hu₂) hu₁).trans_lt hL₁,
      (essentialNorm_indicatorProjLp_comp_mono T₂
      Set.inter_subset_right (hu₁.inter hu₂) hu₂).trans_lt hL₂]

/-- Operators whose difference is compact are locally equivalent at every point. -/
theorem locallyEquivAt_of_isCompactOperator_sub {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (hK : IsCompactOperator (A - B)) (x₀ : α) : LocallyEquivAt A B x₀ := fun _ hε ↦
  ⟨Set.univ, Filter.univ_mem, MeasurableSet.univ,
    by rw [indicatorProjLp_univ, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      clm_essentialNorm_eq_zero_of_compact hK]; exact hε,
    by rw [indicatorProjLp_univ, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      clm_essentialNorm_eq_zero_of_compact hK]; exact hε⟩

/-- Operators with equal images in the Calkin algebra are locally equivalent at every point. -/
theorem locallyEquivAt_of_calkinMk_eq {A B : Lp E p μ →L[𝕜] Lp E p μ}
    (h : ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) A =
      ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) B) (x₀ : α) : LocallyEquivAt A B x₀ :=
  locallyEquivAt_of_isCompactOperator_sub (by convert ContinuousLinearMap.calkinMk_eq_iff.mp h) x₀

/-- Local equivalence at a point is reflexive. -/
@[simp]
theorem locallyEquivAt_refl (A : Lp E p μ →L[𝕜] Lp E p μ) (x₀ : α) : LocallyEquivAt A A x₀ :=
  locallyEquivAt_of_isCompactOperator_sub
    (by rw [sub_self]; exact clm_isCompactOperator_zero (𝕜 := 𝕜)) x₀

/-- Local equivalence at a point is symmetric. -/
theorem locallyEquivAt_symm {A B : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (h : LocallyEquivAt A B x₀) : LocallyEquivAt B A x₀ := fun ε hε ↦ by
  obtain ⟨u, hu_nhds, hu, hR, hL⟩ := h ε hε
  exact ⟨u, hu_nhds, hu,
    by simpa only [← neg_sub A B, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.essentialNorm_neg] using hR,
    by simpa only [← neg_sub A B, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.essentialNorm_neg] using hL⟩

/-- Symmetry equivalence for `LocallyEquivAt`. -/
theorem locallyEquivAt_comm {A B : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α} :
    LocallyEquivAt A B x₀ ↔ LocallyEquivAt B A x₀ := ⟨locallyEquivAt_symm, locallyEquivAt_symm⟩

/-- Local equivalence at a point is transitive. -/
theorem locallyEquivAt_trans {A B C : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (hAB : LocallyEquivAt A B x₀) (hBC : LocallyEquivAt B C x₀) : LocallyEquivAt A C x₀ :=
  locallyEquivAt_add_of_sub (sub_add_sub_cancel A B C).symm hAB hBC

/-- Local equivalence at a point is preserved under addition. -/
theorem locallyEquivAt_add {A₁ A₂ B₁ B₂ : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (h₁ : LocallyEquivAt A₁ B₁ x₀) (h₂ : LocallyEquivAt A₂ B₂ x₀) :
    LocallyEquivAt (A₁ + A₂) (B₁ + B₂) x₀ := locallyEquivAt_add_of_sub (by abel) h₁ h₂

/-- Local equivalence at a point is preserved under negation. -/
theorem locallyEquivAt_neg {A B : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (h : LocallyEquivAt A B x₀) : LocallyEquivAt (-A) (-B) x₀ := fun ε hε ↦ by
  obtain ⟨u, hu_nhds, hu, hR, hL⟩ := h ε hε
  have hneg : -A - -B = -(A - B) := by abel
  exact ⟨u, hu_nhds, hu,
    by rwa [hneg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.essentialNorm_neg],
    by rwa [hneg, ContinuousLinearMap.comp_neg, ContinuousLinearMap.essentialNorm_neg]⟩

/-- Local equivalence at a point is preserved under subtraction. -/
theorem locallyEquivAt_sub {A₁ A₂ B₁ B₂ : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (h₁ : LocallyEquivAt A₁ B₁ x₀) (h₂ : LocallyEquivAt A₂ B₂ x₀) :
    LocallyEquivAt (A₁ - A₂) (B₁ - B₂) x₀ := by
  simpa only [sub_eq_add_neg] using locallyEquivAt_add h₁ (locallyEquivAt_neg h₂)

/-- Local equivalence at a point is preserved under scalar multiplication. -/
theorem locallyEquivAt_smul {A B : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (h : LocallyEquivAt A B x₀) (c : 𝕜) : LocallyEquivAt (c • A) (c • B) x₀ := fun ε hε ↦ by
  obtain ⟨u, hu_nhds, hu, hR, hL⟩ := h (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
  have hsmul : c • A - c • B = c • (A - B) := (smul_sub c A B).symm
  refine ⟨u, hu_nhds, hu, ?_, ?_⟩
  · rw [hsmul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.essentialNorm_smul]
    exact (mul_le_mul_of_nonneg_left hR.le (norm_nonneg c)).trans_lt
      (mul_div_add_one_lt (norm_nonneg c) hε)
  · rw [hsmul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.essentialNorm_smul]
    exact (mul_le_mul_of_nonneg_left hL.le (norm_nonneg c)).trans_lt
      (mul_div_add_one_lt (norm_nonneg c) hε)

/-- In an opens-measurable space, local equivalence at `x₀` may be tested on open neighborhoods
of `x₀`. -/
theorem locallyEquivAt_iff_isOpen [OpensMeasurableSpace α]
    (A B : Lp E p μ →L[𝕜] Lp E p μ) (x₀ : α) :
    LocallyEquivAt A B x₀ ↔
      ∀ ε > 0, ∃ u : Set α, IsOpen u ∧ x₀ ∈ u ∧ ∃ hu : MeasurableSet u,
        ((A - B).comp (indicatorProjLp μ p 𝕜 u hu)).essentialNorm < ε ∧
          ((indicatorProjLp μ p 𝕜 u hu).comp (A - B)).essentialNorm < ε :=
  ⟨fun h ε hε ↦ by
    obtain ⟨w, hw_nhds, hw, hR, hL⟩ := h ε hε
    obtain ⟨u, hu_sub, hu_open, hxu⟩ := mem_nhds_iff.mp hw_nhds
    exact ⟨u, hu_open, hxu, hu_open.measurableSet,
      (essentialNorm_comp_indicatorProjLp_mono (A - B) hu_sub _ hw).trans_lt hR,
      (essentialNorm_indicatorProjLp_comp_mono (A - B) hu_sub _ hw).trans_lt hL⟩,
   fun h ε hε ↦ let ⟨u, hu_open, hxu, hu, hR, hL⟩ := h ε hε
    ⟨u, hu_open.mem_nhds hxu, hu, hR, hL⟩⟩

section Comp

private lemma locallyEquivAt_comp_sub_zero {A A' B B' : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (hA : LocallyEquivAt A A' x₀) (hB : LocallyEquivAt B B' x₀) :
    LocallyEquivAt ((A - A').comp (B - B')) 0 x₀ := fun ε hε ↦ by
  obtain ⟨u₁, hu₁_nhds, hu₁, _, hL⟩ := hA (ε / (‖B - B'‖ + 1)) (div_pos hε (by positivity))
  obtain ⟨u₂, hu₂_nhds, hu₂, hR, _⟩ := hB (ε / (‖A - A'‖ + 1)) (div_pos hε (by positivity))
  refine ⟨u₁ ∩ u₂, Filter.inter_mem hu₁_nhds hu₂_nhds, hu₁.inter hu₂, ?_, ?_⟩
  · rw [sub_zero, ContinuousLinearMap.comp_assoc]
    exact (ContinuousLinearMap.essentialNorm_comp_le_left _ _).trans_lt
      ((mul_le_mul_of_nonneg_left ((essentialNorm_comp_indicatorProjLp_mono (B - B')
        Set.inter_subset_right (hu₁.inter hu₂) hu₂).trans_lt hR).le (norm_nonneg _)).trans_lt
        (mul_div_add_one_lt (norm_nonneg _) hε))
  · rw [sub_zero, ← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.essentialNorm_comp_le_right _ _).trans_lt ?_; rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((essentialNorm_indicatorProjLp_comp_mono (A - A')
      Set.inter_subset_left (hu₁.inter hu₂) hu₁).trans_lt hL).le (norm_nonneg _)).trans_lt
      (mul_div_add_one_lt (norm_nonneg _) hε)

variable [RegularSpace α] [OpensMeasurableSpace α]

/-- Left-multiplication invariance of local equivalence by an operator of local type. -/
theorem locallyEquivAt_comp_left {A B B' : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (hA : IsLocalType A) (hB : LocallyEquivAt B B' x₀) :
    LocallyEquivAt (A.comp B) (A.comp B') x₀ := fun ε hε ↦ by
  obtain ⟨v, hv_nhds, hv, hR, hL⟩ := hB (ε / (‖A‖ + 1)) (div_pos hε (by positivity))
  obtain ⟨u, hu_nhds, hu_closed, huv₀⟩ :=
    exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hv_nhds)
  have hu : MeasurableSet u := hu_closed.measurableSet
  have hv₀ : MeasurableSet (interior v) := isOpen_interior.measurableSet
  refine ⟨u, hu_nhds, hu, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
    exact (ContinuousLinearMap.essentialNorm_comp_le_left _ _).trans_lt
      ((mul_le_mul_of_nonneg_left ((essentialNorm_comp_indicatorProjLp_mono (B - B')
        (huv₀.trans interior_subset) hu hv).trans_lt hR).le (norm_nonneg A)).trans_lt
        (mul_div_add_one_lt (norm_nonneg A) hε))
  · rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.id_comp (B - B'),
      ← ContinuousLinearMap.one_def, ← indicatorProjLp_add_compl hv₀, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
    have hK_cpt : IsCompactOperator ((indicatorProjLp μ p 𝕜 u hu).comp
        (A.comp ((indicatorProjLp μ p 𝕜 (interior v)ᶜ hv₀.compl).comp (B - B')))) := by
      simp only [← ContinuousLinearMap.comp_assoc]
      exact clm_isCompactOperator_comp_right (hA u (interior v)ᶜ hu_closed
        isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr huv₀) hu hv₀.compl)
    rw [clm_essentialNorm_add_of_compact _ hK_cpt]
    have heq : (indicatorProjLp μ p 𝕜 u hu).comp
          (A.comp ((indicatorProjLp μ p 𝕜 (interior v) hv₀).comp (B - B'))) =
        ((indicatorProjLp μ p 𝕜 u hu).comp (A.comp (indicatorProjLp μ p 𝕜 (interior v) hv₀))).comp
          ((indicatorProjLp μ p 𝕜 v hv).comp (B - B')) := by
      conv_lhs => rw [(indicatorProjLp_comp_of_subset (E := E) interior_subset hv₀ hv).symm]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [heq]
    exact (ContinuousLinearMap.essentialNorm_comp_le_left _ _).trans_lt
      ((mul_le_mul (opNorm_indicatorProjLp_comp_le hu hv₀ A) hL.le
        (ContinuousLinearMap.essentialNorm_nonneg _) (norm_nonneg A)).trans_lt
        (mul_div_add_one_lt (norm_nonneg A) hε))

/-- Right-multiplication invariance of local equivalence by an operator of local type. -/
theorem locallyEquivAt_comp_right {A A' B : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (hB : IsLocalType B) (hA : LocallyEquivAt A A' x₀) :
    LocallyEquivAt (A.comp B) (A'.comp B) x₀ := fun ε hε ↦ by
  obtain ⟨v, hv_nhds, hv, hR, hL⟩ := hA (ε / (‖B‖ + 1)) (div_pos hε (by positivity))
  obtain ⟨u, hu_nhds, hu_closed, huv₀⟩ :=
    exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hv_nhds)
  have hu : MeasurableSet u := hu_closed.measurableSet
  have hv₀ : MeasurableSet (interior v) := isOpen_interior.measurableSet
  refine ⟨u, hu_nhds, hu, ?_, ?_⟩
  · rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_id (A - A'),
      ← ContinuousLinearMap.one_def, ← indicatorProjLp_add_compl hv₀, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp]
    have hK_cpt : IsCompactOperator (((A - A').comp
        (indicatorProjLp μ p 𝕜 (interior v)ᶜ hv₀.compl)).comp
        (B.comp (indicatorProjLp μ p 𝕜 u hu))) := by
      rw [ContinuousLinearMap.comp_assoc]
      exact clm_isCompactOperator_comp (hB (interior v)ᶜ u isOpen_interior.isClosed_compl hu_closed
        (Set.disjoint_compl_left_iff_subset.mpr huv₀) hv₀.compl hu)
    simp only [ContinuousLinearMap.comp_assoc] at hK_cpt ⊢
    rw [clm_essentialNorm_add_of_compact _ hK_cpt]
    have heq : (A - A').comp ((indicatorProjLp μ p 𝕜 (interior v) hv₀).comp
          (B.comp (indicatorProjLp μ p 𝕜 u hu))) =
        ((A - A').comp (indicatorProjLp μ p 𝕜 v hv)).comp
          ((indicatorProjLp μ p 𝕜 (interior v) hv₀).comp
            (B.comp (indicatorProjLp μ p 𝕜 u hu))) := by
      conv_lhs =>
        rw [(indicatorProjLp_comp_of_subset_right (E := E) interior_subset hv₀ hv).symm]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [heq]
    refine (ContinuousLinearMap.essentialNorm_comp_le_right _ _).trans_lt ?_
    rw [mul_comm]
    exact (mul_le_mul (opNorm_indicatorProjLp_comp_le hv₀ hu B) hR.le
      (ContinuousLinearMap.essentialNorm_nonneg _) (norm_nonneg B)).trans_lt
      (mul_div_add_one_lt (norm_nonneg B) hε)
  · rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.essentialNorm_comp_le_right _ _).trans_lt ?_; rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((essentialNorm_indicatorProjLp_comp_mono (A - A')
      (huv₀.trans interior_subset) hu hv).trans_lt hL).le (norm_nonneg B)).trans_lt
      (mul_div_add_one_lt (norm_nonneg B) hε)

private lemma locallyEquivAt_comp_of_local {A A' B B' : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (hAA' : LocallyEquivAt A A' x₀) (hBB' : LocallyEquivAt B B' x₀)
    (hA : IsLocalType A) (hB : IsLocalType B) :
    LocallyEquivAt (A.comp B) (A'.comp B') x₀ := by
  have h123 := locallyEquivAt_sub (locallyEquivAt_add (locallyEquivAt_comp_right hB hAA')
    (locallyEquivAt_comp_left hA hBB')) (locallyEquivAt_comp_sub_zero hAA' hBB')
  intro ε hε; obtain ⟨u, hu_nhds, hu, hR, hL⟩ := h123 ε hε
  have h_eq : (A.comp B + A.comp B - (A - A').comp (B - B')) -
      (A'.comp B + A.comp B' - 0) = A.comp B - A'.comp B' := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
  exact ⟨u, hu_nhds, hu, by simpa only [h_eq] using hR, by simpa only [h_eq] using hL⟩

/-- In a regular opens-measurable space, local equivalence at a point is preserved under operator
composition whenever at least one factor on each side is of local type. -/
theorem locallyEquivAt_comp {A A' B B' : Lp E p μ →L[𝕜] Lp E p μ} {x₀ : α}
    (hAA' : LocallyEquivAt A A' x₀) (hBB' : LocallyEquivAt B B' x₀)
    (hLA : IsLocalType A ∨ IsLocalType A') (hLB : IsLocalType B ∨ IsLocalType B') :
    LocallyEquivAt (A.comp B) (A'.comp B') x₀ := by
  rcases hLA with hA | hA' <;> rcases hLB with hB | hB'
  · exact locallyEquivAt_comp_of_local hAA' hBB' hA hB
  · exact locallyEquivAt_trans
      (locallyEquivAt_comp_left hA hBB') (locallyEquivAt_comp_right hB' hAA')
  · exact locallyEquivAt_trans
      (locallyEquivAt_comp_right hB hAA') (locallyEquivAt_comp_left hA' hBB')
  · exact locallyEquivAt_symm (locallyEquivAt_comp_of_local (locallyEquivAt_symm hAA')
      (locallyEquivAt_symm hBB') hA' hB')

end Comp

end LocallyEquivAtProps

/-! ### Envelopes and local synthesis -/

section Envelope

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Any operator `A` is an envelope of the constant family `fun _ ↦ A`. -/
@[simp]
theorem isEnvelope_const (A : Lp E p μ →L[𝕜] Lp E p μ) : IsEnvelope A (fun _ ↦ A) :=
  fun x ↦ locallyEquivAt_refl A x

/-- Transferring an envelope along global pointwise local equivalence. -/
theorem IsEnvelope.of_locallyEquivAt {A B : Lp E p μ →L[𝕜] Lp E p μ}
    {Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)} (hAB : ∀ x, LocallyEquivAt A B x)
    (hB : IsEnvelope B Ax) : IsEnvelope A Ax := fun x ↦ locallyEquivAt_trans (hAB x) (hB x)

/-- Sums of envelopes are envelopes of pointwise sums. -/
theorem IsEnvelope.add {A B : Lp E p μ →L[𝕜] Lp E p μ}
    {Ax Bx : α → (Lp E p μ →L[𝕜] Lp E p μ)} (hA : IsEnvelope A Ax) (hB : IsEnvelope B Bx) :
    IsEnvelope (A + B) (fun x ↦ Ax x + Bx x) := fun x ↦ locallyEquivAt_add (hA x) (hB x)

/-- Scalar multiples of envelopes are envelopes of pointwise scalar multiples. -/
theorem IsEnvelope.smul {A : Lp E p μ →L[𝕜] Lp E p μ}
    {Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)} (hA : IsEnvelope A Ax) (c : 𝕜) :
    IsEnvelope (c • A) (fun x ↦ c • Ax x) := fun x ↦ locallyEquivAt_smul (hA x) c

/-- Composition of envelopes in a regular opens-measurable space under local-type hypotheses. -/
theorem IsEnvelope.comp [RegularSpace α] [OpensMeasurableSpace α]
    {A B : Lp E p μ →L[𝕜] Lp E p μ} {Ax Bx : α → (Lp E p μ →L[𝕜] Lp E p μ)}
    (hA : IsEnvelope A Ax) (hB : IsEnvelope B Bx)
    (hLA : IsLocalType A ∨ ∀ x, IsLocalType (Ax x))
    (hLB : IsLocalType B ∨ ∀ x, IsLocalType (Bx x)) :
    IsEnvelope (A.comp B) (fun x ↦ (Ax x).comp (Bx x)) := fun x ↦
  locallyEquivAt_comp (hA x) (hB x) (hLA.imp id (fun h ↦ h x)) (hLB.imp id (fun h ↦ h x))

/-- For an operator `A` of local type and pairwise disjoint closed measurable sets `u j` (`j ∈ s`),
the compression `P_{⋃ j ∈ s, u j} ∘L A ∘L P_{⋃ j ∈ s, u j}` differs from
`envelopeApprox u hu (fun _ ↦ A) x s` by a compact operator. -/
theorem envelopeApprox_const_sub_proj_of_isLocalType {ι : Type*} (u : ι → Set α)
    (hu : ∀ j, MeasurableSet (u j)) (s : Finset ι) (huc : ∀ j ∈ s, IsClosed (u j))
    (A : Lp E p μ →L[𝕜] Lp E p μ) (hA : IsLocalType A) (x : ι → α)
    (hdisj : (s : Set ι).Pairwise (Disjoint on u)) :
    IsCompactOperator
      ((indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
          (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
          (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j))) -
        envelopeApprox u hu (fun _ ↦ A) x s) := by
  classical
  have hP : indicatorProjLp (E := E) μ p 𝕜 (⋃ j ∈ s, u j)
        (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j) =
      ∑ j ∈ s, indicatorProjLp μ p 𝕜 (u j) (hu j) :=
    indicatorProjLp_biUnion_of_disjoint s u hu hdisj
  rw [hP, envelopeApprox_def, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.finsetSum_comp]
  have hsplit : (∑ j ∈ s, ∑ k ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (u k) (hu k)))) =
      (∑ j ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (u j) (hu j)))) +
      (∑ j ∈ s, ∑ k ∈ s.erase j, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (u k) (hu k)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [add_comm, Finset.sum_erase_eq_sub hj, sub_add_cancel]
  rw [Finset.sum_congr rfl (fun j _ ↦ ContinuousLinearMap.comp_finsetSum _ _), hsplit,
    add_sub_cancel_left]
  refine clm_isCompactOperator_sum _ fun j hj ↦ clm_isCompactOperator_sum _ fun k hk ↦
    hA (u j) (u k) (huc j hj) (huc k (Finset.erase_subset j s hk))
      (hdisj hj (Finset.erase_subset j s hk) (Finset.mem_erase.mp hk).1.symm) (hu j) (hu k)

/-- Essential-norm approximation error bound (`\label{eq:envelope-approx}`) on any union
`U := ⋃ j ∈ s, u j` of pairwise disjoint closed measurable pieces `u j` (`j ∈ s`):
for an operator `A` of local type, if each piece `P_{u j} ∘L (A - Ax (x j)) ∘L P_{u j}` has
essential norm at most `ε`, then the compressed difference
`P_U ∘L A ∘L P_U - envelopeApprox u hu Ax x s` has essential norm at most `ε`. This holds for
arbitrary multi-piece closed partitions on connected spaces such as `ℝⁿ` or homogeneous Lie
groups (where `U` need not be `Set.univ`). -/
theorem envelopeApprox_sub_diag_proj_essentialNorm_le {ι : Type*} (u : ι → Set α)
    (hu : ∀ j, MeasurableSet (u j)) (s : Finset ι) (huc : ∀ j ∈ s, IsClosed (u j))
    (A : Lp E p μ →L[𝕜] Lp E p μ) (hA : IsLocalType A)
    (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) (x : ι → α)
    (hdisj : (s : Set ι).Pairwise (Disjoint on u))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ j ∈ s, ((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
      ((A - Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j)))).essentialNorm ≤ ε) :
    ((indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
          (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
          (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j))) -
      envelopeApprox u hu Ax x s).essentialNorm ≤ ε := by
  have hK := envelopeApprox_const_sub_proj_of_isLocalType u hu s huc A hA x hdisj
  have hsplit : (indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
          (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
          (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j))) -
      envelopeApprox u hu Ax x s =
      (envelopeApprox u hu (fun _ ↦ A) x s - envelopeApprox u hu Ax x s) +
        ((indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
            (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j)).comp
          (A.comp (indicatorProjLp μ p 𝕜 (⋃ j ∈ s, u j)
            (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j))) -
          envelopeApprox u hu (fun _ ↦ A) x s) := by abel
  rw [hsplit, clm_essentialNorm_add_of_compact _ hK, envelopeApprox_def, envelopeApprox_def,
    ← Finset.sum_sub_distrib]
  have hsum : (∑ j ∈ s, ((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) -
      (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))))) =
      ∑ j ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        ((A - Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [hsum]
  exact essentialNorm_sum_indicatorProjLp_comp_le s u u hu hu hdisj hdisj (fun j ↦ A - Ax (x j))
    hε hloc

omit [TopologicalSpace α] in
/-- Global Borel-partition essential-norm bound (`\label{eq:envelope-approx}`): when measurable
(not necessarily closed) pairwise disjoint pieces `u j` (`j ∈ s`) cover `Set.univ` and every
pairwise off-diagonal block `P_{u j} ∘L A ∘L P_{u k}` (`j ≠ k`) is compact (for example, disjoint
half-open cubes/cells on `ℝⁿ` or a connected homogeneous group when off-diagonal boundary
interactions vanish), `A - envelopeApprox u hu Ax x s` has essential norm at most `ε`. -/
theorem envelopeApprox_sub_diag_essentialNorm_le_of_pairwise_compact {ι : Type*} (u : ι → Set α)
    (hu : ∀ j, MeasurableSet (u j)) (s : Finset ι)
    (A : Lp E p μ →L[𝕜] Lp E p μ)
    (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) (x : ι → α)
    (hdisj : (s : Set ι).Pairwise (Disjoint on u)) (hcov : (⋃ j ∈ s, u j) = Set.univ)
    (hoff : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → IsCompactOperator
      ((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (u k) (hu k)))))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ j ∈ s, ((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
      ((A - Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j)))).essentialNorm ≤ ε) :
    (A - envelopeApprox u hu Ax x s).essentialNorm ≤ ε := by
  classical
  have hP : indicatorProjLp (E := E) μ p 𝕜 (⋃ j ∈ s, u j)
        (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j) =
      ∑ j ∈ s, indicatorProjLp μ p 𝕜 (u j) (hu j) :=
    indicatorProjLp_biUnion_of_disjoint s u hu hdisj
  have hU : indicatorProjLp (E := E) μ p 𝕜 (⋃ j ∈ s, u j)
      (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hu j) = 1 :=
    (indicatorProjLp_congr hcov _ MeasurableSet.univ).trans indicatorProjLp_univ
  have hK : IsCompactOperator (A - envelopeApprox u hu (fun _ ↦ A) x s) := by
    have hsplit : (∑ j ∈ s, ∑ k ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
          (A.comp (indicatorProjLp μ p 𝕜 (u k) (hu k)))) =
        (∑ j ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
          (A.comp (indicatorProjLp μ p 𝕜 (u j) (hu j)))) +
        (∑ j ∈ s, ∑ k ∈ s.erase j, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
          (A.comp (indicatorProjLp μ p 𝕜 (u k) (hu k)))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [add_comm, Finset.sum_erase_eq_sub hj, sub_add_cancel]
    have hproj : A - envelopeApprox u hu (fun _ ↦ A) x s =
        ∑ j ∈ s, ∑ k ∈ s.erase j, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
          (A.comp (indicatorProjLp μ p 𝕜 (u k) (hu k))) := by
      calc A - envelopeApprox u hu (fun _ ↦ A) x s
        _ = (1 : Lp E p μ →L[𝕜] Lp E p μ).comp (A.comp 1) -
              envelopeApprox u hu (fun _ ↦ A) x s := by
            rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
              ContinuousLinearMap.comp_id]
        _ = (∑ j ∈ s, indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
              (A.comp (∑ k ∈ s, indicatorProjLp μ p 𝕜 (u k) (hu k))) -
              envelopeApprox u hu (fun _ ↦ A) x s := by
            rw [← hP, hU]
        _ = (∑ j ∈ s, ∑ k ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
              (A.comp (indicatorProjLp μ p 𝕜 (u k) (hu k)))) -
              envelopeApprox u hu (fun _ ↦ A) x s := by
            rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
            rw [Finset.sum_congr rfl fun j _ ↦ ContinuousLinearMap.comp_finsetSum _ _]
        _ = _ := by rw [envelopeApprox_def, hsplit, add_sub_cancel_left]
    rw [hproj]
    exact clm_isCompactOperator_sum _ fun j hj ↦ clm_isCompactOperator_sum _ fun k hk ↦
      hoff j hj k (Finset.erase_subset j s hk) (Finset.mem_erase.mp hk).1.symm
  have hsplit : A - envelopeApprox u hu Ax x s =
      (envelopeApprox u hu (fun _ ↦ A) x s - envelopeApprox u hu Ax x s) +
        (A - envelopeApprox u hu (fun _ ↦ A) x s) := by abel
  rw [hsplit, clm_essentialNorm_add_of_compact _ hK, envelopeApprox_def, envelopeApprox_def,
    ← Finset.sum_sub_distrib]
  have hsum : (∑ j ∈ s, ((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        (A.comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) -
      (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))))) =
      ∑ j ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        ((A - Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [hsum]
  exact essentialNorm_sum_indicatorProjLp_comp_le s u u hu hu hdisj hdisj (fun j ↦ A - Ax (x j))
    hε hloc

end Envelope

section EnvelopeMetricWitness

variable {α 𝕜 E : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Envelope approximation witness for continuous bounded multiplication operators on a compact
metric space: for any `F : α →ᵇ (E →L[𝕜] E)` and compact `K ⊆ α`, `(P_K ∘ F.mulLp)` admits a
finite disjoint Borel cell partition `{u j}` of `K` with sample points `x j` such that
`‖P_K ∘ F.mulLp - envelopeApprox u hu (fun z ↦ (F z).compLpL p μ) x Finset.univ‖ ≤ ε`. -/
theorem exists_envelopeApprox_mulLp_sub_norm_lt (hp : p ≠ ∞) (F : α →ᵇ (E →L[𝕜] E)) (K : Set α)
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → Set α) (hu : ∀ j, MeasurableSet (u j)) (x : Fin n → α),
      (Set.univ : Set (Fin n)).Pairwise (Disjoint on u) ∧
      (⋃ j : Fin n, u j) = K ∧
      (∀ j : Fin n, u j ⊆ K) ∧
      ‖((indicatorProjLp μ p 𝕜 K hK.isClosed.measurableSet).comp
          (F.mulLp μ p hp)) -
        envelopeApprox u hu (fun z ↦ (F z).compLpL p μ) x Finset.univ‖ ≤ ε := by
  classical
  have hcov : ∀ z ∈ K, ∃ δ > 0, ∀ y ∈ Metric.ball z δ, ‖F y - F z‖ < ε := fun z _ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp F.continuous.continuousAt ε hε
    exact ⟨δ, hδ, fun y hy ↦ by simpa only [dist_eq_norm] using hball hy⟩
  choose δ hδ_pos hδ_bound using fun z : K ↦ hcov z.1 z.2
  obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover (fun z : K ↦ Metric.ball z.1 (δ z))
    (fun z ↦ Metric.isOpen_ball) fun z hz ↦
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos ⟨z, hz⟩)⟩
  let e : Fin t.card ≃ t := (Finset.equivFin t).symm
  let B : Fin t.card → Set α := fun j ↦ K ∩ Metric.ball (e j : K).1 (δ (e j))
  let u : Fin t.card → Set α := fun j ↦ B j \ ⋃ k < j, B k
  have hu : ∀ j, MeasurableSet (u j) := fun j ↦
    (hK.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦
        hK.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet)
  have hdisj : (Set.univ : Set (Fin t.card)).Pairwise (Disjoint on u) := by
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact Set.disjoint_left.mpr fun z hzj hzk ↦
        hzk.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hzj.1⟩)
    · exact Set.disjoint_left.mpr fun z hzj hzk ↦
        hzj.2 (Set.mem_iUnion₂.mpr ⟨k, hlt, hzk.1⟩)
  have hunion : (⋃ j : Fin t.card, u j) = K := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hz⟩
      exact hz.1.1
    · intro hzK
      obtain ⟨c, hct, hzc⟩ := Set.mem_iUnion₂.mp (ht_sub hzK)
      have hex : ∃ j : Fin t.card, z ∈ B j :=
        ⟨e.symm ⟨c, hct⟩, hzK, by simpa using hzc⟩
      let j₀ : ℕ := Nat.find (p := fun m ↦ ∃ (hm : m < t.card), z ∈ B ⟨m, hm⟩)
        (let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩)
      have hj₀_spec := Nat.find_spec (p := fun m ↦ ∃ (hm : m < t.card), z ∈ B ⟨m, hm⟩)
        (let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩)
      refine Set.mem_iUnion.mpr ⟨⟨j₀, hj₀_spec.1⟩, hj₀_spec.2, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro k hk hzk
      exact Nat.find_min (p := fun m ↦ ∃ (hm : m < t.card), z ∈ B ⟨m, hm⟩)
        (let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩) hk ⟨k.2, hzk⟩
  let x : Fin t.card → α := fun j ↦ (e j : K).1
  refine ⟨t.card, u, hu, x, hdisj, hunion, fun j z hz ↦ hz.1.1, ?_⟩
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hdisj' :
      ((Finset.univ : Finset (Fin t.card)) : Set (Fin t.card)).Pairwise (Disjoint on u) := by
    simpa using hdisj
  have hP_K : indicatorProjLp (E := E) μ p 𝕜 K hK_meas =
      ∑ j : Fin t.card, indicatorProjLp μ p 𝕜 (u j) (hu j) := by
    have hbu := indicatorProjLp_biUnion_of_disjoint (E := E) (μ := μ) (p := p) (𝕜 := 𝕜)
      Finset.univ u hu hdisj'
    have hunion' : (⋃ j ∈ (Finset.univ : Finset (Fin t.card)), u j) = K := by
      simpa using hunion
    rw [← hbu]
    exact indicatorProjLp_congr hunion'.symm hK_meas _
  have hcomm : ∀ j : Fin t.card,
      (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp (F.mulLp μ p hp) =
        (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
          ((F.mulLp μ p hp).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) := fun j ↦ by
    calc (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp (F.mulLp μ p hp)
      _ = ((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
            (indicatorProjLp μ p 𝕜 (u j) (hu j))).comp (F.mulLp μ p hp) := by
          rw [indicatorProjLp_comp_self]
      _ = (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
            ((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp (F.mulLp μ p hp)) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
            ((F.mulLp μ p hp).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) := by
          rw [indicatorProjLp_comp_mulLp hp F (hu j)]
  have hsub_eq : ((indicatorProjLp μ p 𝕜 K hK_meas).comp (F.mulLp μ p hp)) -
      envelopeApprox u hu (fun z ↦ (F z).compLpL p μ) x Finset.univ =
      ∑ j : Fin t.card, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        ((F.mulLp μ p hp - (F (x j)).compLpL p μ).comp
          (indicatorProjLp μ p 𝕜 (u j) (hu j))) := by
    rw [hP_K, ContinuousLinearMap.finsetSum_comp, envelopeApprox_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcomm j, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  rw [hsub_eq]
  refine norm_sum_indicatorProjLp_comp_le Finset.univ u u hu hu hdisj' hdisj'
    (fun j ↦ F.mulLp μ p hp - (F (x j)).compLpL p μ) hε.le fun j _ ↦ ?_
  have hu_bound : ∀ j : Fin t.card, ∀ z ∈ u j, ‖F z - F (x j)‖ < ε := fun j z hz ↦ by
    have hzB : z ∈ B j := hz.1
    exact hδ_bound (e j) z (by simpa [B] using hzB.2)
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun g ↦ ?_
  calc ‖((indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
          ((F.mulLp μ p hp - (F (x j)).compLpL p μ).comp
            (indicatorProjLp μ p 𝕜 (u j) (hu j)))) g‖
    _ = ‖(indicatorProjLp μ p 𝕜 (u j) (hu j))
          ((F.mulLp μ p hp - (F (x j)).compLpL p μ)
            (indicatorProjLp μ p 𝕜 (u j) (hu j) g))‖ := rfl
    _ ≤ ‖indicatorProjLp (E := E) μ p 𝕜 (u j) (hu j)‖ *
          ‖(F.mulLp μ p hp - (F (x j)).compLpL p μ)
            (indicatorProjLp μ p 𝕜 (u j) (hu j) g)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (ε * ‖g‖) := by
        refine mul_le_mul (opNorm_indicatorProjLp_le (hu j)) ?_ (norm_nonneg _) zero_le_one
        let Pj : Lp E p μ →L[𝕜] Lp E p μ := indicatorProjLp μ p 𝕜 (u j) (hu j)
        let d : Lp E p μ := F.mulLp μ p hp (Pj g) - (F (x j)).compLpL p μ (Pj g)
        refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε) (f := d) (g := Pj g) ?_).trans
          (mul_le_mul_of_nonneg_left (norm_indicatorProjLp_le (hu j) g) hε.le)
        filter_upwards [Lp.coeFn_sub (F.mulLp μ p hp (Pj g)) ((F (x j)).compLpL p μ (Pj g)),
          F.coeFn_mulLp hp (Pj g),
          ContinuousLinearMap.coeFn_compLpL (𝕜 := 𝕜) (F (x j)) (Pj g),
          coeFn_indicatorProjLp (𝕜 := 𝕜) (hu j) g] with z hzsub hzF hzFx hzg
        change ‖(F.mulLp μ p hp (Pj g) - (F (x j)).compLpL p μ (Pj g)) z‖ ≤ ε * ‖(Pj g) z‖
        rw [hzsub, Pi.sub_apply, hzF, hzFx, ← sub_apply]
        by_cases hzu : z ∈ u j
        · exact (F z - F (x j)).le_of_opNorm_le (hu_bound j z hzu).le _
        · rw [hzg, Set.indicator_of_notMem hzu, map_zero, norm_zero, mul_zero]
    _ = ε * ‖g‖ := one_mul _

end EnvelopeMetricWitness

section EnvelopeInterior

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In a regular opens-measurable space, on pairwise disjoint sets `u`, `envelopeApprox` is
locally equivalent to `Ax (x j)` at every point `x₀ ∈ interior (u j)` whenever `Ax (x j)` is of
local type. -/
theorem locallyEquivAt_envelopeApprox_of_mem_interior [RegularSpace α] [OpensMeasurableSpace α]
    {ι : Type*} (u : ι → Set α) (hu : ∀ j, MeasurableSet (u j))
    (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) (x : ι → α) {s : Finset ι}
    (hdisj : (s : Set ι).Pairwise (Disjoint on u)) {j : ι} (hj : j ∈ s)
    (hAx : IsLocalType (Ax (x j))) {x₀ : α} (hx₀ : x₀ ∈ interior (u j)) :
    LocallyEquivAt (envelopeApprox u hu Ax x s) (Ax (x j)) x₀ := fun _ _ ↦ by
  obtain ⟨w, hw_nhds, hw_closed, hwu⟩ :=
    exists_mem_nhds_isClosed_subset (isOpen_interior.mem_nhds hx₀)
  have hw : MeasurableSet w := hw_closed.measurableSet
  have hw_sub : w ⊆ u j := hwu.trans interior_subset
  have hint_c : MeasurableSet (interior (u j))ᶜ := isOpen_interior.measurableSet.compl
  have huc_sub : (u j)ᶜ ⊆ (interior (u j))ᶜ := Set.compl_subset_compl.mpr interior_subset
  have hsub1 : indicatorProjLp (E := E) μ p 𝕜 (u j) (hu j) - 1 =
      -(indicatorProjLp μ p 𝕜 (u j)ᶜ (hu j).compl) := by rw [indicatorProjLp_compl (hu j), neg_sub]
  refine ⟨w, hw_nhds, hw, ?_, ?_⟩
  · have h1 : (envelopeApprox u hu Ax x s).comp (indicatorProjLp μ p 𝕜 w hw) =
        (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp ((Ax (x j)).comp
          (indicatorProjLp μ p 𝕜 w hw)) := by
      rw [← indicatorProjLp_comp_of_subset_right hw_sub hw (hu j),
        ← ContinuousLinearMap.comp_assoc,
        envelopeApprox_comp_indicatorProjLp_of_mem u hu Ax x hdisj hj,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        indicatorProjLp_comp_of_subset_right hw_sub hw (hu j)]
    have heq : (envelopeApprox u hu Ax x s - Ax (x j)).comp (indicatorProjLp μ p 𝕜 w hw) =
        -((indicatorProjLp μ p 𝕜 (u j)ᶜ (hu j).compl).comp
          ((indicatorProjLp μ p 𝕜 (interior (u j))ᶜ hint_c).comp
            ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 w hw)))) := by
      rw [ContinuousLinearMap.sub_comp, h1]
      conv_lhs =>
        arg 2
        rw [← ContinuousLinearMap.id_comp ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 w hw)),
          ← ContinuousLinearMap.one_def]
      rw [← ContinuousLinearMap.sub_comp, hsub1, ContinuousLinearMap.neg_comp]
      conv_lhs => rw [(indicatorProjLp_comp_of_subset huc_sub (hu j).compl hint_c).symm]
      simp only [ContinuousLinearMap.comp_assoc]
    have hK := heq ▸ clm_isCompactOperator_neg (clm_isCompactOperator_comp
      (hAx (interior (u j))ᶜ w isOpen_interior.isClosed_compl hw_closed
        (Set.disjoint_compl_left_iff_subset.mpr hwu) hint_c hw))
    simpa only [clm_essentialNorm_eq_zero_of_compact hK]
  · have h1 : (indicatorProjLp μ p 𝕜 w hw).comp (envelopeApprox u hu Ax x s) =
        (indicatorProjLp μ p 𝕜 w hw).comp
          ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) := by
      rw [envelopeApprox_def, ContinuousLinearMap.comp_finsetSum]
      refine (Finset.sum_eq_single j (fun k hk hkj ↦ ?_) (by grind)).trans ?_
      · rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
          indicatorProjLp_comp_of_disjoint ((hdisj hj hk hkj.symm).mono_left hw_sub) hw (hu k),
          ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
      · simp only [← ContinuousLinearMap.comp_assoc,
          indicatorProjLp_comp_of_subset hw_sub hw (hu j)]
    have heq : (indicatorProjLp μ p 𝕜 w hw).comp (envelopeApprox u hu Ax x s - Ax (x j)) =
        -(((indicatorProjLp μ p 𝕜 w hw).comp ((Ax (x j)).comp
          (indicatorProjLp μ p 𝕜 (interior (u j))ᶜ hint_c))).comp
          (indicatorProjLp μ p 𝕜 (u j)ᶜ (hu j).compl)) := by
      rw [ContinuousLinearMap.comp_sub, h1]
      rw [show (indicatorProjLp μ p 𝕜 w hw).comp (Ax (x j)) =
          ((indicatorProjLp μ p 𝕜 w hw).comp (Ax (x j))).comp 1 from
        (ContinuousLinearMap.comp_id _).symm]
      rw [← ContinuousLinearMap.comp_assoc (indicatorProjLp μ p 𝕜 w hw) (Ax (x j))
          (indicatorProjLp μ p 𝕜 (u j) (hu j)),
        ← ContinuousLinearMap.comp_sub, hsub1, ContinuousLinearMap.comp_neg]
      conv_lhs => rw [(indicatorProjLp_comp_of_subset_right huc_sub (hu j).compl hint_c).symm]
      simp only [ContinuousLinearMap.comp_assoc]
    have hK := heq ▸ clm_isCompactOperator_neg (clm_isCompactOperator_comp_right
      (hAx w (interior (u j))ᶜ hw_closed isOpen_interior.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.mpr hwu) hw hint_c))
    simpa only [clm_essentialNorm_eq_zero_of_compact hK]

end EnvelopeInterior

/-! ### Non-vacuity and separation witnesses on `L²(ℝ)` -/

section Witnesses

/-- Positive witness on `L²(ℝ)`: every continuous bounded operator-valued symbol
`F : ℝ →ᵇ (ℂ →L[ℂ] ℂ)` yields an operator `F.mulLp volume 2 ENNReal.ofNat_ne_top` of local type
that is locally equivalent at each `x₀ : ℝ` to the constant-coefficient operator
`(F x₀).compLpL 2 (volume : Measure ℝ)`. -/
theorem mulLp_isLocalType_and_locallyEquivAt_real (F : ℝ →ᵇ (ℂ →L[ℂ] ℂ)) (x₀ : ℝ) :
    IsLocalType (F.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top) ∧
      LocallyEquivAt (F.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top)
        ((F x₀).compLpL 2 (volume : Measure ℝ)) x₀ := by
  refine ⟨isLocalType_mulLp ENNReal.ofNat_ne_top F, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp F.continuous.continuousAt (ε / 2) (half_pos hε)
  let v : Set ℝ := Metric.ball x₀ δ
  have hv_open : IsOpen v := Metric.isOpen_ball
  have hv : MeasurableSet v := hv_open.measurableSet
  have h_ae : ∀ g : Lp ℂ 2 (volume : Measure ℝ), ∀ᵐ x ∂volume,
      ((F.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top -
        (F x₀).compLpL 2 (volume : Measure ℝ)) g) x = (F x - F x₀) (g x) := fun g ↦ by
    filter_upwards [Lp.coeFn_sub (F.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top g)
        ((F x₀).compLpL 2 (volume : Measure ℝ) g),
      F.coeFn_mulLp ENNReal.ofNat_ne_top g, (F x₀).coeFn_compLpL g] with x hsub hF hFx0
    rw [sub_apply, hsub, Pi.sub_apply, hF, hFx0, sub_apply]
  have hR_norm : ‖(F.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top -
      (F x₀).compLpL 2 (volume : Measure ℝ)).comp (indicatorProjLp volume 2 ℂ v hv)‖ ≤ ε / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun g ↦ by
      rw [ContinuousLinearMap.comp_apply]
      refine (Lp.norm_le_mul_norm_of_ae_le_mul ?_).trans
        (mul_le_mul_of_nonneg_left (norm_indicatorProjLp_le (𝕜 := ℂ) hv g) (half_pos hε).le)
      filter_upwards [h_ae (indicatorProjLp (volume : Measure ℝ) 2 ℂ v hv g),
        coeFn_indicatorProjLp (𝕜 := ℂ) hv g] with x h1 h2
      rw [h1]; by_cases hx : x ∈ v
      · exact (F x - F x₀).le_of_opNorm_le (by simpa only [dist_eq_norm] using (hball hx).le) _
      · rw [h2, Set.indicator_of_notMem hx, map_zero, norm_zero, mul_zero]
  have hL_norm : ‖(indicatorProjLp (volume : Measure ℝ) 2 ℂ v hv).comp
      (F.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top -
        (F x₀).compLpL 2 (volume : Measure ℝ))‖ ≤ ε / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun g ↦ by
      rw [ContinuousLinearMap.comp_apply]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) hv
          ((F.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top -
            (F x₀).compLpL 2 (volume : Measure ℝ)) g),
        h_ae g] with x h1 h2
      rw [h1]; by_cases hx : x ∈ v
      · rw [Set.indicator_of_mem hx, h2]
        exact (F x - F x₀).le_of_opNorm_le (by simpa only [dist_eq_norm] using (hball hx).le) _
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (half_pos hε).le (norm_nonneg (g x))
  refine ⟨v, hv_open.mem_nhds (Metric.mem_ball_self hδ), hv,
    (ContinuousLinearMap.essentialNorm_le_opNorm _).trans_lt (hR_norm.trans_lt (half_lt_self hε)),
    (ContinuousLinearMap.essentialNorm_le_opNorm _).trans_lt (hL_norm.trans_lt (half_lt_self hε))⟩

/-- Negative witness on `L²(ℝ)`: translation by `2` is an isometric linear operator on
`Lp ℂ 2 (volume : Measure ℝ)` that is not of local type. -/
theorem not_isLocalType_translate_real :
    ¬ IsLocalType ((Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ ↦ x - 2)
      (measurePreserving_sub_right (volume : Measure ℝ) 2)).toContinuousLinearMap) := by
  let S_iso := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ ↦ x - 2)
    (measurePreserving_sub_right (volume : Measure ℝ) 2)
  let S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    S_iso.toContinuousLinearMap
  intro hS; let F₁ : Set ℝ := Set.Ici 0; let F₂ : Set ℝ := Set.Iic (-1)
  have hdisj : Disjoint F₁ F₂ := Set.disjoint_left.mpr fun x (h1 : 0 ≤ x) (h2 : x ≤ -1) ↦ by
    linarith
  have hcomp_cpt := hS F₁ F₂ isClosed_Ici isClosed_Iic hdisj measurableSet_Ici measurableSet_Iic
  let A : ℕ → Set ℝ := fun n ↦ Set.Ico (-2 + 1 / ((n : ℝ) + 2)) (-2 + 1 / ((n : ℝ) + 1))
  have hA_meas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ico
  have hA_sub : ∀ n, A n ⊆ F₂ := fun n x hx ↦
    le_trans hx.2.le (by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith)
  have hA_ge : ∀ n, ∀ x ∈ A n, (-2 : ℝ) ≤ x := fun n x hx ↦ by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith [hx.1]
  have hA_Icc : ∀ n, A n ⊆ Set.Icc (-2 : ℝ) (-1) := fun n x hx ↦ ⟨hA_ge n x hx, hA_sub n hx⟩
  have hA_lt_top : ∀ n, (volume : Measure ℝ) (A n) ≠ ∞ := fun n ↦
    ((measure_mono (hA_Icc n)).trans_lt
      (by simp [Real.volume_Icc] : (volume : Measure ℝ) (Set.Icc (-2 : ℝ) (-1)) < ∞)).ne
  let e : ℕ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun n ↦ indicatorConstLp 2 (hA_meas n) (hA_lt_top n) (1 : ℂ)
  have he_pos : ∀ n, 0 < ‖e n‖ := fun n ↦ by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul]
    refine Real.rpow_pos_of_pos (ENNReal.toReal_pos ?_ (hA_lt_top n)) _
    rw [Real.volume_Ico]
    exact (ENNReal.ofReal_pos.mpr (by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith)).ne'
  let u : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ ((‖e n‖⁻¹ : ℝ) : ℂ) • e n
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (he_pos n).ne']
  have hu_proj : ∀ n, indicatorProjLp (volume : Measure ℝ) 2 ℂ (A n) (hA_meas n) (u n) = u n :=
    fun n ↦ Lp.ext <| by
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) (hA_meas n) (u n),
        Lp.coeFn_smul ((‖e n‖⁻¹ : ℝ) : ℂ) (e n),
        indicatorConstLp_coeFn (p := 2) (hs := hA_meas n) (hμs := hA_lt_top n) (c := (1 : ℂ))]
        with x h1 h2 h3
      rw [h1]; by_cases hx : x ∈ A n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        dsimp only [u]; rw [h2, Pi.smul_apply, h3, Set.indicator_of_notMem hx, smul_zero]
  have h_apply : ∀ n, ((indicatorProjLp volume 2 ℂ F₁ measurableSet_Ici).comp
      (S.comp (indicatorProjLp volume 2 ℂ F₂ measurableSet_Iic))) (u n) = S (u n) := fun n ↦ by
    have hPF₂ : indicatorProjLp volume 2 ℂ F₂ measurableSet_Iic (u n) = u n := by
      rw [← hu_proj n, ← ContinuousLinearMap.comp_apply,
        indicatorProjLp_comp_of_subset_right (hA_sub n) (hA_meas n) measurableSet_Iic]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPF₂,
      indicatorProjLp_eq_iff]
    have hS_ae : ⇑(S (u n)) =ᵐ[volume] fun x ↦ (u n) (x - 2) :=
      Lp.coeFn_compMeasurePreserving (u n) (measurePreserving_sub_right (volume : Measure ℝ) 2)
    filter_upwards [hS_ae,
      (measurePreserving_sub_right (volume : Measure ℝ) 2).quasiMeasurePreserving.ae
        (coeFn_indicatorProjLp (𝕜 := ℂ) (hA_meas n) (u n))] with x hSx hAu
    have hAu' : ⇑(u n) (x - 2) = (A n).indicator (u n) (x - 2) := by
      have := hAu; rwa [hu_proj n] at this
    rw [Set.indicator_apply]; by_cases hx : x - 2 ∈ A n
    · have hxF₁ : x ∈ F₁ := by have := hA_ge n _ hx; change (0 : ℝ) ≤ x; linarith
      simp [hxF₁]
    · have h0 : ⇑(S (u n)) x = 0 := by rw [hSx, hAu', Set.indicator_of_notMem hx]
      rw [h0]; split_ifs <;> rfl
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦ by
    wlog hlt : m < n generalizing m n
    · exact (this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    exact Set.disjoint_left.mpr fun x hxm hxn ↦ by
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 1))
      linarith [hxm.1, hxn.2]
  have hu_dist : ∀ m n, m ≠ n → ‖S (u m) - S (u n)‖ ^ 2 = 2 := fun m n hmn ↦ by
    rw [← map_sub S (u m) (u n)]; change ‖S_iso (u m - u n)‖ ^ 2 = 2; rw [S_iso.norm_map]
    let g : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ if k = m then u m else -u n
    have hsum_eq : u m - u n =
        ∑ k ∈ ({m, n} : Finset ℕ), indicatorProjLp volume 2 ℂ (A k) (hA_meas k) (g k) := by
      rw [Finset.sum_pair hmn]
      simp only [g, ↓reduceIte, hmn.symm, map_neg, hu_proj, sub_eq_add_neg]
    have hrpow := norm_rpow_sum_indicatorProjLp (𝕜 := ℂ) ENNReal.ofNat_ne_top {m, n} A hA_meas
      (fun i _ j _ hij ↦ hA_disj hij) g
    simp only [← hsum_eq, Finset.sum_pair hmn, ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
    have h1 : ‖indicatorProjLp volume 2 ℂ (A m) (hA_meas m) (g m)‖ ^ 2 = 1 := by
      simp [g, hu_proj, hu_norm]
    have h2 : ‖indicatorProjLp volume 2 ℂ (A n) (hA_meas n) (g n)‖ ^ 2 = 1 := by
      simp [g, hmn.symm, hu_proj, hu_norm]
    rw [hrpow, h1, h2]; norm_num
  have htb : TotallyBounded (Set.range (fun n ↦ S (u n))) := by
    refine (hcomp_cpt.isCompact_closure_image_closedBall 1).totallyBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    exact subset_closure ⟨u n, by rw [Metric.mem_closedBall, dist_zero_right, hu_norm n], h_apply n⟩
  obtain ⟨t, ht_fin, ht_sub⟩ := Metric.totallyBounded_iff.mp htb (1 / 2 : ℝ) (by norm_num)
  have hchoose : ∀ n : ℕ, ∃ c : t,
      S (u n) ∈ Metric.ball (c : Lp ℂ 2 (volume : Measure ℝ)) (1 / 2) := fun n ↦
    let ⟨c, hct, hc⟩ := Set.mem_iUnion₂.mp (ht_sub (Set.mem_range_self n)); ⟨⟨c, hct⟩, hc⟩
  choose c hc using hchoose; have : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, hcmn⟩ := Finite.exists_ne_map_eq_of_infinite c
  have hdist_lt : ‖S (u m) - S (u n)‖ < 1 := by
    rw [← dist_eq_norm]
    refine (dist_triangle_right (S (u m)) (S (u n)) (c m : Lp ℂ 2 (volume : Measure ℝ))).trans_lt ?_
    have hm := Metric.mem_ball.mp (hc m); have hn := Metric.mem_ball.mp (hcmn ▸ hc n); linarith
  have hsq_lt : ‖S (u m) - S (u n)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (S (u m) - S (u n))]
  linarith [hu_dist m n hmn]

end Witnesses

end Papers.arxiv_1201_1749.SimonenkoLocal

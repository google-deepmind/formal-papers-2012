module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Cao, Geng Tian, Bingzhe Hou, "Schauder
   Bases and Operator Theory III: Schauder Spectrums", arXiv:1204.4232v1,
   https://arxiv.org/abs/1204.4232. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.ContinuousOnePoint
public import Papers.arxiv_1204_4232.OrthogonalBlockSpreads
public import Papers.arxiv_1204_4232.SpectralBands
public import Papers.arxiv_1204_4232.SpectralHelpers

import Papers.arxiv_1204_4232.UnitarySpreads
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Continuous-Spectrum Case of the Second Main Theorem

This module formalizes the continuous-spectrum case of the second main theorem
(Theorem 3.28) from Section 3.4 of Cao, Tian, and Hou (*Schauder
Bases and Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`): every self-adjoint
operator `A` with dense range and finite point spectrum of finite multiplicities on a separable
infinite-dimensional complex Hilbert space admits a unitary spread `U` (in fact a basis permutation
unitary `permOp e σ`) such that `σ_p(U A) = σ_p(A U^*) = ∅`.

## Main declarations

- `Papers.arxiv_1204_4232.continuousCase_main_permOp`: permutation unitary spread construction
  for the continuous-spectrum case (Theorem 3.28).
- `Papers.arxiv_1204_4232.continuousCase_main`: unitary spread formulation
  (Theorem 3.28).

## Source correspondence

- `main.tex` (Section 3.4, Theorem 3.28, lines 1041--1092).

-/

namespace Papers.arxiv_1204_4232

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section ContinuousCaseMainTheorem

private lemma orthogonal_inv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {H₀ : Submodule ℂ E} (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀) :
    ∀ y ∈ H₀ᗮ, A y ∈ H₀ᗮ := fun y hy u hu ↦ by
  rw [Submodule.mem_orthogonal] at hy
  calc ⟪u, A y⟫_ℂ = ⟪(A†) u, y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left A y u).symm
    _ = ⟪A u, y⟫_ℂ := by rw [hA.adjoint_eq]
    _ = 0 := hy (A u) (hH₀_inv u hu)

private lemma isSelfAdjoint_restrictSA_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {H₀ : Submodule ℂ H} (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀) :
    IsSelfAdjoint (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)) :=
  isSelfAdjoint_restrictSA hA H₀ᗮ H₀.isClosed_orthogonal (orthogonal_inv hA hH₀_inv)

private lemma orthogonal_nontrivial_of_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (hinf : ¬ FiniteDimensional ℂ H)
    {H₀ : Submodule ℂ H} (hH₀_fin : FiniteDimensional ℂ H₀) :
    Nontrivial H₀ᗮ := by
  have hHᵣ_inf : ¬ FiniteDimensional ℂ H₀ᗮ := fun hfin ↦ by
    have : FiniteDimensional ℂ (↥(H₀ ⊔ H₀ᗮ)) := Submodule.finiteDimensional_sup H₀ H₀ᗮ
    have hsup : H₀ ⊔ H₀ᗮ = ⊤ := by
      ext x; simp only [Submodule.mem_top, iff_true]
      obtain ⟨u, hu, w, hw, rfl⟩ := H₀.exists_add_mem_mem_orthogonal x
      exact Submodule.add_mem_sup hu hw
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := hsup ▸ this
    exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  by_contra hnt; have : Subsingleton H₀ᗮ := not_nontrivial_iff_subsingleton.mp hnt
  exact hHᵣ_inf inferInstance

private lemma hasSum_proj_of_pairwise_disjoint_countable
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure X H) {ι : Type*} [Countable ι]
    (f : ι → Set X) (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Disjoint on f))
    (ξ : H) :
    HasSum (fun i ↦ P.proj (f i) (hf i) ξ) (P.proj (⋃ i, f i) (MeasurableSet.iUnion hf) ξ) := by
  classical
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  let s : ℕ → Set X := fun n ↦ if h : ∃ i, g i = n then f h.choose else ∅
  have hs : ∀ n, MeasurableSet (s n) := fun n ↦ by
    dsimp only [s]; split_ifs
    · exact hf _
    · exact MeasurableSet.empty
  have hs_disj : Pairwise (Disjoint on s) := fun m n hmn ↦ by
    dsimp only [Function.onFun, s]; split_ifs with hm hn hn
    · exact hdisj (fun heq ↦ hmn (hm.choose_spec.symm.trans (heq ▸ hn.choose_spec)))
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  have hs_union : (⋃ n, s n) = ⋃ i, f i := by
    ext x; simp only [Set.mem_iUnion]; refine ⟨?_, ?_⟩
    · rintro ⟨n, hn⟩; dsimp only [s] at hn; split_ifs at hn with h
      · exact ⟨h.choose, hn⟩
      · exact False.elim hn
    · rintro ⟨i, hi⟩; refine ⟨g i, ?_⟩
      have h : ∃ j, g j = g i := ⟨i, rfl⟩
      dsimp only [s]; rw [dite_eq_left h, hg h.choose_spec]; exact hi
  have hsum_nat := P.hasSum_proj_of_pairwise_disjoint hs hs_disj ξ
  rw [P.proj_congr hs_union (MeasurableSet.iUnion hs) (MeasurableSet.iUnion hf)] at hsum_nat
  have hsum_comp : HasSum (fun i ↦ P.proj (s (g i)) (hs (g i)) ξ)
      (P.proj (⋃ i, f i) (MeasurableSet.iUnion hf) ξ) := by
    refine (hg.hasSum_iff ?_).mpr hsum_nat
    intro n hn
    have hnot : ¬ ∃ i, g i = n := fun ⟨i, hi⟩ ↦ hn ⟨i, hi⟩
    have hsn : s n = ∅ := dite_eq_right hnot
    rw [P.proj_congr hsn (hs n) MeasurableSet.empty, P.proj_empty, zero_apply]
  refine hsum_comp.congr_fun fun i ↦ ?_
  have h : ∃ j, g j = g i := ⟨i, rfl⟩
  have hsi : s (g i) = f i := by dsimp only [s]; rw [dite_eq_left h, hg h.choose_spec]
  exact DFunLike.congr_fun (P.proj_congr hsi (hs (g i)) (hf i)).symm ξ

private lemma specSub_orthogonal_of_disjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {B₁ B₂ : Set ℝ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hdisj : Disjoint B₁ B₂)
    {u w : E} (hu : u ∈ specSub T hT B₁ hB₁) (hw : w ∈ specSub T hT B₂ hB₂) :
    ⟪u, w⟫_ℂ = 0 := by
  rw [specSub_def] at hu hw
  rw [← ((T.realSpectralPVM hT).mem_range_proj_iff hB₁ u).mp hu,
    ← ((T.realSpectralPVM hT).mem_range_proj_iff hB₂ w).mp hw]
  calc ⟪(T.realSpectralPVM hT).proj B₁ hB₁ u, (T.realSpectralPVM hT).proj B₂ hB₂ w⟫_ℂ
      = ⟪u, (T.realSpectralPVM hT).proj B₁ hB₁ ((T.realSpectralPVM hT).proj B₂ hB₂ w)⟫_ℂ :=
        ((T.realSpectralPVM hT).isSelfAdjoint_proj B₁ hB₁).isSymmetric u _
    _ = 0 := by
        rw [← mul_apply_eq_comp,
          (T.realSpectralPVM hT).proj_mul_eq_zero_of_disjoint hB₁ hB₂ hdisj,
          zero_apply, inner_zero_right]

private lemma le_norm_sub_smul_of_mem_specSub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {B : Set ℝ} (hB : MeasurableSet B) (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsub : ∀ s ∈ B, δ ≤ |r - s|) {x : E} (hx : x ∈ specSub T hT B hB) :
    δ * ‖x‖ ≤ ‖((r : ℂ) • (1 : E →L[ℂ] E) - T) x‖ := by
  have := hT.isStarNormal
  rw [specSub_def, (T.realSpectralPVM hT).mem_range_proj_iff hB,
    (T.realSpectralPVM hT).proj_apply_eq_self_iff_diag_compl_eq_zero hB] at hx
  let f : TauCeti.BoundedBorelFunction (spectrum ℂ T) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap
      ((r : ℂ) • (1 : C(spectrum ℂ T, ℂ)) - (ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  have hsq : (δ * ‖x‖) ^ 2 ≤ ‖((r : ℂ) • (1 : E →L[ℂ] E) - T) x‖ ^ 2 := by
    have hTx : ((r : ℂ) • (1 : E →L[ℂ] E) - T) x = T.borelCalculus f x := by
      have hcal : T.borelCalculus f = (r : ℂ) • (1 : E →L[ℂ] E) - T := by
        dsimp only [f]
        rw [map_sub, map_sub, map_smul, map_smul, map_one, map_one, T.borelCalculus_restrict_id]
      rw [hcal]
    rw [hTx, T.norm_sq_borelCalculus_apply f x]
    let S : Set (spectrum ℂ T) := (fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' B
    have hSc : T.diagMeasure x Sᶜ = 0 := by
      have hmap := ContinuousLinearMap.realSpectralPVM_diag T hT x
      have hmeas : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
        Complex.continuous_re.measurable.comp measurable_subtype_coe
      have hx' :
          (Measure.map (fun z : spectrum ℂ T ↦ (z : ℂ).re) (T.diagMeasure x)) Bᶜ = 0 := by
        simpa [hmap] using hx
      rw [Measure.map_apply hmeas hB.compl] at hx'
      exact hx'
    have hf_val : ∀ z : spectrum ℂ T, f z = (r : ℂ) - (z : ℂ) := fun z ↦ by
      simp [f, TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
    have : IsFiniteMeasure (T.diagMeasure x) :=
      ⟨by
        rw [← T.spectralPVM_diag, T.spectralPVM.diag_univ x]
        exact ENNReal.pow_lt_top eNorm_lt_top⟩
    have hint_f : Integrable (fun z : spectrum ℂ T ↦ ‖f z‖ ^ 2) (T.diagMeasure x) := by
      have hcont : Continuous (fun z : spectrum ℂ T ↦ (r : ℂ) - (z : ℂ)) :=
        continuous_const.sub continuous_subtype_val
      simp_rw [hf_val]
      exact (hcont.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae : (fun _ : spectrum ℂ T ↦ δ ^ 2) ≤ᵐ[T.diagMeasure x] fun z ↦ ‖f z‖ ^ 2 := by
      rw [Filter.EventuallyLE, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hSc
      simp only [mem_ofPred_eq, not_le, mem_compl_iff] at hz ⊢
      intro hzS
      apply not_lt_of_ge _ hz
      have hre := hT.mem_spectrum_eq_re z.2
      have habs : δ ≤ |r - (z : ℂ).re| := hsub _ hzS
      have hfnorm : ‖f z‖ = |r - (z : ℂ).re| := by
        rw [hf_val]; nth_rw 1 [hre]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hfnorm]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hδ, abs_abs])
    calc (δ * ‖x‖) ^ 2
        = ∫ _ : spectrum ℂ T, δ ^ 2 ∂(T.diagMeasure x) := by
          simp only [integral_const, ← T.spectralPVM_diag,
            T.spectralPVM.diag_real_univ, smul_eq_mul]
          ring
      _ ≤ ∫ z, ‖f z‖ ^ 2 ∂(T.diagMeasure x) :=
          integral_mono_ae (integrable_const _) hint_f hae
  nlinarith [norm_nonneg (((r : ℂ) • (1 : E →L[ℂ] E) - T) x), mul_nonneg hδ (norm_nonneg x)]

private lemma empty_pointSpectrum_block_permOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : H →L[ℂ] H} (M : Submodule ℂ H) [CompleteSpace M]
    (hM_inf : ¬ FiniteDimensional ℂ M) (hM_inv : ∀ x ∈ M, A x ∈ M)
    (hpM : (restrictSA A M hM_inv).pointSpectrum ℂ = ∅) :
    ∃ (e : HilbertBasis ℕ ℂ M) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L restrictSA A M hM_inv).pointSpectrum ℂ = ∅ ∧
      (restrictSA A M hM_inv ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e⟩ := nonempty_hilbertBasis_nat_of_separable_infiniteDimensional (H := M) hM_inf
  have hid : permOp e (Equiv.refl ℕ) = 1 := clm_ext_hilbertBasis e fun k ↦ by
    rw [permOp_apply_basis]; rfl
  refine ⟨e, Equiv.refl ℕ, ?_, ?_⟩
  · have hcomp : permOp e (Equiv.refl ℕ) ∘L restrictSA A M hM_inv = restrictSA A M hM_inv := by
      rw [hid]; ext x; simp
    rwa [hcomp]
  · have hcomp : restrictSA A M hM_inv ∘L (permOp e (Equiv.refl ℕ))† = restrictSA A M hM_inv := by
      rw [hid, ContinuousLinearMap.adjoint_one]; ext x; simp
    rwa [hcomp]

private lemma onePoint_eigenvector_plus_band_block
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {H₀ : Submodule ℂ H} (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀)
    (hp_r : (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)).pointSpectrum ℂ = ∅)
    {v : H} (hv0 : v ≠ 0) (hv_mem : v ∈ H₀) {t : ℝ} (ht : t ≠ 0) (hv_eig : A v = (t : ℂ) • v)
    {B : Set ℝ} (hB : MeasurableSet B)
    (hB_inf : ¬ FiniteDimensional ℂ
      (specSub (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv))
        (isSelfAdjoint_restrictSA hA H₀ᗮ H₀.isClosed_orthogonal _) B hB))
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (ha₀_le : a₀ ≤ b₀)
    (hB_sub : B ⊆ Set.Icc (-b₀) (-a₀) ∪ Set.Icc a₀ b₀)
    (K : Submodule ℂ H) [CompleteSpace K]
    (hK_eq : K = Submodule.span ℂ {v} ⊔
      (specSub (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv))
        (isSelfAdjoint_restrictSA hA H₀ᗮ H₀.isClosed_orthogonal _) B hB).map H₀ᗮ.subtype)
    (hK_inv : ∀ x ∈ K, A x ∈ K) :
    ∃ (e : HilbertBasis ℕ ℂ K) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L restrictSA A K hK_inv).pointSpectrum ℂ = ∅ ∧
      (restrictSA A K hK_inv ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  let Hᵣ : Submodule ℂ H := H₀ᗮ
  have : CompleteSpace Hᵣ := H₀.isClosed_orthogonal.completeSpace_coe
  let Aᵣ : Hᵣ →L[ℂ] Hᵣ := restrictSA A Hᵣ (orthogonal_inv hA hH₀_inv)
  have hAᵣ : IsSelfAdjoint Aᵣ := isSelfAdjoint_restrictSA_orthogonal hA hH₀_inv
  let M : Submodule ℂ Hᵣ := specSub Aᵣ hAᵣ B hB
  have hK_closed : IsClosed (K : Set H) :=
    (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have hK_inf : ¬ FiniteDimensional ℂ K := fun hfin ↦ by
    rw [hK_eq] at hfin
    have hmap_fin : FiniteDimensional ℂ (M.map Hᵣ.subtype) :=
      @Submodule.finiteDimensional_of_le ℂ H _ _ _ _ _ hfin le_sup_right
    exact hB_inf (Submodule.equivMapOfInjective Hᵣ.subtype
      (LinearMap.ker_eq_bot.mp (Submodule.ker_subtype Hᵣ)) M).symm.finiteDimensional
  let AK : K →L[ℂ] K := restrictSA A K hK_inv
  have hAK : IsSelfAdjoint AK := isSelfAdjoint_restrictSA hA K hK_closed hK_inv
  let a : ℝ := min (a₀ / 2) (|t| / 2)
  let b : ℝ := max (2 * b₀) (2 * |t|)
  have ha : 0 < a := lt_min (half_pos ha₀) (half_pos (abs_pos.mpr ht))
  have hspec_AK : spectrum ℂ AK ⊆ Complex.ofReal '' (Set.Ioo (-b) (-a) ∪ Set.Ioo a b) := by
    refine spectrum_restrictSA_subset_of_norm_ge hA K hK_inv fun r hr ↦ ?_
    have hr_abs : |r| ≤ a ∨ b ≤ |r| := by
      simp only [Set.mem_Ioo, not_or, not_and, not_lt] at hr
      rcases le_total r 0 with hr0 | hr0
      · rw [abs_of_nonpos hr0]
        by_cases h1 : -b < r
        · exact Or.inl (by linarith [hr.1 h1])
        · exact Or.inr (by linarith)
      · rw [abs_of_nonneg hr0]
        by_cases h1 : r < b
        · rcases lt_or_ge a r with har | har
          · exact False.elim (not_le.mpr h1 (hr.2 har))
          · exact Or.inl har
        · exact Or.inr (not_lt.mp h1)
    have hrt : a ≤ |r - t| := by
      rcases hr_abs with hle | hge
      · have h1 : |t| - |r| ≤ |t - r| := abs_sub_abs_le_abs_sub t r
        rw [abs_sub_comm] at h1
        have ha_le : a ≤ |t| / 2 := min_le_right _ _
        linarith
      · have h1 : |r| - |t| ≤ |r - t| := abs_sub_abs_le_abs_sub r t
        have hb_ge : 2 * |t| ≤ b := le_max_right _ _
        have ha_le : a ≤ |t| / 2 := min_le_right _ _
        linarith
    have hrs : ∀ s ∈ B, a ≤ |r - s| := by
      intro s hs
      have hs_abs : a₀ ≤ |s| ∧ |s| ≤ b₀ := by
        rcases hB_sub hs with hneg | hpos
        · rw [abs_of_neg (by linarith [hneg.2])]; exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
        · rw [abs_of_pos (lt_of_lt_of_le ha₀ hpos.1)]; exact ⟨hpos.1, hpos.2⟩
      rcases hr_abs with hle | hge
      · have h1 : |s| - |r| ≤ |s - r| := abs_sub_abs_le_abs_sub s r
        rw [abs_sub_comm] at h1
        have ha_le : a ≤ a₀ / 2 := min_le_left _ _
        linarith [hs_abs.1]
      · have h1 : |r| - |s| ≤ |r - s| := abs_sub_abs_le_abs_sub r s
        have hb_ge : 2 * b₀ ≤ b := le_max_left _ _
        have ha_le : a ≤ a₀ / 2 := min_le_left _ _
        linarith [hs_abs.2, ha₀_le]
    refine ⟨a, ha, fun x hx ↦ ?_⟩
    rw [hK_eq] at hx
    obtain ⟨u, hu, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hm
    have hu_eq : (r : ℂ) • (c • v) - A (c • v) = ((r - t : ℝ) : ℂ) • (c • v) := by
      rw [map_smul, hv_eig, smul_smul, smul_smul, smul_smul, Complex.ofReal_sub, ← sub_smul,
        sub_mul, mul_comm c]
    have hu_norm : a * ‖c • v‖ ≤ ‖(r : ℂ) • (c • v) - A (c • v)‖ := by
      rw [hu_eq, norm_smul ((r - t : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hrt (norm_nonneg _)
    have hw_norm : a * ‖w‖ ≤ ‖(r : ℂ) • w.1 - A w.1‖ := by
      have hsub := le_norm_sub_smul_of_mem_specSub hAᵣ hB r ha.le hrs hw
      have heq : (((r : ℂ) • (1 : Hᵣ →L[ℂ] Hᵣ) - Aᵣ) w : H) = (r : ℂ) • w.1 - A w.1 := by
        change ((r : ℂ) • w - Aᵣ w : Hᵣ).1 = _
        rw [Submodule.coe_sub, Submodule.coe_smul, restrictSA_apply]
      rw [← Submodule.norm_coe (((r : ℂ) • (1 : Hᵣ →L[ℂ] Hᵣ) - Aᵣ) w), heq] at hsub
      exact hsub
    have hsq_x : ‖c • v + w.1‖ ^ 2 = ‖c • v‖ ^ 2 + ‖w‖ ^ 2 := by
      have horth : ⟪c • v, w.1⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal H₀ w.1).mp w.2 (c • v) (H₀.smul_mem c hv_mem)
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • v) w.1 horth
    have hsq_rx :
        ‖(r : ℂ) • (c • v + w.1) - A (c • v + w.1)‖ ^ 2 =
          ‖(r : ℂ) • (c • v) - A (c • v)‖ ^ 2 + ‖(r : ℂ) • w.1 - A w.1‖ ^ 2 := by
      have hsplit : (r : ℂ) • (c • v + w.1) - A (c • v + w.1) =
          ((r : ℂ) • (c • v) - A (c • v)) + ((r : ℂ) • w.1 - A w.1) := by
        rw [smul_add, map_add]; abel
      have horth2 : ⟪(r : ℂ) • (c • v) - A (c • v), (r : ℂ) • w.1 - A w.1⟫_ℂ = 0 := by
        have h1 : (r : ℂ) • (c • v) - A (c • v) ∈ H₀ :=
          H₀.sub_mem (H₀.smul_mem _ (H₀.smul_mem _ hv_mem)) (hH₀_inv _ (H₀.smul_mem _ hv_mem))
        have h2 : (r : ℂ) • w.1 - A w.1 ∈ Hᵣ :=
          Hᵣ.sub_mem (Hᵣ.smul_mem _ w.2) (orthogonal_inv hA hH₀_inv w.1 w.2)
        exact (Submodule.mem_orthogonal H₀ _).mp h2 _ h1
      rw [hsplit]; simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
    have hsq : (a * ‖c • v + w.1‖) ^ 2 ≤ ‖(r : ℂ) • (c • v + w.1) - A (c • v + w.1)‖ ^ 2 := by
      rw [mul_pow, hsq_x, hsq_rx]
      have h1 : (a * ‖c • v‖) ^ 2 ≤ ‖(r : ℂ) • (c • v) - A (c • v)‖ ^ 2 := by
        simp only [sq]; exact mul_self_le_mul_self (by positivity) hu_norm
      have h2 : (a * ‖w‖) ^ 2 ≤ ‖(r : ℂ) • w.1 - A w.1‖ ^ 2 := by
        simp only [sq]; exact mul_self_le_mul_self (by positivity) hw_norm
      linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hvK_mem : v ∈ K := hK_eq ▸ Submodule.mem_sup_left (Submodule.subset_span rfl)
  let vK : K := ⟨v, hvK_mem⟩
  have hvK0 : vK ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  have hvK_eig : AK vK = (t : ℂ) • vK := Subtype.ext (by rw [restrictSA_apply]; exact hv_eig)
  have hsplit_eig : ∀ (μ : ℂ) (x : K), AK x = μ • x → ∃ c : ℂ, x = c • vK := by
    intro μ x hx
    have hxK : x.1 ∈ Submodule.span ℂ {v} ⊔ M.map Hᵣ.subtype := hK_eq ▸ x.2
    obtain ⟨u, hu, m, hm, hxm⟩ := Submodule.mem_sup.mp hxK
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hm
    have hAx : A (c • v + w.1) = μ • (c • v + w.1) := by
      have h1 := congrArg Subtype.val hx
      rwa [restrictSA_apply, Submodule.coe_smul, ← hxm] at h1
    have hdiff : ((c * ((t : ℂ) - μ)) • v) + (A w.1 - μ • w.1) = 0 := by
      have hL : A (c • v + w.1) - μ • (c • v + w.1) = 0 := sub_eq_zero.mpr hAx
      rw [map_add, map_smul, hv_eig, smul_add] at hL
      calc ((c * ((t : ℂ) - μ)) • v) + (A w.1 - μ • w.1)
          = (c * (t : ℂ)) • v - (c * μ) • v + (A w.1 - μ • w.1) := by rw [mul_sub, sub_smul]
        _ = (c • (t : ℂ) • v + A w.1) - (μ • c • v + μ • w.1) := by
            rw [smul_smul, smul_smul, mul_comm μ c]; abel
        _ = 0 := hL
    have hw_zero : A w.1 - μ • w.1 = 0 := by
      have hmem0 : (c * ((t : ℂ) - μ)) • v ∈ H₀ := H₀.smul_mem _ hv_mem
      have hmemr : A w.1 - μ • w.1 ∈ Hᵣ :=
        Hᵣ.sub_mem (orthogonal_inv hA hH₀_inv w.1 w.2) (Hᵣ.smul_mem _ w.2)
      have heq_neg : A w.1 - μ • w.1 = -((c * ((t : ℂ) - μ)) • v) :=
        eq_neg_of_add_eq_zero_right hdiff
      have hmem_inf : A w.1 - μ • w.1 ∈ H₀ ⊓ Hᵣ := ⟨heq_neg ▸ H₀.neg_mem hmem0, hmemr⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem_inf
    have hw0 : w = 0 := by
      by_contra hw_ne
      have hAᵣw : Aᵣ w = μ • w :=
        Subtype.ext (by rw [restrictSA_apply]; exact sub_eq_zero.mp hw_zero)
      have hμ_mem : μ ∈ Aᵣ.pointSpectrum ℂ :=
        mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨w, hw_ne, hAᵣw⟩
      rw [hp_r] at hμ_mem; exact Set.notMem_empty μ hμ_mem
    refine ⟨c, Subtype.ext ?_⟩
    rw [← hxm, hw0]; simp [vK]
  have hp_AK : AK.pointSpectrum ℂ = {(t : ℂ)} := by
    ext μ; rw [Set.mem_singleton_iff, mem_pointSpectrum_iff_exists_ne_zero]
    refine ⟨fun ⟨x, hx0, hx⟩ ↦ ?_, fun hμ ↦ ⟨vK, hvK0, hμ ▸ hvK_eig⟩⟩
    obtain ⟨c, rfl⟩ := hsplit_eig μ x hx
    have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
    have h1 : (c * (t : ℂ)) • vK = (c * μ) • vK := by
      rw [← smul_smul, ← hvK_eig, ← map_smul, hx, smul_smul, mul_comm μ c]
    have h2 : (c * ((t : ℂ) - μ)) • vK = 0 := by
      rw [mul_sub, sub_smul, sub_eq_zero]; exact h1
    rcases smul_eq_zero.mp h2 with hc_eq | hv_eq
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp hc_eq).resolve_left hc0)).symm
    · exact absurd hv_eq hvK0
  have hdim_AK : Module.finrank ℂ
      (LinearMap.ker ((AK - (t : ℂ) • (1 : K →L[ℂ] K) : K →L[ℂ] K) : K →ₗ[ℂ] K)) = 1 := by
    have hker_eq :
        LinearMap.ker ((AK - (t : ℂ) • (1 : K →L[ℂ] K) : K →L[ℂ] K) : K →ₗ[ℂ] K) =
          Submodule.span ℂ {vK} := by
      refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · rw [LinearMap.mem_ker] at hx
        obtain ⟨c, rfl⟩ := hsplit_eig (t : ℂ) x (sub_eq_zero.mp hx)
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        change AK vK - (t : ℂ) • vK = 0; rw [hvK_eig, sub_self]
    rw [hker_eq, finrank_span_singleton hvK0]
  exact continuousCase_onePointSpectrum_block hK_inf hAK ha ht hspec_AK hp_AK hdim_AK

private lemma glue_eigenvectors_with_band_partition
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {H₀ : Submodule ℂ H} (hH₀_fin : FiniteDimensional ℂ H₀) (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀)
    {m : ℕ} (v : Fin m → H) (t : Fin m → ℝ)
    (hv_mem : ∀ j, v j ∈ H₀) (hv_ne : ∀ j, v j ≠ 0) (hv_eig : ∀ j, A (v j) = (t j : ℂ) • v j)
    (ht_ne : ∀ j, t j ≠ 0)
    (hv_span : ∀ x ∈ H₀, x ∈ ⨆ j : Fin m, Submodule.span ℂ {v j})
    (hv_orth : ∀ i j : Fin m, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hp_r : (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)).pointSpectrum ℂ = ∅)
    {ι : Type} [Countable ι] [Nonempty ι] (f : Fin m ↪ ι)
    (S : ι → Set ℝ) (hS_meas : ∀ i, MeasurableSet (S i)) (hS_disj : Pairwise (Disjoint on S))
    (hS_inf : ∀ i, ¬ FiniteDimensional ℂ
      (specSub (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv))
        (isSelfAdjoint_restrictSA hA H₀ᗮ H₀.isClosed_orthogonal _) (S i) (hS_meas i)))
    (hS_band : ∀ j : Fin m, ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ a₀ ≤ b₀ ∧
      S (f j) ⊆ Set.Icc (-b₀) (-a₀) ∪ Set.Icc a₀ b₀)
    (hS_proj_id :
      ((restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)).realSpectralPVM
        (isSelfAdjoint_restrictSA hA H₀ᗮ H₀.isClosed_orthogonal _)).proj
        (⋃ i : ι, S i) (MeasurableSet.iUnion hS_meas) = ContinuousLinearMap.id ℂ H₀ᗮ) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  classical
  have : CompleteSpace H₀ := FiniteDimensional.completeSpace ℂ H₀
  let Hᵣ : Submodule ℂ H := H₀ᗮ
  have : CompleteSpace Hᵣ := H₀.isClosed_orthogonal.completeSpace_coe
  let Aᵣ : Hᵣ →L[ℂ] Hᵣ := restrictSA A Hᵣ (orthogonal_inv hA hH₀_inv)
  have hAᵣ : IsSelfAdjoint Aᵣ := isSelfAdjoint_restrictSA_orthogonal hA hH₀_inv
  let M : ι → Submodule ℂ Hᵣ := fun i ↦ specSub Aᵣ hAᵣ (S i) (hS_meas i)
  let W : ι → Submodule ℂ H := fun i ↦
    if h : ∃ j : Fin m, f j = i then Submodule.span ℂ {v h.choose} ⊔ (M i).map Hᵣ.subtype
    else (M i).map Hᵣ.subtype
  have hM_closed : ∀ i : ι, IsClosed (((M i).map Hᵣ.subtype : Submodule ℂ H) : Set H) := fun i ↦
    isClosed_map_subtype (isClosed_specSub Aᵣ hAᵣ (S i) (hS_meas i))
  have hW_closed : ∀ i : ι, IsClosed (W i : Set H) := fun i ↦ by
    dsimp only [W]; split_ifs with h
    · refine isClosed_sup_of_orthogonal
        ((Submodule.span ℂ {v h.choose}).isClosed_of_finiteDimensional) (hM_closed i)
        fun u hu w hw ↦ ?_
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hw
      have hu0 : u ∈ H₀ := (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (hv_mem h.choose))) hu
      exact (Submodule.mem_orthogonal H₀ y.1).mp y.2 u hu0
    · exact hM_closed i
  have hW_orth : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∀ x ∈ W i₁, ∀ y ∈ W i₂, ⟪x, y⟫_ℂ = 0 := by
    intro i₁ i₂ hii x hx y hy
    have hdecomp : ∀ (i : ι) (z : H), z ∈ W i →
        ∃ (z₀ : H) (zᵣ : Hᵣ), z = z₀ + zᵣ.1 ∧ zᵣ ∈ M i ∧
          (z₀ = 0 ∨ ∃ j : Fin m, f j = i ∧ z₀ ∈ Submodule.span ℂ {v j}) := by
      intro i z hz; dsimp only [W] at hz; split_ifs at hz with h
      · obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨zᵣ, hzᵣ, rfl⟩ := Submodule.mem_map.mp hw
        exact ⟨u, zᵣ, rfl, hzᵣ, Or.inr ⟨h.choose, h.choose_spec, hu⟩⟩
      · obtain ⟨zᵣ, hzᵣ, rfl⟩ := Submodule.mem_map.mp hz
        exact ⟨0, zᵣ, (zero_add _).symm, hzᵣ, Or.inl rfl⟩
    obtain ⟨x₀, xᵣ, rfl, hxᵣ, hx₀⟩ := hdecomp i₁ x hx
    obtain ⟨y₀, yᵣ, rfl, hyᵣ, hy₀⟩ := hdecomp i₂ y hy
    have hx₀_mem : x₀ ∈ H₀ := by
      rcases hx₀ with rfl | ⟨j, _, hj⟩
      · exact H₀.zero_mem
      · exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_mem j))) hj
    have hy₀_mem : y₀ ∈ H₀ := by
      rcases hy₀ with rfl | ⟨j, _, hj⟩
      · exact H₀.zero_mem
      · exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_mem j))) hj
    have h00 : ⟪x₀, y₀⟫_ℂ = 0 := by
      rcases hx₀ with rfl | ⟨j₁, hj₁, hx₁⟩
      · exact inner_zero_left y₀
      · rcases hy₀ with rfl | ⟨j₂, hj₂, hy₂⟩
        · exact inner_zero_right x₀
        · obtain ⟨cx, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
          obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
          have hj_ne : j₁ ≠ j₂ := by rintro rfl; exact hii (hj₁.symm.trans hj₂)
          rw [inner_smul_left, inner_smul_right, hv_orth j₁ j₂ hj_ne, mul_zero, mul_zero]
    rw [inner_add_left, inner_add_right, inner_add_right, h00,
      (Submodule.mem_orthogonal H₀ yᵣ.1).mp yᵣ.2 x₀ hx₀_mem,
      ← inner_conj_symm xᵣ.1 y₀, (Submodule.mem_orthogonal H₀ xᵣ.1).mp xᵣ.2 y₀ hy₀_mem,
      map_zero, (Hᵣ.coe_inner xᵣ yᵣ).symm.trans (specSub_orthogonal_of_disjoint hAᵣ
        (hS_meas i₁) (hS_meas i₂) (hS_disj hii) hxᵣ hyᵣ),
      zero_add, zero_add]
  have hW_dense : (⨆ i : ι, W i).topologicalClosure = ⊤ := by
    rw [Submodule.eq_top_iff']; intro x
    obtain ⟨u, hu, w, hw, hxw⟩ := H₀.exists_add_mem_mem_orthogonal x
    have hu_mem : u ∈ ⨆ i : ι, W i := by
      have hle : (⨆ j : Fin m, Submodule.span ℂ {v j}) ≤ ⨆ i : ι, W i := iSup_le fun j ↦ by
        have h : ∃ j' : Fin m, f j' = f j := ⟨j, rfl⟩
        have hj : h.choose = j := f.injective h.choose_spec
        refine le_trans ?_ (le_iSup W (f j))
        dsimp only [W]; rw [dite_eq_left h, hj]; exact le_sup_left
      exact hle (hv_span u hu)
    let w' : Hᵣ := ⟨w, hw⟩
    have hw_sum :
        HasSum (fun i : ι ↦ ((Aᵣ.realSpectralPVM hAᵣ).proj (S i) (hS_meas i) w' : H)) w := by
      have h1 := hasSum_proj_of_pairwise_disjoint_countable (Aᵣ.realSpectralPVM hAᵣ) S
        hS_meas hS_disj w'
      rw [hS_proj_id, ContinuousLinearMap.id_apply] at h1
      exact Hᵣ.subtypeL.hasSum h1
    have hw_mem : w ∈ (⨆ i : ι, W i).topologicalClosure := by
      refine (⨆ i : ι, W i).isClosed_topologicalClosure.mem_of_tendsto hw_sum
        (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦
          subset_closure (Submodule.mem_iSup_of_mem i ?_))
      have hmem_M : ((Aᵣ.realSpectralPVM hAᵣ).proj (S i) (hS_meas i) w' : H) ∈
          (M i).map Hᵣ.subtype := by
        refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
        dsimp only [M]; rw [specSub_def]; exact LinearMap.mem_range_self _ w'
      dsimp only [W]; split_ifs
      · exact Submodule.mem_sup_right hmem_M
      · exact hmem_M
    rw [hxw]
    exact (⨆ i : ι, W i).topologicalClosure.add_mem (subset_closure hu_mem) hw_mem
  have hW_inv : ∀ (i : ι) (x : H), x ∈ W i → A x ∈ W i := by
    intro i x hx; dsimp only [W] at hx ⊢
    by_cases h : ∃ j : Fin m, f j = i
    · rw [dite_eq_left h] at hx ⊢
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
      rw [map_add, map_smul, hv_eig h.choose, smul_smul]
      refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ?_
      refine Submodule.mem_map.mpr ⟨Aᵣ w, ?_, restrictSA_apply A Hᵣ (orthogonal_inv hA hH₀_inv) w⟩
      dsimp only [M] at hw ⊢; rw [specSub_def] at hw ⊢
      exact apply_mem_range_realSpectralPVM_proj hAᵣ (hS_meas i) hw
    · rw [dite_eq_right h] at hx ⊢
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      refine Submodule.mem_map.mpr ⟨Aᵣ w, ?_, restrictSA_apply A Hᵣ (orthogonal_inv hA hH₀_inv) w⟩
      dsimp only [M] at hw ⊢; rw [specSub_def] at hw ⊢
      exact apply_mem_range_realSpectralPVM_proj hAᵣ (hS_meas i) hw
  have h_each : ∀ i : ι, ∃ (e_i : HilbertBasis ℕ ℂ (W i)) (σ_i : ℕ ≃ ℕ),
      (permOp e_i σ_i ∘L restrictSA A (W i) (hW_inv i)).pointSpectrum ℂ = ∅ ∧
      (restrictSA A (W i) (hW_inv i) ∘L (permOp e_i σ_i)†).pointSpectrum ℂ = ∅ := by
    intro i; have : CompleteSpace (W i) := (hW_closed i).completeSpace_coe
    by_cases h : ∃ j : Fin m, f j = i
    · have hW_eq : W i = Submodule.span ℂ {v h.choose} ⊔ (M i).map Hᵣ.subtype := by
        dsimp only [W]; rw [dite_eq_left h]
      obtain ⟨a₀, b₀, ha₀, ha₀_le, hsub⟩ := hS_band h.choose
      exact onePoint_eigenvector_plus_band_block hA hH₀_inv hp_r (hv_ne h.choose)
        (hv_mem h.choose) (ht_ne h.choose) (hv_eig h.choose) (hS_meas i) (hS_inf i)
        ha₀ ha₀_le (h.choose_spec ▸ hsub) (W i) hW_eq (hW_inv i)
    · have hW_eq : W i = (M i).map Hᵣ.subtype := by dsimp only [W]; rw [dite_eq_right h]
      have hMi_inf : ¬ FiniteDimensional ℂ (W i) := fun hfin ↦ by
        rw [hW_eq] at hfin
        exact hS_inf i (Submodule.equivMapOfInjective Hᵣ.subtype
          (LinearMap.ker_eq_bot.mp (Submodule.ker_subtype Hᵣ)) (M i)).symm.finiteDimensional
      have hp_Mi : (restrictSA A (W i) (hW_inv i)).pointSpectrum ℂ = ∅ := by
        ext μ; rw [mem_pointSpectrum_iff_exists_ne_zero]
        refine ⟨fun ⟨x, hx0, hx⟩ ↦ ?_, fun h ↦ False.elim (Set.notMem_empty μ h)⟩
        have hx_map : x.1 ∈ (M i).map Hᵣ.subtype := hW_eq ▸ x.2
        obtain ⟨w, _, hw_eq⟩ := Submodule.mem_map.mp hx_map
        simp only [Submodule.coe_subtype] at hw_eq
        have hw0 : w ≠ 0 := fun h ↦ hx0 (Subtype.ext (by rw [← hw_eq, h]; rfl))
        have hAᵣw : Aᵣ w = μ • w := Subtype.ext (by
          rw [restrictSA_apply, Submodule.coe_smul, hw_eq]
          have h1 := congrArg Subtype.val hx
          simpa only [restrictSA_apply, Submodule.coe_smul] using h1)
        have hμ_mem : μ ∈ Aᵣ.pointSpectrum ℂ :=
          mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨w, hw0, hAᵣw⟩
        rw [hp_r] at hμ_mem; exact Set.notMem_empty μ hμ_mem
      exact empty_pointSpectrum_block_permOp (W i) hMi_inf (hW_inv i) hp_Mi
  choose e_blk σ_blk hblk using h_each
  exact glue_orthogonal_blocks_empty_pointSpectrum hA W hW_closed hW_orth hW_dense hW_inv
    e_blk σ_blk (fun i ↦ (hblk i).1) (fun i ↦ (hblk i).2)

private lemma exists_band_step_around_zero
    {Hᵣ : Type*} [NormedAddCommGroup Hᵣ] [InnerProductSpace ℂ Hᵣ] [CompleteSpace Hᵣ]
    {Aᵣ : Hᵣ →L[ℂ] Hᵣ} (hAᵣ : IsSelfAdjoint Aᵣ) (hpᵣ : Aᵣ.pointSpectrum ℂ = ∅)
    (h0 : (0 : ℂ) ∈ spectrum ℂ Aᵣ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ β : ℝ, 0 < β ∧ β ≤ min (δ / 2) η ∧
      ¬ FiniteDimensional ℂ
        (specSub Aᵣ hAᵣ (Set.Ioo (-δ) (-β) ∪ Set.Ioo β δ)
          (measurableSet_Ioo.union measurableSet_Ioo)) := by
  let μ : ℝ := min (δ / 2) η
  have hμ : 0 < μ := lt_min (half_pos hδ) hη
  by_contra hall; push Not at hall
  let β : ℕ → ℝ := fun n ↦ μ / (n + 1)
  have hβ_pos : ∀ n : ℕ, 0 < β n := fun n ↦ by dsimp only [β]; positivity
  have hβ_le : ∀ n : ℕ, β n ≤ μ := fun n ↦
    div_le_self hμ.le (by exact_mod_cast Nat.succ_pos n)
  let B : ℕ → Set ℝ := fun n ↦ Set.Ioo (-δ) (-β n) ∪ Set.Ioo (β n) δ
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun _ ↦
    measurableSet_Ioo.union measurableSet_Ioo
  have hproj0 : ∀ n : ℕ, (Aᵣ.realSpectralPVM hAᵣ).proj (B n) (hB_meas n) = 0 := fun n ↦
    realSpectralPVM_proj_eq_zero_of_finiteDimensional hAᵣ hpᵣ (hB_meas n)
      (hall (β n) (hβ_pos n) (hβ_le n))
  have hunion : (⋃ n : ℕ, B n) = Set.Ioo (-δ) δ \ {0} := by
    ext r
    simp only [B, Set.mem_iUnion, Set.mem_union, Set.mem_Ioo, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨⟨h1, lt_trans h2 (lt_trans (neg_lt_zero.mpr (hβ_pos n)) hδ)⟩,
          (lt_trans h2 (neg_lt_zero.mpr (hβ_pos n))).ne⟩
      · exact ⟨⟨lt_trans (neg_lt_zero.mpr hδ) (lt_trans (hβ_pos n) h1), h2⟩,
          (lt_trans (hβ_pos n) h1).ne'⟩
    · rintro ⟨⟨h1, h2⟩, hr0⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (μ / |r|)
      have hβ_lt : β n < |r| := by
        have hpos_r : 0 < |r| := abs_pos.mpr hr0
        dsimp only [β]
        rw [div_lt_iff₀ (by positivity)]
        have h1' : μ < (n : ℝ) * |r| := (div_lt_iff₀ hpos_r).mp hn
        nlinarith
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · rw [abs_of_neg hr_neg] at hβ_lt
        exact ⟨n, Or.inl ⟨h1, by linarith⟩⟩
      · rw [abs_of_pos hr_pos] at hβ_lt
        exact ⟨n, Or.inr ⟨hβ_lt, h2⟩⟩
  have hdiff0 : (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo (-δ) δ \ {0})
      (measurableSet_Ioo.diff (measurableSet_singleton 0)) = 0 := by
    rw [← (Aᵣ.realSpectralPVM hAᵣ).proj_congr hunion
      (MeasurableSet.iUnion hB_meas) (measurableSet_Ioo.diff (measurableSet_singleton 0))]
    exact (Aᵣ.realSpectralPVM hAᵣ).proj_iUnion_eq_zero B hB_meas hproj0
  have hIoo0 : (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo (-δ) δ) measurableSet_Ioo = 0 := by
    rw [← realSpectralPVM_proj_diff_singleton hAᵣ hpᵣ measurableSet_Ioo 0]; exact hdiff0
  have hinf := infiniteDimensional_range_realSpectralPVM_Ioo_of_not_mem_pointSpectrum hAᵣ
    (r := 0) (by rw [Complex.ofReal_zero]; exact h0)
    (by rw [hpᵣ, Complex.ofReal_zero]; exact Set.notMem_empty 0) hδ
  have heq : ((Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo (0 - δ) (0 + δ)) measurableSet_Ioo).range =
      specSub Aᵣ hAᵣ (Set.Ioo (-δ) δ) measurableSet_Ioo := by
    rw [specSub_def, zero_sub, zero_add]
  apply hinf
  rw [heq, specSub_eq_bot_of_proj_eq_zero hAᵣ hIoo0]
  infer_instance

private lemma exists_split_k_infDim_Ioo
    {Hᵣ : Type*} [NormedAddCommGroup Hᵣ] [InnerProductSpace ℂ Hᵣ] [CompleteSpace Hᵣ]
    {Aᵣ : Hᵣ →L[ℂ] Hᵣ} (hAᵣ : IsSelfAdjoint Aᵣ) (hpᵣ : Aᵣ.pointSpectrum ℂ = ∅)
    (k : ℕ) {a b : ℝ} (hab : a < b)
    (hinf : ¬ FiniteDimensional ℂ (specSub Aᵣ hAᵣ (Set.Ioo a b) measurableSet_Ioo)) :
    ∃ (l u : Fin (k + 1) → ℝ),
      (∀ i, a ≤ l i ∧ l i < u i ∧ u i ≤ b) ∧
      Pairwise (Disjoint on fun i ↦ Set.Ioo (l i) (u i)) ∧
      (∀ i, ¬ FiniteDimensional ℂ (specSub Aᵣ hAᵣ (Set.Ioo (l i) (u i)) measurableSet_Ioo)) ∧
      (Aᵣ.realSpectralPVM hAᵣ).proj (⋃ i, Set.Ioo (l i) (u i))
          (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) =
        (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo a b) measurableSet_Ioo := by
  induction k generalizing a b with
  | zero =>
    refine ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ ⟨le_rfl, hab, le_rfl⟩, ?_, fun _ ↦ hinf, ?_⟩
    · intro i j hij; exact absurd (Fin.ext (by omega)) hij
    · have hunion : (⋃ _ : Fin 1, Set.Ioo a b) = Set.Ioo a b := by ext r; simp
      exact (Aᵣ.realSpectralPVM hAᵣ).proj_congr hunion
        (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) measurableSet_Ioo
  | succ k ih =>
    obtain ⟨c, hc, hinf_ac, hinf_cb_ico⟩ := exists_split_infDim_Ioo hAᵣ hpᵣ hab hinf
    have hdiff_cb : Set.Ico c b \ {c} = Set.Ioo c b := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioo]
      exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
    have hproj_cb :
        (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo c b) measurableSet_Ioo =
          (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ico c b) measurableSet_Ico := by
      rw [← (Aᵣ.realSpectralPVM hAᵣ).proj_congr hdiff_cb
        (measurableSet_Ico.diff (measurableSet_singleton c)) measurableSet_Ioo]
      exact realSpectralPVM_proj_diff_singleton hAᵣ hpᵣ measurableSet_Ico c
    have hinf_cb : ¬ FiniteDimensional ℂ (specSub Aᵣ hAᵣ (Set.Ioo c b) measurableSet_Ioo) := by
      intro hfin; apply hinf_cb_ico; rwa [specSub_def, ← hproj_cb, ← specSub_def]
    obtain ⟨l', u', hlu', hdisj', hinf', hproj'⟩ := ih hc.2 hinf_cb
    let l : Fin (k + 2) → ℝ := Fin.cons a l'
    let u : Fin (k + 2) → ℝ := Fin.cons c u'
    refine ⟨l, u, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ⟨le_rfl, hc.1, hc.2.le⟩ fun j ↦ ?_
      exact ⟨hc.1.le.trans (hlu' j).1, (hlu' j).2.1, (hlu' j).2.2⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
            simp only [l, u, Fin.cons_zero, Fin.cons_succ, Set.mem_Ioo] at ht1 ht2
            linarith [ht1.2, ht2.1, (hlu' j).1]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
            simp only [l, u, Fin.cons_zero, Fin.cons_succ, Set.mem_Ioo] at ht1 ht2
            linarith [ht1.1, ht2.2, (hlu' i).1]
        | succ j => exact hdisj' (fun h ↦ hij (congrArg Fin.succ h))
    · refine Fin.cases hinf_ac fun j ↦ hinf' j
    · have hunion : (⋃ i : Fin (k + 2), Set.Ioo (l i) (u i)) =
          Set.Ioo a c ∪ ⋃ j : Fin (k + 1), Set.Ioo (l' j) (u' j) := by
        ext t; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]; rfl
      have hdisj_ac : Disjoint (Set.Ioo a c) (⋃ j : Fin (k + 1), Set.Ioo (l' j) (u' j)) :=
        Set.disjoint_left.mpr fun t htac htU ↦ by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp htU
          linarith [htac.2, hj.1, (hlu' j).1]
      have hunion_ab : Set.Ioo a c ∪ Set.Ioo c b = Set.Ioo a b \ {c} := by
        ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨?_, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ?_⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1, lt_trans h2 hc.2⟩, h2.ne⟩
          · exact ⟨⟨lt_trans hc.1 h1, h2⟩, h1.ne'⟩
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨hgt, h2⟩
      have hdisj_cb : Disjoint (Set.Ioo a c) (Set.Ioo c b) :=
        Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
      rw [(Aᵣ.realSpectralPVM hAᵣ).proj_congr hunion
          (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
          (measurableSet_Ioo.union (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)),
        (Aᵣ.realSpectralPVM hAᵣ).proj_union measurableSet_Ioo
          (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) hdisj_ac,
        hproj',
        ← (Aᵣ.realSpectralPVM hAᵣ).proj_union measurableSet_Ioo measurableSet_Ioo hdisj_cb,
        (Aᵣ.realSpectralPVM hAᵣ).proj_congr hunion_ab
          (measurableSet_Ioo.union measurableSet_Ioo)
          (measurableSet_Ioo.diff (measurableSet_singleton c)),
        realSpectralPVM_proj_diff_singleton hAᵣ hpᵣ measurableSet_Ioo c]

private lemma continuousCase_main_zero_mem_spectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {H₀ : Submodule ℂ H} (hH₀_fin : FiniteDimensional ℂ H₀) (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀)
    {m : ℕ} (v : Fin m → H) (t : Fin m → ℝ)
    (hv_mem : ∀ j, v j ∈ H₀) (hv_ne : ∀ j, v j ≠ 0) (hv_eig : ∀ j, A (v j) = (t j : ℂ) • v j)
    (ht_ne : ∀ j, t j ≠ 0)
    (hv_span : ∀ x ∈ H₀, x ∈ ⨆ j : Fin m, Submodule.span ℂ {v j})
    (hv_orth : ∀ i j : Fin m, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hp_r : (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)).pointSpectrum ℂ = ∅)
    (h0 : (0 : ℂ) ∈ spectrum ℂ (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv))) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  let Hᵣ : Submodule ℂ H := H₀ᗮ
  have : CompleteSpace Hᵣ := H₀.isClosed_orthogonal.completeSpace_coe
  let Aᵣ : Hᵣ →L[ℂ] Hᵣ := restrictSA A Hᵣ (orthogonal_inv hA hH₀_inv)
  have hAᵣ : IsSelfAdjoint Aᵣ := isSelfAdjoint_restrictSA_orthogonal hA hH₀_inv
  have : Nontrivial Hᵣ := orthogonal_nontrivial_of_finiteDimensional hinf hH₀_fin
  let R : ℝ := ‖Aᵣ‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg Aᵣ]
  have hspec_Aᵣ : spectrum ℂ Aᵣ ⊆ Complex.ofReal '' Set.Icc (-R) R := by
    intro z hz
    have hzr : ((z.re : ℝ) : ℂ) = z := (hAᵣ.mem_spectrum_eq_re hz).symm
    have hnorm : |z.re| ≤ R := by
      have h1 : ‖z‖ ≤ ‖Aᵣ‖ := spectrum.norm_le_norm_of_mem hz
      have h2 : ‖z‖ = |z.re| := by
        nth_rw 1 [← hzr]; rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp only [R]; linarith
    exact ⟨z.re, abs_le.mp hnorm, hzr⟩
  let step : ∀ (k : ℕ) (p : {r : ℝ // 0 < r}),
      {q : {r : ℝ // 0 < r} // q.1 ≤ min (p.1 / 2) (1 / (k + 2)) ∧
        ¬ FiniteDimensional ℂ
          (specSub Aᵣ hAᵣ (Set.Ioo (-p.1) (-q.1) ∪ Set.Ioo q.1 p.1)
            (measurableSet_Ioo.union measurableSet_Ioo))} := fun k p ↦
    let ex := exists_band_step_around_zero hAᵣ hp_r h0 p.2 (by positivity : 0 < (1 : ℝ) / (k + 2))
    ⟨⟨ex.choose, ex.choose_spec.1⟩, ex.choose_spec.2⟩
  let α_sub : ℕ → {r : ℝ // 0 < r} := Nat.rec ⟨R, hR_pos⟩ fun k p ↦ (step k p).1
  let α : ℕ → ℝ := fun k ↦ (α_sub k).1
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ (α_sub k).2
  have hα_le_half : ∀ k : ℕ, α (k + 1) ≤ α k / 2 := fun k ↦
    (step k (α_sub k)).2.1.trans (min_le_left _ _)
  have hα_le_inv : ∀ k : ℕ, α (k + 1) ≤ 1 / (k + 2) := fun k ↦
    (step k (α_sub k)).2.1.trans (min_le_right _ _)
  have hα_lt : ∀ k : ℕ, α (k + 1) < α k := fun k ↦
    lt_of_le_of_lt (hα_le_half k) (half_lt_self (hα_pos k))
  have hα_anti : Antitone α := antitone_nat_of_succ_le fun k ↦ (hα_lt k).le
  let I : ℕ → Set ℝ := fun k ↦ Set.Ico (-α k) (-α (k + 1)) ∪ Set.Ioc (α (k + 1)) (α k)
  have hI_meas : ∀ k : ℕ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ico.union measurableSet_Ioc
  have hI_inf : ∀ k : ℕ, ¬ FiniteDimensional ℂ (specSub Aᵣ hAᵣ (I k) (hI_meas k)) := fun k hfin ↦ by
    apply (step k (α_sub k)).2.2
    rw [specSub_def] at hfin ⊢
    exact @Submodule.finiteDimensional_of_le ℂ Hᵣ _ _ _ _ _ hfin
      ((Aᵣ.realSpectralPVM hAᵣ).range_proj_mono
        (Set.union_subset_union Set.Ioo_subset_Ico_self Set.Ioo_subset_Ioc_self)
        (measurableSet_Ioo.union measurableSet_Ioo) (hI_meas k))
  have hI_disj : Pairwise (Disjoint on I) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (I i) (I j) := fun {i j} hij ↦
      Set.disjoint_left.mpr fun r hri hrj ↦ by
        have hle : α j ≤ α (i + 1) := hα_anti (Nat.succ_le_of_lt hij)
        have h1 : α (i + 1) < |r| := by
          rcases hri with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [abs_of_neg (lt_trans h2 (neg_lt_zero.mpr (hα_pos (i + 1))))]; linarith
          · rw [abs_of_pos (lt_trans (hα_pos (i + 1)) h1)]; exact h1
        have h2 : |r| ≤ α j := by
          rcases hrj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_neg (lt_trans h2 (neg_lt_zero.mpr (hα_pos (j + 1))))]; linarith
          · rw [abs_of_pos (lt_trans (hα_pos (j + 1)) h1)]; exact h2
        linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hI_union : (⋃ k : ℕ, I k) = Set.Icc (-R) R \ {0} := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      have h0le : α k ≤ R := hα_anti (Nat.zero_le k)
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨by linarith, by linarith [hα_pos (k + 1)]⟩,
          (lt_trans h2 (neg_lt_zero.mpr (hα_pos (k + 1)))).ne⟩
      · refine ⟨⟨by linarith [hα_pos (k + 1)], by linarith⟩,
          (lt_trans (hα_pos (k + 1)) h1).ne'⟩
    · rintro ⟨⟨hr1, hr2⟩, hr0⟩
      have hex : ∃ k : ℕ, α (k + 1) < |r| := by
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / |r|)
        have hr_pos : 0 < |r| := abs_pos.mpr hr0
        have hk' : 1 / ((k : ℝ) + 2) < |r| := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : (1 : ℝ) < (k : ℝ) * |r| := (div_lt_iff₀ hr_pos).mp hk
          nlinarith
        exact ⟨k, lt_of_le_of_lt (hα_le_inv k) hk'⟩
      classical
      have hk₀_lt : α (Nat.find hex + 1) < |r| := Nat.find_spec hex
      have hk₀_le : |r| ≤ α (Nat.find hex) := by
        cases hk₀ : Nat.find hex with
        | zero => exact abs_le.mpr ⟨hr1, hr2⟩
        | succ j => exact not_lt.mp (Nat.find_min hex (by rw [hk₀]; exact Nat.lt_succ_self j))
      refine ⟨Nat.find hex, ?_⟩
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · have hlt : α (Nat.find hex + 1) < -r := calc
          α (Nat.find hex + 1) < |r| := hk₀_lt
          _ = -r := abs_of_neg hr_neg
        have hle : -r ≤ α (Nat.find hex) := calc
          -r = |r| := (abs_of_neg hr_neg).symm
          _ ≤ α (Nat.find hex) := hk₀_le
        exact Or.inl ⟨by linarith, by linarith⟩
      · have hlt : α (Nat.find hex + 1) < r := calc
          α (Nat.find hex + 1) < |r| := hk₀_lt
          _ = r := abs_of_pos hr_pos
        have hle : r ≤ α (Nat.find hex) := calc
          r = |r| := (abs_of_pos hr_pos).symm
          _ ≤ α (Nat.find hex) := hk₀_le
        exact Or.inr ⟨hlt, hle⟩
  have hI_proj_id : (Aᵣ.realSpectralPVM hAᵣ).proj (⋃ k : ℕ, I k)
      (MeasurableSet.iUnion hI_meas) = ContinuousLinearMap.id ℂ Hᵣ := by
    rw [(Aᵣ.realSpectralPVM hAᵣ).proj_congr hI_union (MeasurableSet.iUnion hI_meas)
        (measurableSet_Icc.diff (measurableSet_singleton 0)),
      realSpectralPVM_proj_diff_singleton hAᵣ hp_r measurableSet_Icc 0]
    exact realSpectralPVM_proj_eq_id_of_spectrum_subset hAᵣ measurableSet_Icc hspec_Aᵣ
  exact glue_eigenvectors_with_band_partition hA hH₀_fin hH₀_inv v t hv_mem hv_ne hv_eig ht_ne
    hv_span hv_orth hp_r ⟨Fin.val, Fin.val_injective⟩ I hI_meas hI_disj hI_inf
    (fun j ↦ ⟨α (j.1 + 1), α j.1, hα_pos (j.1 + 1), (hα_lt j.1).le,
      Set.union_subset_union Set.Ico_subset_Icc_self Set.Ioc_subset_Icc_self⟩)
    hI_proj_id

private lemma continuousCase_main_not_zero_mem_spectrum_side
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {H₀ : Submodule ℂ H} (hH₀_fin : FiniteDimensional ℂ H₀) (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀)
    {m : ℕ} (hm : 0 < m) (v : Fin m → H) (t : Fin m → ℝ)
    (hv_mem : ∀ j, v j ∈ H₀) (hv_ne : ∀ j, v j ≠ 0) (hv_eig : ∀ j, A (v j) = (t j : ℂ) • v j)
    (ht_ne : ∀ j, t j ≠ 0)
    (hv_span : ∀ x ∈ H₀, x ∈ ⨆ j : Fin m, Submodule.span ℂ {v j})
    (hv_orth : ∀ i j : Fin m, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hp_r : (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)).pointSpectrum ℂ = ∅)
    {δ R a₁ b₁ a₂ b₂ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hab₁ : a₁ < b₁)
    (hB₁_sub : Set.Ioo a₁ b₁ ⊆ Set.Icc (-R) (-δ) ∪ Set.Icc δ R)
    (hdisj_B : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂))
    (hproj_id :
      ((restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)).realSpectralPVM
        (isSelfAdjoint_restrictSA hA H₀ᗮ H₀.isClosed_orthogonal _)).proj
        (Set.Ioo a₁ b₁ ∪ Set.Ioo a₂ b₂) (measurableSet_Ioo.union measurableSet_Ioo) =
          ContinuousLinearMap.id ℂ H₀ᗮ)
    (hB₁_inf : ¬ FiniteDimensional ℂ
      (specSub (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv))
        (isSelfAdjoint_restrictSA hA H₀ᗮ H₀.isClosed_orthogonal _)
        (Set.Ioo a₁ b₁) measurableSet_Ioo)) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  let Hᵣ : Submodule ℂ H := H₀ᗮ
  have : CompleteSpace Hᵣ := H₀.isClosed_orthogonal.completeSpace_coe
  let Aᵣ : Hᵣ →L[ℂ] Hᵣ := restrictSA A Hᵣ (orthogonal_inv hA hH₀_inv)
  have hAᵣ : IsSelfAdjoint Aᵣ := isSelfAdjoint_restrictSA_orthogonal hA hH₀_inv
  obtain ⟨k, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  subst hm_eq
  obtain ⟨l, u, hlu, hJ_disj, hJ_inf, hJ_proj⟩ :=
    exists_split_k_infDim_Ioo hAᵣ hp_r k hab₁ hB₁_inf
  let J : Fin (k + 1) → Set ℝ := fun j ↦ Set.Ioo (l j) (u j)
  have hJ_sub_B₁ : ∀ j : Fin (k + 1), J j ⊆ Set.Ioo a₁ b₁ := fun j _ ht ↦
    ⟨lt_of_le_of_lt (hlu j).1 ht.1, lt_of_lt_of_le ht.2 (hlu j).2.2⟩
  by_cases hB₂_fin : FiniteDimensional ℂ (specSub Aᵣ hAᵣ (Set.Ioo a₂ b₂) measurableSet_Ioo)
  · have hB₂_proj0 : (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo a₂ b₂) measurableSet_Ioo = 0 :=
      realSpectralPVM_proj_eq_zero_of_finiteDimensional hAᵣ hp_r measurableSet_Ioo hB₂_fin
    have hJ_proj_id : (Aᵣ.realSpectralPVM hAᵣ).proj (⋃ j : Fin (k + 1), J j)
        (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) = ContinuousLinearMap.id ℂ Hᵣ := by
      rw [hJ_proj]
      have h1 := hproj_id
      rw [(Aᵣ.realSpectralPVM hAᵣ).proj_union measurableSet_Ioo measurableSet_Ioo hdisj_B,
        hB₂_proj0, add_zero] at h1
      exact h1
    exact glue_eigenvectors_with_band_partition hA hH₀_fin hH₀_inv v t hv_mem hv_ne hv_eig ht_ne
      hv_span hv_orth hp_r (Equiv.refl (Fin (k + 1))).toEmbedding J (fun _ ↦ measurableSet_Ioo)
      hJ_disj hJ_inf (fun j ↦ ⟨δ, R, hδ, hδR, fun _ hr ↦ hB₁_sub (hJ_sub_B₁ j hr)⟩)
      hJ_proj_id
  · let S : Fin (k + 2) → Set ℝ := Fin.snoc J (Set.Ioo a₂ b₂)
    have hS_meas : ∀ i : Fin (k + 2), MeasurableSet (S i) := fun i ↦ by
      induction i using Fin.lastCases with
      | last => simp [S]
      | cast j => simp [S, J]
    have hS_disj : Pairwise (Disjoint on S) := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          change Disjoint (S (Fin.last (k + 1))) (S j.castSucc)
          simp only [S, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hdisj_B.mono_left (hJ_sub_B₁ j)).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          change Disjoint (S i.castSucc) (S (Fin.last (k + 1)))
          simp only [S, Fin.snoc_castSucc, Fin.snoc_last]
          exact hdisj_B.mono_left (hJ_sub_B₁ i)
        | cast j =>
          change Disjoint (S i.castSucc) (S j.castSucc)
          simp only [S, Fin.snoc_castSucc]
          exact hJ_disj (fun h ↦ hij (congrArg Fin.castSucc h))
    have hS_inf : ∀ i : Fin (k + 2),
        ¬ FiniteDimensional ℂ (specSub Aᵣ hAᵣ (S i) (hS_meas i)) := fun i ↦ by
      induction i using Fin.lastCases with
      | last =>
        intro hfin
        have hS_last : S (Fin.last (k + 1)) = Set.Ioo a₂ b₂ := Fin.snoc_last _ _
        apply hB₂_fin
        rw [specSub_def] at hfin ⊢
        rwa [(Aᵣ.realSpectralPVM hAᵣ).proj_congr hS_last (hS_meas (Fin.last (k + 1)))
          measurableSet_Ioo] at hfin
      | cast j =>
        intro hfin
        have hS_cast : S j.castSucc = J j := Fin.snoc_castSucc _ _ j
        apply hJ_inf j
        rw [specSub_def] at hfin ⊢
        rwa [(Aᵣ.realSpectralPVM hAᵣ).proj_congr hS_cast (hS_meas j.castSucc)
          measurableSet_Ioo] at hfin
    have hS_proj_id : (Aᵣ.realSpectralPVM hAᵣ).proj (⋃ i : Fin (k + 2), S i)
        (MeasurableSet.iUnion hS_meas) = ContinuousLinearMap.id ℂ Hᵣ := by
      have hunion_S : (⋃ i : Fin (k + 2), S i) =
          (⋃ j : Fin (k + 1), J j) ∪ Set.Ioo a₂ b₂ := by
        ext r; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ']
        simp only [S, Fin.snoc_last, Fin.snoc_castSucc, or_comm]
      have hdisj_JU : Disjoint (⋃ j : Fin (k + 1), J j) (Set.Ioo a₂ b₂) :=
        Set.disjoint_iUnion_left.mpr fun j ↦ hdisj_B.mono_left (hJ_sub_B₁ j)
      rw [(Aᵣ.realSpectralPVM hAᵣ).proj_congr hunion_S (MeasurableSet.iUnion hS_meas)
          ((MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo).union measurableSet_Ioo),
        (Aᵣ.realSpectralPVM hAᵣ).proj_union (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
          measurableSet_Ioo hdisj_JU,
        hJ_proj,
        ← (Aᵣ.realSpectralPVM hAᵣ).proj_union measurableSet_Ioo measurableSet_Ioo hdisj_B]
      exact hproj_id
    exact glue_eigenvectors_with_band_partition hA hH₀_fin hH₀_inv v t hv_mem hv_ne hv_eig ht_ne
      hv_span hv_orth hp_r (Fin.castSuccEmb (n := k + 1)) S hS_meas hS_disj hS_inf
      (fun j ↦ ⟨δ, R, hδ, hδR, fun _ hr ↦ by
        change _ ∈ S j.castSucc at hr; simp only [S, Fin.snoc_castSucc] at hr
        exact hB₁_sub (hJ_sub_B₁ j hr)⟩)
      hS_proj_id

private lemma continuousCase_main_not_zero_mem_spectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {H₀ : Submodule ℂ H} (hH₀_fin : FiniteDimensional ℂ H₀) (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀)
    {m : ℕ} (hm : 0 < m) (v : Fin m → H) (t : Fin m → ℝ)
    (hv_mem : ∀ j, v j ∈ H₀) (hv_ne : ∀ j, v j ≠ 0) (hv_eig : ∀ j, A (v j) = (t j : ℂ) • v j)
    (ht_ne : ∀ j, t j ≠ 0)
    (hv_span : ∀ x ∈ H₀, x ∈ ⨆ j : Fin m, Submodule.span ℂ {v j})
    (hv_orth : ∀ i j : Fin m, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hp_r : (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)).pointSpectrum ℂ = ∅)
    (hnot0 : (0 : ℂ) ∉ spectrum ℂ (restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv))) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  let Hᵣ : Submodule ℂ H := H₀ᗮ
  have : CompleteSpace Hᵣ := H₀.isClosed_orthogonal.completeSpace_coe
  let Aᵣ : Hᵣ →L[ℂ] Hᵣ := restrictSA A Hᵣ (orthogonal_inv hA hH₀_inv)
  have hAᵣ : IsSelfAdjoint Aᵣ := isSelfAdjoint_restrictSA_orthogonal hA hH₀_inv
  have : Nontrivial Hᵣ := orthogonal_nontrivial_of_finiteDimensional hinf hH₀_fin
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp (spectrum.isClosed Aᵣ).isOpen_compl 0 hnot0
  let δ : ℝ := δ₀ / 2
  let R : ℝ := ‖Aᵣ‖ + 1
  have hδ : 0 < δ := half_pos hδ₀
  have hspec_Aᵣ : spectrum ℂ Aᵣ ⊆ Complex.ofReal '' (Set.Ioo (-R) (-δ) ∪ Set.Ioo δ R) := by
    intro z hz
    have hzr : ((z.re : ℝ) : ℂ) = z := (hAᵣ.mem_spectrum_eq_re hz).symm
    have hnot_ball : z ∉ Metric.ball (0 : ℂ) δ₀ := fun hb ↦ hball hb hz
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot_ball
    have hnorm_le : |z.re| < R := by
      have h1 : ‖z‖ ≤ ‖Aᵣ‖ := spectrum.norm_le_norm_of_mem hz
      have h2 : ‖z‖ = |z.re| := by
        nth_rw 1 [← hzr]; rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp only [R]; linarith
    have hnorm_ge : δ < |z.re| := by
      have h2 : ‖z‖ = |z.re| := by
        nth_rw 1 [← hzr]; rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp only [δ]; linarith
    refine ⟨z.re, ?_, hzr⟩
    rcases lt_or_ge z.re 0 with hneg | hpos
    · rw [abs_of_neg hneg] at hnorm_le hnorm_ge
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg hpos] at hnorm_le hnorm_ge
      exact Or.inr ⟨hnorm_ge, hnorm_le⟩
  obtain ⟨z₀, hz₀⟩ := spectrum.nonempty Aᵣ
  obtain ⟨r₀, hr₀_mem, _⟩ := hspec_Aᵣ hz₀
  have hδR : δ < R := by
    rcases hr₀_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Ioo (-R) (-δ)) (Set.Ioo δ R) :=
    Set.disjoint_left.mpr fun r h1 h2 ↦ by linarith [h1.2, h2.1]
  have hproj_id : (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo (-R) (-δ) ∪ Set.Ioo δ R)
      (measurableSet_Ioo.union measurableSet_Ioo) = ContinuousLinearMap.id ℂ Hᵣ :=
    realSpectralPVM_proj_eq_id_of_spectrum_subset hAᵣ (measurableSet_Ioo.union measurableSet_Ioo)
      hspec_Aᵣ
  by_cases hpos_inf : ¬ FiniteDimensional ℂ (specSub Aᵣ hAᵣ (Set.Ioo δ R) measurableSet_Ioo)
  · have hproj_sw : (Aᵣ.realSpectralPVM hAᵣ).proj (Set.Ioo δ R ∪ Set.Ioo (-R) (-δ))
        (measurableSet_Ioo.union measurableSet_Ioo) = ContinuousLinearMap.id ℂ Hᵣ := by
      rw [(Aᵣ.realSpectralPVM hAᵣ).proj_congr (Set.union_comm _ _)
        (measurableSet_Ioo.union measurableSet_Ioo) (measurableSet_Ioo.union measurableSet_Ioo)]
      exact hproj_id
    exact continuousCase_main_not_zero_mem_spectrum_side hA hH₀_fin hH₀_inv hm v t hv_mem hv_ne
      hv_eig ht_ne hv_span hv_orth hp_r hδ hδR.le hδR (fun _ hr ↦ Or.inr ⟨hr.1.le, hr.2.le⟩)
      hdisj.symm hproj_sw hpos_inf
  · have hneg_inf : ¬ FiniteDimensional ℂ
        (specSub Aᵣ hAᵣ (Set.Ioo (-R) (-δ)) measurableSet_Ioo) := by
      intro hneg_fin
      push Not at hpos_inf
      have h0_neg := realSpectralPVM_proj_eq_zero_of_finiteDimensional hAᵣ hp_r measurableSet_Ioo
        hneg_fin
      have h0_pos := realSpectralPVM_proj_eq_zero_of_finiteDimensional hAᵣ hp_r measurableSet_Ioo
        hpos_inf
      have h10 : (ContinuousLinearMap.id ℂ Hᵣ : Hᵣ →L[ℂ] Hᵣ) = 0 := by
        rw [← hproj_id,
          (Aᵣ.realSpectralPVM hAᵣ).proj_union measurableSet_Ioo measurableSet_Ioo hdisj,
          h0_neg, h0_pos, add_zero]
      obtain ⟨y, hy0⟩ := exists_ne (0 : Hᵣ)
      exact hy0 (DFunLike.congr_fun h10 y)
    exact continuousCase_main_not_zero_mem_spectrum_side hA hH₀_fin hH₀_inv hm v t hv_mem hv_ne
      hv_eig ht_ne hv_span hv_orth hp_r hδ hδR.le (by linarith)
      (fun _ hr ↦ Or.inl ⟨hr.1.le, hr.2.le⟩) hdisj hproj_id hneg_inf

/-- **Continuous case of the second main theorem** (permutation unitary spread form): if `A` is a
self-adjoint operator with dense range on a separable infinite-dimensional complex Hilbert space `H`
such that `A.pointSpectrum ℂ` is finite and every eigenspace of `A` is finite-dimensional, then
there exist an orthonormal basis `e : HilbertBasis ℕ ℂ H` and a bijection `σ : ℕ ≃ ℕ` such that
`σ_p(permOp e σ ∘ A) = σ_p(A ∘ (permOp e σ)†) = ∅`. -/
theorem continuousCase_main_permOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hp_fin : (A.pointSpectrum ℂ).Finite)
    (hdim_fin : ∀ μ ∈ A.pointSpectrum ℂ, FiniteDimensional ℂ
      (LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)))
    (hdense : DenseRange A) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  by_cases hp_empty : A.pointSpectrum ℂ = ∅
  · obtain ⟨e⟩ := nonempty_hilbertBasis_nat_of_separable_infiniteDimensional (H := H) hinf
    have hid : permOp e (Equiv.refl ℕ) = 1 := clm_ext_hilbertBasis e fun k ↦ by
      rw [permOp_apply_basis]; rfl
    refine ⟨e, Equiv.refl ℕ, ?_, ?_⟩
    · have hcomp : permOp e (Equiv.refl ℕ) ∘L A = A := by rw [hid]; ext x; simp
      rwa [hcomp]
    · have hcomp : A ∘L (permOp e (Equiv.refl ℕ))† = A := by
        rw [hid, ContinuousLinearMap.adjoint_one]; ext x; simp
      rwa [hcomp]
  · have hp_ne : (A.pointSpectrum ℂ).Nonempty := Set.nonempty_iff_ne_empty.mpr hp_empty
    let E : ℂ → Submodule ℂ H := fun μ ↦
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
    let H₀ : Submodule ℂ H := ⨆ μ ∈ A.pointSpectrum ℂ, E μ
    have hH₀_fin : FiniteDimensional ℂ H₀ := by
      have : Finite (A.pointSpectrum ℂ) := hp_fin
      have : ∀ μ : A.pointSpectrum ℂ, FiniteDimensional ℂ (E μ.1) := fun μ ↦ hdim_fin μ.1 μ.2
      have hH₀_eq : H₀ = ⨆ μ : A.pointSpectrum ℂ, E μ.1 := by dsimp only [H₀]; rw [iSup_subtype']
      rw [hH₀_eq]; exact Submodule.finiteDimensional_iSup _
    have hH₀_closed : IsClosed (H₀ : Set H) := H₀.isClosed_of_finiteDimensional
    have : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
    have hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀ := by
      intro x hx
      refine Submodule.iSup_induction (fun μ ↦ ⨆ (_ : μ ∈ A.pointSpectrum ℂ), E μ)
        (motive := fun z ↦ A z ∈ H₀) hx (fun μ z hz ↦ ?_) (by rw [map_zero]; exact H₀.zero_mem)
        (fun u v hu hv ↦ by rw [map_add]; exact H₀.add_mem hu hv)
      refine Submodule.iSup_induction (fun _ ↦ E μ) (motive := fun z ↦ A z ∈ H₀) hz
        (fun hμ y hy ↦ ?_) (by rw [map_zero]; exact H₀.zero_mem)
        (fun u v hu hv ↦ by rw [map_add]; exact H₀.add_mem hu hv)
      have hAy : A y = μ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
      rw [hAy]; exact H₀.smul_mem μ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hy))
    have hH₀_ne_bot : H₀ ≠ ⊥ := by
      obtain ⟨μ, hμ⟩ := hp_ne
      obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists_ne_zero.mp hμ
      have hx_mem : x ∈ H₀ := Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
        (by rw [LinearMap.mem_ker]; change A x - μ • x = 0; rw [hx, sub_self]))
      exact (Submodule.ne_bot_iff H₀).mpr ⟨x, hx_mem, hx0⟩
    have : Nontrivial H₀ := Submodule.nontrivial_iff_ne_bot.mpr hH₀_ne_bot
    let m : ℕ := Module.finrank ℂ H₀
    have hm : 0 < m := Module.finrank_pos
    let A₀ : H₀ →L[ℂ] H₀ := restrictSA A H₀ hH₀_inv
    have hA₀_symm : (A₀ : H₀ →ₗ[ℂ] H₀).IsSymmetric :=
      (isSelfAdjoint_restrictSA hA H₀ hH₀_closed hH₀_inv).isSymmetric
    let b₀ := hA₀_symm.eigenvectorBasis (rfl : Module.finrank ℂ H₀ = m)
    let t : Fin m → ℝ := hA₀_symm.eigenvalues (rfl : Module.finrank ℂ H₀ = m)
    let v : Fin m → H := fun j ↦ (b₀ j : H)
    have hv_mem : ∀ j, v j ∈ H₀ := fun j ↦ (b₀ j).2
    have hv_ne : ∀ j, v j ≠ 0 := fun j ↦ Subtype.coe_ne_coe.mpr (b₀.orthonormal.ne_zero j)
    have hv_eig : ∀ j, A (v j) = (t j : ℂ) • v j := fun j ↦ by
      have h1 : (A₀ (b₀ j) : H) = ((t j : ℂ) • b₀ j : H₀) :=
        congrArg Subtype.val (hA₀_symm.apply_eigenvectorBasis rfl j)
      rwa [restrictSA_apply, Submodule.coe_smul] at h1
    have ht_ne : ∀ j, t j ≠ 0 := fun j ht0 ↦ by
      have h0_mem : (0 : ℂ) ∈ A.pointSpectrum ℂ := mem_pointSpectrum_iff_exists_ne_zero.mpr
        ⟨v j, hv_ne j, by rw [hv_eig j, ht0, Complex.ofReal_zero]⟩
      exact (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA).mp hdense h0_mem
    have hv_span : ∀ x ∈ H₀, x ∈ ⨆ j : Fin m, Submodule.span ℂ {v j} := fun x hx ↦ by
      have hsum := congrArg Subtype.val (b₀.sum_repr' ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
      rw [← hsum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hv_orth : ∀ i j : Fin m, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦
      b₀.orthonormal.2 hij
    let Aᵣ : H₀ᗮ →L[ℂ] H₀ᗮ := restrictSA A H₀ᗮ (orthogonal_inv hA hH₀_inv)
    have hp_r : Aᵣ.pointSpectrum ℂ = ∅ := by
      ext μ; simp only [mem_pointSpectrum_iff_exists_ne_zero, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro y hy0 hμy
      have hAy : A y.1 = μ • y.1 := by
        have h1 := congrArg Subtype.val hμy
        simpa [Aᵣ, restrictSA_apply] using h1
      have hμp : μ ∈ A.pointSpectrum ℂ :=
        mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨y.1, Subtype.coe_ne_coe.mpr hy0, hAy⟩
      have hyH₀ : y.1 ∈ H₀ := Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμp
        (by rw [LinearMap.mem_ker]; change A y.1 - μ • y.1 = 0; rw [hAy, sub_self]))
      exact hy0 (Subtype.ext
        (inner_self_eq_zero.mp ((Submodule.mem_orthogonal H₀ y.1).mp y.2 y.1 hyH₀)))
    by_cases h0 : (0 : ℂ) ∈ spectrum ℂ Aᵣ
    · exact continuousCase_main_zero_mem_spectrum hinf hA hH₀_fin hH₀_inv v t hv_mem hv_ne
        hv_eig ht_ne hv_span hv_orth hp_r h0
    · exact continuousCase_main_not_zero_mem_spectrum hinf hA hH₀_fin hH₀_inv hm v t hv_mem hv_ne
        hv_eig ht_ne hv_span hv_orth hp_r h0

/-- **Continuous case of the second main theorem**: if `A` is a self-adjoint operator with dense
range on a separable infinite-dimensional complex Hilbert space `H` such that `A.pointSpectrum ℂ`
is finite and every eigenspace of `A` is finite-dimensional, then there exists a unitary spread
`U` such that `σ_p(U A) = σ_p(A U^*) = ∅`. -/
theorem continuousCase_main
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hp_fin : (A.pointSpectrum ℂ).Finite)
    (hdim_fin : ∀ μ ∈ A.pointSpectrum ℂ, FiniteDimensional ℂ
      (LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)))
    (hdense : DenseRange A) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧
      (U ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp_left, hp_right⟩ := continuousCase_main_permOp hinf hA hp_fin hdim_fin hdense
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp_left, hp_right⟩

end ContinuousCaseMainTheorem

end

end Papers.arxiv_1204_4232

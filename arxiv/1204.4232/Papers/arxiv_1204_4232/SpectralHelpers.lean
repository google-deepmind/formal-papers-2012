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

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Bases
public import Papers.arxiv_1204_4232.Basic

import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Spectral and Schauder-Operator Characterization Helpers

This module provides shared functional-analytic tools used throughout the formalization of Cao,
Tian, and Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`):
point-spectrum characterizations of injectivity and dense range, real spectral projection-valued
measure bounds and infinite-dimensionality of continuous spectral bands, and the characterization of
Schauder operators on separable infinite-dimensional Hilbert spaces as injective operators with
dense range (Theorem 2.1).

## Main declarations

- `Papers.arxiv_1204_4232.mem_pointSpectrum_iff_exists_ne_zero`,
  `Papers.arxiv_1204_4232.injective_sub_smul_iff_not_mem_pointSpectrum`,
  `Papers.arxiv_1204_4232.denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint`,
  `Papers.arxiv_1204_4232.denseRange_sub_smul_iff_not_mem_pointSpectrum_of_isSelfAdjoint`:
  point-spectrum criteria for injectivity and dense range.
- `Papers.arxiv_1204_4232.isSchauderOperator_of_injective_denseRange`,
  `Papers.arxiv_1204_4232.isSchauderOperator_iff_injective_and_denseRange`,
  `Papers.arxiv_1204_4232.schauderSpectrum_eq_empty_of_pointSpectrum_empty`: characterization of
  Schauder operators on separable infinite-dimensional Hilbert spaces (Theorem 2.1) and the empty
  Schauder spectrum criterion (Claim 3.5).
- `Papers.arxiv_1204_4232.norm_apply_le_of_mem_range_realSpectralPVM_subset`,
  `Papers.arxiv_1204_4232.le_norm_apply_of_mem_range_realSpectralPVM_subset`,
  `Papers.arxiv_1204_4232.infiniteDimensional_range_realSpectralPVM_Ioo_of_not_mem_pointSpectrum`:
  norm estimates and infinite-dimensionality of spectral projections for self-adjoint operators.

## Source correspondence

- `main.tex` (Section 2, Theorem 2.1, lines 156--158; Section 3.1,
  Claim 3.5, lines 322--337; Section 3.3--3.4 orthogonal direct sum constructions).

-/

namespace Papers.arxiv_1204_4232

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section PointSpectrumCriteria

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A scalar `μ : ℂ` belongs to `pointSpectrum ℂ T` iff there exists `x ≠ 0` with `T x = μ • x`. -/
theorem mem_pointSpectrum_iff_exists_ne_zero {T : H →L[ℂ] H} {μ : ℂ} :
    μ ∈ T.pointSpectrum ℂ ↔ ∃ x : H, x ≠ 0 ∧ T x = μ • x := by
  rw [ContinuousLinearMap.mem_pointSpectrum_iff, Submodule.ne_bot_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxker, hx0⟩
    rw [LinearMap.mem_ker] at hxker
    change T x - μ • x = 0 at hxker
    rw [sub_eq_zero] at hxker
    exact ⟨x, hx0, hxker⟩
  · rintro ⟨x, hx0, hx⟩
    refine ⟨x, ?_, hx0⟩
    rw [LinearMap.mem_ker]
    change T x - μ • x = 0
    rw [hx, sub_self]

/-- `μ • 1 - T` is injective iff `μ ∉ T.pointSpectrum ℂ`. -/
theorem injective_sub_smul_iff_not_mem_pointSpectrum {T : H →L[ℂ] H} {μ : ℂ} :
    Function.Injective (μ • (1 : H →L[ℂ] H) - T) ↔ μ ∉ T.pointSpectrum ℂ := by
  rw [mem_pointSpectrum_iff_exists_ne_zero, not_exists]
  refine ⟨?_, ?_⟩
  · intro hinj x ⟨hx0, hx⟩
    apply hx0
    apply hinj
    simp [hx]
  · intro hall
    suffices h0 : ∀ z : H, (μ • (1 : H →L[ℂ] H) - T) z = 0 → z = 0 by
      intro x y hxy
      rw [← sub_eq_zero]
      exact h0 (x - y) (by rw [map_sub, hxy, sub_self])
    intro z hz
    by_contra hz0
    apply hall z ⟨hz0, ?_⟩
    change μ • z - T z = 0 at hz
    rw [sub_eq_zero] at hz
    exact hz.symm

/-- On a complete Hilbert space, `μ • 1 - T` has dense range iff `star μ ∉ (T†).pointSpectrum ℂ`. -/
theorem denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint [CompleteSpace H]
    {T : H →L[ℂ] H} {μ : ℂ} :
    DenseRange (μ • (1 : H →L[ℂ] H) - T) ↔ star μ ∉ (T†).pointSpectrum ℂ := by
  let S : H →L[ℂ] H := μ • (1 : H →L[ℂ] H) - T
  have hadj : S† = star μ • (1 : H →L[ℂ] H) - T† := by
    dsimp only [S]
    rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one]
    rfl
  change DenseRange S ↔ _
  rw [← injective_sub_smul_iff_not_mem_pointSpectrum, ← hadj]
  have hclo : DenseRange S ↔ S.range.topologicalClosure = ⊤ := by
    rw [denseRange_iff_closure_range, ← Submodule.dense_iff_topologicalClosure_eq_top,
      Dense, Set.eq_univ_iff_forall]
    rfl
  rw [hclo, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff,
    injective_iff_map_eq_zero]
  refine ⟨fun horth y hy ↦ horth y ?_, fun hinj y hy ↦ hinj y ?_⟩
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    change ⟪S x, y⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right S x y, hy, inner_zero_right]
  · have hself : ⟪(S†) y, (S†) y⟫_ℂ = 0 := by
      have hadj_in : ⟪(S†) y, (S†) y⟫_ℂ = ⟪S ((S†) y), y⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right S ((S†) y) y
      rw [hadj_in]
      exact (Submodule.mem_orthogonal S.range y).mp hy (S ((S†) y)) ⟨(S†) y, rfl⟩
    exact inner_self_eq_zero.mp hself

/-- For a self-adjoint operator `A`, `μ • 1 - A` has dense range iff `μ ∉ A.pointSpectrum ℂ`. -/
theorem denseRange_sub_smul_iff_not_mem_pointSpectrum_of_isSelfAdjoint [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℂ} :
    DenseRange (μ • (1 : H →L[ℂ] H) - A) ↔ μ ∉ A.pointSpectrum ℂ := by
  by_cases him : μ.im = 0
  · have hstar : star μ = μ := by
      apply Complex.ext
      · simp
      · simp [him]
    rw [denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint, hA.adjoint_eq, hstar]
  · have hnot1 : μ ∉ A.pointSpectrum ℂ := fun hmem ↦
      him (hA.im_eq_zero_of_mem_spectrum (A.pointSpectrum_subset_spectrum hmem))
    have hnot2 : star μ ∉ (A†).pointSpectrum ℂ := by
      rw [hA.adjoint_eq]
      intro hmem
      have hre := hA.im_eq_zero_of_mem_spectrum (A.pointSpectrum_subset_spectrum hmem)
      simp only [Complex.star_def, Complex.conj_im, neg_eq_zero] at hre
      exact him hre
    rw [denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint]
    exact ⟨fun _ ↦ hnot1, fun _ ↦ hnot2⟩

/-- A self-adjoint operator on a complete Hilbert space has dense range iff
`0 ∉ A.pointSpectrum ℂ`. -/
theorem denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    DenseRange A ↔ (0 : ℂ) ∉ A.pointSpectrum ℂ := by
  have heq : (0 : ℂ) • (1 : H →L[ℂ] H) - A = -A := by simp
  have h := denseRange_sub_smul_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA (μ := 0)
  rw [heq] at h
  have hnegA : (⇑(-A) : H → H) = (⇑A) ∘ Neg.neg := by ext x; simp
  refine ⟨fun hd ↦ h.mp (by rw [hnegA]; exact hd.comp neg_surjective.denseRange A.continuous),
    fun hn ↦ ?_⟩
  have hd := h.mpr hn
  have hsmulA : (⇑A : H → H) = (fun y : H ↦ (-1 : ℂ) • y) ∘ ⇑(-A) := by ext x; simp
  rw [hsmulA]
  have hsurj : Function.Surjective (fun y : H ↦ (-1 : ℂ) • y) :=
    fun y ↦ ⟨(-1 : ℂ) • y, by simp⟩
  exact hsurj.denseRange.comp hd (continuous_const_smul (-1 : ℂ))

end PointSpectrumCriteria

section SpectralMeasureHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every spectral projection `(A.realSpectralPVM hA).proj B hB` commutes with `A`. -/
theorem commute_realSpectralPVM_proj {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (B : Set ℝ) (hB : MeasurableSet B) :
    Commute A ((A.realSpectralPVM hA).proj B hB) := by
  have := hA.isStarNormal
  rw [ContinuousLinearMap.realSpectralPVM_proj]
  exact ((A.forall_commute_spectralPVM_proj_iff
    (A.spectralPVM.proj ((fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' B)
      ((Complex.continuous_re.measurable.comp measurable_subtype_coe) hB))).mp
    (fun C hC ↦ (A.spectralPVM.proj_mul_comm _ _ hC _).symm)).symm

/-- The range of any spectral projection `(A.realSpectralPVM hA).proj B hB` is `A`-invariant. -/
theorem apply_mem_range_realSpectralPVM_proj {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {B : Set ℝ} (hB : MeasurableSet B) {x : H}
    (hx : x ∈ ((A.realSpectralPVM hA).proj B hB).range) :
    A x ∈ ((A.realSpectralPVM hA).proj B hB).range := by
  rw [(A.realSpectralPVM hA).mem_range_proj_iff hB] at hx ⊢
  have hcomm := commute_realSpectralPVM_proj hA B hB
  calc (A.realSpectralPVM hA).proj B hB (A x)
      = (((A.realSpectralPVM hA).proj B hB) * A) x := rfl
    _ = (A * ((A.realSpectralPVM hA).proj B hB)) x := by rw [hcomm.eq]
    _ = A ((A.realSpectralPVM hA).proj B hB x) := rfl
    _ = A x := by rw [hx]

/-- If `x` lies in the spectral subspace of `A` for a Borel set `B ⊆ [-M, M]` (`0 ≤ M`), then
`‖A x‖ ≤ M * ‖x‖`. -/
theorem norm_apply_le_of_mem_range_realSpectralPVM_subset {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {B : Set ℝ} (hB : MeasurableSet B) {M : ℝ} (hM : 0 ≤ M)
    (hsub : ∀ r ∈ B, |r| ≤ M) {x : H}
    (hx : x ∈ ((A.realSpectralPVM hA).proj B hB).range) :
    ‖A x‖ ≤ M * ‖x‖ := by
  have := hA.isStarNormal
  rw [(A.realSpectralPVM hA).mem_range_proj_iff hB,
    (A.realSpectralPVM hA).proj_apply_eq_self_iff_diag_compl_eq_zero hB] at hx
  let f : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ A))
  have hsq : ‖A x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    have hAx : A x = A.borelCalculus f x := by
      rw [A.borelCalculus_restrict_id]
    rw [hAx, A.norm_sq_borelCalculus_apply f x]
    let S : Set (spectrum ℂ A) := (fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' B
    have hSc : A.diagMeasure x Sᶜ = 0 := by
      have hmap := ContinuousLinearMap.realSpectralPVM_diag A hA x
      have hmeas : Measurable (fun z : spectrum ℂ A ↦ (z : ℂ).re) :=
        Complex.continuous_re.measurable.comp measurable_subtype_coe
      have hx' : (Measure.map (fun z : spectrum ℂ A ↦ (z : ℂ).re) (A.diagMeasure x)) Bᶜ = 0 := by
        simpa [hmap] using hx
      rw [Measure.map_apply hmeas hB.compl] at hx'
      exact hx'
    have hf_val : ∀ z : spectrum ℂ A, f z = (z : ℂ) := fun _ ↦ by
      rw [TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
      rfl
    have : IsFiniteMeasure (A.diagMeasure x) :=
      ⟨by
        rw [← A.spectralPVM_diag, A.spectralPVM.diag_univ x]
        exact ENNReal.pow_lt_top eNorm_lt_top⟩
    have hint_f : Integrable (fun z : spectrum ℂ A ↦ ‖f z‖ ^ 2) (A.diagMeasure x) := by
      simp_rw [hf_val]
      exact (continuous_subtype_val.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae : (fun z : spectrum ℂ A ↦ ‖f z‖ ^ 2) ≤ᵐ[A.diagMeasure x] fun _ ↦ M ^ 2 := by
      rw [Filter.EventuallyLE, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hSc
      simp only [mem_ofPred_eq, not_le, mem_compl_iff] at hz ⊢
      intro hzS
      apply not_lt_of_ge _ hz
      have hre := hA.mem_spectrum_eq_re z.2
      have habs : |((z : ℂ).re)| ≤ M := hsub _ hzS
      have hfnorm : ‖f z‖ = |((z : ℂ).re)| := by
        rw [hf_val, hre, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      rw [hfnorm]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hM, abs_abs])
    calc ∫ z, ‖f z‖ ^ 2 ∂(A.diagMeasure x)
        ≤ ∫ _ : spectrum ℂ A, M ^ 2 ∂(A.diagMeasure x) :=
          integral_mono_ae hint_f (integrable_const _) hae
      _ = M ^ 2 * ((A.diagMeasure x) Set.univ).toReal := by
          simp [mul_comm]
      _ = (M * ‖x‖) ^ 2 := by
          rw [← A.spectralPVM_diag, ← MeasureTheory.measureReal_def,
            A.spectralPVM.diag_real_univ]
          ring
  nlinarith [norm_nonneg (A x), mul_nonneg hM (norm_nonneg x)]

/-- If `x` lies in the spectral subspace of `A` for a Borel set `B` on which `m ≤ |r|` (`0 ≤ m`),
then `m * ‖x‖ ≤ ‖A x‖`. -/
theorem le_norm_apply_of_mem_range_realSpectralPVM_subset {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {B : Set ℝ} (hB : MeasurableSet B) {m : ℝ} (hm : 0 ≤ m)
    (hsub : ∀ r ∈ B, m ≤ |r|) {x : H}
    (hx : x ∈ ((A.realSpectralPVM hA).proj B hB).range) :
    m * ‖x‖ ≤ ‖A x‖ := by
  have := hA.isStarNormal
  rw [(A.realSpectralPVM hA).mem_range_proj_iff hB,
    (A.realSpectralPVM hA).proj_apply_eq_self_iff_diag_compl_eq_zero hB] at hx
  let f : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ A))
  have hsq : (m * ‖x‖) ^ 2 ≤ ‖A x‖ ^ 2 := by
    have hAx : A x = A.borelCalculus f x := by
      rw [A.borelCalculus_restrict_id]
    rw [hAx, A.norm_sq_borelCalculus_apply f x]
    let S : Set (spectrum ℂ A) := (fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' B
    have hSc : A.diagMeasure x Sᶜ = 0 := by
      have hmap := ContinuousLinearMap.realSpectralPVM_diag A hA x
      have hmeas : Measurable (fun z : spectrum ℂ A ↦ (z : ℂ).re) :=
        Complex.continuous_re.measurable.comp measurable_subtype_coe
      have hx' : (Measure.map (fun z : spectrum ℂ A ↦ (z : ℂ).re) (A.diagMeasure x)) Bᶜ = 0 := by
        simpa [hmap] using hx
      rw [Measure.map_apply hmeas hB.compl] at hx'
      exact hx'
    have hf_val : ∀ z : spectrum ℂ A, f z = (z : ℂ) := fun _ ↦ by
      rw [TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
      rfl
    have : IsFiniteMeasure (A.diagMeasure x) :=
      ⟨by
        rw [← A.spectralPVM_diag, A.spectralPVM.diag_univ x]
        exact ENNReal.pow_lt_top eNorm_lt_top⟩
    have hint_f : Integrable (fun z : spectrum ℂ A ↦ ‖f z‖ ^ 2) (A.diagMeasure x) := by
      simp_rw [hf_val]
      exact (continuous_subtype_val.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae : (fun _ : spectrum ℂ A ↦ m ^ 2) ≤ᵐ[A.diagMeasure x] fun z ↦ ‖f z‖ ^ 2 := by
      rw [Filter.EventuallyLE, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hSc
      simp only [mem_ofPred_eq, not_le, mem_compl_iff] at hz ⊢
      intro hzS
      apply not_lt_of_ge _ hz
      have hre := hA.mem_spectrum_eq_re z.2
      have habs : m ≤ |((z : ℂ).re)| := hsub _ hzS
      have hfnorm : ‖f z‖ = |((z : ℂ).re)| := by
        rw [hf_val, hre, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      rw [hfnorm]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hm, abs_abs])
    calc (m * ‖x‖) ^ 2
        = ∫ _ : spectrum ℂ A, m ^ 2 ∂(A.diagMeasure x) := by
          simp only [integral_const, ← A.spectralPVM_diag,
            A.spectralPVM.diag_real_univ, smul_eq_mul]
          ring
      _ ≤ ∫ z, ‖f z‖ ^ 2 ∂(A.diagMeasure x) :=
          integral_mono_ae (integrable_const _) hint_f hae
  nlinarith [norm_nonneg (A x), mul_nonneg hm (norm_nonneg x)]

private lemma countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℂ v) : Countable ι := by
  by_cases hemp : IsEmpty ι
  · exact inferInstance
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    have : Nonempty E := ⟨v i₀⟩
    have hds := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E)
    have hex : ∀ i : ι, ∃ n : ℕ, dist (v i) (TopologicalSpace.denseSeq E n) < 1 / 2 :=
      fun i ↦ hds (v i) (1 / 2) (by norm_num)
    classical
    let f : ι → ℕ := fun i ↦ Nat.find (hex i)
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hi : dist (v i) (TopologicalSpace.denseSeq E (f i)) < 1 / 2 := Nat.find_spec (hex i)
      have hj : dist (v j) (TopologicalSpace.denseSeq E (f i)) < 1 / 2 :=
        hij ▸ Nat.find_spec (hex j)
      have hdist_lt : dist (v i) (v j) < 1 := by
        calc dist (v i) (v j)
            ≤ dist (v i) (TopologicalSpace.denseSeq E (f i)) +
                dist (TopologicalSpace.denseSeq E (f i)) (v j) := dist_triangle _ _ _
          _ = dist (v i) (TopologicalSpace.denseSeq E (f i)) +
                dist (v j) (TopologicalSpace.denseSeq E (f i)) := by
                rw [dist_comm (TopologicalSpace.denseSeq E (f i))]
          _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
          _ = 1 := by norm_num
      have hsq : ‖v i - v j‖ ^ 2 = 2 := by
        have hℂ : RCLike.ofReal (K := ℂ) (‖v i - v j‖ ^ 2) = 2 := by
          push_cast
          rw [← inner_self_eq_norm_sq_to_K, inner_sub_left,
            inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
            inner_self_eq_norm_sq_to_K, hv.1 i, hv.1 j, hv.2 hne, hv.2 (Ne.symm hne)]
          norm_num
        exact RCLike.ofReal_inj.mp hℂ
      rw [dist_eq_norm] at hdist_lt
      nlinarith [norm_nonneg (v i - v j)]
    exact hfinj.countable

/-- Every separable infinite-dimensional complex Hilbert space admits an `ℕ`-indexed orthonormal
basis. -/
theorem nonempty_hilbertBasis_nat_of_separable_infiniteDimensional
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (HilbertBasis ℕ ℂ H) := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ H
  have : Countable ι := countable_of_orthonormal b.orthonormal
  have : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite ι := hfin
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hfg : (⊤ : Submodule ℂ H).FG := by
      have hclo : (Submodule.span ℂ (Set.range b)).topologicalClosure =
          Submodule.span ℂ (Set.range b) :=
        Submodule.ext fun x ↦ by simp
      rw [← b.dense_span, hclo]
      exact Submodule.fg_span (Set.finite_range b)
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := Module.Finite.iff_fg.mpr hfg
    exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  obtain ⟨eι⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  refine ⟨HilbertBasis.mk (b.orthonormal.comp eι eι.injective) ?_⟩
  rw [Set.range_comp, eι.surjective.range_eq, Set.image_univ]
  exact b.dense_span.ge

/-- If `r : ℝ` belongs to `spectrum ℂ A` for a self-adjoint operator `A` and `(r : ℂ)` is not an
eigenvalue of `A`, then for every `δ > 0` the spectral projection of `(r - δ, r + δ)` has
infinite-dimensional range. -/
theorem infiniteDimensional_range_realSpectralPVM_Ioo_of_not_mem_pointSpectrum
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {r : ℝ} (hr : (r : ℂ) ∈ spectrum ℂ A)
    (hnotp : (r : ℂ) ∉ A.pointSpectrum ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ FiniteDimensional ℂ ((A.realSpectralPVM hA).proj (Set.Ioo (r - δ) (r + δ))
      measurableSet_Ioo).range := by
  have := hA.isStarNormal
  intro hfin
  let W : Submodule ℂ H :=
    ((A.realSpectralPVM hA).proj (Set.Ioo (r - δ) (r + δ)) measurableSet_Ioo).range
  have : FiniteDimensional ℂ W := hfin
  let resW : Module.End ℂ W :=
    { toFun := fun w ↦ ⟨A w.1, apply_mem_range_realSpectralPVM_proj hA measurableSet_Ioo w.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul A c u.1) }
  let μs : Set ℂ := {μ : ℂ | Module.End.HasEigenvalue resW μ}
  have hfinEig : μs.Finite := by
    have hli : LinearIndependent ℂ
        (fun μ : μs ↦ Classical.choose (Module.End.HasEigenvalue.exists_hasEigenvector μ.2)) :=
      Module.End.eigenvectors_linearIndependent resW μs _
        (fun μ ↦ Classical.choose_spec (Module.End.HasEigenvalue.exists_hasEigenvector μ.2))
    have : Finite μs := hli.finite
    exact Set.toFinite μs
  have hdist : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue resW μ → δ' ≤ ‖μ - (r : ℂ)‖ := by
    by_cases hemp : μs.Nonempty
    · let S := hfinEig.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨μ, hμ⟩ := hemp
        exact ⟨μ, hfinEig.mem_toFinset.mpr hμ⟩
      let m := S.inf' hSne (fun μ ↦ ‖μ - (r : ℂ)‖)
      have hmpos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro μ hμS
        have hμ : Module.End.HasEigenvalue resW μ := hfinEig.mem_toFinset.mp hμS
        obtain ⟨w, hw⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
        have hne : μ ≠ (r : ℂ) := by
          rintro rfl
          apply hnotp
          rw [mem_pointSpectrum_iff_exists_ne_zero]
          refine ⟨w.1, Subtype.coe_ne_coe.mpr hw.2, ?_⟩
          have heq := Subtype.ext_iff.mp hw.apply_eq_smul
          simpa [resW] using heq
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      refine ⟨min δ (m / 2), lt_min hδ (half_pos hmpos), min_le_left _ _, fun μ hμ ↦ ?_⟩
      have hμS : μ ∈ S := hfinEig.mem_toFinset.mpr hμ
      have hle : m ≤ ‖μ - (r : ℂ)‖ := Finset.inf'_le _ hμS
      linarith [min_le_right δ (m / 2)]
    · rw [not_nonempty_iff_eq_empty] at hemp
      refine ⟨δ, hδ, le_rfl, fun μ hμ ↦ ?_⟩
      have : μ ∈ (∅ : Set ℂ) := hemp ▸ hμ
      exact False.elim this
  obtain ⟨δ', hδ', hδ'le, hbound⟩ := hdist
  let W' : Submodule ℂ H :=
    ((A.realSpectralPVM hA).proj (Set.Ioo (r - δ') (r + δ')) measurableSet_Ioo).range
  have hsubIoo : Set.Ioo (r - δ') (r + δ') ⊆ Set.Ioo (r - δ) (r + δ) :=
    Set.Ioo_subset_Ioo (by linarith) (by linarith)
  have hW'leW : W' ≤ W :=
    (A.realSpectralPVM hA).range_proj_mono hsubIoo measurableSet_Ioo measurableSet_Ioo
  have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le hW'leW
  have hW'nt : Nontrivial W' := by
    let U : Set (spectrum ℂ A) :=
      (fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' Set.Ioo (r - δ') (r + δ')
    have hUopen : IsOpen U :=
      isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_subtype_val)
    have hUne : U.Nonempty := ⟨⟨(r : ℂ), hr⟩, by simp [U, hδ']⟩
    have hpne : A.spectralPVM.proj U hUopen.measurableSet ≠ 0 :=
      A.spectralPVM_proj_ne_zero hUopen hUne
    have hprojne :
        (A.realSpectralPVM hA).proj (Set.Ioo (r - δ') (r + δ')) measurableSet_Ioo ≠ 0 := by
      rw [ContinuousLinearMap.realSpectralPVM_proj]
      exact hpne
    obtain ⟨x, hx⟩ : ∃ x : H,
        (A.realSpectralPVM hA).proj (Set.Ioo (r - δ') (r + δ')) measurableSet_Ioo x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hprojne
      ext x
      exact hall x
    refine ⟨⟨⟨_, LinearMap.mem_range_self _ x⟩, 0, ?_⟩⟩
    intro heq
    exact hx (Subtype.ext_iff.mp heq)
  let resW' : W' →L[ℂ] W' :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ⟨A w.1, apply_mem_range_realSpectralPVM_proj hA measurableSet_Ioo w.2⟩
        map_add' := fun u v ↦ Subtype.ext (map_add A u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul A c u.1) }
  obtain ⟨μ, hμ_spec⟩ := spectrum.nonempty resW'
  rw [spectrum.mem_iff] at hμ_spec
  have hker_ne : ((algebraMap ℂ (W' →ₗ[ℂ] W')) μ - (resW' : W' →ₗ[ℂ] W')).ker ≠ ⊥ := by
    intro hker0
    apply hμ_spec
    obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker0
    refine ⟨⟨⟨u.1, LinearMap.continuous_of_finiteDimensional _⟩,
      ⟨u.inv, LinearMap.continuous_of_finiteDimensional _⟩,
      ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun u.val_inv x,
      ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun u.inv_val x⟩,
      ContinuousLinearMap.coe_injective hu⟩
  rw [Submodule.ne_bot_iff] at hker_ne
  obtain ⟨w', hw'ker, hw'ne⟩ := hker_ne
  have hw'spec : A w'.1 = μ • w'.1 := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply,
      sub_eq_zero] at hw'ker
    have heq := Subtype.ext_iff.mp hw'ker
    simpa [resW'] using heq.symm
  have hμW : Module.End.HasEigenvalue resW μ := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨⟨w'.1, hW'leW w'.2⟩, ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      exact Subtype.ext hw'spec
    · intro h0
      have h0' : w'.1 = 0 := congrArg Subtype.val h0
      exact hw'ne (Subtype.ext h0')
  have hμp : μ ∈ A.pointSpectrum ℂ :=
    mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨w'.1, Subtype.coe_ne_coe.mpr hw'ne, hw'spec⟩
  have hμre : μ = (μ.re : ℂ) := hA.mem_spectrum_eq_re (A.pointSpectrum_subset_spectrum hμp)
  have hmemSingle :
      w'.1 ∈ ((A.realSpectralPVM hA).proj {μ.re} (measurableSet_singleton μ.re)).range := by
    rw [← ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton A hA μ.re,
      LinearMap.mem_ker]
    simp [hw'spec, ← hμre]
  have hμinIoo : μ.re ∈ Set.Ioo (r - δ') (r + δ') := by
    by_contra hnotin
    have hdisj : Disjoint ({μ.re} : Set ℝ) (Set.Ioo (r - δ') (r + δ')) :=
      Set.disjoint_singleton_left.mpr hnotin
    have hmul0 := (A.realSpectralPVM hA).proj_mul_eq_zero_of_disjoint
      (measurableSet_singleton μ.re) measurableSet_Ioo hdisj
    have hw'1 :=
      ((A.realSpectralPVM hA).mem_range_proj_iff (measurableSet_singleton μ.re) w'.1).mp hmemSingle
    have hw'2 := ((A.realSpectralPVM hA).mem_range_proj_iff measurableSet_Ioo w'.1).mp w'.2
    have hw'0 : w'.1 = 0 := by
      calc w'.1
          = (A.realSpectralPVM hA).proj {μ.re} (measurableSet_singleton μ.re)
              ((A.realSpectralPVM hA).proj (Set.Ioo (r - δ') (r + δ')) measurableSet_Ioo w'.1) := by
              rw [hw'2, hw'1]
        _ = (((A.realSpectralPVM hA).proj {μ.re} (measurableSet_singleton μ.re)) *
              ((A.realSpectralPVM hA).proj (Set.Ioo (r - δ') (r + δ')) measurableSet_Ioo)) w'.1 :=
            rfl
        _ = 0 := by rw [hmul0]; rfl
    exact hw'ne (Subtype.ext hw'0)
  have hlt : ‖μ - (r : ℂ)‖ < δ' := by
    rw [hμre]
    have hsub : ((μ.re : ℂ) - (r : ℂ)) = ((μ.re - r : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hμinIoo.2], by linarith [hμinIoo.1]⟩
  exact not_lt_of_ge (hbound μ hμW) hlt

end SpectralMeasureHelpers

section CharacterizationAndOrthogonalBlocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma dyadicInterval_pairwise_disjoint (A : H →L[ℂ] H) :
    Pairwise (Disjoint on fun k : ℕ ↦ Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k)) := by
  intro j k hjk
  have hc : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    have hp : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    have hdiv : (‖A‖ + 1) / 2 ^ k ≤ (‖A‖ + 1) / 2 ^ (j + 1) :=
      div_le_div_of_nonneg_left hc.le (pow_pos (by norm_num) _) hp
    linarith [ht1.1, ht2.2]
  · rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
    have hdiv : (‖A‖ + 1) / 2 ^ j ≤ (‖A‖ + 1) / 2 ^ (k + 1) :=
      div_le_div_of_nonneg_left hc.le (pow_pos (by norm_num) _) hp
    linarith [ht1.2, ht2.1]

section CompleteCharacterization

variable [CompleteSpace H]

private noncomputable def dyadicBlock (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (k : ℕ) :
    Submodule ℂ H :=
  ((A.realSpectralPVM hA).proj
    (Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k)) measurableSet_Ioc).range

private lemma dyadicBlock_pairwise_orthogonal (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    Pairwise (fun j k ↦ ∀ x ∈ dyadicBlock A hA j, ∀ y ∈ dyadicBlock A hA k, ⟪x, y⟫_ℂ = 0) := by
  intro j k hjk x hx y hy
  have hdisj : Disjoint
      (Set.Ioc ((‖A‖ + 1) / 2 ^ (j + 1)) ((‖A‖ + 1) / 2 ^ j))
      (Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k)) :=
    dyadicInterval_pairwise_disjoint A hjk
  let Pj := (A.realSpectralPVM hA).proj
    (Set.Ioc ((‖A‖ + 1) / 2 ^ (j + 1)) ((‖A‖ + 1) / 2 ^ j)) measurableSet_Ioc
  let Pk := (A.realSpectralPVM hA).proj
    (Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k)) measurableSet_Ioc
  have hmul0 : Pj * Pk = 0 :=
    (A.realSpectralPVM hA).proj_mul_eq_zero_of_disjoint measurableSet_Ioc measurableSet_Ioc hdisj
  have hx' : Pj x = x := ((A.realSpectralPVM hA).mem_range_proj_iff measurableSet_Ioc x).mp hx
  have hy' : Pk y = y := ((A.realSpectralPVM hA).mem_range_proj_iff measurableSet_Ioc y).mp hy
  have hadj : Pj† = Pj :=
    ((A.realSpectralPVM hA).isSelfAdjoint_proj _ measurableSet_Ioc).adjoint_eq
  calc ⟪x, y⟫_ℂ
      = ⟪Pj x, Pk y⟫_ℂ := by rw [hx', hy']
    _ = ⟪x, (Pj†) (Pk y)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right Pj x (Pk y)).symm
    _ = ⟪x, (Pj * Pk) y⟫_ℂ := by rw [hadj]; rfl
    _ = 0 := by rw [hmul0]; simp

private lemma realSpectralPVM_proj_dyadicUnion_eq_id (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hnonneg : 0 ≤ A) (hinj : Function.Injective A) :
    (A.realSpectralPVM hA).proj
      (⋃ k : ℕ, Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k))
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc) = ContinuousLinearMap.id ℂ H := by
  have := hA.isStarNormal
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k)
  have hJunion : (⋃ k : ℕ, J k) = Set.Ioc 0 (‖A‖ + 1) := by
    ext t
    simp only [mem_iUnion, J, mem_Ioc]
    constructor
    · rintro ⟨k, h1, h2⟩
      have hc : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
      have hpos : 0 < (‖A‖ + 1) / 2 ^ (k + 1) := div_pos hc (pow_pos (by norm_num) _)
      have hle : (‖A‖ + 1) / 2 ^ k ≤ ‖A‖ + 1 :=
        div_le_self hc.le (one_le_pow₀ (by norm_num))
      exact ⟨lt_trans hpos h1, le_trans h2 hle⟩
    · rintro ⟨ht0, htle⟩
      have hc : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
      have htens : Tendsto (fun k : ℕ ↦ (‖A‖ + 1) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      have hev : ∀ᶠ k : ℕ in atTop, (‖A‖ + 1) / (2 : ℝ) ^ k < t :=
        (tendsto_order.mp htens).2 t ht0
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      let P : ℕ → Prop := fun k ↦ (‖A‖ + 1) / 2 ^ k < t
      have hex : ∃ k, P k := ⟨N, hN N le_rfl⟩
      classical
      have hk₀ : (‖A‖ + 1) / 2 ^ (Nat.find hex) < t := Nat.find_spec hex
      cases h₀ : Nat.find hex with
      | zero =>
        rw [h₀, pow_zero, div_one] at hk₀
        linarith
      | succ m =>
        rw [h₀] at hk₀
        refine ⟨m, hk₀, ?_⟩
        by_contra hgt
        push Not at hgt
        have hltm : m < Nat.find hex := by rw [h₀]; exact Nat.lt_succ_self m
        exact Nat.find_min hex hltm hgt
  have hproj_congr : (A.realSpectralPVM hA).proj (⋃ k : ℕ, J k)
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc) =
      (A.realSpectralPVM hA).proj (Set.Ioc 0 (‖A‖ + 1)) measurableSet_Ioc :=
    (A.realSpectralPVM hA).proj_congr hJunion _ measurableSet_Ioc
  change (A.realSpectralPVM hA).proj (⋃ k : ℕ, J k) _ = ContinuousLinearMap.id ℂ H
  rw [hproj_congr]
  have h0proj : (A.realSpectralPVM hA).proj {0} (measurableSet_singleton 0) = 0 := by
    ext x
    have hker : (A - ((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H).ker = ⊥ := by
      ext z
      simp only [LinearMap.mem_ker, Complex.ofReal_zero, zero_smul, sub_zero,
        Submodule.mem_bot]
      exact ⟨fun hz ↦ hinj (hz.trans (map_zero A).symm), fun hz ↦ by rw [hz, map_zero]⟩
    have hr := ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton A hA 0
    rw [hker, eq_comm, LinearMap.range_eq_bot] at hr
    exact LinearMap.congr_fun hr x
  have hunion0 : Set.Ioc (0 : ℝ) (‖A‖ + 1) ∪ {0} = Set.Icc 0 (‖A‖ + 1) := by
    ext t; simp only [mem_union, mem_Ioc, mem_singleton_iff, mem_Icc]; constructor
    · rintro (⟨h1, h2⟩ | rfl) <;> constructor <;> linarith [norm_nonneg A]
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hlt, h2⟩
  have hdisj0 : Disjoint (Set.Ioc (0 : ℝ) (‖A‖ + 1)) {0} := by simp
  have hIcc : (A.realSpectralPVM hA).proj (Set.Icc 0 (‖A‖ + 1)) measurableSet_Icc =
      ContinuousLinearMap.id ℂ H := by
    let U : Set (spectrum ℂ A) :=
      (fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' (Set.Icc 0 (‖A‖ + 1))ᶜ
    have hUopen : IsOpen U :=
      isClosed_Icc.isOpen_compl.preimage (Complex.continuous_re.comp continuous_subtype_val)
    have hUempty : U = ∅ := by
      ext z
      simp only [U, mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
      by_cases hH : Nontrivial H
      · have hre_eq : ((z : ℂ).re : ℂ) = (z : ℂ) := (hA.mem_spectrum_eq_re z.2).symm
        have hz_real : (z : ℂ).re ∈ spectrum ℝ A := by
          have hz2 := z.2
          rw [spectrum.mem_iff] at hz2 ⊢
          intro hunit
          apply hz2
          have hmap : algebraMap ℂ (H →L[ℂ] H) (z : ℂ) - A =
              algebraMap ℝ (H →L[ℂ] H) (z : ℂ).re - A := by
            rw [← hre_eq]
            rfl
          rw [hmap]
          exact hunit
        have hre_nonneg : 0 ≤ (z : ℂ).re := spectrum_nonneg_of_nonneg hnonneg hz_real
        have hre_le : (z : ℂ).re ≤ ‖A‖ + 1 := by
          have h1 : (z : ℂ).re ≤ ‖(z : ℂ)‖ := Complex.re_le_norm _
          have h2 : ‖(z : ℂ)‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem z.2
          linarith
        exact ⟨hre_nonneg, hre_le⟩
      · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
        exact False.elim (by simpa [spectrum.of_subsingleton] using z.2)
    have hcompl0 : (A.realSpectralPVM hA).proj (Set.Icc 0 (‖A‖ + 1))ᶜ
        measurableSet_Icc.compl = 0 := by
      rw [ContinuousLinearMap.realSpectralPVM_proj]
      have hmeas_compl : MeasurableSet ((fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹'
          (Set.Icc 0 (‖A‖ + 1))ᶜ) :=
        (Complex.continuous_re.measurable.comp measurable_subtype_coe) measurableSet_Icc.compl
      have hsub_congr : A.spectralPVM.proj ((fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹'
          (Set.Icc 0 (‖A‖ + 1))ᶜ) hmeas_compl = A.spectralPVM.proj U hUopen.measurableSet :=
        A.spectralPVM.proj_congr rfl hmeas_compl hUopen.measurableSet
      rw [hsub_congr]
      exact (A.spectralPVM_proj_eq_zero_iff hUopen).mpr hUempty
    have hcompl := (A.realSpectralPVM hA).proj_compl (Set.Icc 0 (‖A‖ + 1)) measurableSet_Icc
    rw [hcompl0, eq_comm, sub_eq_zero] at hcompl
    exact hcompl.symm
  have hadd0 := (A.realSpectralPVM hA).proj_union measurableSet_Ioc
    (measurableSet_singleton 0) hdisj0
  have hunion_congr : (A.realSpectralPVM hA).proj (Set.Ioc 0 (‖A‖ + 1) ∪ {0})
      (measurableSet_Ioc.union (measurableSet_singleton 0)) =
      (A.realSpectralPVM hA).proj (Set.Icc 0 (‖A‖ + 1)) measurableSet_Icc :=
    (A.realSpectralPVM hA).proj_congr hunion0 _ measurableSet_Icc
  rw [hunion_congr, hIcc, h0proj, add_zero] at hadd0
  exact hadd0.symm

private lemma iSup_dyadicBlock_topologicalClosure_eq_top (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hnonneg : 0 ≤ A) (hinj : Function.Injective A) :
    (⨆ k : ℕ, dyadicBlock A hA k).topologicalClosure = ⊤ := by
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k)
  have hJmeas : ∀ k, MeasurableSet (J k) := fun _ ↦ measurableSet_Ioc
  rw [eq_top_iff]
  intro x _
  have hsum := (A.realSpectralPVM hA).hasSum_proj_of_pairwise_disjoint hJmeas
    (dyadicInterval_pairwise_disjoint A) x
  rw [realSpectralPVM_proj_dyadicUnion_eq_id A hA hnonneg hinj,
    ContinuousLinearMap.id_apply] at hsum
  refine mem_closure_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun n ↦ ?_)
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  exact Submodule.mem_iSup_of_mem k (LinearMap.mem_range_self _ x)

omit [CompleteSpace H] in
private lemma norm_sum_sq_of_pairwise_inner_eq_zero {ι : Type*}
    (s : Finset ι) (f : ι → H) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_orth : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s)
          i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
      simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ s, f i) ha_orth]
      simp only [← sq]
      congr 1
      exact ih (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)

private lemma isSchauderOperator_of_positive_injective [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hnonneg : 0 ≤ A) (hinj : Function.Injective A) :
    IsSchauderOperator A := by
  have := hA.isStarNormal
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioc ((‖A‖ + 1) / 2 ^ (k + 1)) ((‖A‖ + 1) / 2 ^ k)
  let V : ℕ → Submodule ℂ H := dyadicBlock A hA
  have hVclosed : ∀ k : ℕ, IsClosed (V k : Set H) := by
    intro k
    have heq : (V k : Set H) =
        {x : H | (A.realSpectralPVM hA).proj (J k) measurableSet_Ioc x = x} := by
      ext x
      exact (A.realSpectralPVM hA).mem_range_proj_iff measurableSet_Ioc x
    rw [heq]
    exact isClosed_eq ((A.realSpectralPVM hA).proj (J k) measurableSet_Ioc).continuous continuous_id
  have : ∀ k : ℕ, CompleteSpace (V k) := fun k ↦ (hVclosed k).completeSpace_coe
  have : ∀ k : ℕ, TopologicalSpace.SeparableSpace (V k) := fun _ ↦ inferInstance
  let s : ∀ k : ℕ, Set (V k) := fun k ↦ Classical.choose (exists_hilbertBasis ℂ (V k))
  let b : ∀ k : ℕ, HilbertBasis (s k) ℂ (V k) :=
    fun k ↦ Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ (V k)))
  have : ∀ k : ℕ, Countable (s k) := fun k ↦ countable_of_orthonormal (b k).orthonormal
  let Idx := Sigma (fun k : ℕ ↦ s k)
  let e_fam : Idx → H := fun p ↦ ((b p.1 p.2 : V p.1) : H)
  have hortho : Orthonormal ℂ e_fam := by
    refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · simp only [e_fam]
      exact (b p.1).orthonormal.1 p.2
    · by_cases hk : p.1 = q.1
      · rcases p with ⟨k, i⟩
        rcases q with ⟨k', j⟩
        dsimp at hk
        subst hk
        have hij : i ≠ j := fun h ↦ hpq (by subst h; rfl)
        simpa [e_fam] using (b k).orthonormal.2 hij
      · exact dyadicBlock_pairwise_orthogonal A hA hk _ (b p.1 p.2).2 _ (b q.1 q.2).2
  have hdense_fam : (Submodule.span ℂ (Set.range e_fam)).topologicalClosure = ⊤ := by
    rw [← iSup_dyadicBlock_topologicalClosure_eq_top A hA hnonneg hinj]
    refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_topologicalClosure _)
      rintro _ ⟨⟨k, i⟩, rfl⟩
      exact subset_closure (Submodule.mem_iSup_of_mem k (b k i).2)
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun k ↦ ?_)
        (Submodule.isClosed_topologicalClosure _)
      intro x hx
      have hx' : (⟨x, hx⟩ : V k) ∈ (Submodule.span ℂ (Set.range (b k))).topologicalClosure := by
        rw [(b k).dense_span]
        trivial
      have hmap : (Submodule.span ℂ (Set.range (b k))).map (V k).subtype ≤
          Submodule.span ℂ (Set.range e_fam) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨⟨k, i⟩, rfl⟩
      have hclo := image_closure_subset_closure_image (V k).subtypeL.continuous
        (s := (Submodule.span ℂ (Set.range (b k)) : Set (V k)))
      have hx_in :
          x ∈ ((Submodule.span ℂ (Set.range (b k))).map (V k).subtype).topologicalClosure :=
        closure_mono (Set.image_subset_iff.mpr fun y hy ↦ Submodule.mem_map_of_mem hy)
          (hclo (Set.mem_image_of_mem _ hx'))
      exact Submodule.topologicalClosure_mono hmap hx_in
  let e_raw : HilbertBasis Idx ℂ H := HilbertBasis.mk hortho hdense_fam.ge
  have : Infinite Idx := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite Idx := hfin
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range e_raw)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range e_raw)
    have hfg : (⊤ : Submodule ℂ H).FG := by
      have hclo : (Submodule.span ℂ (Set.range e_raw)).topologicalClosure =
          Submodule.span ℂ (Set.range e_raw) :=
        Submodule.ext fun x ↦ by simp
      rw [← e_raw.dense_span, hclo]
      exact Submodule.fg_span (Set.finite_range e_raw)
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := Module.Finite.iff_fg.mpr hfg
    exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  let σ : ℕ ≃ Idx := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := Idx))
  let e : HilbertBasis ℕ ℂ H :=
    HilbertBasis.mk (e_raw.orthonormal.comp σ σ.injective)
      (by rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]; exact e_raw.dense_span.ge)
  have hinv_block : ∀ k : ℕ, ∀ y : V k, ∃ x : V k, A x.1 = y.1 := by
    intro k y
    let Ak : V k →L[ℂ] V k :=
      { toFun := fun v ↦ ⟨A v.1, apply_mem_range_realSpectralPVM_proj hA measurableSet_Ioc v.2⟩
        map_add' := fun u v ↦ Subtype.ext (map_add A u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul A c u.1)
        cont := (A.continuous.comp continuous_subtype_val).subtype_mk _ }
    let ck : ℝ := (‖A‖ + 1) / 2 ^ (k + 1)
    have hck_pos : 0 < ck := div_pos (by linarith [norm_nonneg A]) (pow_pos (by norm_num) _)
    have hlow : ∀ v : V k, ck * ‖v‖ ≤ ‖Ak v‖ := by
      intro v
      change ck * ‖v.1‖ ≤ ‖A v.1‖
      refine le_norm_apply_of_mem_range_realSpectralPVM_subset hA measurableSet_Ioc hck_pos.le
        (fun r hr ↦ ?_) v.2
      rw [abs_of_pos (lt_trans hck_pos hr.1)]
      exact hr.1.le
    have hAk_symm : (Ak : V k →ₗ[ℂ] V k).IsSymmetric := by
      intro u v
      change ⟪A u.1, v.1⟫_ℂ = ⟪u.1, A v.1⟫_ℂ
      exact hA.isSymmetric u.1 v.1
    have hAk_closed : IsClosed (Set.range Ak) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u_seq y_lim hu_mem hy_tendsto
      choose v_seq hv_eq using hu_mem
      have hcauchy : CauchySeq v_seq := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy_tendsto.cauchySeq (ck * ε) (mul_pos hck_pos hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 : ck * ‖v_seq m - v_seq n‖ ≤ ‖Ak (v_seq m - v_seq n)‖ := hlow _
        rw [map_sub, hv_eq m, hv_eq n] at h1
        have h2 : dist (u_seq m) (u_seq n) < ck * ε := hN m hm n hn
        rw [dist_eq_norm] at h2 ⊢
        nlinarith
      obtain ⟨v_lim, hv_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨v_lim, tendsto_nhds_unique (Ak.continuous.continuousAt.tendsto.comp hv_tendsto) ?_⟩
      simpa only [Function.comp_def, hv_eq] using hy_tendsto
    have hAk_dense : DenseRange Ak := by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      intro z
      by_contra hz
      let R : Submodule ℂ (V k) :=
        { carrier := closure (Set.range Ak)
          add_mem' := fun ha hb ↦ by
            obtain ⟨u, hu, rfl⟩ := Set.mem_range.mp (hAk_closed.closure_eq ▸ ha)
            obtain ⟨v, hv, rfl⟩ := Set.mem_range.mp (hAk_closed.closure_eq ▸ hb)
            rw [hAk_closed.closure_eq]
            exact ⟨u + v, map_add Ak u v⟩
          zero_mem' := subset_closure ⟨0, map_zero Ak⟩
          smul_mem' := fun c _ ha ↦ by
            obtain ⟨u, hu, rfl⟩ := Set.mem_range.mp (hAk_closed.closure_eq ▸ ha)
            rw [hAk_closed.closure_eq]
            exact ⟨c • u, map_smul Ak c u⟩ }
      have hRclosed : IsClosed (R : Set (V k)) := isClosed_closure
      have : CompleteSpace R := hRclosed.completeSpace_coe
      let w : V k := z - (R.orthogonalProjectionOnto z : V k)
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hz
        have hzeq : z = (R.orthogonalProjectionOnto z : V k) := sub_eq_zero.mp hw0
        rw [hzeq]
        exact (R.orthogonalProjectionOnto z).2
      have hw_ortho : ∀ v : V k, ⟪Ak v, w⟫_ℂ = 0 := by
        intro v
        have hmemR : Ak v ∈ R := subset_closure ⟨v, rfl⟩
        have hwR : w ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal z
        exact (Submodule.mem_orthogonal R w).mp hwR (Ak v) hmemR
      have hAkw0 : Ak w = 0 := by
        have hinner : ⟪Ak w, Ak w⟫_ℂ = 0 := by
          have hsym := hAk_symm w (Ak w)
          change ⟪Ak w, Ak w⟫_ℂ = ⟪w, Ak (Ak w)⟫_ℂ at hsym
          rw [hsym, ← inner_conj_symm, hw_ortho (Ak w), map_zero]
        exact inner_self_eq_zero.mp hinner
      have hw_norm0 : ck * ‖w‖ ≤ 0 := by
        simpa [hAkw0] using hlow w
      exact hw_ne (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hw_norm0 hck_pos))
    have hsurj : Function.Surjective Ak := by
      rw [← Set.range_eq_univ, ← hAk_closed.closure_eq, ← denseRange_iff_closure_range]
      exact hAk_dense
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, Subtype.ext_iff.mp hx⟩
  let invV : ∀ k : ℕ, V k → V k := fun k y ↦ Classical.choose (hinv_block k y)
  have hinvV_spec : ∀ k : ℕ, ∀ y : V k, A (invV k y).1 = y.1 :=
    fun k y ↦ Classical.choose_spec (hinv_block k y)
  have hinvV_norm : ∀ k : ℕ, ∀ y : V k, ‖invV k y‖ ≤ (2 ^ (k + 1) / (‖A‖ + 1)) * ‖y‖ := by
    intro k y
    let ck : ℝ := (‖A‖ + 1) / 2 ^ (k + 1)
    have hck_pos : 0 < ck := div_pos (by linarith [norm_nonneg A]) (pow_pos (by norm_num) _)
    have hlow : ck * ‖(invV k y).1‖ ≤ ‖A (invV k y).1‖ :=
      le_norm_apply_of_mem_range_realSpectralPVM_subset hA measurableSet_Ioc hck_pos.le
        (fun r hr ↦ by rw [abs_of_pos (lt_trans hck_pos hr.1)]; exact hr.1.le) (invV k y).2
    rw [hinvV_spec k y] at hlow
    change ‖(invV k y).1‖ ≤ (2 ^ (k + 1) / (‖A‖ + 1)) * ‖y.1‖
    have hmul : (2 ^ (k + 1) / (‖A‖ + 1)) * (ck * ‖(invV k y).1‖) ≤
        (2 ^ (k + 1) / (‖A‖ + 1)) * ‖y.1‖ :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    have hcancel : (2 ^ (k + 1) / (‖A‖ + 1)) * ck = 1 := by
      dsimp only [ck]
      have hne1 : ‖A‖ + 1 ≠ 0 := by linarith [norm_nonneg A]
      have hne2 : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne1, hne2]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  let invVCLM : ∀ k : ℕ, V k →L[ℂ] V k := fun k ↦
    LinearMap.mkContinuous
      { toFun := invV k
        map_add' := fun u v ↦ Subtype.ext (hinj (by
          change A (invV k (u + v)).1 = A ((invV k u).1 + (invV k v).1)
          rw [map_add A, hinvV_spec, hinvV_spec, hinvV_spec]
          rfl))
        map_smul' := fun c u ↦ Subtype.ext (hinj (by
          change A (invV k (c • u)).1 = A (c • (invV k u).1)
          rw [map_smul A, hinvV_spec, hinvV_spec]
          rfl)) }
      (2 ^ (k + 1) / (‖A‖ + 1)) (hinvV_norm k)
  let bCoord : ∀ (k : ℕ) (i : s k), V k →L[ℂ] ℂ := fun k i ↦
    LinearMap.mkContinuous
      { toFun := fun v ↦ (b k).repr v i
        map_add' := fun u v ↦ by simp
        map_smul' := fun c u ↦ by simp }
      1 (fun v ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        exact (lp.norm_apply_le_norm (by norm_num) ((b k).repr v) i).trans_eq
          ((b k).repr.norm_map v))
  let coord : ℕ → (H →L[ℂ] ℂ) := fun n ↦
    (bCoord (σ n).1 (σ n).2).comp
      ((invVCLM (σ n).1).comp (V (σ n).1).orthogonalProjectionOnto)
  have hortho_coord : ∀ m n : ℕ, coord m (A (e n)) = Pi.single (M := fun _ : ℕ ↦ ℂ) n 1 m := by
    intro m n
    classical
    have hen : e n = e_raw (σ n) := by simp [e, HilbertBasis.coe_mk]
    rw [hen]
    have he_mem : e_raw (σ n) ∈ dyadicBlock A hA (σ n).1 := by
      dsimp [e_raw]
      rw [HilbertBasis.coe_mk]
      exact (b (σ n).1 (σ n).2).2
    have hmem : A (e_raw (σ n)) ∈ V (σ n).1 :=
      apply_mem_range_realSpectralPVM_proj hA measurableSet_Ioc he_mem
    by_cases hk : (σ m).1 = (σ n).1
    · revert hk hmem
      generalize hpm : σ m = pm
      generalize hpn : σ n = pn
      rcases pm with ⟨k, i⟩
      rcases pn with ⟨k', j⟩
      intro hmem hk
      dsimp at hk
      subst hk
      have hproj : (V k).orthogonalProjectionOnto (A (e_raw ⟨k, j⟩)) = ⟨A (e_raw ⟨k, j⟩), hmem⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A (e_raw ⟨k, j⟩), hmem⟩
      have hinv_eq : invVCLM k ⟨A (e_raw ⟨k, j⟩), hmem⟩ = b k j := by
        apply Subtype.ext
        apply hinj
        change A (invV k ⟨A (e_raw ⟨k, j⟩), hmem⟩).1 = A (b k j).1
        rw [hinvV_spec]
        simp only [e_raw, HilbertBasis.coe_mk]
        rfl
      dsimp only [coord, bCoord, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [hpm]
      dsimp only
      rw [hproj, hinv_eq, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
      by_cases hmn : m = n
      · subst hmn
        have hij : i = j := by
          have hpair : (⟨k, i⟩ : Idx) = ⟨k, j⟩ := hpm.symm.trans hpn
          exact eq_of_heq (Sigma.mk.inj hpair).2
        simp [hij]
      · have hij : i ≠ j := by
          intro hij
          subst hij
          exact hmn (σ.injective (hpm.trans hpn.symm))
        simp [hmn, hij]
    · have horthV : V (σ m).1 ⟂ V (σ n).1 := by
        rw [Submodule.isOrtho_iff_inner_eq]
        exact fun u hu v hv ↦ dyadicBlock_pairwise_orthogonal A hA hk u hu v hv
      have hproj0 : (V (σ m).1).orthogonalProjectionOnto (A (e_raw (σ n))) = 0 := by
        have hcomp := Submodule.IsOrtho.orthogonalProjectionOnto_comp_subtypeL horthV
        exact DFunLike.congr_fun hcomp ⟨A (e_raw (σ n)), hmem⟩
      have hmn : m ≠ n := fun h ↦ hk (by subst h; rfl)
      simp [coord, hproj0, hmn]
  have hexp : ∀ x : H, HasSum (fun n : ℕ ↦ coord n x • A (e n)) x := by
    intro x
    let u : Idx → H := fun p ↦ coord (σ.symm p) x • A (e (σ.symm p))
    have hcomp : (fun n : ℕ ↦ coord n x • A (e n)) = u ∘ σ := by
      ext n
      simp [u]
    rw [hcomp]
    refine (Equiv.hasSum_iff σ).mpr ?_
    have hu_eq : ∀ (k : ℕ) (i : s k),
        u ⟨k, i⟩ = ((b k).repr (invVCLM k ((V k).orthogonalProjectionOnto x)) i •
          A ((b k i : V k) : H)) := by
      intro k i
      dsimp only [u, coord, bCoord, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Equiv.apply_symm_apply]
      dsimp only [e, e_raw, e_fam]
      rw [HilbertBasis.coe_mk, HilbertBasis.coe_mk]
      simp only [Function.comp_apply]
      rw [Equiv.apply_symm_apply]
    have hP_sum : HasSum (fun k : ℕ ↦ ((V k).orthogonalProjectionOnto x : H)) x := by
      have hproj_eq : ∀ k : ℕ, ((V k).orthogonalProjectionOnto x : H) =
          (A.realSpectralPVM hA).proj (J k) measurableSet_Ioc x := by
        intro k
        have hsub : ((V k).orthogonalProjectionOnto x : H) -
            (A.realSpectralPVM hA).proj (J k) measurableSet_Ioc x ∈ (V k) ⊓ (V k)ᗮ := by
          refine ⟨Submodule.sub_mem _ ((V k).orthogonalProjectionOnto x).2
            (LinearMap.mem_range_self _ x), ?_⟩
          refine (Submodule.mem_orthogonal' (V k) _).mpr fun v hv ↦ ?_
          have hv_range : v ∈ ((A.realSpectralPVM hA).proj (J k) measurableSet_Ioc).range := hv
          have hv' : (A.realSpectralPVM hA).proj (J k) measurableSet_Ioc v = v :=
            ((A.realSpectralPVM hA).mem_range_proj_iff measurableSet_Ioc v).mp hv_range
          have hadj :=
            ((A.realSpectralPVM hA).isSelfAdjoint_proj (J k) measurableSet_Ioc).adjoint_eq
          have h1 : ⟪((V k).orthogonalProjectionOnto x : H), v⟫_ℂ = ⟪x, v⟫_ℂ := by
            have hs : ⟪(V k).starProjection x, (v : H)⟫_ℂ =
                ⟪x, (V k).starProjection (v : H)⟫_ℂ :=
              Submodule.inner_starProjection_left_eq_right (V k) x v
            have hvid : (V k).starProjection (v : H) = (v : H) :=
              Subtype.ext_iff.mp (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩)
            rw [hvid] at hs
            exact hs
          have h2 : ⟪(A.realSpectralPVM hA).proj (J k) measurableSet_Ioc x, v⟫_ℂ = ⟪x, v⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hadj, hv']
          rw [inner_sub_left, h1, h2, sub_self]
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub
        exact hsub
      simp_rw [hproj_eq]
      have hsum := (A.realSpectralPVM hA).hasSum_proj_of_pairwise_disjoint
        (fun _ ↦ measurableSet_Ioc) (dyadicInterval_pairwise_disjoint A) x
      rwa [realSpectralPVM_proj_dyadicUnion_eq_id A hA hnonneg hinj,
        ContinuousLinearMap.id_apply] at hsum
    have hP_norm_sum : Summable (fun k : ℕ ↦ ‖(V k).orthogonalProjectionOnto x‖ ^ 2) := by
      have horthoP : Pairwise (fun j k ↦
          ⟪((V j).orthogonalProjectionOnto x : H), ((V k).orthogonalProjectionOnto x : H)⟫_ℂ = 0) :=
        fun j k hjk ↦ dyadicBlock_pairwise_orthogonal A hA hjk _
          ((V j).orthogonalProjectionOnto x).2 _ ((V k).orthogonalProjectionOnto x).2
      have hnorm_eq : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, ((V k).orthogonalProjectionOnto x : H)‖ ^ 2 =
          ∑ k ∈ Finset.range n, ‖(V k).orthogonalProjectionOnto x‖ ^ 2 := by
        intro n
        rw [norm_sum_sq_of_pairwise_inner_eq_zero _ _ fun i _ j _ hij ↦ horthoP hij]
        rfl
      refine summable_of_sum_range_le (fun k ↦ sq_nonneg _) (c := ‖x‖ ^ 2) fun n ↦ ?_
      rw [← hnorm_eq n]
      have horth_rem : ⟪∑ k ∈ Finset.range n, ((V k).orthogonalProjectionOnto x : H),
          x - ∑ k ∈ Finset.range n, ((V k).orthogonalProjectionOnto x : H)⟫_ℂ = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have horth_k : ∀ j ∈ Finset.range n, j ≠ k →
            ⟪((V k).orthogonalProjectionOnto x : H),
              ((V j).orthogonalProjectionOnto x : H)⟫_ℂ = 0 :=
          fun j _ hjk ↦ horthoP hjk.symm
        have hself : ⟪((V k).orthogonalProjectionOnto x : H), x⟫_ℂ =
            ⟪((V k).orthogonalProjectionOnto x : H), ((V k).orthogonalProjectionOnto x : H)⟫_ℂ := by
          have hs : ⟪(V k).starProjection x, ((V k).orthogonalProjectionOnto x : H)⟫_ℂ =
              ⟪x, (V k).starProjection ((V k).orthogonalProjectionOnto x : H)⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right (V k) x
              ((V k).orthogonalProjectionOnto x)
          have hid : (V k).starProjection ((V k).orthogonalProjectionOnto x : H) =
              ((V k).orthogonalProjectionOnto x : H) :=
            Subtype.ext_iff.mp
              (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
                ((V k).orthogonalProjectionOnto x))
          rw [hid] at hs
          rw [← inner_conj_symm, ← hs, inner_conj_symm]
          rfl
        rw [inner_sub_right, hself, inner_sum,
          Finset.sum_eq_single k (fun j hj hjk ↦ horth_k j hj hjk)
            (fun hnot ↦ absurd hk hnot), sub_self]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (∑ k ∈ Finset.range n, ((V k).orthogonalProjectionOnto x : H))
        (x - ∑ k ∈ Finset.range n, ((V k).orthogonalProjectionOnto x : H)) horth_rem
      rw [add_sub_cancel] at hpyth
      nlinarith [sq_nonneg ‖x - ∑ k ∈ Finset.range n, ((V k).orthogonalProjectionOnto x : H)‖]
    have hblock_sum :
        ∀ k : ℕ, HasSum (fun i : s k ↦ u ⟨k, i⟩) ((V k).orthogonalProjectionOnto x : H) := by
      intro k
      simp_rw [hu_eq k]
      let yk : V k := invVCLM k ((V k).orthogonalProjectionOnto x)
      have hb_sum : HasSum (fun i : s k ↦ (b k).repr yk i • b k i) yk := (b k).hasSum_repr yk
      let φk : V k →L[ℂ] H := A.comp (V k).subtypeL
      have hφ_sum := φk.hasSum hb_sum
      have hφ_yk : φk yk = ((V k).orthogonalProjectionOnto x : H) := by
        change A (invV k ((V k).orthogonalProjectionOnto x)).1 =
          ((V k).orthogonalProjectionOnto x).1
        rw [hinvV_spec]
      rw [hφ_yk] at hφ_sum
      simpa only [φk, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_smul]
        using hφ_sum
    have hblock_bound : ∀ (k : ℕ) (F : Finset (s k)),
        ‖∑ i ∈ F, u ⟨k, i⟩‖ ^ 2 ≤ 4 * ‖(V k).orthogonalProjectionOnto x‖ ^ 2 := by
      intro k F
      classical
      let yk : V k := invVCLM k ((V k).orthogonalProjectionOnto x)
      let w : V k := ∑ i ∈ F, (b k).repr yk i • b k i
      have hsum_eq : ∑ i ∈ F, u ⟨k, i⟩ = A w.1 := by
        simp only [w, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, hu_eq k]
        rfl
      rw [hsum_eq]
      let Ck : ℝ := (‖A‖ + 1) / 2 ^ k
      have hCk_nonneg : 0 ≤ Ck :=
        div_nonneg (by linarith [norm_nonneg A]) (pow_nonneg (by norm_num) _)
      have hA_le : ‖A w.1‖ ≤ Ck * ‖w.1‖ := by
        refine norm_apply_le_of_mem_range_realSpectralPVM_subset hA measurableSet_Ioc hCk_nonneg
          (fun r hr ↦ ?_) w.2
        have hpos_r : 0 < r := lt_trans (div_pos (by linarith [norm_nonneg A])
          (pow_pos (by norm_num) _)) hr.1
        rw [abs_of_pos hpos_r]
        exact hr.2
      have hw_norm_sq : ‖w‖ ^ 2 ≤ ‖yk‖ ^ 2 := by
        have hw_orth : ‖w‖ ^ 2 = ∑ i ∈ F, ‖(b k).repr yk i‖ ^ 2 := by
          have horth_i : Pairwise (fun i j : s k ↦
              ⟪(b k).repr yk i • b k i, (b k).repr yk j • b k j⟫_ℂ = 0) := by
            intro i j hij
            rw [inner_smul_left, inner_smul_right, (b k).orthonormal.2 hij, mul_zero, mul_zero]
          rw [norm_sum_sq_of_pairwise_inner_eq_zero _ _ fun i _ j _ hij ↦ horth_i hij]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, (b k).orthonormal.1 i, mul_one]
        rw [hw_orth]
        have hparseval : HasSum (fun i : s k ↦ ‖(b k).repr yk i‖ ^ 2) (‖yk‖ ^ 2) := by
          have hp := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((b k).repr yk)
          simpa [Real.rpow_two, (b k).repr.norm_map yk] using hp
        exact sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) hparseval
      have hyk_le : ‖yk‖ ≤ (2 ^ (k + 1) / (‖A‖ + 1)) * ‖(V k).orthogonalProjectionOnto x‖ :=
        hinvV_norm k _
      have hprod : Ck * (2 ^ (k + 1) / (‖A‖ + 1)) = 2 := by
        dsimp only [Ck]
        have hne1 : ‖A‖ + 1 ≠ 0 := by linarith [norm_nonneg A]
        have hne2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [pow_succ]
        field_simp [hne1, hne2]
      have hnorm_le : ‖A w.1‖ ≤ 2 * ‖(V k).orthogonalProjectionOnto x‖ := by
        have hw1 : ‖w.1‖ ≤ ‖yk‖ := by
          change ‖w‖ ≤ ‖yk‖
          nlinarith [hw_norm_sq, norm_nonneg w, norm_nonneg yk]
        calc ‖A w.1‖
            ≤ Ck * ‖w.1‖ := hA_le
          _ ≤ Ck * ‖yk‖ := mul_le_mul_of_nonneg_left hw1 hCk_nonneg
          _ ≤ Ck * ((2 ^ (k + 1) / (‖A‖ + 1)) * ‖(V k).orthogonalProjectionOnto x‖) :=
              mul_le_mul_of_nonneg_left hyk_le hCk_nonneg
          _ = 2 * ‖(V k).orthogonalProjectionOnto x‖ := by rw [← mul_assoc, hprod]
      nlinarith [norm_nonneg (A w.1), norm_nonneg ((V k).orthogonalProjectionOnto x)]
    rw [HasSum, SummationFilter.unconditional_filter, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    rw [Filter.eventually_atTop]
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hP_sum.tendsto_sum_nat (ε / 3) (by linarith)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hP_norm_sum.hasSum.tendsto_sum_nat
      ((ε / 6) ^ 2) (by positivity)
    let K := max K₁ K₂
    have hK_approx :
        ‖(∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)) - x‖ < ε / 3 := by
      simpa [dist_eq_norm] using hK₁ K (le_max_left _ _)
    have hK_tail : ∀ M : ℕ, K ≤ M →
        ∑ k ∈ Finset.Ico K M, ‖(V k).orthogonalProjectionOnto x‖ ^ 2 < (ε / 6) ^ 2 := by
      intro M hKM
      have hK := hK₂ K (le_max_right _ _)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
        (sum_le_hasSum (Finset.range K) (fun _ _ ↦ sq_nonneg _) hP_norm_sum.hasSum)),
        neg_sub] at hK
      have hle_tsum : ∑ i ∈ Finset.range M, ‖(V i).orthogonalProjectionOnto x‖ ^ 2 ≤
          ∑' b : ℕ, ‖(V b).orthogonalProjectionOnto x‖ ^ 2 :=
        hP_norm_sum.sum_le_tsum (Finset.range M) (fun _ _ ↦ sq_nonneg _)
      have hsplit :=
        Finset.sum_range_add_sum_Ico (fun k ↦ ‖(V k).orthogonalProjectionOnto x‖ ^ 2) hKM
      have hsum_eq : ∑ i ∈ Finset.range M, ‖(V i).orthogonalProjectionOnto x‖ ^ 2 =
          ∑ k ∈ Finset.range M, ‖(V k).orthogonalProjectionOnto x‖ ^ 2 := rfl
      rw [hsum_eq] at hle_tsum
      linarith [hK, hle_tsum, hsplit]
    have hfin_sets : ∀ k ∈ Finset.range K, ∃ Fk : Finset (s k), ∀ Gk : Finset (s k), Fk ⊆ Gk →
        ‖(∑ i ∈ Gk, u ⟨k, i⟩) - ((V k).orthogonalProjectionOnto x : H)‖ < ε / (3 * (K + 1)) := by
      intro k _
      have hbk := hblock_sum k
      rw [HasSum, SummationFilter.unconditional_filter,
        Metric.nhds_basis_ball.tendsto_right_iff] at hbk
      obtain ⟨Fk, hFk⟩ := Filter.eventually_atTop.mp (hbk (ε / (3 * (K + 1))) (by positivity))
      exact ⟨Fk, fun Gk hGk ↦ by simpa [dist_eq_norm] using hFk Gk hGk⟩
    choose Fk hFk using hfin_sets
    classical
    let S₀ : Finset Idx := (Finset.range K).sigma fun k ↦
      if hk : k ∈ Finset.range K then Fk k hk else ∅
    refine ⟨S₀, fun S hS ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    let S_in := S.filter (fun p ↦ p.1 < K)
    let S_out := S.filter (fun p ↦ ¬ p.1 < K)
    have hS_split : ∑ p ∈ S, u p = (∑ p ∈ S_in, u p) + (∑ p ∈ S_out, u p) :=
      (Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 < K) u).symm
    let fiberIn (k : ℕ) : Finset (s k) :=
      (S_in.filter (fun p ↦ p.1 = k)).attach.image
        fun (p : {p ∈ S_in | p.1 = k}) ↦ (Finset.mem_filter.mp p.2).2 ▸ p.1.2
    have hSin_eq : ∑ p ∈ S_in, u p = ∑ k ∈ Finset.range K, ∑ i ∈ fiberIn k, u ⟨k, i⟩ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) (t := Finset.range K)
        (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) u]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_attach (S_in.filter (fun p ↦ p.1 = k)) u]
      refine Finset.sum_bij
        (fun (p : {p ∈ S_in | p.1 = k}) _ ↦ (Finset.mem_filter.mp p.2).2 ▸ p.1.2)
        (fun p hp ↦ Finset.mem_image_of_mem _ hp) ?_ ?_ ?_
      · intro p₁ _ p₂ _ heq
        apply Subtype.ext
        have h1 : p₁.1.1 = k := (Finset.mem_filter.mp p₁.2).2
        have h2 : p₂.1.1 = k := (Finset.mem_filter.mp p₂.2).2
        rcases p₁ with ⟨⟨k₁, i₁⟩, hp₁⟩
        rcases p₂ with ⟨⟨k₂, i₂⟩, hp₂⟩
        dsimp at h1 h2 heq
        subst h1 h2
        simp only at heq
        subst heq
        rfl
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨p, hp, rfl⟩
      · intro p _
        have h1 : p.1.1 = k := (Finset.mem_filter.mp p.2).2
        rcases p with ⟨⟨k₁, i₁⟩, hp₁⟩
        dsimp at h1
        subst h1
        rfl
    have hSin_err : ‖(∑ p ∈ S_in, u p) -
        ∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)‖ < ε / 3 := by
      rw [hSin_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range K, ((∑ i ∈ fiberIn k, u ⟨k, i⟩) -
              ((V k).orthogonalProjectionOnto x : H))‖
          ≤ ∑ k ∈ Finset.range K, ‖(∑ i ∈ fiberIn k, u ⟨k, i⟩) -
              ((V k).orthogonalProjectionOnto x : H)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range K, (ε / (3 * (K + 1))) := by
            refine Finset.sum_le_sum fun k hk ↦ le_of_lt (hFk k hk (fiberIn k) fun i hi ↦ ?_)
            have hmem_filt : (⟨k, i⟩ : Idx) ∈ S_in.filter (fun p ↦ p.1 = k) := by
              refine Finset.mem_filter.mpr ⟨?_, rfl⟩
              refine Finset.mem_filter.mpr ⟨hS ?_, Finset.mem_range.mp hk⟩
              refine Finset.mem_sigma.mpr ⟨hk, ?_⟩
              rw [dite_eq_left hk]
              exact hi
            exact Finset.mem_image.mpr ⟨⟨⟨k, i⟩, hmem_filt⟩, Finset.mem_attach _ _, by simp⟩
        _ = (K : ℝ) * (ε / (3 * (K + 1))) := by simp
        _ < ε / 3 := by
            have hKpos : (0 : ℝ) < K + 1 := by positivity
            have hlt : (K : ℝ) < K + 1 := lt_add_one _
            calc (K : ℝ) * (ε / (3 * (K + 1)))
                < (K + 1 : ℝ) * (ε / (3 * (K + 1))) :=
                  mul_lt_mul_of_pos_right hlt (by positivity)
              _ = ε / 3 := by field_simp [hKpos.ne']
    let M := (S_out.image Sigma.fst).sup id + K + 1
    let fiberOut (k : ℕ) : Finset (s k) :=
      (S_out.filter (fun p ↦ p.1 = k)).attach.image
        fun (p : {p ∈ S_out | p.1 = k}) ↦ (Finset.mem_filter.mp p.2).2 ▸ p.1.2
    have hSout_eq : ∑ p ∈ S_out, u p = ∑ k ∈ Finset.Ico K M, ∑ i ∈ fiberOut k, u ⟨k, i⟩ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) (t := Finset.Ico K M) ?_ u]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_attach (S_out.filter (fun p ↦ p.1 = k)) u]
        refine Finset.sum_bij
          (fun (p : {p ∈ S_out | p.1 = k}) _ ↦ (Finset.mem_filter.mp p.2).2 ▸ p.1.2)
          (fun p hp ↦ Finset.mem_image_of_mem _ hp) ?_ ?_ ?_
        · intro p₁ _ p₂ _ heq
          apply Subtype.ext
          have h1 : p₁.1.1 = k := (Finset.mem_filter.mp p₁.2).2
          have h2 : p₂.1.1 = k := (Finset.mem_filter.mp p₂.2).2
          rcases p₁ with ⟨⟨k₁, i₁⟩, hp₁⟩
          rcases p₂ with ⟨⟨k₂, i₂⟩, hp₂⟩
          dsimp at h1 h2 heq
          subst h1 h2
          simp only at heq
          subst heq
          rfl
        · intro i hi
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
          exact ⟨p, hp, rfl⟩
        · intro p _
          have h1 : p.1.1 = k := (Finset.mem_filter.mp p.2).2
          rcases p with ⟨⟨k₁, i₁⟩, hp₁⟩
          dsimp at h1
          subst h1
          rfl
      · intro p hp
        refine Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp hp).2, ?_⟩
        have hle : p.1 ≤ (S_out.image Sigma.fst).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)
        omega
    have hSout_norm : ‖∑ p ∈ S_out, u p‖ < ε / 3 := by
      rw [hSout_eq]
      have horth_out : Pairwise (fun j k : ℕ ↦
          ⟪∑ i ∈ fiberOut j, u ⟨j, i⟩, ∑ i ∈ fiberOut k, u ⟨k, i⟩⟫_ℂ = 0) := by
        intro j k hjk
        refine dyadicBlock_pairwise_orthogonal A hA hjk _ (Submodule.sum_mem _ fun i _ ↦ ?_)
          _ (Submodule.sum_mem _ fun i _ ↦ ?_)
        · rw [hu_eq j i]
          exact Submodule.smul_mem _ _
            (apply_mem_range_realSpectralPVM_proj hA measurableSet_Ioc (b j i).2)
        · rw [hu_eq k i]
          exact Submodule.smul_mem _ _
            (apply_mem_range_realSpectralPVM_proj hA measurableSet_Ioc (b k i).2)
      have hsq : ‖∑ k ∈ Finset.Ico K M, ∑ i ∈ fiberOut k, u ⟨k, i⟩‖ ^ 2 < (ε / 3) ^ 2 := by
        rw [norm_sum_sq_of_pairwise_inner_eq_zero _ _ fun i _ j _ hij ↦ horth_out hij]
        calc ∑ k ∈ Finset.Ico K M, ‖∑ i ∈ fiberOut k, u ⟨k, i⟩‖ ^ 2
            ≤ ∑ k ∈ Finset.Ico K M, 4 * ‖(V k).orthogonalProjectionOnto x‖ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hblock_bound k _
          _ = 4 * ∑ k ∈ Finset.Ico K M, ‖(V k).orthogonalProjectionOnto x‖ ^ 2 := by
              rw [Finset.mul_sum]
          _ < 4 * (ε / 6) ^ 2 := mul_lt_mul_of_pos_left (hK_tail M (by omega)) (by norm_num)
          _ = (ε / 3) ^ 2 := by ring
      nlinarith [norm_nonneg (∑ k ∈ Finset.Ico K M, ∑ i ∈ fiberOut k, u ⟨k, i⟩)]
    calc ‖(∑ p ∈ S, u p) - x‖
        = ‖((∑ p ∈ S_in, u p) - ∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)) +
            ((∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)) - x) +
            (∑ p ∈ S_out, u p)‖ := by rw [hS_split]; abel_nf
      _ ≤ ‖((∑ p ∈ S_in, u p) - ∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)) +
            ((∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)) - x)‖ +
            ‖∑ p ∈ S_out, u p‖ := norm_add_le _ _
      _ ≤ ‖(∑ p ∈ S_in, u p) - ∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)‖ +
            ‖(∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)) - x‖ +
            ‖∑ p ∈ S_out, u p‖ := by
          have htri := norm_add_le
            ((∑ p ∈ S_in, u p) - ∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H))
            ((∑ k ∈ Finset.range K, ((V k).orthogonalProjectionOnto x : H)) - x)
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let b_schauder : SchauderBasis ℂ H :=
    { basis := fun n ↦ A (e n)
      coord := coord
      ortho := fun i j ↦ by
        simp only [hortho_coord i j, Pi.single_apply]
        split_ifs <;> rfl
      expansion := fun x ↦ by
        rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
        exact (hexp x).tendsto_sum_nat }
  rw [isSchauderOperator_iff]
  exact ⟨e, b_schauder, fun _ ↦ rfl⟩

/-- On a separable infinite-dimensional complex Hilbert space `H`, every injective operator
`T : H →L[ℂ] H` with dense range is a Schauder operator. -/
theorem isSchauderOperator_of_injective_denseRange [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hinj : Function.Injective T) (hdense : DenseRange T) :
    IsSchauderOperator T := by
  have hW : IsUnit T.polarFactor :=
    Unitary.isUnit_coe (U := ⟨T.polarFactor,
      polarFactor_mem_unitary_of_injective_denseRange hinj hdense⟩)
  have hmod_schauder : IsSchauderOperator T.modulus :=
    isSchauderOperator_of_positive_injective hinf T.isSelfAdjoint_modulus
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr T.isPositive_modulus)
      (injective_modulus_of_injective hinj)
  have hdecomp : T = T.polarFactor ∘L T.modulus := by
    ext x
    exact (T.polarFactor_modulus_apply x).symm
  rw [hdecomp]
  exact hmod_schauder.comp_of_isUnit hW

/-- **Theorem 2.1**: On a separable infinite-dimensional complex
Hilbert space `H`, `T : H →L[ℂ] H` is a Schauder operator if and only if `T` is injective and has
dense range. -/
theorem isSchauderOperator_iff_injective_and_denseRange [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    IsSchauderOperator T ↔ Function.Injective T ∧ DenseRange T :=
  ⟨IsSchauderOperator.injective_and_denseRange,
   fun ⟨hinj, hdense⟩ ↦ isSchauderOperator_of_injective_denseRange hinf hinj hdense⟩

/-- **Claim in Section 3.1**: If `A : H →L[ℂ] H` is self-adjoint on a separable
infinite-dimensional complex Hilbert space `H` and `U : H →L[ℂ] H` is a bounded operator such that
both `U ∘L A` and `A ∘L U†` have empty point spectrum, then `σ_S(U ∘L A) = ∅`. -/
theorem schauderSpectrum_eq_empty_of_pointSpectrum_empty [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) {A U : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hp1 : (U ∘L A).pointSpectrum ℂ = ∅) (hp2 : (A ∘L U†).pointSpectrum ℂ = ∅) :
    schauderSpectrum (U ∘L A) = ∅ := by
  ext μ
  simp only [mem_schauderSpectrum_iff, mem_empty_iff_false, iff_false, not_not]
  rw [isSchauderOperator_iff_injective_and_denseRange hinf]
  refine ⟨?_, ?_⟩
  · rw [injective_sub_smul_iff_not_mem_pointSpectrum, hp1]
    exact Set.notMem_empty μ
  · rw [denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint]
    have hadj : (U ∘L A)† = A ∘L U† := by
      rw [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq]
    rw [hadj, hp2]
    exact Set.notMem_empty (star μ)

end CompleteCharacterization

end CharacterizationAndOrthogonalBlocks

end

end Papers.arxiv_1204_4232

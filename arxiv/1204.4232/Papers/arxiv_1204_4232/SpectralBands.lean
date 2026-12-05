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

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1204_4232.Basic

import Papers.arxiv_1204_4232.BilateralBlocks
import Papers.arxiv_1204_4232.SpectralHelpers

/-!
# Spectral PVM Subspace Helpers, Band Splitting, and Orthogonal Block Gluing

This module collects the spectral projection-valued measure (PVM) subspace toolkit used in
Section 3.4 of Cao, Tian, and Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*,
`arXiv:1204.4232v1`):

- Spectral subspaces `specSub` (`((T.realSpectralPVM hT).proj B hB).range`) and invariant-subspace
  restrictions `restrictSA`.
- Closedness of lifted submodules and orthogonal sums, invertibility from lower norm bounds, and
  spectral inclusions for `restrictSA`.
- Infinite-dimensionality splitting of continuous spectral bands (`exists_split_infDim_Ioo`) and
  orthogonal block gluing for empty left- and right-shifted point spectra
  (`glue_orthogonal_blocks_empty_pointSpectrum`).

## Main declarations

- `Papers.arxiv_1204_4232.specSub`, `Papers.arxiv_1204_4232.specSub_def`,
  `Papers.arxiv_1204_4232.isClosed_specSub`: PVM spectral subspaces and closedness.
- `Papers.arxiv_1204_4232.restrictSA`, `Papers.arxiv_1204_4232.restrictSA_apply`,
  `Papers.arxiv_1204_4232.isSelfAdjoint_restrictSA`: invariant-subspace restriction.
- `Papers.arxiv_1204_4232.spectrum_restrictSA_subset_of_orthogonal_inv`,
  `Papers.arxiv_1204_4232.spectrum_restrictSA_subset_of_norm_ge`: spectral localization on
  invariant subspaces.
- `Papers.arxiv_1204_4232.exists_subinterval_infDim_left`,
  `Papers.arxiv_1204_4232.exists_subinterval_infDim_right`,
  `Papers.arxiv_1204_4232.exists_split_infDim_Ioo`: splitting infinite-dimensional spectral bands.
- `Papers.arxiv_1204_4232.glue_orthogonal_blocks_empty_pointSpectrum`: gluing block permutation
  unitary spreads with empty shifted point spectra.

## Source correspondence

- `main.tex` (Section 3.4, lines 867--1092).

-/

namespace Papers.arxiv_1204_4232

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section SpectralPVMSubspaceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Restriction of a bounded operator `T` to an invariant submodule `W`. -/
noncomputable def restrictSA (T : E →L[ℂ] E)
    (W : Submodule ℂ E) (hWinv : ∀ x ∈ W, T x ∈ W) : W →L[ℂ] W where
  toFun v := ⟨T v.1, hWinv v.1 v.2⟩
  map_add' u v := Subtype.ext (map_add T u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul T c u.1)
  cont := (T.continuous.comp continuous_subtype_val).subtype_mk _

/-- Application formula for `restrictSA`. -/
@[simp]
theorem restrictSA_apply (T : E →L[ℂ] E)
    (W : Submodule ℂ E) (hWinv : ∀ x ∈ W, T x ∈ W) (v : W) :
    (restrictSA T W hWinv v : E) = T v.1 := by
  rfl

/-- Mapping a closed submodule `M` of a complete subspace `H₁` into `E` yields a closed submodule
of `E`. -/
lemma isClosed_map_subtype {H₁ : Submodule ℂ E} [CompleteSpace H₁]
    {M : Submodule ℂ H₁} (hM : IsClosed (M : Set H₁)) :
    IsClosed ((M.map H₁.subtype : Submodule ℂ E) : Set E) := by
  have : CompleteSpace M := hM.completeSpace_coe
  have hisom : Isometry (fun v : M ↦ (v.1 : E)) := isometry_subtype_coe.comp isometry_subtype_coe
  have hrange : ((M.map H₁.subtype : Submodule ℂ E) : Set E) =
      Set.range (fun v : M ↦ (v.1 : E)) := by ext x; simp
  rw [hrange]; exact hisom.isClosedEmbedding.isClosed_range

/-- A finite-dimensional invariant submodule of an operator with empty point spectrum is trivial. -/
lemma submodule_eq_bot_of_finiteDimensional_of_pointSpectrum_empty
    {T : E →L[ℂ] E} (hp : T.pointSpectrum ℂ = ∅)
    (W : Submodule ℂ E) (hWinv : ∀ x ∈ W, T x ∈ W) (hfin : FiniteDimensional ℂ W) :
    W = ⊥ := by
  by_contra hne
  have hnt : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  let TW : W →L[ℂ] W := restrictSA T W hWinv
  obtain ⟨μ, hμ⟩ := spectrum.nonempty TW
  rw [spectrum.mem_iff] at hμ
  have hker_ne : ((algebraMap ℂ (W →ₗ[ℂ] W)) μ - (TW : W →ₗ[ℂ] W)).ker ≠ ⊥ := by
    intro hker0; apply hμ
    obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker0
    refine ⟨⟨⟨u.1, LinearMap.continuous_of_finiteDimensional _⟩,
      ⟨u.inv, LinearMap.continuous_of_finiteDimensional _⟩,
      ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun u.val_inv x,
      ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun u.inv_val x⟩,
      ContinuousLinearMap.coe_injective hu⟩
  obtain ⟨w, hwker, hwne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  have hwspec : T w.1 = μ • w.1 := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hwker
    simpa [TW, restrictSA] using (Subtype.ext_iff.mp hwker).symm
  have hμp : μ ∈ T.pointSpectrum ℂ :=
    mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨w.1, Subtype.coe_ne_coe.mpr hwne, hwspec⟩
  rw [hp] at hμp; exact Set.notMem_empty μ hμp

/-- If `W` and `Wᗮ` are both `T`-invariant and `W` is complete, then the spectrum of `restrictSA`
on `W` is contained in the spectrum of `T`. -/
lemma spectrum_restrictSA_subset_of_orthogonal_inv {T : E →L[ℂ] E}
    (W : Submodule ℂ E) [CompleteSpace W]
    (hWinv : ∀ w ∈ W, T w ∈ W) (hWinv_orth : ∀ v ∈ Wᗮ, T v ∈ Wᗮ) :
    spectrum ℂ (restrictSA T W hWinv) ⊆ spectrum ℂ T := by
  intro z hz; by_contra hnotT; rw [spectrum.notMem_iff] at hnotT; obtain ⟨u, hu⟩ := hnotT
  have hu_eq : (↑u : E →L[ℂ] E) = z • (1 : E →L[ℂ] E) - T := by
    simpa [Algebra.algebraMap_eq_smul_one] using hu
  have hinv_W : ∀ x ∈ W, (↑u⁻¹ : E →L[ℂ] E) x ∈ W := by
    intro x hx
    obtain ⟨w, hw, v, hv, hwv⟩ := W.exists_add_mem_mem_orthogonal ((↑u⁻¹ : E →L[ℂ] E) x)
    have hx_eq : x = (z • (1 : E →L[ℂ] E) - T) w + (z • (1 : E →L[ℂ] E) - T) v := by
      have h1 : (↑u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) x) = x := by
        change ((u * u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) x = x; simp
      rw [← h1, hu_eq, hwv, map_add]
    have hTw : (z • (1 : E →L[ℂ] E) - T) w ∈ W := W.sub_mem (W.smul_mem _ hw) (hWinv w hw)
    have hTv : (z • (1 : E →L[ℂ] E) - T) v ∈ Wᗮ :=
      Wᗮ.sub_mem (Wᗮ.smul_mem _ hv) (hWinv_orth v hv)
    have hTv0 : (z • (1 : E →L[ℂ] E) - T) v = 0 := by
      have hmem : (z • (1 : E →L[ℂ] E) - T) v ∈ W ⊓ Wᗮ :=
        ⟨by rw [show (z • (1 : E →L[ℂ] E) - T) v = x - (z • (1 : E →L[ℂ] E) - T) w from
          eq_sub_of_add_eq ((add_comm _ _).trans hx_eq.symm)]; exact W.sub_mem hx hTw, hTv⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    have hv0 : v = 0 := by
      have h1 : (↑u⁻¹ : E →L[ℂ] E) ((↑u : E →L[ℂ] E) v) = v := by
        change ((u⁻¹ * u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) v = v; simp
      rw [← h1, hu_eq, hTv0, map_zero]
    rw [hwv, hv0, add_zero]; exact hw
  apply hz; rw [resolventSet]
  let uW : W →L[ℂ] W := restrictSA (↑u⁻¹ : E →L[ℂ] E) W hinv_W
  refine ⟨⟨algebraMap ℂ (W →L[ℂ] W) z - restrictSA T W hWinv, uW, ?_, ?_⟩, rfl⟩
  · ext y
    have h1 : (↑u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) y.1) = y.1 := by
      change ((u * u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y.1 = y.1; simp
    rw [hu_eq] at h1; simpa [Algebra.algebraMap_eq_smul_one, uW, restrictSA] using h1
  · ext y
    have h1 : (↑u⁻¹ : E →L[ℂ] E) ((↑u : E →L[ℂ] E) y.1) = y.1 := by
      change ((u⁻¹ * u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y.1 = y.1; simp
    rw [hu_eq] at h1; simpa [Algebra.algebraMap_eq_smul_one, uW, restrictSA] using h1

section CompleteSpaceE

variable [CompleteSpace E]

/-- Spectral subspace associated with a measurable subset `B ⊆ ℝ` via the real spectral PVM
of a self-adjoint operator `T`. -/
noncomputable def specSub (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (B : Set ℝ) (hB : MeasurableSet B) : Submodule ℂ E :=
  ((T.realSpectralPVM hT).proj B hB).range

/-- Definitional characterization of `specSub`. -/
lemma specSub_def (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (B : Set ℝ) (hB : MeasurableSet B) :
    specSub T hT B hB = ((T.realSpectralPVM hT).proj B hB).range := by
  rfl

/-- Every spectral subspace `specSub T hT B hB` is closed in `E`. -/
lemma isClosed_specSub (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (B : Set ℝ) (hB : MeasurableSet B) : IsClosed (specSub T hT B hB : Set E) := by
  have heq : (specSub T hT B hB : Set E) = {x : E | (T.realSpectralPVM hT).proj B hB x = x} := by
    ext x; exact (T.realSpectralPVM hT).mem_range_proj_iff hB x
  rw [heq]; exact isClosed_eq ((T.realSpectralPVM hT).proj B hB).continuous continuous_id

/-- The restriction of a self-adjoint operator `T` to a closed invariant submodule `W` is
self-adjoint. -/
lemma isSelfAdjoint_restrictSA {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (W : Submodule ℂ E) (hW : IsClosed (W : Set E)) (hWinv : ∀ x ∈ W, T x ∈ W) :
    IsSelfAdjoint (restrictSA T W hWinv) := by
  have : CompleteSpace W := hW.completeSpace_coe
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v; change ⟪T u.1, v.1⟫_ℂ = ⟪u.1, T v.1⟫_ℂ; exact hT.isSymmetric u.1 v.1

/-- The sum `K ⊔ M` of two closed pairwise orthogonal submodules of a Hilbert space is closed. -/
lemma isClosed_sup_of_orthogonal {K M : Submodule ℂ E}
    (hK : IsClosed (K : Set E)) (hM : IsClosed (M : Set E))
    (horth : ∀ u ∈ K, ∀ v ∈ M, ⟪u, v⟫_ℂ = 0) :
    IsClosed ((K ⊔ M : Submodule ℂ E) : Set E) := by
  rw [← isSeqClosed_iff_isClosed]; intro u x hu hx
  choose a ha b hb hab using fun k ↦ Submodule.mem_sup.mp (hu k)
  have hnorm_sq : ∀ i j : ℕ, ‖a i - a j‖ ^ 2 + ‖b i - b j‖ ^ 2 = ‖u i - u j‖ ^ 2 := fun i j ↦ by
    have hdiff : u i - u j = (a i - a j) + (b i - b j) := by rw [← hab i, ← hab j]; abel
    rw [hdiff]; simp only [sq]
    exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (horth _ (K.sub_mem (ha i) (ha j)) _ (M.sub_mem (hb i) (hb j)))).symm
  have hcauchy_a : CauchySeq a := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have h1 := hN i hi j hj; rw [dist_eq_norm] at h1 ⊢; have := hnorm_sq i j
    nlinarith [norm_nonneg (a i - a j), norm_nonneg (b i - b j), norm_nonneg (u i - u j)]
  have hcauchy_b : CauchySeq b := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have h1 := hN i hi j hj; rw [dist_eq_norm] at h1 ⊢; have := hnorm_sq i j
    nlinarith [norm_nonneg (a i - a j), norm_nonneg (b i - b j), norm_nonneg (u i - u j)]
  obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hcauchy_a
  obtain ⟨b₀, hb₀⟩ := cauchySeq_tendsto_of_complete hcauchy_b
  rw [tendsto_nhds_unique hx ((ha₀.add hb₀).congr fun k ↦ hab k)]
  exact Submodule.add_mem_sup
    (hK.mem_of_tendsto ha₀ (Filter.Eventually.of_forall ha))
    (hM.mem_of_tendsto hb₀ (Filter.Eventually.of_forall hb))

/-- A self-adjoint operator bounded below by `δ > 0` on a Hilbert space is invertible. -/
lemma isSelfAdjoint_invertible_of_norm_ge {S : E →L[ℂ] E} (hS : IsSelfAdjoint S)
    {δ : ℝ} (hδ : 0 < δ) (hge : ∀ x : E, δ * ‖x‖ ≤ ‖S x‖) : IsUnit S := by
  have hker : LinearMap.ker (S : E →ₗ[ℂ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    change S x = 0 at hx; have h1 := hge x; rw [hx, norm_zero] at h1
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hδ)
  have hdense : DenseRange S :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hS).mpr fun h0 ↦ by
      obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists_ne_zero.mp h0
      rw [zero_smul] at hx; exact hx0 (LinearMap.ker_eq_bot.mp hker (by simpa using hx))
  have hclosed : IsClosed (Set.range S) := by
    rw [← isSeqClosed_iff_isClosed]; intro u y hu hy
    choose x hx using hu
    have hcauchy : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn; rw [dist_eq_norm, ← hx m, ← hx n, ← map_sub] at h1
      rw [dist_eq_norm]; exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (hge _) h1) hδ.le
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨x₀, tendsto_nhds_unique ((S.continuous.tendsto x₀).comp hx₀)
      (hy.congr fun m ↦ (hx m).symm)⟩
  have hrange : LinearMap.range (S : E →ₗ[ℂ] E) = ⊤ := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
    have hy : y ∈ Set.range S := by rw [← hclosed.closure_eq, hdense.closure_eq]; trivial
    exact hy
  exact ⟨(ContinuousLinearEquiv.ofBijective S hker hrange).toUnit, rfl⟩

/-- If a spectral projection vanishes, the corresponding spectral subspace is `⊥`. -/
lemma specSub_eq_bot_of_proj_eq_zero {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {B : Set ℝ} {hB : MeasurableSet B} (h0 : (T.realSpectralPVM hT).proj B hB = 0) :
    specSub T hT B hB = ⊥ := by
  ext x; simp only [specSub, LinearMap.mem_range, h0, Submodule.mem_bot]
  exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hx ↦ ⟨0, hx.symm⟩⟩

/-- The spectral subspace of the empty set is `⊥`. -/
lemma specSub_eq_bot_of_eq_empty {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {B : Set ℝ} {hB : MeasurableSet B} (hempty : B = ∅) :
    specSub T hT B hB = ⊥ := by
  refine specSub_eq_bot_of_proj_eq_zero hT ?_
  rw [(T.realSpectralPVM hT).proj_congr hempty hB MeasurableSet.empty,
    (T.realSpectralPVM hT).proj_empty]

/-- If `T` is self-adjoint with empty point spectrum and `specSub T hT B hB` is finite-dimensional,
then its spectral projection vanishes. -/
lemma realSpectralPVM_proj_eq_zero_of_finiteDimensional
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (hp : T.pointSpectrum ℂ = ∅)
    {B : Set ℝ} (hB : MeasurableSet B) (hfin : FiniteDimensional ℂ (specSub T hT B hB)) :
    (T.realSpectralPVM hT).proj B hB = 0 := by
  have hbot := submodule_eq_bot_of_finiteDimensional_of_pointSpectrum_empty hp
    (specSub T hT B hB) (fun _ hx ↦ apply_mem_range_realSpectralPVM_proj hT hB hx) hfin
  ext x
  have hmem : (T.realSpectralPVM hT).proj B hB x ∈ specSub T hT B hB :=
    LinearMap.mem_range_self _ x
  rw [hbot, Submodule.mem_bot] at hmem; exact hmem

/-- If `spectrum ℂ T ⊆ Complex.ofReal '' B`, then the real spectral projection on `B` is `id`. -/
lemma realSpectralPVM_proj_eq_id_of_spectrum_subset
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {B : Set ℝ} (hB : MeasurableSet B)
    (hspec : spectrum ℂ T ⊆ Complex.ofReal '' B) :
    (T.realSpectralPVM hT).proj B hB = ContinuousLinearMap.id ℂ E := by
  have := hT.isStarNormal
  let U : Set (spectrum ℂ T) := (fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' Bᶜ
  have hUempty : U = ∅ := by
    ext z
    simp only [U, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    obtain ⟨r, hrB, hrz⟩ := hspec z.2
    have hre : (z : ℂ).re = r := by rw [← hrz, Complex.ofReal_re]
    rwa [hre]
  have hmeas : MeasurableSet ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' Bᶜ) :=
    (Complex.continuous_re.measurable.comp measurable_subtype_coe) hB.compl
  have hcompl0 : (T.realSpectralPVM hT).proj Bᶜ hB.compl = 0 := by
    rw [ContinuousLinearMap.realSpectralPVM_proj,
      T.spectralPVM.proj_congr hUempty hmeas MeasurableSet.empty]
    exact (T.spectralPVM_proj_eq_zero_iff isOpen_empty).mpr rfl
  have hcompl := (T.realSpectralPVM hT).proj_compl B hB
  rw [hcompl0, eq_comm, sub_eq_zero] at hcompl; exact hcompl.symm

/-- For a self-adjoint operator with empty point spectrum, every singleton spectral projection
vanishes. -/
lemma realSpectralPVM_proj_singleton_eq_zero {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hp : T.pointSpectrum ℂ = ∅) (c : ℝ) :
    (T.realSpectralPVM hT).proj {c} (measurableSet_singleton c) = 0 := by
  refine realSpectralPVM_proj_eq_zero_of_finiteDimensional hT hp (measurableSet_singleton c) ?_
  have hker_eq := ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton T hT c
  have hker : LinearMap.ker ((T - (c : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv; by_contra hv0
    have hc_mem : (c : ℂ) ∈ T.pointSpectrum ℂ :=
      mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨v, hv0, sub_eq_zero.mp hv⟩
    rw [hp] at hc_mem; exact Set.notMem_empty _ hc_mem
  have hfin_ker : FiniteDimensional ℂ
      (LinearMap.ker ((T - (c : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by
    rw [hker]; infer_instance
  exact (show specSub T hT {c} (measurableSet_singleton c) =
    LinearMap.ker ((T - (c : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E) from
      hker_eq.symm) ▸ hfin_ker

/-- If the spectral projections of `T` (with empty point spectrum) vanish on `(a, c)` and `(c, b)`,
then the projection on `(a, b)` also vanishes. -/
lemma realSpectralPVM_proj_Ioo_eq_zero_of_left_right {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hp : T.pointSpectrum ℂ = ∅) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hL : (T.realSpectralPVM hT).proj (Set.Ioo a c) measurableSet_Ioo = 0)
    (hR : (T.realSpectralPVM hT).proj (Set.Ioo c b) measurableSet_Ioo = 0) :
    (T.realSpectralPVM hT).proj (Set.Ioo a b) measurableSet_Ioo = 0 := by
  have hunion : Set.Ioo a c ∪ ({c} ∪ Set.Ioo c b) = Set.Ioo a b := by
    ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    refine ⟨by rintro (⟨h1, _⟩ | rfl | ⟨_, h2⟩) <;> refine ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    rcases lt_trichotomy t c with hlt | rfl | hgt
    · exact Or.inl ⟨h1, hlt⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hgt, h2⟩)
  have hdisj : Disjoint (Set.Ioo a c) ({c} ∪ Set.Ioo c b) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff] at ht1 ht2
      rcases ht2 with rfl | ⟨_, _⟩ <;> linarith [ht1.2]
  rw [← (T.realSpectralPVM hT).proj_congr hunion
    (measurableSet_Ioo.union ((measurableSet_singleton c).union measurableSet_Ioo))
    measurableSet_Ioo,
    (T.realSpectralPVM hT).proj_union measurableSet_Ioo
      ((measurableSet_singleton c).union measurableSet_Ioo) hdisj,
    (T.realSpectralPVM hT).proj_union (measurableSet_singleton c) measurableSet_Ioo (by simp),
    hL, realSpectralPVM_proj_singleton_eq_zero hT hp c, hR, add_zero, add_zero]

/-- Removing a single point `c` from a measurable set `B` does not change the spectral projection
of a self-adjoint operator with empty point spectrum. -/
lemma realSpectralPVM_proj_diff_singleton {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hp : T.pointSpectrum ℂ = ∅) {B : Set ℝ} (hB : MeasurableSet B) (c : ℝ) :
    (T.realSpectralPVM hT).proj (B \ {c}) (hB.diff (measurableSet_singleton c)) =
      (T.realSpectralPVM hT).proj B hB := by
  have hB_eq : (B \ {c}) ∪ (B ∩ {c}) = B := Set.sdiff_union_inter B {c}
  have h0 :
      (T.realSpectralPVM hT).proj (B ∩ {c}) (hB.inter (measurableSet_singleton c)) = 0 := by
    refine realSpectralPVM_proj_eq_zero_of_finiteDimensional hT hp _ ?_
    have hfin_c : FiniteDimensional ℂ (specSub T hT {c} (measurableSet_singleton c)) := by
      rw [specSub_eq_bot_of_proj_eq_zero hT (realSpectralPVM_proj_singleton_eq_zero hT hp c)]
      infer_instance
    exact @Submodule.finiteDimensional_of_le ℂ E _ _ _ _ _ hfin_c
      ((T.realSpectralPVM hT).range_proj_mono Set.inter_subset_right _ _)
  rw [← (T.realSpectralPVM hT).proj_congr hB_eq
    ((hB.diff (measurableSet_singleton c)).union (hB.inter (measurableSet_singleton c))) hB,
    (T.realSpectralPVM hT).proj_union (hB.diff (measurableSet_singleton c))
      (hB.inter (measurableSet_singleton c)) disjoint_sdiff_inter, h0, add_zero]

/-- Lower norm estimates away from `{r | P r}` localize the spectrum of `restrictSA` on a
complete invariant subspace `W` into `Complex.ofReal '' {r | P r}`. -/
lemma spectrum_restrictSA_subset_of_norm_ge {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (W : Submodule ℂ E) [CompleteSpace W] (hWinv : ∀ x ∈ W, T x ∈ W)
    {P : ℝ → Prop}
    (hge : ∀ r : ℝ, ¬ P r → ∃ δ > 0, ∀ x ∈ W, δ * ‖x‖ ≤ ‖(r : ℂ) • x - T x‖) :
    spectrum ℂ (restrictSA T W hWinv) ⊆ Complex.ofReal '' {r : ℝ | P r} := by
  have hW : IsClosed (W : Set E) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  let TW := restrictSA T W hWinv
  have hTW := isSelfAdjoint_restrictSA hT W hW hWinv
  intro z hz
  have hzr : ((z.re : ℝ) : ℂ) = z := (hTW.mem_spectrum_eq_re hz).symm
  refine ⟨z.re, ?_, hzr⟩
  by_contra hnotP
  obtain ⟨δ, hδ, hbound⟩ := hge z.re hnotP
  let S : W →L[ℂ] W := algebraMap ℂ (W →L[ℂ] W) z - TW
  have hS_sa : IsSelfAdjoint S := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    have hsym : ⟪TW u, v⟫_ℂ = ⟪u, TW v⟫_ℂ := hTW.isSymmetric u v
    have hconj : starRingEnd ℂ z = z := by rw [← hzr, Complex.conj_ofReal]
    change ⟪S u, v⟫_ℂ = ⟪u, S v⟫_ℂ
    simp only [S, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hconj, hsym]
  have hS_ge : ∀ v : W, δ * ‖v‖ ≤ ‖S v‖ := fun v ↦ by
    have hv := hbound v.1 v.2
    simpa [S, Algebra.algebraMap_eq_smul_one, TW, restrictSA, hzr] using hv
  exact hz (isSelfAdjoint_invertible_of_norm_ge hS_sa hδ hS_ge)

/-- An infinite-dimensional spectral band `specSub T hT (Ioo a b)` contains an
infinite-dimensional left subband `specSub T hT (Ioo a c)` with `c ∈ (a, b)`. -/
lemma exists_subinterval_infDim_left {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hp : T.pointSpectrum ℂ = ∅) {a b : ℝ} (hab : a < b)
    (hinf : ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo a b) measurableSet_Ioo)) :
    ∃ c ∈ Set.Ioo a b,
      ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo a c) measurableSet_Ioo) := by
  by_contra hall; push Not at hall
  let s : ℕ → Set ℝ := fun n ↦ Set.Ioo a (b - (b - a) / (n + 2))
  have hs_zero : ∀ n : ℕ, (T.realSpectralPVM hT).proj (s n) measurableSet_Ioo = 0 := fun n ↦ by
    have : (b - a) / (n + 2) < b - a := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have : 0 < (b - a) / (n + 2) := by positivity
    exact realSpectralPVM_proj_eq_zero_of_finiteDimensional hT hp measurableSet_Ioo
      (hall _ ⟨by linarith, by linarith⟩)
  have hunion : (⋃ n : ℕ, s n) = Set.Ioo a b := by
    ext t; simp only [s, Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le h2 (sub_le_self _ (by positivity))⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (b - t))
    have h1' : b - a < (n : ℝ) * (b - t) := (div_lt_iff₀ (sub_pos.mpr h2)).mp hn
    have : (b - a) / (n + 2) < b - t := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact ⟨n, h1, by linarith⟩
  have hproj0 : (T.realSpectralPVM hT).proj (Set.Ioo a b) measurableSet_Ioo = 0 := by
    rw [← (T.realSpectralPVM hT).proj_congr hunion
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) measurableSet_Ioo]
    exact (T.realSpectralPVM hT).proj_iUnion_eq_zero s (fun _ ↦ measurableSet_Ioo) hs_zero
  apply hinf; rw [specSub_eq_bot_of_proj_eq_zero hT hproj0]; infer_instance

/-- An infinite-dimensional spectral band `specSub T hT (Ioo a b)` contains an
infinite-dimensional right subband `specSub T hT (Ioo c b)` with `c ∈ (a, b)`. -/
lemma exists_subinterval_infDim_right {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hp : T.pointSpectrum ℂ = ∅) {a b : ℝ} (hab : a < b)
    (hinf : ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo a b) measurableSet_Ioo)) :
    ∃ c ∈ Set.Ioo a b,
      ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo c b) measurableSet_Ioo) := by
  by_contra hall; push Not at hall
  let s : ℕ → Set ℝ := fun n ↦ Set.Ioo (a + (b - a) / (n + 2)) b
  have hs_zero : ∀ n : ℕ, (T.realSpectralPVM hT).proj (s n) measurableSet_Ioo = 0 := fun n ↦ by
    have : (b - a) / (n + 2) < b - a := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have : 0 < (b - a) / (n + 2) := by positivity
    exact realSpectralPVM_proj_eq_zero_of_finiteDimensional hT hp measurableSet_Ioo
      (hall _ ⟨by linarith, by linarith⟩)
  have hunion : (⋃ n : ℕ, s n) = Set.Ioo a b := by
    ext t; simp only [s, Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (t - a))
    have h1' : b - a < (n : ℝ) * (t - a) := (div_lt_iff₀ (sub_pos.mpr h1)).mp hn
    have : (b - a) / (n + 2) < t - a := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact ⟨n, by linarith, h2⟩
  have hproj0 : (T.realSpectralPVM hT).proj (Set.Ioo a b) measurableSet_Ioo = 0 := by
    rw [← (T.realSpectralPVM hT).proj_congr hunion
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) measurableSet_Ioo]
    exact (T.realSpectralPVM hT).proj_iUnion_eq_zero s (fun _ ↦ measurableSet_Ioo) hs_zero
  apply hinf; rw [specSub_eq_bot_of_proj_eq_zero hT hproj0]; infer_instance

/-- Every infinite-dimensional spectral band `specSub T hT (Ioo a b)` splits at some `c ∈ (a, b)`
into two infinite-dimensional subbands `specSub T hT (Ioo a c)` and `specSub T hT (Ico c b)`. -/
lemma exists_split_infDim_Ioo {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hp : T.pointSpectrum ℂ = ∅) {a b : ℝ} (hab : a < b)
    (hinf : ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo a b) measurableSet_Ioo)) :
    ∃ c ∈ Set.Ioo a b,
      ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo a c) measurableSet_Ioo) ∧
      ¬ FiniteDimensional ℂ (specSub T hT (Set.Ico c b) measurableSet_Ico) := by
  let S : Set ℝ :=
    {t ∈ Set.Icc a b | FiniteDimensional ℂ (specSub T hT (Set.Ioo a t) measurableSet_Ioo)}
  have haS : a ∈ S := ⟨Set.left_mem_Icc.mpr hab.le, by
    rw [specSub_eq_bot_of_eq_empty hT (Set.Ioo_self a)]; infer_instance⟩
  have hSbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let c : ℝ := sSup S
  have hac : a ≤ c := le_csSup hSbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun _ ht ↦ ht.1.2
  have hproj_ac : (T.realSpectralPVM hT).proj (Set.Ioo a c) measurableSet_Ioo = 0 := by
    rcases eq_or_lt_of_le hac with h_eq | hlt
    · exact ((T.realSpectralPVM hT).proj_congr (h_eq ▸ Set.Ioo_self a)
        measurableSet_Ioo MeasurableSet.empty).trans (T.realSpectralPVM hT).proj_empty
    · by_contra hne
      have hinf_ac : ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo a c) measurableSet_Ioo) :=
        fun hfin ↦ hne
          (realSpectralPVM_proj_eq_zero_of_finiteDimensional hT hp measurableSet_Ioo hfin)
      obtain ⟨d, hd, hinf_ad⟩ := exists_subinterval_infDim_left hT hp hlt hinf_ac
      obtain ⟨t, htS, hdt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hd.2
      exact hinf_ad (@Submodule.finiteDimensional_of_le ℂ E _ _ _ _ _ htS.2
        ((T.realSpectralPVM hT).range_proj_mono (Set.Ioo_subset_Ioo_right hdt.le)
          measurableSet_Ioo measurableSet_Ioo))
  have hcb_lt : c < b := by
    by_contra hge
    have hproj_ab := ((T.realSpectralPVM hT).proj_congr
      (congrArg (Set.Ioo a) (le_antisymm hcb (not_lt.mp hge)).symm)
      measurableSet_Ioo measurableSet_Ioo).trans hproj_ac
    apply hinf; rw [specSub_eq_bot_of_proj_eq_zero hT hproj_ab]; infer_instance
  have hinf_cb : ¬ FiniteDimensional ℂ (specSub T hT (Set.Ioo c b) measurableSet_Ioo) := by
    intro hfin_cb
    have hproj_cb :=
      realSpectralPVM_proj_eq_zero_of_finiteDimensional hT hp measurableSet_Ioo hfin_cb
    have hproj_ab : (T.realSpectralPVM hT).proj (Set.Ioo a b) measurableSet_Ioo = 0 := by
      rcases eq_or_lt_of_le hac with hac_eq | hac_lt
      · exact ((T.realSpectralPVM hT).proj_congr (congrArg (fun t ↦ Set.Ioo t b) hac_eq)
          measurableSet_Ioo measurableSet_Ioo).trans hproj_cb
      · exact realSpectralPVM_proj_Ioo_eq_zero_of_left_right hT hp hac_lt hcb_lt hproj_ac hproj_cb
    apply hinf; rw [specSub_eq_bot_of_proj_eq_zero hT hproj_ab]; infer_instance
  obtain ⟨c', hc', hinf_c'b_oo⟩ := exists_subinterval_infDim_right hT hp hcb_lt hinf_cb
  have hc'a : a < c' := lt_of_le_of_lt hac hc'.1
  refine ⟨c', ⟨hc'a, hc'.2⟩, fun hfin ↦ not_lt_of_ge
    (le_csSup hSbdd ⟨⟨hc'a.le, hc'.2.le⟩, hfin⟩) hc'.1, fun hfin ↦ ?_⟩
  exact hinf_c'b_oo (@Submodule.finiteDimensional_of_le ℂ E _ _ _ _ _ hfin
    ((T.realSpectralPVM hT).range_proj_mono Set.Ioo_subset_Ico_self
      measurableSet_Ioo measurableSet_Ico))

/-- Orthogonal block gluing for empty shifted point spectra: given a countable nonempty family of
pairwise orthogonal closed `T`-invariant subspaces `M i` with dense span and block permutation
unitaries `permOp (e_blk i) (σ_blk i)` eliminating the left- and right-shifted point spectra of
`restrictSA T (M i)`, there exist a global orthonormal basis `e` and bijection `σ` such that
`σ_p(permOp e σ ∘ T) = σ_p(T ∘ (permOp e σ)†) = ∅`. -/
lemma glue_orthogonal_blocks_empty_pointSpectrum
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {ι : Type*} [Countable ι] [Nonempty ι]
    (M : ι → Submodule ℂ E) (hM_closed : ∀ i, IsClosed (M i : Set E))
    (hM_orth : ∀ i j, i ≠ j → ∀ u ∈ M i, ∀ v ∈ M j, ⟪u, v⟫_ℂ = 0)
    (hM_dense : (⨆ i, M i).topologicalClosure = ⊤)
    (hM_inv : ∀ i, ∀ x ∈ M i, T x ∈ M i)
    (e_blk : ∀ i, HilbertBasis ℕ ℂ (M i)) (σ_blk : ι → ℕ ≃ ℕ)
    (hp_left : ∀ i,
      (permOp (e_blk i) (σ_blk i) ∘L restrictSA T (M i) (hM_inv i)).pointSpectrum ℂ = ∅)
    (hp_right : ∀ i,
      (restrictSA T (M i) (hM_inv i) ∘L (permOp (e_blk i) (σ_blk i))†).pointSpectrum ℂ = ∅) :
    ∃ (e : HilbertBasis ℕ ℂ E) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L T).pointSpectrum ℂ = ∅ ∧
      (T ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  have : ∀ i, CompleteSpace (M i) := fun i ↦ (hM_closed i).completeSpace_coe
  let σ_raw : (ι × ℕ) ≃ (ι × ℕ) :=
    { toFun := fun p ↦ (p.1, σ_blk p.1 p.2), invFun := fun p ↦ (p.1, (σ_blk p.1).symm p.2)
      left_inv := fun p ↦ Prod.ext rfl ((σ_blk p.1).symm_apply_apply p.2)
      right_inv := fun p ↦ Prod.ext rfl ((σ_blk p.1).apply_symm_apply p.2) }
  obtain ⟨e, σ, hU_basis⟩ :=
    exists_permOp_of_indexed_blocks M hM_orth hM_dense e_blk σ_raw
  let U : E →L[ℂ] E := permOp e σ
  have hU_unit : U ∈ unitary (E →L[ℂ] E) := permOp_mem_unitary e σ
  have hU_blk : ∀ (i : ι) (v : M i), U v.1 = ((permOp (e_blk i) (σ_blk i) v : M i) : E) := by
    intro i v
    let φ₁ : M i →L[ℂ] E := U.comp (M i).subtypeL
    let φ₂ : M i →L[ℂ] E := (M i).subtypeL.comp (permOp (e_blk i) (σ_blk i))
    have hagree : ∀ k : ℕ, φ₁ (e_blk i k) = φ₂ (e_blk i k) := fun k ↦ by
      change permOp e σ ((e_blk i k : M i) : E) =
        ((permOp (e_blk i) (σ_blk i) (e_blk i k) : M i) : E)
      rw [hU_basis, permOp_apply_basis]; rfl
    have hsum₁ := φ₁.hasSum ((e_blk i).hasSum_repr v)
    have hsum₂ := φ₂.hasSum ((e_blk i).hasSum_repr v)
    simp only [map_smul, hagree] at hsum₁ hsum₂; exact hsum₁.unique hsum₂
  have hUadj_blk : ∀ (i : ι) (v : M i),
      (U†) v.1 = ((((permOp (e_blk i) (σ_blk i))†) v : M i) : E) := by
    intro i v
    have hid_i : (permOp (e_blk i) (σ_blk i)) (((permOp (e_blk i) (σ_blk i))†) v) = v := by
      simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
        DFunLike.congr_fun (Unitary.mem_iff.mp (permOp_mem_unitary (e_blk i) (σ_blk i))).2 v
    have hadj_U : (U†) (U ((((permOp (e_blk i) (σ_blk i))†) v : M i) : E)) =
        ((((permOp (e_blk i) (σ_blk i))†) v : M i) : E) := by
      simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
        DFunLike.congr_fun (Unitary.mem_iff.mp hU_unit).1
          ((((permOp (e_blk i) (σ_blk i))†) v : M i) : E)
    rwa [hU_blk, hid_i] at hadj_U
  have hP_comm : ∀ (i : ι) (S : E →L[ℂ] E) (Si : M i →L[ℂ] M i),
      (∀ v : M i, S v.1 = (Si v).1) → (∀ v : M i, (S†) v.1 = ((Si†) v).1) →
      ∀ x : E, (M i).orthogonalProjectionOnto (S x) = Si ((M i).orthogonalProjectionOnto x) := by
    intro i S Si hS hSadj x
    apply Subtype.ext; rw [← hS ((M i).orthogonalProjectionOnto x)]
    exact orthogonalProjectionOnto_apply_eq_of_map_sub_orthogonal S
      (fun u hu ↦ by rw [hS ⟨u, hu⟩]; exact (Si ⟨u, hu⟩).2)
      (fun u hu ↦ by rw [hSadj ⟨u, hu⟩]; exact ((Si†) ⟨u, hu⟩).2) x
  have hAi_adj :
      ∀ (i : ι) (v : M i), (T†) v.1 = (((restrictSA T (M i) (hM_inv i))†) v).1 := fun i v ↦ by
    rw [hT.adjoint_eq, (isSelfAdjoint_restrictSA hT (M i) (hM_closed i) (hM_inv i)).adjoint_eq]
    rfl
  have hU_adj_i : ∀ (i : ι) (v : M i),
      ((U†)†) v.1 = (((permOp (e_blk i) (σ_blk i))††) v).1 := fun i v ↦ by
    rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]; exact hU_blk i v
  refine ⟨e, σ, ?_, ?_⟩
  · ext μ; simp only [mem_pointSpectrum_iff_exists_ne_zero, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro x hx0 hμx; apply hx0
    refine eq_zero_of_forall_orthogonalProjectionOnto_eq_zero M hM_dense fun i ↦ ?_
    have hproj_eq : (permOp (e_blk i) (σ_blk i) ∘L restrictSA T (M i) (hM_inv i))
        ((M i).orthogonalProjectionOnto x) = μ • ((M i).orthogonalProjectionOnto x) := by
      rw [ContinuousLinearMap.comp_apply,
        ← hP_comm i T (restrictSA T (M i) (hM_inv i)) (fun _ ↦ rfl) (hAi_adj i) x,
        ← hP_comm i U (permOp (e_blk i) (σ_blk i)) (hU_blk i) (hUadj_blk i) (T x)]
      change (M i).orthogonalProjectionOnto ((permOp e σ ∘L T) x) = _; rw [hμx, map_smul]
    have hnotμ := (Set.eq_empty_iff_forall_notMem.mp (hp_left i)) μ
    rw [mem_pointSpectrum_iff_exists_ne_zero, not_exists] at hnotμ
    by_contra hne0
    exact hnotμ ((M i).orthogonalProjectionOnto x) ⟨fun h ↦ hne0 (congrArg Subtype.val h), hproj_eq⟩
  · ext μ; simp only [mem_pointSpectrum_iff_exists_ne_zero, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro y hy0 hμy; apply hy0
    refine eq_zero_of_forall_orthogonalProjectionOnto_eq_zero M hM_dense fun i ↦ ?_
    have hproj_eq : (restrictSA T (M i) (hM_inv i) ∘L (permOp (e_blk i) (σ_blk i))†)
        ((M i).orthogonalProjectionOnto y) = μ • ((M i).orthogonalProjectionOnto y) := by
      rw [ContinuousLinearMap.comp_apply,
        ← hP_comm i (U†) ((permOp (e_blk i) (σ_blk i))†) (hUadj_blk i) (hU_adj_i i) y,
        ← hP_comm i T (restrictSA T (M i) (hM_inv i)) (fun _ ↦ rfl) (hAi_adj i) ((U†) y)]
      change (M i).orthogonalProjectionOnto ((T ∘L (permOp e σ)†) y) = _; rw [hμy, map_smul]
    have hnotμ := (Set.eq_empty_iff_forall_notMem.mp (hp_right i)) μ
    rw [mem_pointSpectrum_iff_exists_ne_zero, not_exists] at hnotμ
    by_contra hne0
    exact hnotμ ((M i).orthogonalProjectionOnto y) ⟨fun h ↦ hne0 (congrArg Subtype.val h), hproj_eq⟩

end CompleteSpaceE

end SpectralPVMSubspaceHelpers

end

end Papers.arxiv_1204_4232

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
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.SpectralHelpers
public import Papers.arxiv_1204_4232.UnitarySpreads

import Papers.arxiv_1204_4232.OrthogonalBlockSpreads
import Papers.arxiv_1204_4232.SchauderSpectrum
import Papers.arxiv_1204_4232.ZChainRecurrence
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Point-Spectrum Elimination When `0` Is the Unique Accumulation Point

Formalizes the first part of Section 3.3 of Cao, Tian, and Hou (*Schauder Bases and Operator
Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`): shared orthogonal-block and eigenspace
tools, Lemma 3.16, Corollary 3.17, and Lemma 3.18.

## Main declarations

- `pointSpectrum_eq_empty_of_orthogonal_blocks`, `exists_permOp_from_bilateralBlocks`,
  `exists_unitarySpread_from_bilateralBlocks`
- `inner_eq_zero_of_eigenvector`, `countable_pointSpectrum`, `isClosed_eigenspace`,
  `isSelfAdjoint_blockRestrict`, `iSup_eigenspace_topologicalClosure_eq_top_of_subset`,
  `nontrivial_of_not_finiteDimensional`, `pointSpectrum_bilateralShiftOp_smul_eq_empty`,
  `pointSpectrum_smul_adjoint_bilateralShiftOp_eq_empty`,
  `exists_ray_and_orth_complement_of_infiniteDimensional_eigenspace`
- `exists_permOp_empty_pointSpectrum_of_unique_accPt_zero`,
  `exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero` (Lemma 3.18)
- `exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero_finrank_one` (Lemma 3.16)
- `exists_unitarySpread_denseRange_sub_smul_of_unique_accPt_zero_finrank_one` (Corollary 3.17)

## Source correspondence

- `main.tex` (Section 3.3, lines 443--575).
-/

namespace Papers.arxiv_1204_4232

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section OrthogonalBlockReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma countable_of_orthonormal_subspace {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E] {v : κ → E}
    (hv : Orthonormal ℂ v) : Countable κ := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨i₀⟩⟩
  · exact inferInstance
  · have : Nonempty E := ⟨v i₀⟩
    have hex : ∀ i : κ, ∃ n : ℕ, dist (v i) (TopologicalSpace.denseSeq E n) < 1 / 2 :=
      fun i ↦ Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) (v i) (1 / 2)
        (by norm_num)
    classical
    refine Function.Injective.countable (f := fun i ↦ Nat.find (hex i)) fun i j hij ↦ ?_
    dsimp only at hij; by_contra hne
    have hdist_lt : dist (v i) (v j) < 1 := by
      have hi := Nat.find_spec (hex i)
      have hj : dist (v j) (TopologicalSpace.denseSeq E (Nat.find (hex i))) < 1 / 2 :=
        hij ▸ Nat.find_spec (hex j)
      have htri := dist_triangle (v i) (TopologicalSpace.denseSeq E (Nat.find (hex i))) (v j)
      rw [dist_comm (TopologicalSpace.denseSeq E _)] at htri; linarith
    have hsq : ‖v i - v j‖ ^ 2 = 2 := RCLike.ofReal_inj.mp (by
      push_cast
      rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hne, hv.2 (Ne.symm hne)]
      norm_num)
    rw [dist_eq_norm] at hdist_lt; nlinarith [norm_nonneg (v i - v j)]

private lemma mem_orthogonal_iff_orthogonalProjectionOnto_eq_zero
    (W : Submodule ℂ H) [W.HasOrthogonalProjection] (x : H) :
    x ∈ Wᗮ ↔ W.orthogonalProjectionOnto x = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx ↦ Subtype.ext ?_, fun h0 u hu ↦ ?_⟩
  · have hidem : W.starProjection (W.starProjection x) = W.starProjection x :=
      congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (W.orthogonalProjectionOnto x))
    have hs : ⟪W.starProjection x, W.starProjection x⟫_ℂ = ⟪x, W.starProjection x⟫_ℂ := by
      nth_rw 3 [← hidem]; exact Submodule.inner_starProjection_left_eq_right W x _
    have h2 : ⟪x, W.starProjection x⟫_ℂ = 0 := by
      change ⟪x, (W.orthogonalProjectionOnto x : H)⟫_ℂ = 0
      rw [← inner_conj_symm, hx _ (W.orthogonalProjectionOnto x).2, map_zero]
    rw [h2] at hs; exact inner_self_eq_zero.mp hs
  · have hproj : W.starProjection u = u :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨u, hu⟩ : W))
    have hs := Submodule.inner_starProjection_left_eq_right W u x
    rwa [hproj, show W.starProjection x = 0 from congrArg Subtype.val h0, inner_zero_right] at hs

/-- If `T : H →L[ℂ] H` preserves `(W i)ᗮ` for a family of complete subspaces `W i` with dense
span, and every compression `(W i).orthogonalProjectionOnto ∘L T ∘L (W i).subtypeL` has empty
point spectrum, then `T` has empty point spectrum. -/
theorem pointSpectrum_eq_empty_of_orthogonal_blocks
    {ι : Type*} (W : ι → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hdense : (⨆ i, W i).topologicalClosure = ⊤) (T : H →L[ℂ] H)
    (hT_orth : ∀ i x, x ∈ (W i)ᗮ → T x ∈ (W i)ᗮ)
    (hT_pt : ∀ i : ι,
      ((W i).orthogonalProjectionOnto.comp (T.comp (W i).subtypeL)).pointSpectrum ℂ = ∅) :
    T.pointSpectrum ℂ = ∅ := by
  ext μ
  simp only [mem_pointSpectrum_iff_exists_ne_zero, mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro x hx0 hμx
  have horth_all : ∀ i : ι, x ∈ (W i)ᗮ := fun i ↦ by
    let Pi := (W i).orthogonalProjectionOnto
    let Ti : W i →L[ℂ] W i := Pi.comp (T.comp (W i).subtypeL)
    have hPi_comm : Pi (T x) = Ti (Pi x) := by
      have hy : x - (Pi x : H) ∈ (W i)ᗮ := by
        rw [mem_orthogonal_iff_orthogonalProjectionOnto_eq_zero, map_sub Pi,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
      have h2 : Pi (T (x - (Pi x : H))) = 0 :=
        (mem_orthogonal_iff_orthogonalProjectionOnto_eq_zero (W i) _).mp (hT_orth i _ hy)
      conv_lhs => rw [show x = (Pi x : H) + (x - (Pi x : H)) from (add_sub_cancel _ _).symm,
        map_add, map_add]
      rw [h2, add_zero]; rfl
    have hPix0 : Pi x = 0 := by
      by_contra hne
      have hmem : μ ∈ Ti.pointSpectrum ℂ :=
        mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨Pi x, hne, by rw [← hPi_comm, hμx, map_smul]⟩
      rw [hT_pt i] at hmem; exact Set.notMem_empty μ hmem
    exact (mem_orthogonal_iff_orthogonalProjectionOnto_eq_zero (W i) x).mpr hPix0
  have hle : (⨆ i, W i) ≤ (Submodule.span ℂ ({x} : Set H))ᗮ := iSup_le fun i u hu ↦ by
    rw [Submodule.mem_orthogonal]; rintro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [inner_smul_left, ← inner_conj_symm,
      (Submodule.mem_orthogonal (W i) x).mp (horth_all i) u hu, map_zero, mul_zero]
  have hclo := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
  rw [hdense, top_le_iff] at hclo
  have hx_mem : x ∈ (Submodule.span ℂ ({x} : Set H))ᗮ := by rw [hclo]; trivial
  exact hx0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ x).mp hx_mem x
    (Submodule.subset_span (Set.mem_singleton x))))

/-- Glues block bilateral shifts on a countable pairwise orthogonal decomposition `W i` with
dense span into a global permutation `permOp e σ` eliminating point spectra of `permOp e σ ∘L A`
and `A ∘L (permOp e σ)†`. -/
theorem exists_permOp_from_bilateralBlocks [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ι : Type*} [Countable ι] (W : ι → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (horth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0)
    (hdense : (⨆ i, W i).topologicalClosure = ⊤)
    (hAW : ∀ i (v : W i), A v.1 ∈ W i)
    (b : ∀ i, HilbertBasis ℕ ℂ (W i))
    (hblk_pt1 : ∀ i : ι,
      (permOp (b i) bilateralShiftPerm ∘L
        ((W i).orthogonalProjectionOnto.comp (A.comp (W i).subtypeL))).pointSpectrum ℂ = ∅)
    (hblk_pt2 : ∀ i : ι,
      (((W i).orthogonalProjectionOnto.comp (A.comp (W i).subtypeL)) ∘L
        (permOp (b i) bilateralShiftPerm)†).pointSpectrum ℂ = ∅) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  have hsig_inf : Infinite (Sigma fun _ : ι ↦ ℕ) := by
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · exfalso
      rw [Submodule.topologicalClosure_eq_top_iff, iSup_of_empty,
        Submodule.bot_orthogonal_eq_top] at hdense
      have : Subsingleton H := ⟨fun x y ↦ by
        rw [(Submodule.mem_bot ℂ).mp (hdense ▸ trivial : x ∈ ⊥),
          (Submodule.mem_bot ℂ).mp (hdense ▸ trivial : y ∈ ⊥)]⟩
      exact hinf inferInstance
    · exact Infinite.of_injective (fun n : ℕ ↦ (⟨i₀, n⟩ : Sigma fun _ : ι ↦ ℕ)) fun _ _ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
  obtain ⟨e, σ, hperm, _⟩ := exists_permOp_of_orthogonal_blocks W horth hdense (fun _ ↦ ℕ) b
    (fun _ ↦ bilateralShiftPerm) hsig_inf
  let U : H →L[ℂ] H := permOp e σ
  have hU_mem : U ∈ unitary (H →L[ℂ] H) := permOp_mem_unitary e σ
  have hU_inv : ∀ i (v : W i), U v.1 ∈ W i := fun i v ↦ by
    change permOp e σ v.1 ∈ W i; rw [hperm i v]; exact (permOp (b i) bilateralShiftPerm v).2
  have hUadj_blk : ∀ i (v : W i), (U†) v.1 = (((permOp (b i) bilateralShiftPerm)†) v).1 := by
    intro i v; let Ui := permOp (b i) bilateralShiftPerm
    have hU_apply : U ((Ui†) v).1 = v.1 := (hperm i ((Ui†) v)).trans (congrArg Subtype.val
      (DFunLike.congr_fun (Unitary.mem_iff.mp (permOp_mem_unitary (b i) bilateralShiftPerm)).2 v))
    have hUadj_apply : (U†) (U ((Ui†) v).1) = ((Ui†) v).1 := by
      have hmul := DFunLike.congr_fun (Unitary.mem_iff.mp hU_mem).1 ((Ui†) v).1
      simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hmul
    rw [← hU_apply]; exact hUadj_apply
  have hUadj_inv : ∀ i (v : W i), (U†) v.1 ∈ W i := fun i v ↦ by
    rw [hUadj_blk i v]; exact (((permOp (b i) bilateralShiftPerm)†) v).2
  have orth_of_adj : ∀ (S : H →L[ℂ] H), (∀ i (v : W i), (S†) v.1 ∈ W i) →
      ∀ i x, x ∈ (W i)ᗮ → S x ∈ (W i)ᗮ := fun S hS i x hx ↦
    (Submodule.mem_orthogonal (W i) _).mpr fun u hu ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left S x u]
      exact (Submodule.mem_orthogonal (W i) x).mp hx ((S†) u) (hS i ⟨u, hu⟩)
  have hA_orth := orth_of_adj A (fun i v ↦ by rw [hA.adjoint_eq]; exact hAW i v)
  have hU_orth := orth_of_adj U hUadj_inv
  have hUadj_orth := orth_of_adj (U†) (fun i v ↦ by
    rw [ContinuousLinearMap.adjoint_adjoint]; exact hU_inv i v)
  refine ⟨e, σ, ?_, ?_⟩
  · refine pointSpectrum_eq_empty_of_orthogonal_blocks W hdense (U ∘L A)
      (fun i x hx ↦ hU_orth i (A x) (hA_orth i x hx)) fun i ↦ ?_
    have heq : (W i).orthogonalProjectionOnto.comp ((U ∘L A).comp (W i).subtypeL) =
        permOp (b i) bilateralShiftPerm ∘L
          ((W i).orthogonalProjectionOnto.comp (A.comp (W i).subtypeL)) := by
      ext v; simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      have h3 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨A v.1, hAW i v⟩ : W i)
      refine congrArg Subtype.val ?_
      change (W i).orthogonalProjectionOnto (U (⟨A v.1, hAW i v⟩ : W i).1) =
        permOp (b i) bilateralShiftPerm ((W i).orthogonalProjectionOnto (A v.1))
      rw [hperm i _, h3, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [heq]; exact hblk_pt1 i
  · refine pointSpectrum_eq_empty_of_orthogonal_blocks W hdense (A ∘L U†)
      (fun i x hx ↦ hA_orth i ((U†) x) (hUadj_orth i x hx)) fun i ↦ ?_
    have heq : (W i).orthogonalProjectionOnto.comp ((A ∘L U†).comp (W i).subtypeL) =
        ((W i).orthogonalProjectionOnto.comp (A.comp (W i).subtypeL)) ∘L
          (permOp (b i) bilateralShiftPerm)† := by
      ext v; simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hUadj_blk i v]
    rw [heq]; exact hblk_pt2 i

/-- Unitary-spread form of `exists_permOp_from_bilateralBlocks`. -/
theorem exists_unitarySpread_from_bilateralBlocks [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ι : Type*} [Countable ι] (W : ι → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (horth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0)
    (hdense : (⨆ i, W i).topologicalClosure = ⊤)
    (hAW : ∀ i (v : W i), A v.1 ∈ W i)
    (b : ∀ i, HilbertBasis ℕ ℂ (W i))
    (hblk_pt1 : ∀ i : ι,
      (permOp (b i) bilateralShiftPerm ∘L
        ((W i).orthogonalProjectionOnto.comp (A.comp (W i).subtypeL))).pointSpectrum ℂ = ∅)
    (hblk_pt2 : ∀ i : ι,
      (((W i).orthogonalProjectionOnto.comp (A.comp (W i).subtypeL)) ∘L
        (permOp (b i) bilateralShiftPerm)†).pointSpectrum ℂ = ∅) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp1, hp2⟩ :=
    exists_permOp_from_bilateralBlocks hinf hA W horth hdense hAW b hblk_pt1 hblk_pt2
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp1, hp2⟩

end OrthogonalBlockReduction

section SpectralEigenspaceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Eigenvectors of a self-adjoint operator for distinct eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_eigenvector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {μ ν : ℂ} (hμν : μ ≠ ν) {x y : H} (hx : A x = μ • x) (hy : A y = ν • y) :
    ⟪x, y⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hμ_im : μ.im = 0 := hA.im_eq_zero_of_mem_spectrum
      (A.pointSpectrum_subset_spectrum (mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨x, hx0, hx⟩))
    have hμ_star : starRingEnd ℂ μ = μ := Complex.ext (by simp) (by simp [hμ_im])
    have h1 : μ * ⟪x, y⟫_ℂ = ⟪A x, y⟫_ℂ := by rw [hx, inner_smul_left, hμ_star]
    have h2 : ⟪A x, y⟫_ℂ = ν * ⟪x, y⟫_ℂ := by
      calc ⟪A x, y⟫_ℂ = ⟪x, (A†) y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right A x y).symm
        _ = ⟪x, A y⟫_ℂ := by rw [hA.adjoint_eq]
        _ = ν * ⟪x, y⟫_ℂ := by rw [hy, inner_smul_right]
    exact (mul_eq_zero.mp (by rw [sub_mul, h1, h2, sub_self])).resolve_left (sub_ne_zero.mpr hμν)

/-- The point spectrum of a self-adjoint operator on a separable Hilbert space is countable. -/
theorem countable_pointSpectrum [TopologicalSpace.SeparableSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) : (A.pointSpectrum ℂ).Countable := by
  classical
  have hex : ∀ μ : A.pointSpectrum ℂ, ∃ x : H, x ≠ 0 ∧ A x = μ.1 • x :=
    fun μ ↦ mem_pointSpectrum_iff_exists_ne_zero.mp μ.2
  refine countable_of_orthonormal_subspace (v := fun μ : A.pointSpectrum ℂ ↦
    ((‖Classical.choose (hex μ)‖⁻¹ : ℝ) : ℂ) • Classical.choose (hex μ))
    ⟨fun μ ↦ ?_, fun μ ν hμν ↦ ?_⟩
  · have hx0 : Classical.choose (hex μ) ≠ 0 := (Classical.choose_spec (hex μ)).1
    dsimp only; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  · dsimp only
    rw [inner_smul_left, inner_smul_right, inner_eq_zero_of_eigenvector hA
      (fun h ↦ hμν (Subtype.ext h)) (Classical.choose_spec (hex μ)).2
      (Classical.choose_spec (hex ν)).2, mul_zero, mul_zero]

omit [CompleteSpace H] in
/-- Every eigenspace `LinearMap.ker (A - μ • 1)` of a bounded operator `A` is closed. -/
theorem isClosed_eigenspace (A : H →L[ℂ] H) (μ : ℂ) :
    IsClosed
      ((LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
  isClosed_eq (A - μ • (1 : H →L[ℂ] H)).continuous continuous_const

/-- The compression of a self-adjoint operator `A` to a complete `A`-invariant subspace `W` is
self-adjoint. -/
theorem isSelfAdjoint_blockRestrict {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (W : Submodule ℂ H) [CompleteSpace W] (hAW : ∀ v : W, A v.1 ∈ W) :
    IsSelfAdjoint (W.orthogonalProjectionOnto.comp (A.comp W.subtypeL)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  have hu := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨A u.1, hAW u⟩ : W)
  have hv := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨A v.1, hAW v⟩ : W)
  change ⟪(W.orthogonalProjectionOnto (A u.1) : H), v.1⟫_ℂ =
    ⟪u.1, (W.orthogonalProjectionOnto (A v.1) : H)⟫_ℂ
  rw [hu, hv]; exact hA.isSymmetric u.1 v.1

/-- If `A` is self-adjoint with dense range on a separable Hilbert space and
`spectrum ℂ A ⊆ A.pointSpectrum ℂ ∪ {0}`, then its eigenspaces span a dense subspace. -/
theorem iSup_eigenspace_topologicalClosure_eq_top_of_subset
    [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hdense : DenseRange A) (hspec : spectrum ℂ A ⊆ A.pointSpectrum ℂ ∪ {0}) :
    (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
  have := hA.isStarNormal
  have h0not : (0 : ℂ) ∉ A.pointSpectrum ℂ :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA).mp hdense
  have hmeas : Measurable (fun z : spectrum ℂ A ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  have hdiag_of_proj : ∀ (r : ℝ) (y : H),
      (A.realSpectralPVM hA).proj {r} (measurableSet_singleton r) y = 0 →
      A.spectralPVM.diag y {z : spectrum ℂ A | (z : ℂ) = (r : ℂ)} = 0 := fun r y hPy ↦ by
    have hsub : {z : spectrum ℂ A | (z : ℂ) = (r : ℂ)} =
        (fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' ({r} : Set ℝ) := by
      ext z; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun hz ↦ by simp [hz], fun hz ↦ by rw [hA.mem_spectrum_eq_re z.2, hz]⟩
    have hdiag_eq : (A.realSpectralPVM hA).diag y {r} =
        A.spectralPVM.diag y {z : spectrum ℂ A | (z : ℂ) = (r : ℂ)} := by
      rw [ContinuousLinearMap.realSpectralPVM_diag, A.spectralPVM_diag,
        Measure.map_apply hmeas (measurableSet_singleton r), hsub]
    have htoReal : ((A.realSpectralPVM hA).diag y {r}).toReal = 0 := by
      rw [← (A.realSpectralPVM hA).norm_sq_proj_apply {r} (measurableSet_singleton r) y,
        hPy, norm_zero]; norm_num
    rw [← hdiag_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ _), htoReal, ENNReal.ofReal_zero]
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  have h0proj : (A.realSpectralPVM hA).proj ({0} : Set ℝ) (measurableSet_singleton 0) = 0 := by
    have hker : (A - ((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H).ker = ⊥ := by
      ext z; simp only [LinearMap.mem_ker, Complex.ofReal_zero, zero_smul, sub_zero,
        Submodule.mem_bot]
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, map_zero]⟩
      by_contra hz0
      exact h0not (mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨z, hz0, by simpa using hz⟩)
    have hr := ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton A hA 0
    rw [hker, eq_comm, LinearMap.range_eq_bot] at hr; ext v; exact DFunLike.congr_fun hr v
  have hdiag0 : A.spectralPVM.diag y {z : spectrum ℂ A | (z : ℂ) = 0} = 0 := by
    simpa using hdiag_of_proj 0 y (by rw [h0proj]; rfl)
  have hdiag_eig : ∀ μ : A.pointSpectrum ℂ,
      A.spectralPVM.diag y {z : spectrum ℂ A | (z : ℂ) = μ.1} = 0 := fun μ ↦ by
    have hμ_re : μ.1 = (μ.1.re : ℂ) := hA.mem_spectrum_eq_re (A.pointSpectrum_subset_spectrum μ.2)
    let P := (A.realSpectralPVM hA).proj ({μ.1.re} : Set ℝ) (measurableSet_singleton μ.1.re)
    have hPy_ker : P y ∈ LinearMap.ker ((A - μ.1 • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := by
      have hmemP : P y ∈ (P : H →ₗ[ℂ] H).range := LinearMap.mem_range_self (P : H →ₗ[ℂ] H) y
      rwa [← ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton A hA μ.1.re,
        ← hμ_re] at hmemP
    have horth : ⟪P y, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ y).mp hy (P y)
      (Submodule.mem_iSup_of_mem μ.1 (Submodule.mem_iSup_of_mem μ.2 hPy_ker))
    have hPy0 : P y = 0 := by
      have hPsa := (A.realSpectralPVM hA).isSelfAdjoint_proj _ (measurableSet_singleton μ.1.re)
      have hPidem :=
        (A.realSpectralPVM hA).proj_apply_proj ({μ.1.re} : Set ℝ) (measurableSet_singleton μ.1.re) y
      rw [← hPidem, ← ContinuousLinearMap.adjoint_inner_right P (P y) y, hPsa.adjoint_eq] at horth
      exact inner_self_eq_zero.mp horth
    simpa [← hμ_re] using hdiag_of_proj μ.1.re y hPy0
  have huniv : (Set.univ : Set (spectrum ℂ A)) =
      {z : spectrum ℂ A | (z : ℂ) = 0} ∪
        ⋃ μ : A.pointSpectrum ℂ, {z : spectrum ℂ A | (z : ℂ) = μ.1} := by
    ext z; simp only [mem_univ, mem_union, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop,
      true_iff]
    rcases hspec z.2 with hμ | h0; exacts [Or.inr ⟨(z : ℂ), hμ, rfl⟩, Or.inl h0]
  have : Countable (A.pointSpectrum ℂ) := countable_pointSpectrum hA
  have hnull := A.spectralPVM.diag_univ y ▸
    (huniv ▸ measure_union_null hdiag0 (measure_iUnion_null hdiag_eig))
  exact eNorm_eq_zero.mp (by simpa [sq] using hnull)

private lemma tendsto_zero_of_unique_accPt_zero [Nontrivial H] {A : H →L[ℂ] H}
    (hnoacc : ∀ μ : ℂ, μ ≠ 0 → ¬ AccPt μ (𝓟 (spectrum ℂ A)))
    {w : ℕ → ℂ} (hw_spec : ∀ n : ℕ, w n ∈ spectrum ℂ A)
    (hw_fin : ∀ μ : ℂ, μ ≠ 0 → Set.Finite {n : ℕ | w n = μ}) :
    Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hall; push Not at hall
  choose φ hφ_ge hφ_dist using (hall : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (w n) 0)
  let ψ : ℕ → ℕ := Nat.rec (φ 0) (fun _ prev ↦ φ (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    have h := hφ_ge (ψ k + 1); change ψ k + 1 ≤ ψ (k + 1) at h; omega
  have hψ_dist : ∀ k : ℕ, ε ≤ ‖w (ψ k)‖ := fun k ↦ by
    cases k <;> simpa [ψ, dist_zero_right] using hφ_dist _
  let K : Set ℂ := Metric.closedBall (0 : ℂ) ‖A‖ \ Metric.ball (0 : ℂ) ε
  have hwψ_mem : ∀ k : ℕ, w (ψ k) ∈ K := fun k ↦
    ⟨by simpa [dist_zero_right] using spectrum.norm_le_norm_of_mem (hw_spec (ψ k)),
      by simpa [Metric.mem_ball, dist_zero_right] using hψ_dist k⟩
  obtain ⟨μ, hμK, ρ, hρ_mono, hρ_lim⟩ :=
    ((isCompact_closedBall (0 : ℂ) ‖A‖).diff Metric.isOpen_ball).tendsto_subseq hwψ_mem
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hμK.2 (by simpa [h0, Metric.mem_ball, dist_zero_right] using hε)
  have hev_ne : ∀ᶠ j : ℕ in atTop, w (ψ (ρ j)) ≠ μ := by
    have hfin := hw_fin μ hμ_ne
    refine Filter.eventually_atTop.mpr ⟨hfin.toFinset.sup id + 1, fun j hj heq ↦ ?_⟩
    have hle : ψ (ρ j) ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr heq)
    have hj_le : j ≤ ψ (ρ j) := (hψ_mono.comp hρ_mono).id_le j
    omega
  refine hnoacc μ hμ_ne (accPt_iff_nhds.mpr fun U hU ↦ ?_)
  obtain ⟨j, hj⟩ := ((hρ_lim.eventually hU).and hev_ne).exists
  exact ⟨w (ψ (ρ j)), ⟨hj.1, hw_spec (ψ (ρ j))⟩, hj.2⟩

end SpectralEigenspaceHelpers

section BasicLemmaAndOnlyAcc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma tendsto_atTop_of_injective_nat {g : ℕ → ℕ} (hg : Function.Injective g) :
    Tendsto g atTop atTop := by
  rw [Filter.tendsto_atTop]; intro N
  have hfin : {k : ℕ | g k < N}.Finite := (Set.finite_lt_nat N).preimage hg.injOn
  classical
  refine Filter.eventually_atTop.mpr ⟨hfin.toFinset.sup id + 1, fun k hk ↦ ?_⟩
  by_contra hlt
  have hle : k ≤ hfin.toFinset.sup id :=
    Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (not_le.mp hlt))
  omega

omit [CompleteSpace H] in
/-- Any non-finite-dimensional complex Hilbert space is nontrivial. -/
theorem nontrivial_of_not_finiteDimensional (hinf : ¬ FiniteDimensional ℂ H) : Nontrivial H := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hinf inferInstance

/-- For `t ≠ 0`, `permOp b bilateralShiftPerm ∘L (t • 1)` has empty point spectrum. -/
theorem pointSpectrum_bilateralShiftOp_smul_eq_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ℕ ℂ E) {t : ℂ} (ht : t ≠ 0) :
    (permOp b bilateralShiftPerm ∘L (t • (1 : E →L[ℂ] E))).pointSpectrum ℂ = ∅ := by
  have hbdd : ∃ C : ℝ, ∀ _ : ℕ, ‖t‖ ≤ C := ⟨‖t‖, fun _ ↦ le_rfl⟩
  have heq : permOp b bilateralShiftPerm ∘L (t • (1 : E →L[ℂ] E)) =
      permOp b bilateralShiftPerm ∘L diagOp b (fun _ ↦ t) hbdd :=
    clm_ext_hilbertBasis b fun n ↦ by simp [diagOp_apply_basis]
  rw [heq]
  exact pointSpectrum_permOp_comp_diagOp_eq_empty_of_eventually_const b bilateralChain
    bilateralShiftPerm_bilateralChain hbdd (fun _ ↦ ht) (N := 0) ht (fun _ _ ↦ rfl)

/-- For `t ≠ 0`, `(t • 1) ∘L (permOp b bilateralShiftPerm)†` has empty point spectrum. -/
theorem pointSpectrum_smul_adjoint_bilateralShiftOp_eq_empty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ℕ ℂ E) {t : ℂ} (ht : t ≠ 0) :
    ((t • (1 : E →L[ℂ] E)) ∘L (permOp b bilateralShiftPerm)†).pointSpectrum ℂ = ∅ := by
  have hbdd : ∃ C : ℝ, ∀ _ : ℕ, ‖t‖ ≤ C := ⟨‖t‖, fun _ ↦ le_rfl⟩
  have heq : (t • (1 : E →L[ℂ] E)) ∘L (permOp b bilateralShiftPerm)† =
      (diagOp b (fun _ ↦ t) hbdd) ∘L (permOp b bilateralShiftPerm)† :=
    clm_ext_hilbertBasis b fun n ↦ by simp [diagOp_apply_basis, permOp_apply_basis]
  rw [heq]
  exact pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_eventually_const b bilateralChain
    bilateralShiftPerm_bilateralChain hbdd (fun _ ↦ ht) (N := 0) ht (fun _ _ ↦ rfl)

/-- Splits an infinite-dimensional eigenspace `ker (A - μ • 1)` orthogonally as the span of a
unit eigenvector `v₀` and an infinite-dimensional closed complement `W'`. -/
theorem exists_ray_and_orth_complement_of_infiniteDimensional_eigenspace
    [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H} {μ : ℂ}
    (hinfE : ¬ FiniteDimensional ℂ
      (LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H))) :
    ∃ (v₀ : H) (W' : Submodule ℂ H),
      ‖v₀‖ = 1 ∧ A v₀ = μ • v₀ ∧ IsClosed (W' : Set H) ∧
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) =
        Submodule.span ℂ ({v₀} : Set H) ⊔ W' ∧
      (∀ x ∈ Submodule.span ℂ ({v₀} : Set H), ∀ y ∈ W', ⟪x, y⟫_ℂ = 0) ∧
      (∀ w : W', A w.1 = μ • w.1) ∧
      ¬ FiniteDimensional ℂ W' := by
  let E := LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
  have hE_closed : IsClosed (E : Set H) := isClosed_eigenspace A μ
  have : CompleteSpace E := hE_closed.completeSpace_coe
  obtain ⟨b⟩ := nonempty_hilbertBasis_nat_of_separable_infiniteDimensional hinfE
  let v₀ : H := (b 0).1
  let W' : Submodule ℂ H := E ⊓ (Submodule.span ℂ ({v₀} : Set H))ᗮ
  have hv₀_norm : ‖v₀‖ = 1 := b.orthonormal.1 0
  have hv₀_eig : A v₀ = μ • v₀ := sub_eq_zero.mp ((LinearMap.mem_ker).mp (b 0).2)
  have hsup : E = Submodule.span ℂ ({v₀} : Set H) ⊔ W' := by
    refine le_antisymm (fun x hx ↦ ?_)
      (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b 0).2)) inf_le_left)
    let c : ℂ := ⟪v₀, x⟫_ℂ
    have hy_mem : x - c • v₀ ∈ W' := by
      refine ⟨sub_mem hx (Submodule.smul_mem _ c (b 0).2), ?_⟩
      change x - c • v₀ ∈ (Submodule.span ℂ ({v₀} : Set H))ᗮ
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have hself : ⟪v₀, v₀⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv₀_norm]; norm_num
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hself, mul_one, sub_self, mul_zero]
    rw [show x = c • v₀ + (x - c • v₀) from (add_sub_cancel _ _).symm]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) hy_mem
  have hW'_inf : ¬ FiniteDimensional ℂ W' := fun _ ↦ by
    have : FiniteDimensional ℂ (Submodule.span ℂ ({v₀} : Set H)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v₀)
    have hfinE : FiniteDimensional ℂ E := by rw [hsup]; exact Submodule.finiteDimensional_sup _ _
    exact hinfE hfinE
  exact ⟨v₀, W', hv₀_norm, hv₀_eig, hE_closed.inter (Submodule.isClosed_orthogonal _), hsup,
    fun x hx y hy ↦ (Submodule.mem_orthogonal _ y).mp hy.2 x hx,
    fun w ↦ sub_eq_zero.mp ((LinearMap.mem_ker).mp w.2.1), hW'_inf⟩

private lemma exists_closed_eigenvector_block_of_orthonormal
    [TopologicalSpace.SeparableSpace H] {κ : Type*} [Infinite κ]
    {v : κ → H} (hv : Orthonormal ℂ v) {w : κ → ℂ} {A : H →L[ℂ] H}
    (hAv : ∀ k : κ, A (v k) = w k • v k) (hbdd : ∃ C : ℝ, ∀ k : κ, ‖w k‖ ≤ C) :
    ∃ (W : Submodule ℂ H) (τ : ℕ ≃ κ)
      (b : HilbertBasis ℕ ℂ W) (hbdd' : ∃ C : ℝ, ∀ n : ℕ, ‖w (τ n)‖ ≤ C),
      IsClosed (W : Set H) ∧ W = (Submodule.span ℂ (Set.range v)).topologicalClosure ∧
      (∀ x ∈ W, A x ∈ W) ∧
      ∀ [CompleteSpace W],
        W.orthogonalProjectionOnto.comp (A.comp W.subtypeL) =
          diagOp b (fun n ↦ w (τ n)) hbdd' := by
  have : Countable κ := countable_of_orthonormal_subspace hv
  let τ : ℕ ≃ κ := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := κ))
  let W : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hW : IsClosed (W : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace W := hW.completeSpace_coe
  let bv : ℕ → W := fun n ↦ ⟨v (τ n), subset_closure (Submodule.subset_span ⟨τ n, rfl⟩)⟩
  have hbv_ortho : Orthonormal ℂ bv := hv.comp τ τ.injective
  have hbv_dense : ⊤ ≤ (Submodule.span ℂ (Set.range bv)).topologicalClosure := fun y _ ↦ by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp (y.2 : y.1 ∈ _) ε hε
    have hmap :
        (Submodule.span ℂ (Set.range bv)).map W.subtype = Submodule.span ℂ (Set.range v) := by
      rw [Submodule.map_span, ← Set.range_comp]; congr 1; ext x
      simp only [Set.mem_range, Function.comp_apply, bv]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨τ n, hn⟩, fun ⟨k, hk⟩ ↦ ⟨τ.symm k, by simpa using hk⟩⟩
    obtain ⟨u, hu_mem, rfl⟩ := Submodule.mem_map.mp (hmap ▸ hz_mem)
    exact ⟨u, hu_mem, hz_dist⟩
  let b : HilbertBasis ℕ ℂ W := HilbertBasis.mk hbv_ortho hbv_dense
  have hAW : ∀ x ∈ W, A x ∈ W := fun x hx ↦ by
    have hspan_inv : ∀ z ∈ Submodule.span ℂ (Set.range v), A z ∈ W := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨k, rfl⟩ := h; rw [hAv k]
        exact Submodule.smul_mem W (w k) (subset_closure (Submodule.subset_span ⟨k, rfl⟩))
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem W c ha
    have hclo := image_closure_subset_closure_image A.continuous
      (s := (Submodule.span ℂ (Set.range v) : Set H)) (Set.mem_image_of_mem A hx)
    rw [← SetLike.mem_coe, ← hW.closure_eq]
    exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hspan_inv z hz) hclo
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨W, τ, b, ⟨C, fun n ↦ hC (τ n)⟩, hW, rfl, hAW, fun [CompleteSpace W] ↦ ?_⟩
  refine clm_ext_hilbertBasis b fun n ↦ ?_
  rw [diagOp_apply_basis, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  have hAv_mem : A (v (τ n)) ∈ W := by rw [hAv]; exact Submodule.smul_mem W _ (bv n).2
  have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨A (v (τ n)), hAv_mem⟩ : W)
  apply Subtype.ext
  change (W.orthogonalProjectionOnto (A (b n : W).1) : H) = w (τ n) • (b n : W).1
  rw [show (b n : W).1 = v (τ n) by simp [b, bv], hproj]; exact hAv (τ n)

/-- Basis-permutation form of Lemma 3.18 (`main.tex:567-575`). -/
theorem exists_permOp_empty_pointSpectrum_of_unique_accPt_zero
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspec : spectrum ℂ A = A.pointSpectrum ℂ ∪ {0})
    (hacc0 : AccPt (0 : ℂ) (𝓟 (spectrum ℂ A)))
    (hnoacc : ∀ μ : ℂ, μ ≠ 0 → ¬ AccPt μ (𝓟 (spectrum ℂ A)))
    (hdense : DenseRange A) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  classical
  have : Nontrivial H := nontrivial_of_not_finiteDimensional hinf
  have h0not : (0 : ℂ) ∉ A.pointSpectrum ℂ :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA).mp hdense
  have hspan_all :
      (⨆ μ ∈ A.pointSpectrum ℂ,
        LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ :=
    iSup_eigenspace_topologicalClosure_eq_top_of_subset hA hdense (hspec ▸ Set.Subset.rfl)
  let E (μ : ℂ) := LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
  let E₀ : Set ℂ := {μ ∈ A.pointSpectrum ℂ | FiniteDimensional ℂ (E μ)}
  let E₁ : Set ℂ := {μ ∈ A.pointSpectrum ℂ | ¬ FiniteDimensional ℂ (E μ)}
  have : Countable E₁ := Set.Countable.to_subtype ((countable_pointSpectrum hA).mono fun _ h ↦ h.1)
  choose v₁ W₁ hv₁_norm hv₁_eig hW₁_closed hE₁_sup horth_ray hAW₁_smul hW₁_inf using
    fun μ : E₁ ↦ exists_ray_and_orth_complement_of_infiniteDimensional_eigenspace μ.2.2
  have : ∀ μ : E₀, FiniteDimensional ℂ (E μ.1) := fun μ ↦ μ.2.2
  let d (μ : E₀) : ℕ := Module.finrank ℂ (E μ.1)
  let bE₀ (μ : E₀) : OrthonormalBasis (Fin (d μ)) ℂ (E μ.1) := stdOrthonormalBasis ℂ (E μ.1)
  let Idx₀ := (Sigma fun μ : E₀ ↦ Fin (d μ)) ⊕ E₁
  let e₀ : Idx₀ → H
    | Sum.inl ⟨μ, i⟩ => (bE₀ μ i).1
    | Sum.inr μ => v₁ μ
  let t₀ : Idx₀ → ℂ
    | Sum.inl ⟨μ, _⟩ => μ.1
    | Sum.inr μ => μ.1
  have he₀_eig : ∀ k : Idx₀, A (e₀ k) = t₀ k • e₀ k := by
    rintro (⟨μ, i⟩ | μ)
    · exact sub_eq_zero.mp ((LinearMap.mem_ker).mp (bE₀ μ i).2)
    · exact hv₁_eig μ
  have ht₀_pt : ∀ k : Idx₀, t₀ k ∈ A.pointSpectrum ℂ := by rintro (⟨μ, _⟩ | μ) <;> exact μ.2.1
  have he₀_ortho : Orthonormal ℂ e₀ := by
    refine ⟨by rintro (⟨μ, i⟩ | μ); exacts [(bE₀ μ).orthonormal.1 i, hv₁_norm μ],
      fun k₁ k₂ hne ↦ ?_⟩
    by_cases ht : t₀ k₁ = t₀ k₂
    · rcases k₁ with ⟨μ₁, i₁⟩ | μ₁ <;> rcases k₂ with ⟨μ₂, i₂⟩ | μ₂
      · obtain rfl : μ₁ = μ₂ := Subtype.ext ht
        exact (bE₀ μ₁).orthonormal.2 fun h ↦ hne (by subst h; rfl)
      · dsimp only [t₀] at ht; exact absurd ht fun h ↦ μ₂.2.2 (h ▸ μ₁.2.2)
      · dsimp only [t₀] at ht; exact absurd ht fun h ↦ μ₁.2.2 (h.symm ▸ μ₂.2.2)
      · obtain rfl : μ₁ = μ₂ := Subtype.ext ht; exact absurd rfl hne
    · exact inner_eq_zero_of_eigenvector hA ht (he₀_eig k₁) (he₀_eig k₂)
  have : Infinite Idx₀ := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    have : Finite E₁ := Finite.of_injective (Sum.inr : E₁ → Idx₀) Sum.inr_injective
    have : Finite (Sigma fun μ : E₀ ↦ Fin (d μ)) :=
      Finite.of_injective (Sum.inl : (Sigma fun μ : E₀ ↦ Fin (d μ)) → Idx₀) Sum.inl_injective
    have hE₁_fin : E₁.Finite :=
      (Set.finite_range (Subtype.val : E₁ → ℂ)).subset fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
    have hE₀_fin : E₀.Finite :=
      (Set.finite_range fun p : Sigma (fun μ : E₀ ↦ Fin (d μ)) ↦ p.1.1).subset fun ν hν ↦ by
        obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists_ne_zero.mp hν.1
        have hd_pos : 0 < d ⟨ν, hν⟩ := Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨x, (LinearMap.mem_ker).mpr (sub_eq_zero.mpr hx)⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩
        exact ⟨⟨⟨ν, hν⟩, ⟨0, hd_pos⟩⟩, rfl⟩
    have hspec_fin : (spectrum ℂ A).Finite := by
      have hunion : A.pointSpectrum ℂ = E₀ ∪ E₁ := by
        ext μ; simp only [E₀, E₁, mem_union, mem_ofPred_eq]; tauto
      rw [hspec, hunion]; exact (hE₀_fin.union hE₁_fin).union (Set.finite_singleton 0)
    have hopen : IsOpen ((spectrum ℂ A \ {0})ᶜ) := hspec_fin.sdiff.isClosed.isOpen_compl
    rw [accPt_iff_nhds] at hacc0
    obtain ⟨z, ⟨hz_nhds, hz_spec⟩, hz0⟩ := hacc0 _ (hopen.mem_nhds (by simp))
    exact hz_nhds ⟨hz_spec, hz0⟩
  obtain ⟨W₀, τ₀, b₀, hw₀_bdd, hW₀_closed, hW₀_eq, hAW₀_mem, hA₀_diag⟩ :=
    exists_closed_eigenvector_block_of_orthonormal he₀_ortho he₀_eig
      ⟨‖A‖, fun k ↦ spectrum.norm_le_norm_of_mem (A.pointSpectrum_subset_spectrum (ht₀_pt k))⟩
  have hw₀_lim : Tendsto (fun n ↦ t₀ (τ₀ n)) atTop (𝓝 0) := by
    refine tendsto_zero_of_unique_accPt_zero hnoacc
      (fun n ↦ A.pointSpectrum_subset_spectrum (ht₀_pt (τ₀ n))) fun ν _ ↦ ?_
    refine Set.Finite.preimage τ₀.injective.injOn (s := {k : Idx₀ | t₀ k = ν}) ?_
    by_cases hν_pt : ν ∈ A.pointSpectrum ℂ
    · by_cases hfinE : FiniteDimensional ℂ (E ν)
      · let ν₀ : E₀ := ⟨ν, hν_pt, hfinE⟩
        refine (Set.finite_range fun i : Fin (d ν₀) ↦ (Sum.inl ⟨ν₀, i⟩ : Idx₀)).subset ?_
        rintro (⟨μ, i⟩ | μ) hk <;> dsimp only [mem_ofPred_eq, t₀] at hk
        · obtain rfl : μ = ν₀ := Subtype.ext hk; exact ⟨i, rfl⟩
        · exact absurd (show μ.1 = ν from hk) fun h ↦ μ.2.2 (h ▸ hfinE)
      · let ν₁ : E₁ := ⟨ν, hν_pt, hfinE⟩
        refine (Set.finite_singleton (Sum.inr ν₁ : Idx₀)).subset ?_
        rintro (⟨μ, i⟩ | μ) hk <;> dsimp only [mem_ofPred_eq, t₀] at hk
        · exact absurd (show μ.1 = ν from hk) fun h ↦ hfinE (h ▸ μ.2.2)
        · obtain rfl : μ = ν₁ := Subtype.ext hk; rfl
    · have hemp : {k : Idx₀ | t₀ k = ν} = ∅ := by
        ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro rfl; exact hν_pt (ht₀_pt k)
      rw [hemp]; exact Set.finite_empty
  have hW₀_orth_W₁ : ∀ (μ : E₁) (u : H), u ∈ W₀ → ∀ v : H, v ∈ W₁ μ → ⟪u, v⟫_ℂ = 0 := by
    intro μ u hu v hv
    have hle : Submodule.span ℂ (Set.range e₀) ≤ (Submodule.span ℂ ({v} : Set H))ᗮ := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      change e₀ k ∈ (Submodule.span ℂ ({v} : Set H))ᗮ
      rw [Submodule.mem_orthogonal]; intro z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rcases k with ⟨ν, i⟩ | ν
      · have hne : μ.1 ≠ ν.1 := fun h ↦ μ.2.2 (h.symm ▸ ν.2.2)
        rw [inner_smul_left,
          inner_eq_zero_of_eigenvector hA hne (hAW₁_smul μ ⟨v, hv⟩) (he₀_eig (Sum.inl ⟨ν, i⟩)),
          mul_zero]
      · by_cases hνμ : ν = μ
        · subst hνμ; rw [inner_smul_left, ← inner_conj_symm,
            horth_ray ν (v₁ ν) (Submodule.subset_span rfl) v hv, map_zero, mul_zero]
        · rw [inner_smul_left, inner_eq_zero_of_eigenvector hA
            (fun h ↦ hνμ (Subtype.ext h.symm)) (hAW₁_smul μ ⟨v, hv⟩) (hv₁_eig ν), mul_zero]
    have hclo := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    rw [← hW₀_eq] at hclo
    rw [← inner_conj_symm,
      (Submodule.mem_orthogonal _ u).mp (hclo hu) v (Submodule.subset_span (Set.mem_singleton v)),
      map_zero]
  let W_blk : Option E₁ → Submodule ℂ H | none => W₀ | some μ => W₁ μ
  have hW_blk_closed : ∀ i, IsClosed (W_blk i : Set H) | none => hW₀_closed | some μ => hW₁_closed μ
  have : ∀ i, CompleteSpace (W_blk i) := fun i ↦ (hW_blk_closed i).completeSpace_coe
  have hW_blk_orth : ∀ i j, i ≠ j → ∀ u ∈ W_blk i, ∀ v ∈ W_blk j, ⟪u, v⟫_ℂ = 0 := by
    rintro (none | μ) (none | ν) hij u hu v hv
    · exact absurd rfl hij
    · exact hW₀_orth_W₁ ν u hu v hv
    · rw [← inner_conj_symm, hW₀_orth_W₁ μ v hv u hu, map_zero]
    · exact inner_eq_zero_of_eigenvector hA (fun h ↦ hij (congrArg some (Subtype.ext h)))
        (hAW₁_smul μ ⟨u, hu⟩) (hAW₁_smul ν ⟨v, hv⟩)
  have hW_blk_dense : (⨆ i, W_blk i).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← hspan_all]
    refine Submodule.topologicalClosure_mono (iSup₂_le fun μ hμ ↦ ?_)
    by_cases hfinE : FiniteDimensional ℂ (E μ)
    · let μ₀ : E₀ := ⟨μ, hμ, hfinE⟩
      refine le_trans (fun x hx ↦ ?_) (le_iSup W_blk none)
      have hx_span : (⟨x, hx⟩ : E μ₀) ∈ Submodule.span ℂ (Set.range (bE₀ μ₀)) := by
        rw [Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card
          (bE₀ μ₀).orthonormal.linearIndependent).trans (Fintype.card_fin (d μ₀)))]; trivial
      have hmap : (Submodule.span ℂ (Set.range (bE₀ μ₀))).map (E μ₀).subtype ≤
          Submodule.span ℂ (Set.range e₀) := by
        rw [Submodule.map_span_le]; rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl ⟨μ₀, i⟩, rfl⟩
      exact show x ∈ W₀ from hW₀_eq ▸ subset_closure (hmap (Submodule.mem_map_of_mem hx_span))
    · let μ₁ : E₁ := ⟨μ, hμ, hfinE⟩
      have hle : E μ ≤ W₀ ⊔ W₁ μ₁ := by
        change LinearMap.ker ((A - μ₁.1 • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) ≤ W₀ ⊔ W₁ μ₁
        rw [hE₁_sup μ₁, hW₀_eq]
        refine sup_le_sup_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) _
        exact subset_closure (Submodule.subset_span ⟨Sum.inr μ₁, rfl⟩)
      exact hle.trans (sup_le (le_iSup W_blk none) (le_iSup W_blk (some μ₁)))
  have hAW_blk : ∀ i (v : W_blk i), A v.1 ∈ W_blk i
    | none, v => hAW₀_mem v.1 v.2
    | some μ, v => by rw [hAW₁_smul μ v]; exact Submodule.smul_mem _ _ v.2
  let b_blk : ∀ i, HilbertBasis ℕ ℂ (W_blk i)
    | none => b₀
    | some μ =>
      Classical.choice (nonempty_hilbertBasis_nat_of_separable_infiniteDimensional (hW₁_inf μ))
  have hA₁_smul : ∀ μ : E₁, (W₁ μ).orthogonalProjectionOnto.comp (A.comp (W₁ μ).subtypeL) =
      μ.1 • (1 : W₁ μ →L[ℂ] W₁ μ) := fun μ ↦ by
    ext v
    have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A v.1, hAW₁_smul μ v ▸ Submodule.smul_mem _ _ v.2⟩ : W₁ μ)
    change ((W₁ μ).orthogonalProjectionOnto (A v.1) : H) = μ.1 • v.1
    rw [h1]; exact hAW₁_smul μ v
  refine exists_permOp_from_bilateralBlocks hinf hA W_blk hW_blk_orth
    hW_blk_dense hAW_blk b_blk ?_ ?_ <;> rintro (none | μ)
  · change (permOp b₀ bilateralShiftPerm ∘L _).pointSpectrum ℂ = ∅; rw [hA₀_diag]
    exact pointSpectrum_permOp_comp_diagOp_eq_empty_of_tendsto_negSucc b₀ bilateralChain
      bilateralShiftPerm_bilateralChain hw₀_bdd (fun n h0 ↦ h0not (h0 ▸ ht₀_pt (τ₀ n)))
      (hw₀_lim.comp (tendsto_atTop_of_injective_nat fun _ _ h ↦
        Int.negSucc.inj (bilateralChain.injective h)))
  · change (permOp (b_blk (some μ)) bilateralShiftPerm ∘L _).pointSpectrum ℂ = ∅; rw [hA₁_smul μ]
    exact pointSpectrum_bilateralShiftOp_smul_eq_empty _ (fun h0 ↦ h0not (h0 ▸ μ.2.1))
  · change (_ ∘L (permOp b₀ bilateralShiftPerm)†).pointSpectrum ℂ = ∅; rw [hA₀_diag]
    exact pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_tendsto_ofNat b₀ bilateralChain
      bilateralShiftPerm_bilateralChain hw₀_bdd (fun n h0 ↦ h0not (h0 ▸ ht₀_pt (τ₀ n)))
      (hw₀_lim.comp (tendsto_atTop_of_injective_nat fun _ _ h ↦
        Int.ofNat.inj (bilateralChain.injective h)))
  · change (_ ∘L (permOp (b_blk (some μ)) bilateralShiftPerm)†).pointSpectrum ℂ = ∅
    rw [hA₁_smul μ]
    exact pointSpectrum_smul_adjoint_bilateralShiftOp_eq_empty _ (fun h0 ↦ h0not (h0 ▸ μ.2.1))

/-- **Lemma 3.18 (`main.tex:567-575`)**: If `A` is a self-adjoint operator on a separable
infinite-dimensional complex Hilbert space `H` with `σ(A) = σ_p(A) ∪ {0}`, `0` the unique
accumulation point of `σ(A)`, and dense range, then there exists a unitary spread `U` such that
both `U ∘L A` and `A ∘L U†` have empty point spectrum. -/
theorem exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspec : spectrum ℂ A = A.pointSpectrum ℂ ∪ {0})
    (hacc0 : AccPt (0 : ℂ) (𝓟 (spectrum ℂ A)))
    (hnoacc : ∀ μ : ℂ, μ ≠ 0 → ¬ AccPt μ (𝓟 (spectrum ℂ A)))
    (hdense : DenseRange A) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp1, hp2⟩ :=
    exists_permOp_empty_pointSpectrum_of_unique_accPt_zero hinf hA hspec hacc0 hnoacc hdense
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp1, hp2⟩

/-- **Lemma 3.16 (`main.tex:443-453`)**: Direct proof for the case where every eigenspace
`ker(A - tI)` (`t ∈ σ_p(A)`) is one-dimensional. -/
theorem exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero_finrank_one
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspec : spectrum ℂ A = A.pointSpectrum ℂ ∪ {0})
    (hacc0 : AccPt (0 : ℂ) (𝓟 (spectrum ℂ A)))
    (hnoacc : ∀ μ : ℂ, μ ≠ 0 → ¬ AccPt μ (𝓟 (spectrum ℂ A)))
    (hdim1 : ∀ μ ∈ A.pointSpectrum ℂ,
      Module.finrank ℂ (LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = 1)
    (hdense : DenseRange A) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L U†).pointSpectrum ℂ = ∅ := by
  classical
  have : Nontrivial H := nontrivial_of_not_finiteDimensional hinf
  have h0not : (0 : ℂ) ∉ A.pointSpectrum ℂ :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA).mp hdense
  have hspan_all :
      (⨆ μ ∈ A.pointSpectrum ℂ,
        LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ :=
    iSup_eigenspace_topologicalClosure_eq_top_of_subset hA hdense (hspec ▸ Set.Subset.rfl)
  let E (μ : ℂ) := LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
  have : ∀ μ : A.pointSpectrum ℂ, FiniteDimensional ℂ (E μ.1) := fun μ ↦
    Module.finite_of_finrank_pos (by rw [hdim1 μ.1 μ.2]; exact one_pos)
  let bE (μ : A.pointSpectrum ℂ) :
      OrthonormalBasis (Fin (Module.finrank ℂ (E μ.1))) ℂ (E μ.1) :=
    stdOrthonormalBasis ℂ (E μ.1)
  let i₀ (μ : A.pointSpectrum ℂ) : Fin (Module.finrank ℂ (E μ.1)) :=
    ⟨0, by rw [hdim1 μ.1 μ.2]; exact one_pos⟩
  let e₀ : A.pointSpectrum ℂ → H := fun μ ↦ (bE μ (i₀ μ)).1
  have he₀_eig : ∀ μ : A.pointSpectrum ℂ, A (e₀ μ) = μ.1 • e₀ μ := fun μ ↦
    sub_eq_zero.mp ((LinearMap.mem_ker).mp (bE μ (i₀ μ)).2)
  have he₀_ortho : Orthonormal ℂ e₀ := by
    refine ⟨fun μ ↦ (bE μ).orthonormal.1 (i₀ μ), fun μ ν hne ↦ ?_⟩
    exact inner_eq_zero_of_eigenvector hA (fun h ↦ hne (Subtype.ext h)) (he₀_eig μ) (he₀_eig ν)
  have : Countable (A.pointSpectrum ℂ) := Set.Countable.to_subtype (countable_pointSpectrum hA)
  have : Infinite (A.pointSpectrum ℂ) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hpt_fin : (A.pointSpectrum ℂ).Finite := Set.finite_coe_iff.mp hfin
    have hspec_fin : (spectrum ℂ A).Finite := by
      rw [hspec]; exact hpt_fin.union (Set.finite_singleton 0)
    have hopen : IsOpen ((spectrum ℂ A \ {0})ᶜ) := hspec_fin.sdiff.isClosed.isOpen_compl
    rw [accPt_iff_nhds] at hacc0
    obtain ⟨z, ⟨hz_nhds, hz_spec⟩, hz0⟩ := hacc0 _ (hopen.mem_nhds (by simp))
    exact hz_nhds ⟨hz_spec, hz0⟩
  let τ : ℕ ≃ A.pointSpectrum ℂ :=
    Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := A.pointSpectrum ℂ))
  have hdense_e : ⊤ ≤ (Submodule.span ℂ (Set.range (e₀ ∘ τ))).topologicalClosure := by
    rw [← hspan_all]
    refine Submodule.topologicalClosure_mono (iSup₂_le fun μ hμ ↦ ?_)
    let μ' : A.pointSpectrum ℂ := ⟨μ, hμ⟩
    intro x hx
    have hx_span : (⟨x, hx⟩ : E μ'.1) ∈ Submodule.span ℂ (Set.range (bE μ')) := by
      rw [Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card
        (bE μ').orthonormal.linearIndependent).trans (Fintype.card_fin _))]; trivial
    have hmap : (Submodule.span ℂ (Set.range (bE μ'))).map (E μ'.1).subtype ≤
        Submodule.span ℂ (Set.range (e₀ ∘ τ)) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      have hi : i = i₀ μ' := Fin.ext (by
        have hlt : (i : ℕ) < 1 := Nat.lt_of_lt_of_eq i.isLt (hdim1 μ'.1 μ'.2)
        simp only [i₀]
        omega)
      rw [hi]
      exact Submodule.subset_span ⟨τ.symm μ', by
        dsimp only [Function.comp_apply, e₀]; rw [τ.apply_symm_apply]; rfl⟩
    exact hmap (Submodule.mem_map_of_mem hx_span)
  let e : HilbertBasis ℕ ℂ H := HilbertBasis.mk (he₀_ortho.comp τ τ.injective) hdense_e
  let w : ℕ → ℂ := fun n ↦ (τ n).1
  have hw_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C :=
    ⟨‖A‖, fun n ↦ spectrum.norm_le_norm_of_mem (A.pointSpectrum_subset_spectrum (τ n).2)⟩
  have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n h0 ↦ h0not (h0 ▸ (τ n).2)
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    refine tendsto_zero_of_unique_accPt_zero hnoacc
      (fun n ↦ A.pointSpectrum_subset_spectrum (τ n).2) fun ν _ ↦ ?_
    by_cases hν : ν ∈ A.pointSpectrum ℂ
    · refine (Set.finite_singleton (τ.symm ⟨ν, hν⟩)).subset fun n hn ↦ ?_
      exact τ.eq_symm_apply.mpr (Subtype.ext hn)
    · have hemp : {n : ℕ | w n = ν} = ∅ := by
        ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro rfl; exact hν (τ n).2
      rw [hemp]; exact Set.finite_empty
  have hA_diag : A = diagOp e w hw_bdd := by
    refine clm_ext_hilbertBasis e fun n ↦ ?_
    have he_eq : e n = e₀ (τ n) := by simp [e]
    rw [diagOp_apply_basis, he_eq]
    exact he₀_eig (τ n)
  let U : H →L[ℂ] H := permOp e bilateralShiftPerm
  have hp1 : (U ∘L A).pointSpectrum ℂ = ∅ := by
    rw [hA_diag]
    exact pointSpectrum_permOp_comp_diagOp_eq_empty_of_tendsto_negSucc e bilateralChain
      bilateralShiftPerm_bilateralChain hw_bdd hw_ne
      (hw_lim.comp (tendsto_atTop_of_injective_nat fun _ _ h ↦
        Int.negSucc.inj (bilateralChain.injective h)))
  have hp2 : (A ∘L U†).pointSpectrum ℂ = ∅ := by
    rw [hA_diag]
    exact pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_tendsto_ofNat e bilateralChain
      bilateralShiftPerm_bilateralChain hw_bdd hw_ne
      (hw_lim.comp (tendsto_atTop_of_injective_nat fun _ _ h ↦
        Int.ofNat.inj (bilateralChain.injective h)))
  exact ⟨U, isUnitarySpread_permOp e bilateralShiftPerm, hp1, hp2⟩

/-- **Corollary 3.17 (`main.tex:550-562`)**: Under the hypotheses of `BasicLemma`,
there exists a unitary spread `U` such that `(U ∘L A).pointSpectrum ℂ = ∅`, every
`μ • 1 - U ∘L A` has dense range, and `σ_S(U ∘L A) = ∅`. -/
theorem exists_unitarySpread_denseRange_sub_smul_of_unique_accPt_zero_finrank_one
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspec : spectrum ℂ A = A.pointSpectrum ℂ ∪ {0})
    (hacc0 : AccPt (0 : ℂ) (𝓟 (spectrum ℂ A)))
    (hnoacc : ∀ μ : ℂ, μ ≠ 0 → ¬ AccPt μ (𝓟 (spectrum ℂ A)))
    (hdim1 : ∀ μ ∈ A.pointSpectrum ℂ,
      Module.finrank ℂ (LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = 1)
    (hdense : DenseRange A) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧
      (U ∘L A).pointSpectrum ℂ = ∅ ∧
      (∀ μ : ℂ, DenseRange (μ • (1 : H →L[ℂ] H) - U ∘L A)) ∧
      schauderSpectrum (U ∘L A) = ∅ := by
  obtain ⟨U, hspread, hp1, hp2⟩ :=
    exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero_finrank_one
      hinf hA hspec hacc0 hnoacc hdim1 hdense
  refine ⟨U, hspread, hp1, fun μ ↦ ?_,
    schauderSpectrum_eq_empty_of_pointSpectrum_empty hinf hA hp1 hp2⟩
  rw [denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint]
  have hadj : (U ∘L A)† = A ∘L U† := by rw [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq]
  rw [hadj, hp2]; exact Set.notMem_empty (star μ)

end BasicLemmaAndOnlyAcc

end

end Papers.arxiv_1204_4232

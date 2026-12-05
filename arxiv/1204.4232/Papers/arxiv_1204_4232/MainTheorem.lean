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
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.ErrataCounterexamples
public import Papers.arxiv_1204_4232.SchauderSpectrum

import Papers.arxiv_1204_4232.BasisEquivalence
import Papers.arxiv_1204_4232.ContinuousMain
import Papers.arxiv_1204_4232.DiscreteGeneral
import Papers.arxiv_1204_4232.DiscreteUniqueAcc
import Papers.arxiv_1204_4232.OrthogonalBlockSpreads
import Papers.arxiv_1204_4232.SpectralBands
import Papers.arxiv_1204_4232.SpectralHelpers
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Main Theorems of the Paper: Self-Adjoint Point-Spectrum Elimination and Empty Schauder Spectrum

This module combines the discrete-spectrum theorem (`DiscreteGeneral.lean`) and the
continuous-spectrum theorem (`ContinuousMain.lean`) to establish the main results of Cao, Tian, and
Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`):

1. **Theorem 3.3 (`maintheorem3_permOp`, `maintheorem3`)**: For every self-adjoint operator `A`
   with `0 ∉ σ_p(A)` on a separable infinite-dimensional complex Hilbert space `H`, there exists a
   unitary spread `U` (in fact a basis permutation unitary `permOp e σ`) such that
   `σ_p(U ∘L A) = σ_p(A ∘L U†) = ∅`.
2. **Self-adjoint empty Schauder spectrum (`mainTheorem_selfAdjoint_claim`,
   `mainTheorem_selfAdjoint_schauderSpectrum_empty`)**: Under the same hypotheses, there exists a
   unitary spread `U` such that `μ • 1 - U ∘L A` is injective with dense range for every `μ : ℂ`,
   and hence `σ_S(U ∘L A) = ∅`.
3. **Theorems 1.1 and 3.4 (`mainTheorem_thirdPaper`,
   `mainTheorem_thirdPaper_unitarySpread_polar`)**: For every Schauder operator `T` on a separable
   infinite-dimensional complex Hilbert space `H`, there exists `T' ∈ O_u(T)` (specifically
   `T' = U ∘L T.modulus` with `U` a unitary spread) such that `σ_S(T') = ∅`.
4. **Invariant-subspace remark (`unitaryOrbit_one_has_nontrivial_closed_invariant_subspace`)**:
   Every operator in the unitary orbit `O_u(1)` on an infinite-dimensional complex Hilbert space
   admits a nontrivial closed invariant subspace.
5. **Non-vacuity witnesses (`mainTheorem_nonvacuity_witness`)**: Concrete non-degenerate
   witnesses on `l2Seq` showing that the hypotheses of all main theorems are jointly inhabited.

## Main declarations

- `Papers.arxiv_1204_4232.maintheorem3_permOp`, `Papers.arxiv_1204_4232.maintheorem3`:
  Section 3.1 Theorem 3.3.
- `Papers.arxiv_1204_4232.mainTheorem_selfAdjoint_claim`,
  `Papers.arxiv_1204_4232.mainTheorem_selfAdjoint_schauderSpectrum_empty`: Section 3.1 Claim 3.5
  and empty Schauder spectrum corollary for self-adjoint operators.
- `Papers.arxiv_1204_4232.mainTheorem_thirdPaper`,
  `Papers.arxiv_1204_4232.mainTheorem_thirdPaper_unitarySpread_polar`: Theorem 1.1 and
  Theorem 3.4.
- `Papers.arxiv_1204_4232.unitaryOrbit_one_has_nontrivial_closed_invariant_subspace`: Section 3.1
  invariant-subspace remark for `O_u(1)`.
- `Papers.arxiv_1204_4232.mainTheorem_nonvacuity_witness`: concrete non-vacuity witnesses on
  `l2Seq`.

## Source correspondence

- `main.tex` (Section 1, lines 133--143; Section 3.1,
  Theorem 3.3, Theorem 3.4, Claim 3.5, and Remark 3.6,
  lines 308--350; Section 3.4, proof of Theorem 3.3, lines 1094--1115).

-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section EigenspaceSplitting

private lemma eigenspace_sup_inv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} (x : H)
    (hx : x ∈ ⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)) :
    A x ∈ ⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  let E : ℂ → Submodule ℂ H := fun μ ↦
    LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  let S₀ : Submodule ℂ H := ⨆ μ ∈ A.pointSpectrum ℂ, E μ
  refine Submodule.iSup_induction (fun μ ↦ ⨆ (_ : μ ∈ A.pointSpectrum ℂ), E μ)
    (motive := fun z ↦ A z ∈ S₀) hx (fun μ z hz ↦ ?_) (by rw [map_zero]; exact S₀.zero_mem)
    (fun u v hu hv ↦ by rw [map_add]; exact S₀.add_mem hu hv)
  refine Submodule.iSup_induction (fun _ ↦ E μ) (motive := fun z ↦ A z ∈ S₀) hz
    (fun hμ y hy ↦ ?_) (by rw [map_zero]; exact S₀.zero_mem)
    (fun u v hu hv ↦ by rw [map_add]; exact S₀.add_mem hu hv)
  have hAy : A y = μ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
  rw [hAy]
  exact S₀.smul_mem μ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hy))

private lemma eigenspaceClosure_inv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) :
    ∀ x ∈ (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure,
      A x ∈ (⨆ μ ∈ A.pointSpectrum ℂ,
        LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure := by
  let S₀ : Submodule ℂ H := ⨆ μ ∈ A.pointSpectrum ℂ,
    LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  intro x hx
  have himg : A x ∈ A '' closure (S₀ : Set H) := Set.mem_image_of_mem A hx
  have hclo := image_closure_subset_closure_image A.continuous himg
  have hsub : A '' (S₀ : Set H) ⊆ (S₀ : Set H) := by
    rintro _ ⟨y, hy, rfl⟩
    exact eigenspace_sup_inv y hy
  exact closure_mono hsub hclo

private lemma eigenspaceClosure_orth_inv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    ∀ y ∈ (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosureᗮ,
      A y ∈ (⨆ μ ∈ A.pointSpectrum ℂ,
        LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosureᗮ := by
  intro y hy u hu
  rw [Submodule.mem_orthogonal] at hy
  calc ⟪u, A y⟫_ℂ
      = ⟪(A†) u, y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left A y u).symm
    _ = ⟪A u, y⟫_ℂ := by rw [hA.adjoint_eq]
    _ = 0 := hy (A u) (eigenspaceClosure_inv A u hu)

private lemma eigenspace_restrictSA_topologicalClosure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H)
    (H₀ : Submodule ℂ H)
    (hH₀_eq : H₀ = (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure)
    (hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀) :
    let A₀ : H₀ →L[ℂ] H₀ := restrictSA A H₀ hH₀_inv
    (⨆ μ ∈ A₀.pointSpectrum ℂ,
      LinearMap.ker ((A₀ - μ • (1 : H₀ →L[ℂ] H₀) : H₀ →L[ℂ] H₀) : H₀ →ₗ[ℂ] H₀)).topologicalClosure =
        ⊤ := by
  intro A₀
  let E : ℂ → Submodule ℂ H := fun μ ↦
    LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  let S₀ : Submodule ℂ H := ⨆ μ ∈ A.pointSpectrum ℂ, E μ
  let E₀ : ℂ → Submodule ℂ H₀ := fun μ ↦
    LinearMap.ker ((A₀ - μ • (1 : H₀ →L[ℂ] H₀) : H₀ →L[ℂ] H₀) : H₀ →ₗ[ℂ] H₀)
  let S₀' : Submodule ℂ H₀ := ⨆ μ ∈ A₀.pointSpectrum ℂ, E₀ μ
  have hpt_sub : A.pointSpectrum ℂ ⊆ A₀.pointSpectrum ℂ := by
    intro μ hμ
    obtain ⟨v, hv0, hv⟩ := mem_pointSpectrum_iff_exists_ne_zero.mp hμ
    have hv_ker : v ∈ E μ := by
      rw [LinearMap.mem_ker]
      change A v - μ • v = 0
      rw [hv, sub_self]
    have hv_H₀ : v ∈ H₀ := by
      rw [hH₀_eq]
      exact subset_closure (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hv_ker))
    refine mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨⟨v, hv_H₀⟩, ?_, ?_⟩
    · exact fun h ↦ hv0 (congrArg Subtype.val h)
    · apply Subtype.ext
      simpa [A₀] using hv
  have hS₀_le : S₀ ≤ S₀'.map H₀.subtype := by
    refine iSup₂_le fun μ hμ x hx ↦ ?_
    have hx_H₀ : x ∈ H₀ := by
      rw [hH₀_eq]
      exact subset_closure (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hx))
    have hx_E₀ : (⟨x, hx_H₀⟩ : H₀) ∈ E₀ μ := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      rw [LinearMap.mem_ker] at hx
      simpa [A₀] using hx
    refine Submodule.mem_map.mpr ⟨⟨x, hx_H₀⟩, ?_, rfl⟩
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (hpt_sub hμ) hx_E₀)
  rw [eq_top_iff]
  intro z _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hz_H₀ : z.1 ∈ S₀.topologicalClosure := by rw [← hH₀_eq]; exact z.2
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hz_H₀
  obtain ⟨w, hw_mem, hw_dist⟩ := hz_H₀ ε hε
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := Submodule.mem_map.mp (hS₀_le hw_mem)
  refine ⟨w₀, hw₀_mem, ?_⟩
  change dist z.1 (w₀ : H) < ε
  have hw₀_val : (w₀ : H) = w := hw₀_eq
  rw [hw₀_val]
  exact hw_dist

end EigenspaceSplitting

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.3 (`main.tex:308-312, 1094-1115`)**,
permutation unitary form: if `A` is a self-adjoint operator on a separable infinite-dimensional
complex Hilbert space `H` with `0 ∉ σ_p(A)`, then there exist an orthonormal basis
`e : HilbertBasis ℕ ℂ H` and a bijection `σ : ℕ ≃ ℕ` such that
`σ_p(permOp e σ ∘L A) = σ_p(A ∘L (permOp e σ)†) = ∅`. -/
theorem maintheorem3_permOp
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h0 : (0 : ℂ) ∉ A.pointSpectrum ℂ) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  let E : ℂ → Submodule ℂ H := fun μ ↦
    LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  let S₀ : Submodule ℂ H := ⨆ μ ∈ A.pointSpectrum ℂ, E μ
  let H₀ : Submodule ℂ H := S₀.topologicalClosure
  let H₁ : Submodule ℂ H := H₀ᗮ
  have hH₀_closed : IsClosed (H₀ : Set H) := Submodule.isClosed_topologicalClosure S₀
  have hH₁_closed : IsClosed (H₁ : Set H) := H₀.isClosed_orthogonal
  have : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
  have : CompleteSpace H₁ := hH₁_closed.completeSpace_coe
  have hH₀_inv : ∀ x ∈ H₀, A x ∈ H₀ := eigenspaceClosure_inv A
  have hH₁_inv : ∀ y ∈ H₁, A y ∈ H₁ := eigenspaceClosure_orth_inv hA
  have hdense_A : DenseRange A :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA).mpr h0
  let A₀ : H₀ →L[ℂ] H₀ := restrictSA A H₀ hH₀_inv
  let A₁ : H₁ →L[ℂ] H₁ := restrictSA A H₁ hH₁_inv
  have hA₀ : IsSelfAdjoint A₀ := isSelfAdjoint_restrictSA hA H₀ hH₀_closed hH₀_inv
  have hA₁ : IsSelfAdjoint A₁ := isSelfAdjoint_restrictSA hA H₁ hH₁_closed hH₁_inv
  have hp_A₁ : A₁.pointSpectrum ℂ = ∅ := by
    ext μ
    simp only [mem_pointSpectrum_iff_exists_ne_zero, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro y hy0 hμy
    have hAy : A y.1 = μ • y.1 := by
      have h1 := congrArg Subtype.val hμy
      simpa [A₁] using h1
    have hμp : μ ∈ A.pointSpectrum ℂ :=
      mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨y.1, Subtype.coe_ne_coe.mpr hy0, hAy⟩
    have hy_H₀ : y.1 ∈ H₀ := subset_closure (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem
      hμp (by rw [LinearMap.mem_ker]; change A y.1 - μ • y.1 = 0; rw [hAy, sub_self])))
    exact hy0 (Subtype.ext (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal H₀ y.1).mp y.2 _ hy_H₀)))
  by_cases hH₀_fin : FiniteDimensional ℂ H₀
  · have hdim_fin : ∀ μ ∈ A.pointSpectrum ℂ, FiniteDimensional ℂ (E μ) := fun μ hμ ↦ by
      have hle : E μ ≤ H₀ := fun x hx ↦
        subset_closure (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hx))
      exact Submodule.finiteDimensional_of_le hle
    have hp_fin : (A.pointSpectrum ℂ).Finite := by
      classical
      have hex : ∀ μ : A.pointSpectrum ℂ, ∃ x : H, x ≠ 0 ∧ A x = μ.1 • x :=
        fun μ ↦ mem_pointSpectrum_iff_exists_ne_zero.mp μ.2
      let u : A.pointSpectrum ℂ → H₀ := fun μ ↦
        ⟨((‖Classical.choose (hex μ)‖⁻¹ : ℝ) : ℂ) • Classical.choose (hex μ), by
          let x := Classical.choose (hex μ)
          have hx_ker : x ∈ E μ.1 := by
            rw [LinearMap.mem_ker]
            change A x - μ.1 • x = 0
            rw [(Classical.choose_spec (hex μ)).2, sub_self]
          exact H₀.smul_mem _ (subset_closure
            (Submodule.mem_iSup_of_mem μ.1 (Submodule.mem_iSup_of_mem μ.2 hx_ker)))⟩
      have hu_eig : ∀ μ : A.pointSpectrum ℂ, A (u μ).1 = μ.1 • (u μ).1 := fun μ ↦ by
        dsimp only [u]
        rw [map_smul, (Classical.choose_spec (hex μ)).2, smul_comm]
      have hu_ortho : Orthonormal ℂ u := by
        refine ⟨fun μ ↦ ?_, fun μ ν hμν ↦ ?_⟩
        · have hx0 := (Classical.choose_spec (hex μ)).1
          change ‖((‖Classical.choose (hex μ)‖⁻¹ : ℝ) : ℂ) • Classical.choose (hex μ)‖ = 1
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
        · change ⟪(u μ).1, (u ν).1⟫_ℂ = 0
          exact inner_eq_zero_of_eigenvector hA (fun h ↦ hμν (Subtype.ext h))
            (hu_eig μ) (hu_eig ν)
      have : Finite (A.pointSpectrum ℂ) := hu_ortho.linearIndependent.finite
      exact Set.toFinite (A.pointSpectrum ℂ)
    exact continuousCase_main_permOp hinf hA hp_fin hdim_fin hdense_A
  · by_cases hH₁_fin : FiniteDimensional ℂ H₁
    · have htop_bot : (⊤ : Submodule ℂ H₁) = ⊥ :=
        submodule_eq_bot_of_finiteDimensional_of_pointSpectrum_empty hp_A₁ (⊤ : Submodule ℂ H₁)
          (fun _ _ ↦ trivial) inferInstance
      have hH₁_bot : H₁ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        have hmem : (⟨y, hy⟩ : H₁) ∈ (⊥ : Submodule ℂ H₁) := htop_bot ▸ trivial
        exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hmem)
      have hH₀_top : H₀ = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨u, hu, w, hw, rfl⟩ := H₀.exists_add_mem_mem_orthogonal x
        have hw0 : w = 0 := (Submodule.mem_bot ℂ).mp (hH₁_bot ▸ hw)
        simpa [hw0] using hu
      exact discreteCase_main_permOp hinf hA hH₀_top hdense_A
    · have h0_A₀ : (0 : ℂ) ∉ A₀.pointSpectrum ℂ := fun hmem ↦ by
        obtain ⟨y, hy0, hy⟩ := mem_pointSpectrum_iff_exists_ne_zero.mp hmem
        have hAy : A y.1 = (0 : ℂ) • y.1 := by
          have h1 := congrArg Subtype.val hy
          simpa [A₀] using h1
        exact h0 (mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨y.1, Subtype.coe_ne_coe.mpr hy0, hAy⟩)
      have hdense_A₀ : DenseRange A₀ :=
        (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA₀).mpr h0_A₀
      have hspan_A₀ : (⨆ μ ∈ A₀.pointSpectrum ℂ,
          LinearMap.ker ((A₀ - μ • (1 : H₀ →L[ℂ] H₀) : H₀ →L[ℂ] H₀) :
            H₀ →ₗ[ℂ] H₀)).topologicalClosure = ⊤ :=
        eigenspace_restrictSA_topologicalClosure A H₀ rfl hH₀_inv
      obtain ⟨e₀, σ₀, hp0_left, hp0_right⟩ :=
        discreteCase_main_permOp hH₀_fin hA₀ hspan_A₀ hdense_A₀
      obtain ⟨e₁⟩ := nonempty_hilbertBasis_nat_of_separable_infiniteDimensional (H := H₁) hH₁_fin
      have hid₁ : permOp e₁ (Equiv.refl ℕ) = 1 := clm_ext_hilbertBasis e₁ fun k ↦ by
        rw [permOp_apply_basis]; rfl
      let M : Bool → Submodule ℂ H := fun b ↦ if b then H₁ else H₀
      have hM_closed : ∀ b, IsClosed (M b : Set H)
        | false => hH₀_closed
        | true => hH₁_closed
      have hM_orth : ∀ b₁ b₂, b₁ ≠ b₂ → ∀ u ∈ M b₁, ∀ v ∈ M b₂, ⟪u, v⟫_ℂ = 0 := by
        rintro (_ | _) (_ | _) hne u hu v hv
        · exact absurd rfl hne
        · exact (Submodule.mem_orthogonal H₀ v).mp hv u hu
        · rw [← inner_conj_symm, (Submodule.mem_orthogonal H₀ u).mp hu v hv, map_zero]
        · exact absurd rfl hne
      have hM_dense : (⨆ b : Bool, M b).topologicalClosure = ⊤ := by
        have hsup_top : (⨆ b : Bool, M b) = ⊤ := by
          rw [eq_top_iff]
          intro x _
          obtain ⟨u, hu, w, hw, rfl⟩ := H₀.exists_add_mem_mem_orthogonal x
          exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem false hu)
            (Submodule.mem_iSup_of_mem true hw)
        rw [hsup_top]
        exact top_unique (Submodule.le_topologicalClosure _)
      have hM_inv : ∀ b, ∀ x ∈ M b, A x ∈ M b
        | false, x, hx => hH₀_inv x hx
        | true, x, hx => hH₁_inv x hx
      let e_blk : ∀ b : Bool, HilbertBasis ℕ ℂ (M b)
        | false => e₀
        | true => e₁
      let σ_blk : Bool → ℕ ≃ ℕ
        | false => σ₀
        | true => Equiv.refl ℕ
      refine glue_orthogonal_blocks_empty_pointSpectrum hA M hM_closed hM_orth hM_dense hM_inv
        e_blk σ_blk ?_ ?_
      · rintro (_ | _)
        · exact hp0_left
        · have hcomp : permOp e₁ (Equiv.refl ℕ) ∘L restrictSA A (M true) (hM_inv true) = A₁ := by
            rw [hid₁]; ext x; rfl
          change (permOp e₁ (Equiv.refl ℕ) ∘L
            restrictSA A (M true) (hM_inv true)).pointSpectrum ℂ = ∅
          rwa [hcomp]
      · rintro (_ | _)
        · exact hp0_right
        · have hcomp : restrictSA A (M true) (hM_inv true) ∘L (permOp e₁ (Equiv.refl ℕ))† = A₁ := by
            rw [hid₁, ContinuousLinearMap.adjoint_one]; ext x; rfl
          change (restrictSA A (M true) (hM_inv true) ∘L
            (permOp e₁ (Equiv.refl ℕ))†).pointSpectrum ℂ = ∅
          rwa [hcomp]

/-- **Theorem 3.3 (`main.tex:308-312`)**,
unitary-spread form: if `A` is a self-adjoint operator on a separable infinite-dimensional complex
Hilbert space `H` with `0 ∉ σ_p(A)`, then there exists a unitary spread `U` such that
`σ_p(U ∘L A) = σ_p(A ∘L U†) = ∅`. -/
theorem maintheorem3
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h0 : (0 : ℂ) ∉ A.pointSpectrum ℂ) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp1, hp2⟩ := maintheorem3_permOp hinf hA h0
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp1, hp2⟩

/-- **Claim 3.5 (`main.tex:322-326`)**: If `A` is a self-adjoint operator with
`0 ∉ σ_p(A)` on a separable infinite-dimensional complex Hilbert space `H`, then there exists a
unitary spread `U` such that `μ • 1 - U ∘L A` is injective and has dense range for every
`μ : ℂ`. -/
theorem mainTheorem_selfAdjoint_claim
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h0 : (0 : ℂ) ∉ A.pointSpectrum ℂ) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧
      ∀ μ : ℂ,
        Function.Injective (μ • (1 : H →L[ℂ] H) - U ∘L A) ∧
        DenseRange (μ • (1 : H →L[ℂ] H) - U ∘L A) := by
  obtain ⟨U, hspread, hp1, hp2⟩ := maintheorem3 hinf hA h0
  refine ⟨U, hspread, fun μ ↦ ⟨?_, ?_⟩⟩
  · rw [injective_sub_smul_iff_not_mem_pointSpectrum, hp1]
    exact Set.notMem_empty μ
  · rw [denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint]
    have hadj : (U ∘L A)† = A ∘L U† := by
      rw [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq]
    rw [hadj, hp2]
    exact Set.notMem_empty (star μ)

/-- **Self-Adjoint Empty Schauder Spectrum (`main.tex:140-142`)**: If `A` is a self-adjoint operator
with `0 ∉ σ_p(A)` on a separable infinite-dimensional complex Hilbert space `H`, then there exists a
unitary spread `U` such that `σ_S(U ∘L A) = ∅`. -/
theorem mainTheorem_selfAdjoint_schauderSpectrum_empty
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h0 : (0 : ℂ) ∉ A.pointSpectrum ℂ) :
    ∃ U : H →L[ℂ] H, IsUnitarySpread U ∧ schauderSpectrum (U ∘L A) = ∅ := by
  obtain ⟨U, hspread, hp1, hp2⟩ := maintheorem3 hinf hA h0
  exact ⟨U, hspread, schauderSpectrum_eq_empty_of_pointSpectrum_empty hinf hA hp1 hp2⟩

/-- **Theorem 1.1 and Theorem 3.4 (`main.tex:134-142, 317-337`)**, polar unitary-spread
form: for every Schauder operator `T` on a separable infinite-dimensional complex Hilbert space
`H`, there exists a unitary spread `U` such that `T' = U ∘L T.modulus` belongs to `O_u(T)` and
`σ_S(T') = ∅`. -/
theorem mainTheorem_thirdPaper_unitarySpread_polar
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSchauderOperator T) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L T.modulus) ∈ unitaryOrbit T ∧
      schauderSpectrum (U ∘L T.modulus) = ∅ := by
  have hinj : Function.Injective T := hT.injective
  have hdense : DenseRange T := hT.denseRange
  have hmod_inj : Function.Injective T.modulus := injective_modulus_of_injective hinj
  have h0 : (0 : ℂ) ∉ T.modulus.pointSpectrum ℂ := by
    rw [← injective_sub_smul_iff_not_mem_pointSpectrum]
    have hsub : (0 : ℂ) • (1 : H →L[ℂ] H) - T.modulus = -T.modulus := by simp
    rw [hsub]
    exact neg_injective.comp hmod_inj
  obtain ⟨U, hspread, hspec⟩ :=
    mainTheorem_selfAdjoint_schauderSpectrum_empty hinf T.isSelfAdjoint_modulus h0
  have hU : U ∈ unitary (H →L[ℂ] H) := ((isUnitarySpread_iff U).mp hspread).1
  have horb : U ∘L T.modulus ∈ unitaryOrbit T := by
    rw [unitaryOrbit_eq_unitaryOrbit_modulus hinj hdense, mem_unitaryOrbit_iff]
    exact ⟨U, hU, rfl⟩
  exact ⟨U, hspread, horb, hspec⟩

/-- **Theorem 1.1 and Theorem 3.4 (`main.tex:134-136, 317-319`)**: For every Schauder
operator `T` on a separable infinite-dimensional complex Hilbert space `H`, there exists
`T' ∈ O_u(T)` such that `σ_S(T') = ∅`. -/
theorem mainTheorem_thirdPaper
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSchauderOperator T) :
    ∃ T' ∈ unitaryOrbit T, schauderSpectrum T' = ∅ := by
  obtain ⟨U, _, horb, hspec⟩ := mainTheorem_thirdPaper_unitarySpread_polar hinf hT
  exact ⟨U ∘L T.modulus, horb, hspec⟩

end MainTheorems

section InvariantSubspaceRemarkAndWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Remark 3.6 (`main.tex:344-348`)**: Every operator `T ∈ O_u(1)` on an infinite-dimensional
complex Hilbert space admits a nontrivial closed invariant subspace. -/
theorem unitaryOrbit_one_has_nontrivial_closed_invariant_subspace
    (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : T ∈ unitaryOrbit (1 : H →L[ℂ] H)) :
    ∃ W : Submodule ℂ H,
      IsClosed (W : Set H) ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ x ∈ W, T x ∈ W := by
  rw [mem_unitaryOrbit_iff] at hT
  obtain ⟨U, hU, rfl⟩ := hT
  have hcomp1 : U ∘L (1 : H →L[ℂ] H) = U := by ext x; simp
  rw [hcomp1]
  by_cases hp : (U.pointSpectrum ℂ).Nonempty
  · obtain ⟨μ, hμ⟩ := hp
    obtain ⟨v, hv0, hv⟩ := mem_pointSpectrum_iff_exists_ne_zero.mp hμ
    let W : Submodule ℂ H := Submodule.span ℂ ({v} : Set H)
    have hW_fin : FiniteDimensional ℂ W :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
    refine ⟨W, W.isClosed_of_finiteDimensional, ?_, ?_, ?_⟩
    · rw [Submodule.ne_bot_iff]
      exact ⟨v, Submodule.mem_span_singleton_self v, hv0⟩
    · intro htop
      have hfinTop : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hW_fin
      exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hv, smul_comm]
      exact W.smul_mem μ (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hp
    have : Nontrivial H := nontrivial_of_not_finiteDimensional hinf
    have : IsStarNormal U := ⟨by
      rw [Unitary.mem_iff] at hU
      rw [ContinuousLinearMap.star_eq_adjoint] at hU ⊢
      exact hU.1.trans hU.2.symm⟩
    obtain ⟨z₁, hz₁⟩ := spectrum.nonempty U
    have hex_z₂ : ∃ z₂ ∈ spectrum ℂ U, z₂ ≠ z₁ := by
      by_contra hall
      push Not at hall
      let f : TauCeti.BoundedBorelFunction (spectrum ℂ U) :=
        TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ U))
      have hfz₁ : f = z₁ • (1 : TauCeti.BoundedBorelFunction (spectrum ℂ U)) := by
        ext z
        simp only [f, TauCeti.BoundedBorelFunction.ofContinuousMap_apply,
          TauCeti.BoundedBorelFunction.smul_apply, TauCeti.BoundedBorelFunction.one_apply,
          mul_one]
        exact hall z.1 z.2
      have hU_scalar : U = z₁ • (1 : H →L[ℂ] H) := by
        have hid := U.borelCalculus_restrict_id
        change U.borelCalculus f = U at hid
        rw [hfz₁, map_smul, map_one] at hid
        exact hid.symm
      obtain ⟨x, hx0⟩ := exists_ne (0 : H)
      have hz₁_pt : z₁ ∈ U.pointSpectrum ℂ :=
        mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨x, hx0, by simp [hU_scalar]⟩
      rw [hp] at hz₁_pt
      exact Set.notMem_empty z₁ hz₁_pt
    obtain ⟨z₂, hz₂, hz₂_ne⟩ := hex_z₂
    let r : ℝ := ‖z₁ - z₂‖ / 2
    have hr : 0 < r := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz₂_ne.symm))
    let S₁ : Set (spectrum ℂ U) := Subtype.val ⁻¹' Metric.ball z₁ r
    let S₂ : Set (spectrum ℂ U) := Subtype.val ⁻¹' Metric.ball z₂ r
    have hS₁_open : IsOpen S₁ := Metric.isOpen_ball.preimage continuous_subtype_val
    have hS₂_open : IsOpen S₂ := Metric.isOpen_ball.preimage continuous_subtype_val
    have hS₁_ne : S₁.Nonempty := ⟨⟨z₁, hz₁⟩, Metric.mem_ball_self hr⟩
    have hS₂_ne : S₂.Nonempty := ⟨⟨z₂, hz₂⟩, Metric.mem_ball_self hr⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [S₁, S₂, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at h1 h2
      have htri : ‖z₁ - z₂‖ ≤ ‖(z : ℂ) - z₁‖ + ‖(z : ℂ) - z₂‖ := by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub z₁ (z : ℂ) z₂
      dsimp only [r] at h1 h2
      linarith
    let P₁ := U.spectralPVM.proj S₁ hS₁_open.measurableSet
    let P₂ := U.spectralPVM.proj S₂ hS₂_open.measurableSet
    have hP₁_ne : P₁ ≠ 0 := U.spectralPVM_proj_ne_zero hS₁_open hS₁_ne
    have hP₂_ne : P₂ ≠ 0 := U.spectralPVM_proj_ne_zero hS₂_open hS₂_ne
    have hP_mul0 : P₁ * P₂ = 0 :=
      U.spectralPVM.proj_mul_eq_zero_of_disjoint hS₁_open.measurableSet hS₂_open.measurableSet hdisj
    let W : Submodule ℂ H := P₁.range
    have hW_mem : ∀ x : H, x ∈ W ↔ P₁ x = x := fun x ↦
      ⟨fun ⟨y, hy⟩ ↦ by rw [← hy]; exact U.spectralPVM.proj_apply_proj S₁ hS₁_open.measurableSet y,
        fun hx ↦ ⟨x, hx⟩⟩
    have hW_closed : IsClosed (W : Set H) := by
      have heq : (W : Set H) = {x : H | P₁ x = x} := Set.ext hW_mem
      rw [heq]
      exact isClosed_eq P₁.continuous continuous_id
    refine ⟨W, hW_closed, ?_, ?_, ?_⟩
    · rw [Submodule.ne_bot_iff]
      have hex : ∃ x : H, P₁ x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hP₁_ne
        ext x
        exact hall x
      obtain ⟨x, hx⟩ := hex
      exact ⟨P₁ x, LinearMap.mem_range_self _ x, hx⟩
    · intro htop
      have hex : ∃ y : H, P₂ y ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hP₂_ne
        ext y
        exact hall y
      obtain ⟨y, hy⟩ := hex
      have hmemW : P₂ y ∈ W := by rw [htop]; trivial
      have hP₁P₂ : P₁ (P₂ y) = P₂ y := (hW_mem (P₂ y)).mp hmemW
      have h0 : P₁ (P₂ y) = 0 := by change (P₁ * P₂) y = 0; rw [hP_mul0, zero_apply]
      exact hy (hP₁P₂.symm.trans h0)
    · intro x hx
      have hcomm : Commute P₁ U :=
        (U.forall_commute_spectralPVM_proj_iff P₁).mp fun C hC ↦
          U.spectralPVM.proj_mul_comm S₁ C hS₁_open.measurableSet hC
      rw [hW_mem] at hx ⊢
      calc P₁ (U x)
          = (P₁ * U) x := rfl
        _ = (U * P₁) x := by rw [hcomm.eq]
        _ = U (P₁ x) := rfl
        _ = U x := by rw [hx]

/-- Concrete non-vacuity witnesses on `l2Seq`:
1. The self-adjoint harmonic diagonal operator `A = diag(1 / (n + 1))` satisfies `0 ∉ σ_p(A)` and
   `σ_S(A) ≠ ∅`, while admitting a unitary spread `U` with `σ_p(U ∘L A) = σ_p(A ∘L U†) = ∅` and
   `σ_S(U ∘L A) = ∅`.
2. The compact injective bilateral weighted shift `T = cibwsOp e` is a Schauder operator
   admitting `T' ∈ O_u(T)` with `σ_S(T') = ∅`. -/
theorem mainTheorem_nonvacuity_witness :
    (∃ A : l2Seq →L[ℂ] l2Seq,
      IsSelfAdjoint A ∧
      (0 : ℂ) ∉ A.pointSpectrum ℂ ∧
      schauderSpectrum A ≠ ∅ ∧
      ∃ U : l2Seq →L[ℂ] l2Seq,
        IsUnitarySpread U ∧
        (U ∘L A).pointSpectrum ℂ = ∅ ∧
        (A ∘L U†).pointSpectrum ℂ = ∅ ∧
        schauderSpectrum (U ∘L A) = ∅) ∧
    (∃ T : l2Seq →L[ℂ] l2Seq,
      IsCompactOperator T ∧
      IsSchauderOperator T ∧
      ∃ T' ∈ unitaryOrbit T, schauderSpectrum T' = ∅) := by
  have _ : TopologicalSpace.SeparableSpace l2Seq := separableSpace_l2Seq
  let e : HilbertBasis ℕ ℂ l2Seq := default
  let w : ℕ → ℂ := fun n ↦ (1 : ℂ) / ((n : ℂ) + 1)
  have hwbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C := ⟨1, fun n ↦ by
    rw [show w n = 1 / ((n : ℂ) + 1) from rfl, one_div, norm_inv]
    have hcast : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)⟩
  let A : l2Seq →L[ℂ] l2Seq := diagOp e w hwbdd
  have hAsa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine clm_ext_hilbertBasis e fun i ↦ ?_
    apply e.repr.injective
    ext j
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      ContinuousLinearMap.adjoint_inner_right, diagOp_apply_basis, diagOp_apply_basis,
      inner_smul_left, inner_smul_right, starRingEnd_apply]
    have hstar : star (w j) = w j := by simp [w]
    rw [hstar]
    by_cases hij : j = i
    · subst hij; rfl
    · simp [e.orthonormal.2 hij]
  have h0not : (0 : ℂ) ∉ A.pointSpectrum ℂ := by
    rw [pointSpectrum_diagOp]
    rintro ⟨n, hn⟩
    have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact one_ne_zero (div_eq_zero_iff.mp hn |>.resolve_right hne)
  have hspec_ne : schauderSpectrum A ≠ ∅ := by
    intro heq
    have h1 : (1 : ℂ) ∈ schauderSpectrum A := by
      rw [schauderSpectrum_harmonicDiagOp not_finiteDimensional_l2Seq e hwbdd]
      exact ⟨0, by norm_num⟩
    rw [heq] at h1
    exact Set.notMem_empty 1 h1
  obtain ⟨U, hspread, hp1, hp2⟩ := maintheorem3 not_finiteDimensional_l2Seq hAsa h0not
  have hspecU : schauderSpectrum (U ∘L A) = ∅ :=
    schauderSpectrum_eq_empty_of_pointSpectrum_empty not_finiteDimensional_l2Seq hAsa hp1 hp2
  have hT_comp : IsCompactOperator (cibwsOp e) := isCompactOperator_cibwsOp e
  have hT_sch : IsSchauderOperator (cibwsOp e) :=
    isSchauderOperator_cibwsOp not_finiteDimensional_l2Seq e
  obtain ⟨T', hT'_orb, hT'_spec⟩ := mainTheorem_thirdPaper not_finiteDimensional_l2Seq hT_sch
  exact ⟨⟨A, hAsa, h0not, hspec_ne, U, hspread, hp1, hp2, hspecU⟩,
    ⟨cibwsOp e, hT_comp, hT_sch, T', hT'_orb, hT'_spec⟩⟩

end InvariantSubspaceRemarkAndWitness

end

end Papers.arxiv_1204_4232

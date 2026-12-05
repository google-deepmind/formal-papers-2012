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
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.DiscreteUniqueAcc
public import Papers.arxiv_1204_4232.SchauderSpectrum
public import Papers.arxiv_1204_4232.SpectralHelpers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1204_4232.OrthogonalBlockSpreads
import Papers.arxiv_1204_4232.UnitarySpreads
import Papers.arxiv_1204_4232.ZChainRecurrence
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# General Discrete-Spectrum Elimination, Compact Corollary, and Similarity Theorem

This module formalizes the remaining discrete-spectrum results from Section 3.3 of Cao, Tian, and
Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`):

1. Finite point-spectrum elimination (Lemma 3.19 and Claim 3.20): merging finite-dimensional
   eigenspaces with an infinite-dimensional eigenspace into an eventually constant block.
2. Repaired Corollary 3.21: for every compact Schauder operator `T`, there exists a unitary `U`
   such that `σ(U ∘L T) = {0}` and `σ_S(U ∘L T) = ∅`.
3. Partial-product estimates (Claim 3.23, `main.tex:800-805`) for summable sequences.
4. Accumulation-point elimination (Lemma 3.22), repaired Theorem 3.24 under `IsUnit A`, and
   Theorem 3.25 (`discreteCase_main`).

## Main declarations

- `finite_spectrum_block_empty_pointSpectrum`,
  `exists_permOp_empty_pointSpectrum_of_finite_pointSpectrum_dense_eigenspaces`,
  `exists_unitarySpread_empty_pointSpectrum_of_finite_spectrum`
- `compactSchauder_exists_unitary_spectrum_singleton_zero`
- `claim_partial_prod_bounds_of_summable`
- `exists_permOp_empty_pointSpectrum_of_accPt`,
  `exists_unitarySpread_empty_pointSpectrum_of_accPt`,
  `exists_unitarySpread_similarity_of_accPt_ne_zero`
- `discreteCase_main_permOp`, `discreteCase_main`

## Source correspondence

- `main.tex` (Section 3.3, lines 672--861).
- Formalization notes (counterexamples in `ErrataCounterexamples.lean`):
  1. Corollary 3.21 (`main.tex:722-724`): the source writes `σ_S(UT) = {0}`, whereas
     `0 ∉ σ_S(UT)` whenever `T` is Schauder and `U` is unitary; the repaired corollary proves
     `σ(U ∘L T) = {0}` and `σ_S(U ∘L T) = ∅`.
  2. Theorem 3.24 (`main.tex:837-848`): the source omits `0 ∉ σ(A)` (`IsUnit A`), which is
     needed for the conjugating operator `X` and its inverse to be bounded.
-/

namespace Papers.arxiv_1204_4232

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section FinitePointSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def localBilateralChain : ℤ ≃ ℕ where
  toFun
    | Int.ofNat m => 2 * m
    | Int.negSucc m => 2 * m + 1
  invFun n := if Even n then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  left_inv z := by
    cases z with
    | ofNat m =>
      simp only [show Even (2 * m) from ⟨m, by omega⟩, ↓reduceIte]; congr 1; omega
    | negSucc m =>
      simp only [show ¬ Even (2 * m + 1) from fun ⟨k, hk⟩ ↦ by omega, ↓reduceIte]
      congr 1; omega
  right_inv n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte]; omega
    · simp only [show ¬ Even (2 * k + 1) from fun ⟨m, hm⟩ ↦ by omega, ↓reduceIte]; omega

private lemma bilateralShiftPerm_localBilateralChain (z : ℤ) :
    bilateralShiftPerm (localBilateralChain z) = localBilateralChain (z + 1) := by
  cases z with
  | ofNat m =>
    change bilateralShiftPerm (2 * m) = 2 * (m + 1)
    rw [bilateralShiftPerm_apply, ite_eq_left ⟨m, by omega⟩]; omega
  | negSucc m =>
    cases m with
    | zero => change bilateralShiftPerm 1 = 0; rw [bilateralShiftPerm_apply]; simp
    | succ m =>
      have hodd : ¬ Even (2 * (m + 1) + 1) := fun ⟨k, hk⟩ ↦ by omega
      change bilateralShiftPerm (2 * (m + 1) + 1) = 2 * m + 1
      rw [bilateralShiftPerm_apply, ite_eq_right hodd, ite_eq_right (by omega)]; omega

private lemma natAbs_le_localBilateralChain (z : ℤ) :
    z.natAbs ≤ localBilateralChain z := by
  cases z with
  | ofNat m => change m ≤ 2 * m; omega
  | negSucc m => change m + 1 ≤ 2 * m + 1; omega

/-- **Block Claim (`main.tex:712-715`)**: If `A₀ = diagOp b₀ w₀ hbdd` has nonzero weights
`w₀ n ≠ 0` satisfying `w₀ n = t₁ ≠ 0` for all `n ≥ N`, then the bilateral shift
`U₀ = permOp b₀ bilateralShiftPerm` satisfies `σ_p(U₀ A₀) = σ_p(A₀ U₀*) = ∅`. -/
theorem finite_spectrum_block_empty_pointSpectrum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b₀ : HilbertBasis ℕ ℂ E) {w₀ : ℕ → ℂ}
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w₀ n‖ ≤ C) (hw0 : ∀ n : ℕ, w₀ n ≠ 0) {N : ℕ} {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) (hconst : ∀ n : ℕ, N ≤ n → w₀ n = t₁) :
    (permOp b₀ bilateralShiftPerm ∘L diagOp b₀ w₀ hbdd).pointSpectrum ℂ = ∅ ∧
      (diagOp b₀ w₀ hbdd ∘L (permOp b₀ bilateralShiftPerm)†).pointSpectrum ℂ = ∅ := by
  have hz : ∀ z : ℤ, N ≤ z.natAbs → w₀ (localBilateralChain z) = t₁ :=
    fun z hle ↦ hconst (localBilateralChain z) (hle.trans (natAbs_le_localBilateralChain z))
  exact ⟨pointSpectrum_permOp_comp_diagOp_eq_empty_of_eventually_const b₀ localBilateralChain
    bilateralShiftPerm_localBilateralChain hbdd hw0 ht₁ hz,
    pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_eventually_const b₀ localBilateralChain
      bilateralShiftPerm_localBilateralChain hbdd hw0 ht₁ hz⟩

omit [CompleteSpace H] in
private lemma finiteDimensional_biSup_fin {ι : Type*} {S : Set ι} (hS : S.Finite)
    (W : ι → Submodule ℂ H) (hW : ∀ i ∈ S, FiniteDimensional ℂ (W i)) :
    FiniteDimensional ℂ (⨆ i ∈ S, W i : Submodule ℂ H) := by
  classical
  let F : Finset ι := hS.toFinset
  have hFeq : (⨆ i ∈ S, W i : Submodule ℂ H) = ⨆ i ∈ F, W i :=
    le_antisymm
      (iSup₂_le fun i hi ↦ le_iSup₂ (f := fun i _ ↦ W i) i (hS.mem_toFinset.mpr hi))
      (iSup₂_le fun i hi ↦ le_iSup₂ (f := fun i _ ↦ W i) i (hS.mem_toFinset.mp hi))
  rw [hFeq]
  suffices h : ∀ (G : Finset ι), (∀ i ∈ G, FiniteDimensional ℂ (W i)) →
      FiniteDimensional ℂ (⨆ i ∈ G, W i : Submodule ℂ H) from
    h F fun i hi ↦ hW i (hS.mem_toFinset.mp hi)
  intro G hWG
  induction G using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i : Submodule ℂ H) = ⊥ :=
      iSup_eq_bot.mpr fun _ ↦ iSup_eq_bot.mpr fun h ↦ absurd h (Finset.notMem_empty _)
    rw [hbot]; infer_instance
  | @insert a G _ ih =>
    have hsup : (⨆ i ∈ insert a G, W i : Submodule ℂ H) = W a ⊔ ⨆ i ∈ G, W i :=
      le_antisymm
        (iSup₂_le fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ le_sup_left)
          fun h ↦ le_trans (le_iSup₂ (f := fun j _ ↦ W j) i h) le_sup_right)
        (sup_le (le_iSup₂ (f := fun j _ ↦ W j) a (Finset.mem_insert_self a G))
          (iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j _ ↦ W j) i (Finset.mem_insert_of_mem hi)))
    have _ : FiniteDimensional ℂ (W a) := hWG a (Finset.mem_insert_self a G)
    have _ : FiniteDimensional ℂ (⨆ i ∈ G, W i : Submodule ℂ H) :=
      ih fun i hi ↦ hWG i (Finset.mem_insert_of_mem hi)
    rw [hsup]
    exact Submodule.finiteDimensional_sup _ _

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

omit [CompleteSpace H] in
private lemma hilbertBasis_of_closed_orthonormal
    {v : ℕ → H} (hv : Orthonormal ℂ v) (W : Submodule ℂ H)
    (hW_eq : W = (Submodule.span ℂ (Set.range v)).topologicalClosure) [CompleteSpace W] :
    ∃ b : HilbertBasis ℕ ℂ W, ∀ n : ℕ, (b n : H) = v n := by
  let bv : ℕ → W := fun n ↦
    ⟨v n, hW_eq ▸ subset_closure (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hbv_ortho : Orthonormal ℂ bv := hv
  have hbv_dense : ⊤ ≤ (Submodule.span ℂ (Set.range bv)).topologicalClosure := fun y _ ↦ by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hy' : y.1 ∈ closure (Submodule.span ℂ (Set.range v) : Set H) :=
      (SetLike.ext_iff.mp hW_eq y.1).mp y.2
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hy' ε hε
    have hmap :
        (Submodule.span ℂ (Set.range bv)).map W.subtype = Submodule.span ℂ (Set.range v) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    obtain ⟨u, hu_mem, rfl⟩ := Submodule.mem_map.mp (hmap ▸ hz_mem)
    exact ⟨u, hu_mem, hz_dist⟩
  let b : HilbertBasis ℕ ℂ W := HilbertBasis.mk hbv_ortho hbv_dense
  exact ⟨b, fun n ↦ by simp [b, bv]⟩

/-- Finite point-spectrum elimination (`main.tex:672-680`): basis-permutation form when
`σ_p(A)` is finite and eigenspaces span a dense subspace. -/
theorem exists_permOp_empty_pointSpectrum_of_finite_pointSpectrum_dense_eigenspaces
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hp_fin : (A.pointSpectrum ℂ).Finite)
    (hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤)
    (hdense : DenseRange A) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  classical
  have h0not : (0 : ℂ) ∉ A.pointSpectrum ℂ :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA).mp hdense
  let E (μ : ℂ) := LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  let E₀ : Set ℂ := {μ ∈ A.pointSpectrum ℂ | FiniteDimensional ℂ (E μ)}
  let E₁ : Set ℂ := {μ ∈ A.pointSpectrum ℂ | ¬ FiniteDimensional ℂ (E μ)}
  have hE₁_ne : E₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hfin_all : ∀ μ ∈ A.pointSpectrum ℂ, FiniteDimensional ℂ (E μ) := fun μ hμ ↦ by
      by_contra hnot
      have hmem : μ ∈ E₁ := ⟨hμ, hnot⟩
      rw [hemp] at hmem
      exact hmem
    let S_all : Submodule ℂ H := ⨆ μ ∈ A.pointSpectrum ℂ, E μ
    have hS_fin : FiniteDimensional ℂ S_all := finiteDimensional_biSup_fin hp_fin E hfin_all
    have hS_closed : IsClosed (S_all : Set H) := Submodule.isClosed_of_finiteDimensional S_all
    have hS_top : S_all = ⊤ := by
      rw [← hS_closed.submodule_topologicalClosure_eq]
      exact hspan
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := hS_top ▸ hS_fin
    exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  obtain ⟨t₁, ht₁⟩ := hE₁_ne
  let H_fin : Submodule ℂ H := ⨆ μ ∈ E₀, E μ
  have hE₀_fin : E₀.Finite := hp_fin.subset fun _ h ↦ h.1
  have hH_fin : FiniteDimensional ℂ H_fin := finiteDimensional_biSup_fin hE₀_fin E fun _ h ↦ h.2
  have hH_fin_closed : IsClosed (H_fin : Set H) := Submodule.isClosed_of_finiteDimensional H_fin
  have : CompleteSpace H_fin := hH_fin_closed.completeSpace_coe
  have hH_fin_inv : ∀ x ∈ H_fin, A x ∈ H_fin := by
    intro x hx
    refine Submodule.iSup_induction (fun μ ↦ ⨆ _ : μ ∈ E₀, E μ) (motive := fun z ↦ A z ∈ H_fin)
      hx (fun μ y hy ↦ ?_) (by simp)
      (fun u v hu hv ↦ by rw [map_add]; exact H_fin.add_mem hu hv)
    refine Submodule.iSup_induction (fun (_ : μ ∈ E₀) ↦ E μ) (motive := fun z ↦ A z ∈ H_fin)
      hy (fun hμ z hz ↦ ?_) (by simp)
      (fun u v hu hv ↦ by rw [map_add]; exact H_fin.add_mem hu hv)
    have hAz : A z = μ • z := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
    rw [hAz]
    exact H_fin.smul_mem μ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz))
  have hH_fin_orth : ∀ μ ∈ E₁, ∀ x ∈ H_fin, ∀ y ∈ E μ, ⟪x, y⟫_ℂ = 0 := by
    intro μ hμ x hx y hy
    have hAy : A y = μ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
    refine Submodule.iSup_induction (fun ν ↦ ⨆ _ : ν ∈ E₀, E ν) (motive := fun z ↦ ⟪z, y⟫_ℂ = 0)
      hx (fun ν z hz ↦ ?_) (by simp)
      (fun u v hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
    refine Submodule.iSup_induction (fun (_ : ν ∈ E₀) ↦ E ν) (motive := fun z ↦ ⟪z, y⟫_ℂ = 0)
      hz (fun hν z' hz' ↦ ?_) (by simp)
      (fun u v hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
    have hne : ν ≠ μ := fun h ↦ hμ.2 (h ▸ hν.2)
    have hAz' : A z' = ν • z' := sub_eq_zero.mp (LinearMap.mem_ker.mp hz')
    exact inner_eq_zero_of_eigenvector hA hne hAz' hAy
  let N : ℕ := Module.finrank ℂ H_fin
  let A_fin : H_fin →L[ℂ] H_fin := H_fin.orthogonalProjectionOnto.comp (A.comp H_fin.subtypeL)
  have hA_fin : IsSelfAdjoint A_fin :=
    isSelfAdjoint_blockRestrict hA H_fin fun v ↦ hH_fin_inv v.1 v.2
  have hA_fin_symm : (A_fin : H_fin →ₗ[ℂ] H_fin).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_fin
  let b_fin : OrthonormalBasis (Fin N) ℂ H_fin := hA_fin_symm.eigenvectorBasis rfl
  let t_fin : Fin N → ℝ := hA_fin_symm.eigenvalues rfl
  have hb_fin_eig : ∀ j : Fin N, A (b_fin j : H) = (t_fin j : ℂ) • (b_fin j : H) := by
    intro j
    have h1 := congrArg Subtype.val (hA_fin_symm.apply_eigenvectorBasis rfl j)
    have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A (b_fin j : H), hH_fin_inv _ (b_fin j).2⟩ : H_fin)
    have h2 : (A_fin (b_fin j) : H) = A (b_fin j : H) := by
      change (H_fin.orthogonalProjectionOnto (A (b_fin j : H)) : H) = A (b_fin j : H)
      exact congrArg Subtype.val hproj
    rw [← h2]; exact h1
  have ht₁_closed : IsClosed (E t₁ : Set H) := isClosed_eigenspace A t₁
  have : CompleteSpace (E t₁) := ht₁_closed.completeSpace_coe
  obtain ⟨b₁⟩ := nonempty_hilbertBasis_nat_of_separable_infiniteDimensional ht₁.2
  let v₀ : ℕ → H := fun n ↦ if h : n < N then (b_fin ⟨n, h⟩ : H) else (b₁ (n - N) : H)
  let w₀ : ℕ → ℂ := fun n ↦ if h : n < N then (t_fin ⟨n, h⟩ : ℂ) else t₁
  have hv₀_eig : ∀ n : ℕ, A (v₀ n) = w₀ n • v₀ n := by
    intro n
    by_cases hn : n < N
    · simp only [v₀, w₀, dite_eq_left hn]; exact hb_fin_eig ⟨n, hn⟩
    · simp only [v₀, w₀, dite_eq_right hn]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (b₁ (n - N)).2)
  have hv₀_ortho : Orthonormal ℂ v₀ := by
    refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · by_cases hn : n < N
      · simp only [v₀, dite_eq_left hn]; exact b_fin.orthonormal.1 ⟨n, hn⟩
      · simp only [v₀, dite_eq_right hn]; exact b₁.orthonormal.1 (n - N)
    · by_cases hm : m < N <;> by_cases hn : n < N
      · simp only [v₀, dite_eq_left hm, dite_eq_left hn]
        exact b_fin.orthonormal.2 fun h ↦ hmn (by simpa using congrArg Fin.val h)
      · simp only [v₀, dite_eq_left hm, dite_eq_right hn]
        exact hH_fin_orth t₁ ht₁ _ (b_fin ⟨m, hm⟩).2 _ (b₁ (n - N)).2
      · simp only [v₀, dite_eq_right hm, dite_eq_left hn]
        rw [← inner_conj_symm, hH_fin_orth t₁ ht₁ _ (b_fin ⟨n, hn⟩).2 _ (b₁ (m - N)).2, map_zero]
      · simp only [v₀, dite_eq_right hm, dite_eq_right hn]
        exact b₁.orthonormal.2 fun h ↦ hmn (by omega)
  have hw₀_ne : ∀ n : ℕ, w₀ n ≠ 0 := by
    intro n hw
    have hv_ne : v₀ n ≠ 0 := hv₀_ortho.ne_zero n
    have h0 : A (v₀ n) = (0 : ℂ) • v₀ n := by rw [hv₀_eig n, hw]
    exact h0not (mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨v₀ n, hv_ne, h0⟩)
  let W₀ : Submodule ℂ H := (Submodule.span ℂ (Set.range v₀)).topologicalClosure
  have hW₀_closed : IsClosed (W₀ : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace W₀ := hW₀_closed.completeSpace_coe
  obtain ⟨b₀, hb₀_eq⟩ := hilbertBasis_of_closed_orthonormal hv₀_ortho W₀ rfl
  have hW₀_inv : ∀ x ∈ W₀, A x ∈ W₀ := by
    intro x hx
    have hspan_inv : ∀ z ∈ Submodule.span ℂ (Set.range v₀), A z ∈ W₀ := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨k, rfl⟩ := h
        rw [hv₀_eig k]
        exact W₀.smul_mem _ (subset_closure (Submodule.subset_span ⟨k, rfl⟩))
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact W₀.add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact W₀.smul_mem c ha
    have hclo := image_closure_subset_closure_image A.continuous
      (s := (Submodule.span ℂ (Set.range v₀) : Set H)) (Set.mem_image_of_mem A hx)
    rw [← SetLike.mem_coe, ← hW₀_closed.closure_eq]
    exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hspan_inv z hz) hclo
  have hw₀_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖w₀ n‖ ≤ C := ⟨‖A‖, fun n ↦ by
    have h1 : ‖w₀ n‖ = ‖A (v₀ n)‖ := by rw [hv₀_eig n, norm_smul, hv₀_ortho.1 n, mul_one]
    rw [h1]; exact (A.le_opNorm (v₀ n)).trans (by rw [hv₀_ortho.1 n, mul_one])⟩
  have hW₀_diag : W₀.orthogonalProjectionOnto.comp (A.comp W₀.subtypeL) =
      diagOp b₀ w₀ hw₀_bdd := by
    refine clm_ext_hilbertBasis b₀ fun n ↦ Subtype.ext ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      diagOp_apply_basis]
    have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A (b₀ n : H), hW₀_inv _ (b₀ n).2⟩ : W₀)
    have hval : (W₀.orthogonalProjectionOnto (A (b₀ n : H)) : H) = A (b₀ n : H) :=
      congrArg Subtype.val hproj
    simp only [Submodule.coe_smul]
    rw [hval, hb₀_eq n, hv₀_eig n]
  let E₁' : Set ℂ := {μ ∈ E₁ | μ ≠ t₁}
  have : Countable E₁' :=
    Set.Countable.to_subtype ((countable_pointSpectrum hA).mono fun _ h ↦ h.1.1)
  have hE_closed : ∀ μ : E₁', IsClosed (E μ.1 : Set H) := fun μ ↦ isClosed_eigenspace A μ.1
  let W_blk : Option E₁' → Submodule ℂ H
    | none => W₀
    | some μ => E μ.1
  have hW_blk_closed : ∀ i, IsClosed (W_blk i : Set H)
    | none => hW₀_closed
    | some μ => hE_closed μ
  have : ∀ i, CompleteSpace (W_blk i) := fun i ↦ (hW_blk_closed i).completeSpace_coe
  have hW_blk_orth : ∀ i j, i ≠ j → ∀ u ∈ W_blk i, ∀ v ∈ W_blk j, ⟪u, v⟫_ℂ = 0 := by
    have horth_W₀ : ∀ μ : E₁', ∀ u ∈ W₀, ∀ v ∈ E μ.1, ⟪u, v⟫_ℂ = 0 := by
      intro μ u hu v hv
      have hAv : A v = μ.1 • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      have hle : Submodule.span ℂ (Set.range v₀) ≤ (Submodule.span ℂ ({v} : Set H))ᗮ := by
        rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro z hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [inner_smul_left]
        have hne : w₀ n ≠ μ.1 := by
          by_cases hn : n < N
          · intro heq
            have hv_in : v₀ n ∈ H_fin := by
              simp only [v₀, dite_eq_left hn]; exact (b_fin ⟨n, hn⟩).2
            have hv_eig : A (v₀ n) = μ.1 • v₀ n := by rw [hv₀_eig n, heq]
            have horth0 := hH_fin_orth μ.1 μ.2.1 (v₀ n) hv_in (v₀ n)
              (LinearMap.mem_ker.mpr (sub_eq_zero.mpr hv_eig))
            exact hv₀_ortho.ne_zero n (inner_self_eq_zero.mp horth0)
          · simp only [w₀, dite_eq_right hn]; exact μ.2.2.symm
        rw [inner_eq_zero_of_eigenvector hA hne.symm hAv (hv₀_eig n), mul_zero]
      have hclo := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
      rw [← inner_conj_symm,
        (Submodule.mem_orthogonal _ u).mp (hclo hu) v (Submodule.subset_span (Set.mem_singleton v)),
        map_zero]
    rintro (none | μ) (none | ν) hij u hu v hv
    · exact absurd rfl hij
    · exact horth_W₀ ν u hu v hv
    · rw [← inner_conj_symm, horth_W₀ μ v hv u hu, map_zero]
    · have hne : μ.1 ≠ ν.1 := fun h ↦ hij (congrArg some (Subtype.ext h))
      exact inner_eq_zero_of_eigenvector hA hne
        (sub_eq_zero.mp (LinearMap.mem_ker.mp hu)) (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
  have hW_blk_dense : (⨆ i, W_blk i).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine Submodule.topologicalClosure_mono (iSup₂_le fun μ hμ ↦ ?_)
    by_cases hfinE : FiniteDimensional ℂ (E μ)
    · refine le_trans ?_ (le_iSup W_blk none)
      have hle_fin : E μ ≤ H_fin := le_iSup₂ (f := fun ν _ ↦ E ν) μ ⟨hμ, hfinE⟩
      refine hle_fin.trans fun x hx ↦ ?_
      have hsum := congrArg Subtype.val (b_fin.sum_repr' ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
      rw [← hsum]
      refine W₀.sum_mem fun j _ ↦ W₀.smul_mem _ ?_
      have hvj : (b_fin j : H) = v₀ j.1 := by simp [v₀, j.2]
      rw [hvj]
      exact subset_closure (Submodule.subset_span ⟨j.1, rfl⟩)
    · by_cases heq : μ = t₁
      · refine le_trans ?_ (le_iSup W_blk none)
        intro x hx
        rw [heq] at hx
        have hx' : (⟨x, hx⟩ : E t₁) ∈ (Submodule.span ℂ (Set.range b₁)).topologicalClosure := by
          rw [b₁.dense_span]; trivial
        have hmap : (Submodule.span ℂ (Set.range b₁)).map (E t₁).subtype ≤ W₀ := by
          rw [Submodule.map_span_le]; rintro _ ⟨k, rfl⟩
          have hvk : (b₁ k : H) = v₀ (N + k) := by
            have hnot : ¬ (N + k < N) := by omega
            simp [v₀, hnot]
          change (b₁ k : H) ∈ W₀
          rw [hvk]
          exact subset_closure (Submodule.subset_span ⟨N + k, rfl⟩)
        have hclo := image_closure_subset_closure_image (E t₁).subtypeL.continuous
          (s := (Submodule.span ℂ (Set.range b₁) : Set (E t₁))) (Set.mem_image_of_mem _ hx')
        have hx_in :
            x ∈ ((Submodule.span ℂ (Set.range b₁)).map (E t₁).subtype).topologicalClosure :=
          closure_mono (Set.image_subset_iff.mpr fun y hy ↦ Submodule.mem_map_of_mem hy) hclo
        change x ∈ W₀
        rw [← hW₀_closed.submodule_topologicalClosure_eq]
        exact Submodule.topologicalClosure_mono hmap hx_in
      · exact le_iSup W_blk (some ⟨μ, ⟨hμ, hfinE⟩, heq⟩)
  have hAW_blk : ∀ i (v : W_blk i), A v.1 ∈ W_blk i
    | none, v => hW₀_inv v.1 v.2
    | some μ, v => by
      have hv : A v.1 = μ.1 • v.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp v.2)
      rw [hv]; exact Submodule.smul_mem _ _ v.2
  let b_blk : ∀ i, HilbertBasis ℕ ℂ (W_blk i)
    | none => b₀
    | some μ => Classical.choice
        (nonempty_hilbertBasis_nat_of_separable_infiniteDimensional μ.2.1.2)
  have hA₁_smul : ∀ μ : E₁', (E μ.1).orthogonalProjectionOnto.comp (A.comp (E μ.1).subtypeL) =
      μ.1 • (1 : E μ.1 →L[ℂ] E μ.1) := fun μ ↦ by
    ext v
    have hv : A v.1 = μ.1 • v.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp v.2)
    have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A v.1, hv ▸ Submodule.smul_mem _ _ v.2⟩ : E μ.1)
    change ((E μ.1).orthogonalProjectionOnto (A v.1) : H) = μ.1 • v.1
    rw [h1]; exact hv
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ h0not (h0 ▸ ht₁.1)
  have hblk₀ := finite_spectrum_block_empty_pointSpectrum b₀ hw₀_bdd hw₀_ne ht₁_ne (N := N)
    (fun n hn ↦ by simp only [w₀, dite_eq_right (not_lt.mpr hn)])
  refine exists_permOp_from_bilateralBlocks hinf hA W_blk hW_blk_orth hW_blk_dense hAW_blk b_blk
    ?_ ?_
  · rintro (none | μ)
    · change (permOp b₀ bilateralShiftPerm ∘L _).pointSpectrum ℂ = ∅
      rw [hW₀_diag]; exact hblk₀.1
    · change (permOp (b_blk (some μ)) bilateralShiftPerm ∘L _).pointSpectrum ℂ = ∅
      rw [hA₁_smul μ]
      exact pointSpectrum_bilateralShiftOp_smul_eq_empty _ (fun h0 ↦ h0not (h0 ▸ μ.2.1.1))
  · rintro (none | μ)
    · change (_ ∘L (permOp b₀ bilateralShiftPerm)†).pointSpectrum ℂ = ∅
      rw [hW₀_diag]; exact hblk₀.2
    · change (_ ∘L (permOp (b_blk (some μ)) bilateralShiftPerm)†).pointSpectrum ℂ = ∅
      rw [hA₁_smul μ]
      exact pointSpectrum_smul_adjoint_bilateralShiftOp_eq_empty _ (fun h0 ↦ h0not (h0 ▸ μ.2.1.1))

/-- **`Lemma: spectrum is just a finite point spectrum` (`main.tex:672-680`)**: If `A` is
self-adjoint with dense range and `σ(A) = σ_p(A)` is finite on a separable infinite-dimensional
complex Hilbert space, then there exists a unitary spread `U` with
`σ_p(U A) = σ_p(A U*) = ∅`. -/
theorem exists_unitarySpread_empty_pointSpectrum_of_finite_spectrum
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℂ A = A.pointSpectrum ℂ)
    (hspec_fin : (spectrum ℂ A).Finite) (hdense : DenseRange A) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L U†).pointSpectrum ℂ = ∅ := by
  have hp_fin : (A.pointSpectrum ℂ).Finite := hspec ▸ hspec_fin
  have hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤ :=
    iSup_eigenspace_topologicalClosure_eq_top_of_subset hA hdense
      (by rw [hspec]; exact Set.subset_union_left)
  obtain ⟨e, σ, hp1, hp2⟩ :=
    exists_permOp_empty_pointSpectrum_of_finite_pointSpectrum_dense_eigenspaces
      hinf hA hp_fin hspan hdense
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp1, hp2⟩

end FinitePointSpectrum

section CompactSchauderCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Repaired Compact Schauder Corollary (`main.tex:722-724`)**: If `T : H →L[ℂ] H` is a compact
Schauder operator on a separable infinite-dimensional complex Hilbert space `H`, then there exists
a unitary operator `U` such that `σ(U ∘L T) = {0}` and `σ_S(U ∘L T) = ∅`. -/
theorem compactSchauder_exists_unitary_spectrum_singleton_zero
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hK : IsCompactOperator T) (hT : IsSchauderOperator T) :
    ∃ U : H →L[ℂ] H,
      U ∈ unitary (H →L[ℂ] H) ∧ spectrum ℂ (U ∘L T) = {0} ∧ schauderSpectrum (U ∘L T) = ∅ := by
  have hinj : Function.Injective T := hT.injective
  have hdenseT : DenseRange T := hT.denseRange
  have hpol : T.polarFactor ∈ unitary (H →L[ℂ] H) :=
    polarFactor_mem_unitary_of_injective_denseRange hinj hdenseT
  let M : H →L[ℂ] H := T.modulus
  have hM_eq : M = T.polarFactor† ∘L T := by
    ext x; exact (T.adjoint_polarFactor_apply_apply x).symm
  have hM_compact : IsCompactOperator M := by
    rw [hM_eq]; exact hK.mul_left (T.polarFactor†)
  have hM_sa : IsSelfAdjoint M := T.isSelfAdjoint_modulus
  have hM_dense : DenseRange M := denseRange_modulus_of_injective hinj
  have h0not : (0 : ℂ) ∉ M.pointSpectrum ℂ :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hM_sa).mp hM_dense
  have hspec_sub : spectrum ℂ M ⊆ M.pointSpectrum ℂ ∪ {0} := by
    intro μ hμ
    by_cases hμ0 : μ = 0
    · exact Or.inr hμ0
    · exact Or.inl (by
        obtain ⟨x, hx_eig, hx0⟩ :=
          ((hM_compact.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ).exists_hasEigenvector
        exact mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨x, hx0, by simpa using hx_eig⟩)
  have hpt_inf : (M.pointSpectrum ℂ).Infinite := by
    intro hp_fin
    let E (μ : ℂ) := LinearMap.ker ((M - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have hE_fin : ∀ μ ∈ M.pointSpectrum ℂ, FiniteDimensional ℂ (E μ) := fun μ hμ ↦ by
      have hfd := hM_compact.finiteDimensional_eigenspace (fun h0 ↦ h0not (h0 ▸ hμ))
      have hEq : Module.End.eigenspace (M : Module.End ℂ H) μ = E μ := by
        ext x; simp [E, sub_eq_zero]
      exact hEq ▸ hfd
    let S_all : Submodule ℂ H := ⨆ μ ∈ M.pointSpectrum ℂ, E μ
    have hS_fin : FiniteDimensional ℂ S_all := finiteDimensional_biSup_fin hp_fin E hE_fin
    have hS_closed : IsClosed (S_all : Set H) := Submodule.isClosed_of_finiteDimensional S_all
    have hspan := iSup_eigenspace_topologicalClosure_eq_top_of_subset hM_sa hM_dense hspec_sub
    have hS_top : S_all = ⊤ := by
      rw [← hS_closed.submodule_topologicalClosure_eq]
      exact hspan
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := hS_top ▸ hS_fin
    exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  have hacc0 : AccPt (0 : ℂ) (𝓟 (spectrum ℂ M)) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    have hfar_fin : {μ : ℂ | μ ∈ spectrum ℂ M ∧ r ≤ ‖μ‖}.Finite :=
      hM_compact.finite_spectrum_norm_ge hr_pos
    have hrem_inf : ((M.pointSpectrum ℂ \ {μ : ℂ | μ ∈ spectrum ℂ M ∧ r ≤ ‖μ‖}) \ {0}).Infinite :=
      (hpt_inf.sdiff hfar_fin).sdiff (Set.finite_singleton 0)
    obtain ⟨μ, ⟨hμ_pt, hμ_not⟩, hμ_ne⟩ := hrem_inf.nonempty
    have hμ_spec : μ ∈ spectrum ℂ M := M.pointSpectrum_subset_spectrum hμ_pt
    have hμ_lt : ‖μ‖ < r := by
      by_contra hge
      exact hμ_not ⟨hμ_spec, not_lt.mp hge⟩
    refine ⟨μ, ⟨hr_sub (by simpa [Metric.mem_ball, dist_zero_right] using hμ_lt), hμ_spec⟩, hμ_ne⟩
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ M := by
    have hmem_clo : (0 : ℂ) ∈ closure (spectrum ℂ M) := by
      rw [mem_closure_iff_nhds]; intro U hU
      obtain ⟨μ, ⟨hμU, hμ_spec⟩, _⟩ := accPt_iff_nhds.mp hacc0 U hU
      exact ⟨μ, hμU, hμ_spec⟩
    rwa [(spectrum.isClosed M).closure_eq] at hmem_clo
  have hspec_eq : spectrum ℂ M = M.pointSpectrum ℂ ∪ {0} :=
    Set.Subset.antisymm hspec_sub
      (Set.union_subset M.pointSpectrum_subset_spectrum (Set.singleton_subset_iff.mpr h0_spec))
  have hnoacc : ∀ μ : ℂ, μ ≠ 0 → ¬ AccPt μ (𝓟 (spectrum ℂ M)) :=
    fun μ hμ hacc ↦ hμ (hM_compact.eq_zero_of_accPt_spectrum hacc)
  obtain ⟨V, hV_spread, hp1, hp2⟩ :=
    exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero
      hinf hM_sa hspec_eq hacc0 hnoacc hM_dense
  have hV : V ∈ unitary (H →L[ℂ] H) := ((isUnitarySpread_iff V).mp hV_spread).1
  let U : H →L[ℂ] H := V ∘L T.polarFactor†
  have hU : U ∈ unitary (H →L[ℂ] H) :=
    (unitary (H →L[ℂ] H)).mul_mem hV (Unitary.star_mem hpol)
  have hUT_eq : U ∘L T = V ∘L M := by
    change (V ∘L T.polarFactor†) ∘L T = V ∘L M
    rw [ContinuousLinearMap.comp_assoc, ← hM_eq]
  have hUT_compact : IsCompactOperator (U ∘L T) := by
    rw [hUT_eq]; exact hM_compact.mul_left V
  have : Nontrivial H := nontrivial_of_not_finiteDimensional hinf
  have hUT_spec : spectrum ℂ (U ∘L T) = {0} := by
    have hsub : spectrum ℂ (U ∘L T) ⊆ {0} := by
      intro μ hμ
      rw [Set.mem_singleton_iff]
      by_contra hμ0
      obtain ⟨x, hx_eig, hx0⟩ :=
        ((hUT_compact.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ).exists_hasEigenvector
      have hpt : μ ∈ (U ∘L T).pointSpectrum ℂ :=
        mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨x, hx0, by simpa using hx_eig⟩
      rw [hUT_eq, hp1] at hpt
      exact hpt
    obtain ⟨μ₀, hμ₀⟩ := spectrum.nonempty (U ∘L T)
    have h0_mem : (0 : ℂ) ∈ spectrum ℂ (U ∘L T) := (hsub hμ₀) ▸ hμ₀
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0_mem)
  have hUT_schauder : schauderSpectrum (U ∘L T) = ∅ := by
    rw [hUT_eq]
    exact schauderSpectrum_eq_empty_of_pointSpectrum_empty hinf hM_sa hp1 hp2
  exact ⟨U, hU, hUT_spec, hUT_schauder⟩

end CompactSchauderCorollary

section PartialProductBounds

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_bounds_of_summable {x : ℕ → ℂ} {S : ℝ}
    (hx_sum : Summable (fun j : ℕ ↦ ‖x j‖)) (hS : ∑' j : ℕ, ‖x j‖ ≤ S)
    (hx_le : ∀ j : ℕ, ‖x j‖ ≤ 1 / 2) (s : Finset ℕ) :
    Real.exp (-2 * S) ≤ ‖∏ j ∈ s, (1 + x j)‖ ∧ ‖∏ j ∈ s, (1 + x j)‖ ≤ Real.exp S := by
  have hupper_term : ∀ j : ℕ, ‖1 + x j‖ ≤ Real.exp ‖x j‖ := fun j ↦
    (norm_add_le 1 (x j)).trans (by simpa [add_comm] using Real.add_one_le_exp ‖x j‖)
  have hlower_term : ∀ j : ℕ, (Real.exp (2 * ‖x j‖))⁻¹ ≤ ‖1 + x j‖ := fun j ↦ by
    have ht0 : 0 ≤ ‖x j‖ := norm_nonneg _
    have ht1 : ‖x j‖ ≤ 1 / 2 := hx_le j
    have hmul : 1 ≤ (1 - ‖x j‖) * (1 + 2 * ‖x j‖) := by nlinarith
    have hpos1 : 0 < 1 + 2 * ‖x j‖ := by positivity
    have hinv_le : (1 + 2 * ‖x j‖)⁻¹ ≤ 1 - ‖x j‖ := by
      rw [inv_le_iff_one_le_mul₀ hpos1]; linarith
    have hexp_ge : 1 + 2 * ‖x j‖ ≤ Real.exp (2 * ‖x j‖) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * ‖x j‖)
    have hexp_inv : (Real.exp (2 * ‖x j‖))⁻¹ ≤ (1 + 2 * ‖x j‖)⁻¹ :=
      inv_anti₀ hpos1 hexp_ge
    have hrev : 1 - ‖x j‖ ≤ ‖1 + x j‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-x j)
      simpa [sub_neg_eq_add] using htri
    exact hexp_inv.trans (hinv_le.trans hrev)
  have hsum_le : ∑ j ∈ s, ‖x j‖ ≤ S :=
    (hx_sum.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans hS
  refine ⟨?_, ?_⟩
  · have hprod_low : ∏ j ∈ s, (Real.exp (2 * ‖x j‖))⁻¹ ≤ ∏ j ∈ s, ‖1 + x j‖ :=
      prod_le_prod_nonneg s (fun _ _ ↦ by positivity) fun j _ ↦ hlower_term j
    have hprod_eq : ∏ j ∈ s, (Real.exp (2 * ‖x j‖))⁻¹ = Real.exp (-2 * ∑ j ∈ s, ‖x j‖) := by
      rw [Finset.prod_inv_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_neg]
      ring_nf
    rw [norm_prod]
    calc Real.exp (-2 * S) ≤ Real.exp (-2 * ∑ j ∈ s, ‖x j‖) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ j ∈ s, (Real.exp (2 * ‖x j‖))⁻¹ := hprod_eq.symm
      _ ≤ ∏ j ∈ s, ‖1 + x j‖ := hprod_low
  · have hprod_up : ∏ j ∈ s, ‖1 + x j‖ ≤ ∏ j ∈ s, Real.exp ‖x j‖ :=
      prod_le_prod_nonneg s (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hupper_term j
    rw [norm_prod]
    exact hprod_up.trans (by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hsum_le)

/-- **Partial-product estimate (`main.tex:800-805`)**: If `∑' j, ‖x j‖ < ∞` and
`‖x j‖ ≤ 1 / 2` for all `j`, then all partial products `∏ j ∈ Icc k l, (1 + x j)` have norms
uniformly bounded between positive constants `0 < c ≤ C`. -/
theorem claim_partial_prod_bounds_of_summable {x : ℕ → ℂ}
    (hx_sum : Summable (fun j : ℕ ↦ ‖x j‖)) (hx_le : ∀ j : ℕ, ‖x j‖ ≤ 1 / 2) :
    ∃ c C : ℝ,
      0 < c ∧ c ≤ C ∧
      ∀ k l : ℕ, k ≤ l →
        c ≤ ‖∏ j ∈ Finset.Icc k l, (1 + x j)‖ ∧ ‖∏ j ∈ Finset.Icc k l, (1 + x j)‖ ≤ C := by
  let S : ℝ := ∑' j : ℕ, ‖x j‖
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨Real.exp (-2 * S), Real.exp S, Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), ?_⟩
  intro k l _
  exact finset_prod_bounds_of_summable hx_sum le_rfl hx_le (Finset.Icc k l)

end PartialProductBounds

section AccumulationPointAndSimilarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma spectrum_subset_closure_pointSpectrum_of_eigenvector_basis
    {A : H →L[ℂ] H} (b : HilbertBasis ℕ ℂ H) {w : ℕ → ℂ}
    (hAe : ∀ n : ℕ, A (b n) = w n • b n) (hw_pt : ∀ n : ℕ, w n ∈ A.pointSpectrum ℂ) :
    spectrum ℂ A ⊆ closure (A.pointSpectrum ℂ) := by
  intro z hz
  by_contra hnot
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl) z hnot
  have hdist : ∀ n : ℕ, δ ≤ ‖z - w n‖ := fun n ↦ by
    by_contra hlt
    have hmem : w n ∈ Metric.ball z δ := by
      simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using not_le.mp hlt
    exact hδ_ball hmem (subset_closure (hw_pt n))
  have hinv_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖(z - w n)⁻¹‖ ≤ C :=
    ⟨δ⁻¹, fun n ↦ by rw [norm_inv]; exact inv_anti₀ hδ_pos (hdist n)⟩
  let S : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - A
  let S_inv : H →L[ℂ] H := diagOp b (fun n ↦ (z - w n)⁻¹) hinv_bdd
  have hmul1 : S * S_inv = 1 := by
    refine clm_ext_hilbertBasis b fun n ↦ ?_
    have hne : z - w n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hdist n))
    change S (S_inv (b n)) = b n
    simp only [S_inv, diagOp_apply_basis, map_smul]
    have hSb : S (b n) = (z - w n) • b n := by
      simp [S, Algebra.algebraMap_eq_smul_one, hAe n, sub_smul]
    rw [hSb, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hmul2 : S_inv * S = 1 := by
    refine clm_ext_hilbertBasis b fun n ↦ ?_
    have hne : z - w n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hdist n))
    change S_inv (S (b n)) = b n
    have hSb : S (b n) = (z - w n) • b n := by
      simp [S, Algebra.algebraMap_eq_smul_one, hAe n, sub_smul]
    rw [hSb, map_smul, diagOp_apply_basis, smul_smul, mul_inv_cancel₀ hne, one_smul]
  exact hz ⟨⟨S, S_inv, hmul1, hmul2⟩, rfl⟩

private lemma accPt_of_accPt_closure {t₀ : ℂ} {S : Set ℂ}
    (hacc : AccPt t₀ (𝓟 (closure S))) : AccPt t₀ (𝓟 S) := by
  rw [accPt_iff_nhds] at hacc ⊢
  intro U hU
  obtain ⟨V, hVU, hV_open, ht₀V⟩ := mem_nhds_iff.mp hU
  obtain ⟨y, ⟨hyV, hy_clo⟩, hyt₀⟩ := hacc V (hV_open.mem_nhds ht₀V)
  have hopen_diff : IsOpen (V \ {t₀}) := hV_open.sdiff isClosed_singleton
  have hy_diff : y ∈ V \ {t₀} := ⟨hyV, hyt₀⟩
  obtain ⟨s, hs_diff, hsS⟩ :=
    mem_closure_iff_nhds.mp hy_clo (V \ {t₀}) (hopen_diff.mem_nhds hy_diff)
  exact ⟨s, ⟨hVU hs_diff.1, hsS⟩, hs_diff.2⟩

private lemma eigenvector_bilateral_blocks_of_accPt
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤)
    {t₀ : ℂ} (hacc : AccPt t₀ (𝓟 (spectrum ℂ A))) (hdense : DenseRange A) :
    ∃ (e : HilbertBasis ℕ ℂ H) (ψ : ℕ × ℤ ≃ ℕ) (w : ℕ → ℂ),
      (∀ n : ℕ, A (e n) = w n • e n) ∧
      (∀ n : ℕ, w n ∈ A.pointSpectrum ℂ) ∧
      (∀ n : ℕ, w n ≠ 0) ∧
      (∀ n : ℕ, ‖w n‖ ≤ ‖A‖) ∧
      (∀ l : ℕ, Summable (fun k : ℕ ↦ ‖w (ψ (l, Int.ofNat (k + 1))) - t₀‖)) ∧
      (∀ l : ℕ, ∑' k : ℕ, ‖w (ψ (l, Int.ofNat (k + 1))) - t₀‖ ≤
        (if t₀ = 0 then 1 else ‖t₀‖) / 2) ∧
      (∀ (l k : ℕ), ‖w (ψ (l, Int.ofNat (k + 1))) - t₀‖ ≤
        (if t₀ = 0 then 1 else ‖t₀‖) / 4) ∧
      (∀ l : ℕ, Summable (fun k : ℕ ↦ ‖w (ψ (l, Int.negSucc k)) - t₀‖)) ∧
      (∀ l : ℕ, ∑' k : ℕ, ‖w (ψ (l, Int.negSucc k)) - t₀‖ ≤
        (if t₀ = 0 then 1 else ‖t₀‖) / 2) ∧
      (∀ (l k : ℕ), ‖w (ψ (l, Int.negSucc k)) - t₀‖ ≤
        (if t₀ = 0 then 1 else ‖t₀‖) / 4) := by
  classical
  have h0not : (0 : ℂ) ∉ A.pointSpectrum ℂ :=
    (denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA).mp hdense
  let E (μ : ℂ) := LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hE_closed : ∀ μ : A.pointSpectrum ℂ, IsClosed (E μ.1 : Set H) :=
    fun μ ↦ isClosed_eigenspace A μ.1
  have hE_comp : ∀ μ : A.pointSpectrum ℂ, CompleteSpace (E μ.1) :=
    fun μ ↦ (hE_closed μ).completeSpace_coe
  let s : ∀ μ : A.pointSpectrum ℂ, Set (E μ.1) :=
    fun μ ↦ Classical.choose (exists_hilbertBasis ℂ (E μ.1))
  let bμ : ∀ μ : A.pointSpectrum ℂ, HilbertBasis (s μ) ℂ (E μ.1) :=
    fun μ ↦ Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ (E μ.1)))
  have hs_count : ∀ μ : A.pointSpectrum ℂ, Countable (s μ) :=
    fun μ ↦ countable_of_orthonormal_subspace (bμ μ).orthonormal
  have : Countable (A.pointSpectrum ℂ) := (countable_pointSpectrum hA).to_subtype
  let Idx := Σ μ : A.pointSpectrum ℂ, s μ
  have hIdx_count : Countable Idx := inferInstance
  let e_fam : Idx → H := fun p ↦ ((bμ p.1 p.2 : E p.1.1) : H)
  let w_fam : Idx → ℂ := fun p ↦ p.1.1
  have he_eig : ∀ p : Idx, A (e_fam p) = w_fam p • e_fam p := fun p ↦
    sub_eq_zero.mp (LinearMap.mem_ker.mp (bμ p.1 p.2).2)
  have he_ortho : Orthonormal ℂ e_fam := by
    refine ⟨fun p ↦ (bμ p.1).orthonormal.1 p.2, fun p q hpq ↦ ?_⟩
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨μ₁, i₁⟩; rcases q with ⟨μ₂, i₂⟩; dsimp only at h1; subst h1
      exact (bμ μ₁).orthonormal.2 fun h ↦ hpq (by subst h; rfl)
    · exact inner_eq_zero_of_eigenvector hA (fun h ↦ h1 (Subtype.ext h)) (he_eig p) (he_eig q)
  have he_dense : ⊤ ≤ (Submodule.span ℂ (Set.range e_fam)).topologicalClosure := by
    rw [← hspan]
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ ↦ fun x hx ↦ ?_)
      (Submodule.isClosed_topologicalClosure _)
    let μ' : A.pointSpectrum ℂ := ⟨μ, hμ⟩
    have hx' : (⟨x, hx⟩ : E μ') ∈ (Submodule.span ℂ (Set.range (bμ μ'))).topologicalClosure := by
      rw [(bμ μ').dense_span]; trivial
    have hmap : (Submodule.span ℂ (Set.range (bμ μ'))).map (E μ').subtype ≤
        Submodule.span ℂ (Set.range e_fam) := by
      rw [Submodule.map_span_le]; rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨μ', i⟩, rfl⟩
    have hclo := image_closure_subset_closure_image (E μ').subtypeL.continuous
      (s := (Submodule.span ℂ (Set.range (bμ μ')) : Set (E μ'))) (Set.mem_image_of_mem _ hx')
    have hx_in :
        x ∈ ((Submodule.span ℂ (Set.range (bμ μ'))).map (E μ').subtype).topologicalClosure :=
      closure_mono (Set.image_subset_iff.mpr fun y hy ↦ Submodule.mem_map_of_mem hy) hclo
    exact Submodule.topologicalClosure_mono hmap hx_in
  have hIdx_inf : Infinite Idx := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hspan_fin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range e_fam)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range e_fam)
    have hclo : (Submodule.span ℂ (Set.range e_fam)).topologicalClosure =
        Submodule.span ℂ (Set.range e_fam) :=
      (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have htop : Submodule.span ℂ (Set.range e_fam) = ⊤ := by
      simpa [hclo] using top_unique he_dense
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hspan_fin
    exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  obtain ⟨τ⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Idx)
  let e : HilbertBasis ℕ ℂ H := HilbertBasis.mk (he_ortho.comp τ τ.injective)
    (by rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ]; exact he_dense)
  let w : ℕ → ℂ := fun n ↦ w_fam (τ n)
  have he_eq : ∀ n : ℕ, e n = e_fam (τ n) := fun n ↦ by simp [e]
  have hAe : ∀ n : ℕ, A (e n) = w n • e n := fun n ↦ by rw [he_eq n]; exact he_eig (τ n)
  have hw_pt : ∀ n : ℕ, w n ∈ A.pointSpectrum ℂ := fun n ↦ (τ n).1.2
  have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n h0 ↦ h0not (h0 ▸ hw_pt n)
  have hw_norm : ∀ n : ℕ, ‖w n‖ ≤ ‖A‖ := fun n ↦ by
    have h1 : ‖w n‖ = ‖A (e n)‖ := by rw [hAe n, norm_smul, e.orthonormal.1 n, mul_one]
    rw [h1]; exact (A.le_opNorm (e n)).trans (by rw [e.orthonormal.1 n, mul_one])
  have hw_range : Set.range w = A.pointSpectrum ℂ := by
    ext μ
    refine ⟨by rintro ⟨n, rfl⟩; exact hw_pt n, fun hμ ↦ ?_⟩
    obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists_ne_zero.mp hμ
    have hs_ne : Nonempty (s ⟨μ, hμ⟩) := by
      by_contra hemp; rw [not_nonempty_iff] at hemp
      have : Subsingleton (E μ) := by
        rw [← not_nontrivial_iff_subsingleton]; intro hnt
        obtain ⟨y, hy0⟩ := exists_ne (0 : E μ)
        have hsum := (bμ ⟨μ, hμ⟩).hasSum_repr y
        have : IsEmpty (s ⟨μ, hμ⟩) := hemp
        exact hy0 (hasSum_empty.unique hsum).symm
      exact hx0 (congrArg Subtype.val
        (Subsingleton.elim (⟨x, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx)⟩ : E μ) 0))
    obtain ⟨i₀⟩ := hs_ne
    exact ⟨τ.symm ⟨⟨μ, hμ⟩, i₀⟩, by simp [w, w_fam]⟩
  have hspec_sub := spectrum_subset_closure_pointSpectrum_of_eigenvector_basis e hAe hw_pt
  have hacc_pt : AccPt t₀ (𝓟 (A.pointSpectrum ℂ)) :=
    accPt_of_accPt_closure (hacc.mono (Filter.principal_mono.mpr hspec_sub))
  let r₀ : ℝ := if t₀ = 0 then 1 else ‖t₀‖
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; split_ifs with h <;> simp [h]
  have hstep : ∀ (F : Finset ℕ) (k : ℕ), ∃ n : ℕ, n ∉ F ∧ ‖w n - t₀‖ < r₀ / 2 ^ (k + 2) := by
    intro F k
    let E_F : Finset ℂ := F.image w
    let U : Set ℂ := Metric.ball t₀ (r₀ / 2 ^ (k + 2)) \ ((E_F : Set ℂ) \ {t₀})
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.sdiff (E_F.finite_toSet.sdiff.isClosed)
    have ht₀U : t₀ ∈ U := ⟨Metric.mem_ball_self (by positivity), fun h ↦ h.2 rfl⟩
    obtain ⟨μ, ⟨⟨hμ_ball, hμ_not⟩, hμ_pt⟩, hμt₀⟩ :=
      accPt_iff_nhds.mp hacc_pt U (hU_open.mem_nhds ht₀U)
    have hμ_notF : μ ∉ E_F := fun h ↦ hμ_not ⟨h, hμt₀⟩
    obtain ⟨n, hn⟩ := Set.mem_range.mp (hw_range.symm ▸ hμ_pt)
    exact ⟨n, fun hnF ↦ hμ_notF (hn ▸ Finset.mem_image_of_mem w hnF),
      by simpa [Metric.mem_ball, dist_eq_norm, hn] using hμ_ball⟩
  let next (F : Finset ℕ) (k : ℕ) : ℕ := Classical.choose (hstep F k)
  let pref : ℕ → Finset ℕ := Nat.rec ∅ fun k prev ↦ insert (next prev k) prev
  let φ (k : ℕ) : ℕ := next (pref k) k
  have hφ_notMem : ∀ k : ℕ, φ k ∉ pref k := fun k ↦ (Classical.choose_spec (hstep (pref k) k)).1
  have hφ_norm : ∀ k : ℕ, ‖w (φ k) - t₀‖ < r₀ / 2 ^ (k + 2) :=
    fun k ↦ (Classical.choose_spec (hstep (pref k) k)).2
  have hpref_mono : Monotone pref := monotone_nat_of_le_succ fun k ↦ Finset.subset_insert _ _
  have hφ_mem : ∀ i j : ℕ, i < j → φ i ∈ pref j := fun i j hij ↦
    hpref_mono hij (Finset.mem_insert_self _ _)
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd (hij ▸ hφ_mem i j h) (hφ_notMem j)
    · rfl
    · exact absurd (hij.symm ▸ hφ_mem j i h) (hφ_notMem i)
  let R : Set ℕ := Set.range φ
  let A₀ : Set (ℕ × ℤ) := {p : ℕ × ℤ | p.2 = 0 ∧ p.1 ∉ R}
  let A₁ : Set (ℕ × ℤ) := A₀ᶜ
  have hA₁_inf : Infinite A₁ :=
    Infinite.of_injective (fun m : ℕ ↦ (⟨(m, 1), fun h ↦ one_ne_zero h.1⟩ : A₁))
      fun _ _ h ↦ congrArg (fun p : A₁ ↦ p.1.1) h
  obtain ⟨e₁⟩ := nonempty_equiv_of_countable (α := A₁) (β := ℕ)
  let eR : ℕ ≃ R := Equiv.ofBijective (fun k ↦ ⟨φ k, k, rfl⟩)
    ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
  let ψ : ℕ × ℤ ≃ ℕ :=
    { toFun := fun p ↦ if hp : p ∈ A₀ then p.1 else φ (e₁ ⟨p, hp⟩)
      invFun := fun n ↦ if hn : n ∈ R then (e₁.symm (eR.symm ⟨n, hn⟩)).1 else (n, 0)
      left_inv := fun p ↦ by
        by_cases hp : p ∈ A₀
        · have hnotR : p.1 ∉ R := hp.2
          simp only [dite_eq_left hp, dite_eq_right hnotR]
          exact Prod.ext rfl hp.1.symm
        · have hmemR : φ (e₁ ⟨p, hp⟩) ∈ R := ⟨_, rfl⟩
          simp only [dite_eq_right hp, dite_eq_left hmemR]
          have heq : (eR.symm ⟨φ (e₁ ⟨p, hp⟩), hmemR⟩) = e₁ ⟨p, hp⟩ := by
            apply eR.injective; rw [eR.apply_symm_apply]; rfl
          rw [heq, e₁.symm_apply_apply]
      right_inv := fun n ↦ by
        by_cases hn : n ∈ R
        · have hmem1 := (e₁.symm (eR.symm ⟨n, hn⟩)).2
          change (e₁.symm (eR.symm ⟨n, hn⟩)).1 ∉ A₀ at hmem1
          simp only [dite_eq_left hn, dite_eq_right hmem1, Subtype.coe_eta, e₁.apply_symm_apply]
          exact congrArg Subtype.val (eR.apply_symm_apply ⟨n, hn⟩)
        · have hmem0 : (n, (0 : ℤ)) ∈ A₀ := ⟨rfl, hn⟩
          simp only [dite_eq_right hn, dite_eq_left hmem0] }
  have hgeo_eq : (fun k : ℕ ↦ r₀ / 2 ^ (k + 2)) = fun k ↦ (r₀ / 4) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_add, div_pow, one_pow]; field_simp; ring
  have hgeo_sum : Summable (fun k : ℕ ↦ r₀ / 2 ^ (k + 2)) := by
    rw [hgeo_eq]
    exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left _
  have hgeo_tsum : ∑' k : ℕ, r₀ / 2 ^ (k + 2) = r₀ / 2 := by
    rw [hgeo_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hφ_sum : Summable (fun k : ℕ ↦ ‖w (φ k) - t₀‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hφ_norm k).le) hgeo_sum
  have hφ_tsum : ∑' k : ℕ, ‖w (φ k) - t₀‖ ≤ r₀ / 2 :=
    (hφ_sum.tsum_le_tsum (fun k ↦ (hφ_norm k).le) hgeo_sum).trans_eq hgeo_tsum
  have hpos_ne : ∀ l k : ℕ, (l, Int.ofNat (k + 1)) ∉ A₀ := fun l k h ↦
    Nat.succ_ne_zero k (Int.ofNat.inj (show Int.ofNat (k + 1) = Int.ofNat 0 from h.1))
  have hneg_ne : ∀ l k : ℕ, (l, Int.negSucc k) ∉ A₀ := fun l k h ↦ by
    have h0 : Int.negSucc k = Int.ofNat 0 := h.1; cases h0
  let idx_pos (l k : ℕ) : ℕ := e₁ ⟨(l, Int.ofNat (k + 1)), hpos_ne l k⟩
  let idx_neg (l k : ℕ) : ℕ := e₁ ⟨(l, Int.negSucc k), hneg_ne l k⟩
  have hpos_inj : ∀ l : ℕ, Function.Injective (idx_pos l) := fun l _ _ hab ↦ by
    have h1 := Subtype.ext_iff.mp (e₁.injective hab)
    have h2 := Int.ofNat.inj (congrArg Prod.snd h1)
    omega
  have hneg_inj : ∀ l : ℕ, Function.Injective (idx_neg l) := fun l _ _ hab ↦
    Int.negSucc.inj (congrArg Prod.snd (Subtype.ext_iff.mp (e₁.injective hab)))
  have hpos_eq : ∀ l k : ℕ, ψ (l, Int.ofNat (k + 1)) = φ (idx_pos l k) := fun l k ↦ by
    dsimp only [ψ]; rw [Equiv.coe_fn_mk]; exact dite_eq_right (hpos_ne l k)
  have hneg_eq : ∀ l k : ℕ, ψ (l, Int.negSucc k) = φ (idx_neg l k) := fun l k ↦ by
    dsimp only [ψ]; rw [Equiv.coe_fn_mk]; exact dite_eq_right (hneg_ne l k)
  refine ⟨e, ψ, w, hAe, hw_pt, hw_ne, hw_norm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; simp_rw [hpos_eq l]; exact hφ_sum.comp_injective (hpos_inj l)
  · intro l; simp_rw [hpos_eq l]
    exact (tsum_comp_le_tsum_of_inj hφ_sum (fun _ ↦ norm_nonneg _) (hpos_inj l)).trans hφ_tsum
  · intro l k; rw [hpos_eq l]
    have hpow : (4 : ℝ) ≤ 2 ^ (idx_pos l k + 2) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ idx_pos l k + 2)
      linarith
    exact (hφ_norm _).le.trans (div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hpow)
  · intro l; simp_rw [hneg_eq l]; exact hφ_sum.comp_injective (hneg_inj l)
  · intro l; simp_rw [hneg_eq l]
    exact (tsum_comp_le_tsum_of_inj hφ_sum (fun _ ↦ norm_nonneg _) (hneg_inj l)).trans hφ_tsum
  · intro l k; rw [hneg_eq l]
    have hpow : (4 : ℝ) ≤ 2 ^ (idx_neg l k + 2) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ idx_neg l k + 2)
      linarith
    exact (hφ_norm _).le.trans (div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hpow)

private lemma bilateralBlocks_of_equiv
    (e : HilbertBasis ℕ ℂ H) (ψ : ℕ × ℤ ≃ ℕ) :
    let W : ℕ → Submodule ℂ H := fun l ↦
      (Submodule.span ℂ (Set.range fun z : ℤ ↦ e (ψ (l, z)))).topologicalClosure
    let σ : ℕ ≃ ℕ :=
      ψ.symm.trans ((Equiv.prodCongr (Equiv.refl ℕ) (Equiv.addRight (1 : ℤ))).trans ψ)
    ∃ b : ∀ l : ℕ, HilbertBasis ℕ ℂ (W l),
      (∀ l n : ℕ, (b l n : H) = e (ψ (l, bilateralChain.symm n))) ∧
      (∀ i j : ℕ, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0) ∧
      (⨆ l : ℕ, W l).topologicalClosure = ⊤ ∧
      (∀ (l n : ℕ), permOp e σ (b l n).1 = (b l (bilateralShiftPerm n)).1) := by
  intro W σ
  have hW_closed : ∀ l : ℕ, IsClosed (W l : Set H) := fun _ ↦
    Submodule.isClosed_topologicalClosure _
  have : ∀ l : ℕ, CompleteSpace (W l) := fun l ↦ (hW_closed l).completeSpace_coe
  have hrange_eq : ∀ l : ℕ,
      (Set.range fun z : ℤ ↦ e (ψ (l, z))) =
        Set.range fun n : ℕ ↦ e (ψ (l, bilateralChain.symm n)) := fun l ↦ by
    ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨bilateralChain z, by simpa using hz⟩,
      fun ⟨n, hn⟩ ↦ ⟨bilateralChain.symm n, hn⟩⟩
  have hW_eq_nat : ∀ l : ℕ,
      W l = (Submodule.span ℂ
        (Set.range fun n : ℕ ↦ e (ψ (l, bilateralChain.symm n)))).topologicalClosure :=
    fun l ↦ by dsimp only [W]; rw [hrange_eq l]
  have hb_all : ∀ l : ℕ, ∃ b : HilbertBasis ℕ ℂ (W l),
      ∀ n : ℕ, (b n : H) = e (ψ (l, bilateralChain.symm n)) := fun l ↦ by
    have hv_ortho : Orthonormal ℂ (fun n : ℕ ↦ e (ψ (l, bilateralChain.symm n))) :=
      e.orthonormal.comp _ (ψ.injective.comp fun _ _ h ↦
        bilateralChain.symm.injective (congrArg Prod.snd h))
    exact hilbertBasis_of_closed_orthonormal hv_ortho (W l) (hW_eq_nat l)
  choose b hb_eq using hb_all
  have hW_orth : ∀ i j : ℕ, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0 := by
    intro i j hij u hu v hv
    have hle : Submodule.span ℂ (Set.range fun z : ℤ ↦ e (ψ (i, z))) ≤
        (Submodule.span ℂ ({v} : Set H))ᗮ := by
      rw [Submodule.span_le]; rintro _ ⟨z₁, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [inner_smul_left]
      have hle2 : Submodule.span ℂ (Set.range fun z : ℤ ↦ e (ψ (j, z))) ≤
          (Submodule.span ℂ ({e (ψ (i, z₁))} : Set H))ᗮ := by
        rw [Submodule.span_le]; rintro _ ⟨z₂, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro y hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [inner_smul_left]
        have hne : ψ (i, z₁) ≠ ψ (j, z₂) := fun h ↦ hij (congrArg Prod.fst (ψ.injective h))
        rw [e.orthonormal.2 hne, mul_zero]
      have hclo2 := Submodule.topologicalClosure_minimal _ hle2 (Submodule.isClosed_orthogonal _)
      rw [← inner_conj_symm v, (Submodule.mem_orthogonal _ v).mp (hclo2 hv) _
        (Submodule.subset_span (Set.mem_singleton _)), map_zero, mul_zero]
    have hclo1 := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    rw [← inner_conj_symm,
      (Submodule.mem_orthogonal _ u).mp (hclo1 hu) v (Submodule.subset_span (Set.mem_singleton _)),
      map_zero]
  have hW_dense : (⨆ l : ℕ, W l).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← e.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨n, rfl⟩
    have hn : e n = e (ψ ((ψ.symm n).1, (ψ.symm n).2)) := by simp
    rw [hn]
    refine Submodule.mem_iSup_of_mem (ψ.symm n).1 ?_
    exact subset_closure (Submodule.subset_span (Set.mem_range.mpr ⟨(ψ.symm n).2, rfl⟩))
  have hV_shift : ∀ (l n : ℕ), permOp e σ (b l n).1 = (b l (bilateralShiftPerm n)).1 := fun l n ↦ by
    rw [hb_eq l n, hb_eq l (bilateralShiftPerm n), permOp_apply_basis]
    have hσ_step : σ (ψ (l, bilateralChain.symm n)) = ψ (l, bilateralChain.symm n + 1) := by
      simp [σ]
    rw [hσ_step]
    refine congrArg (fun z ↦ e (ψ (l, z))) ?_
    apply bilateralChain.injective
    rw [bilateralChain.apply_symm_apply, ← bilateralShiftPerm_bilateralChain,
      bilateralChain.apply_symm_apply]
  exact ⟨b, hb_eq, hW_orth, hW_dense, hV_shift⟩

/-- **Accumulation-point elimination (`Lemma: Point spectrum do have an Acc point`,
`main.tex:726-736`)**: basis-permutation form. -/
theorem exists_permOp_empty_pointSpectrum_of_accPt
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤)
    {t₀ : ℂ} (hacc : AccPt t₀ (𝓟 (spectrum ℂ A))) (hdense : DenseRange A) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, ψ, w, hAe, _, hw_ne, hw_norm, hpos_sum, _, hpos_le, hneg_sum, _, hneg_le⟩ :=
    eigenvector_bilateral_blocks_of_accPt hinf hA hspan hacc hdense
  let W : ℕ → Submodule ℂ H := fun l ↦
    (Submodule.span ℂ (Set.range fun z : ℤ ↦ e (ψ (l, z)))).topologicalClosure
  let σ : ℕ ≃ ℕ :=
    ψ.symm.trans ((Equiv.prodCongr (Equiv.refl ℕ) (Equiv.addRight (1 : ℤ))).trans ψ)
  obtain ⟨b, hb_eq, _, hW_dense, _⟩ := bilateralBlocks_of_equiv e ψ
  let U : H →L[ℂ] H := permOp e σ
  have hW_closed : ∀ l : ℕ, IsClosed (W l : Set H) := fun _ ↦
    Submodule.isClosed_topologicalClosure _
  have : ∀ l : ℕ, CompleteSpace (W l) := fun l ↦ (hW_closed l).completeSpace_coe
  have hσ_step : ∀ (l : ℕ) (z : ℤ), σ (ψ (l, z)) = ψ (l, z + 1) := fun l z ↦ by simp [σ]
  have hσ_symm : ∀ (l : ℕ) (z : ℤ), σ.symm (ψ (l, z)) = ψ (l, z - 1) := fun l z ↦ by
    apply σ.injective; rw [σ.apply_symm_apply, hσ_step, sub_add_cancel]
  have inv_of_basis : ∀ (T : H →L[ℂ] H),
      (∀ (l : ℕ) (z : ℤ), T (e (ψ (l, z))) ∈ W l) → ∀ (l : ℕ) (x : H), x ∈ W l → T x ∈ W l := by
    intro T hT l x hx
    have hspan_inv : ∀ y ∈ Submodule.span ℂ (Set.range fun z : ℤ ↦ e (ψ (l, z))), T y ∈ W l := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ h => obtain ⟨z, rfl⟩ := h; exact hT l z
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact (W l).add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact (W l).smul_mem c ha
    have hclo := image_closure_subset_closure_image T.continuous
      (s := (Submodule.span ℂ (Set.range fun z : ℤ ↦ e (ψ (l, z))) : Set H))
      (Set.mem_image_of_mem T hx)
    rw [← SetLike.mem_coe, ← (hW_closed l).closure_eq]
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hspan_inv y hy) hclo
  have hA_inv : ∀ (l : ℕ) (x : H), x ∈ W l → A x ∈ W l := inv_of_basis A fun l z ↦ by
    rw [hAe]; exact (W l).smul_mem _ (subset_closure (Submodule.subset_span ⟨z, rfl⟩))
  have hU_inv : ∀ (l : ℕ) (x : H), x ∈ W l → U x ∈ W l := inv_of_basis U fun l z ↦ by
    change permOp e σ (e (ψ (l, z))) ∈ W l
    rw [permOp_apply_basis, hσ_step]
    exact subset_closure (Submodule.subset_span ⟨z + 1, rfl⟩)
  have hUadj_inv : ∀ (l : ℕ) (x : H), x ∈ W l → (U†) x ∈ W l := inv_of_basis (U†) fun l z ↦ by
    change ((permOp e σ)†) (e (ψ (l, z))) ∈ W l
    rw [permOp_adjoint_apply_basis, hσ_symm]
    exact subset_closure (Submodule.subset_span ⟨z - 1, rfl⟩)
  have orth_of_adj : ∀ (S : H →L[ℂ] H), (∀ l x, x ∈ W l → (S†) x ∈ W l) →
      ∀ l x, x ∈ (W l)ᗮ → S x ∈ (W l)ᗮ := fun S hS l x hx ↦
    (Submodule.mem_orthogonal (W l) _).mpr fun u hu ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left S x u]
      exact (Submodule.mem_orthogonal (W l) x).mp hx ((S†) u) (hS l u hu)
  have hUA_orth := orth_of_adj (U ∘L A) fun l x hx ↦ by
    rw [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq]
    exact hA_inv l _ (hUadj_inv l x hx)
  have hAUadj_orth := orth_of_adj (A ∘L U†) fun l x hx ↦ by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hA.adjoint_eq]
    exact hU_inv l _ (hA_inv l x hx)
  let w_blk (l : ℕ) (n : ℕ) : ℂ := w (ψ (l, bilateralChain.symm n))
  have hw_blk_bdd : ∀ l : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖w_blk l n‖ ≤ C :=
    fun _ ↦ ⟨‖A‖, fun _ ↦ hw_norm _⟩
  have hcomp_UA : ∀ l : ℕ,
      (W l).orthogonalProjectionOnto.comp ((U ∘L A).comp (W l).subtypeL) =
        permOp (b l) bilateralShiftPerm ∘L diagOp (b l) (w_blk l) (hw_blk_bdd l) := by
    intro l
    refine clm_ext_hilbertBasis (b l) fun n ↦ Subtype.ext ?_
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, diagOp_apply_basis,
      map_smul, permOp_apply_basis]
    have hmem : U (A (b l n : H)) ∈ W l := hU_inv l _ (hA_inv l _ (b l n).2)
    have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨U (A (b l n : H)), hmem⟩ : W l)
    have hval : ((W l).orthogonalProjectionOnto (U (A (b l n : H))) : H) =
        U (A (b l n : H)) := congrArg Subtype.val hproj
    rw [hval, hb_eq l n, hAe, map_smul]
    have hUe : U (e (ψ (l, bilateralChain.symm n))) = e (ψ (l, bilateralChain.symm n + 1)) := by
      change permOp e σ (e _) = _; rw [permOp_apply_basis, hσ_step]
    change w_blk l n • U (e (ψ (l, bilateralChain.symm n))) =
      w_blk l n • (b l (bilateralShiftPerm n) : H)
    rw [hUe, hb_eq l (bilateralShiftPerm n)]
    refine congrArg (fun x ↦ w_blk l n • e (ψ (l, x))) ?_
    apply bilateralChain.injective
    rw [bilateralChain.apply_symm_apply, ← bilateralShiftPerm_bilateralChain,
      bilateralChain.apply_symm_apply]
  have hcomp_AUadj : ∀ l : ℕ,
      (W l).orthogonalProjectionOnto.comp ((A ∘L U†).comp (W l).subtypeL) =
        diagOp (b l) (w_blk l) (hw_blk_bdd l) ∘L (permOp (b l) bilateralShiftPerm)† := by
    intro l
    refine clm_ext_hilbertBasis (b l) fun n ↦ Subtype.ext ?_
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      permOp_adjoint_apply_basis, diagOp_apply_basis]
    have hmem : A ((U†) (b l n : H)) ∈ W l := hA_inv l _ (hUadj_inv l _ (b l n).2)
    have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A ((U†) (b l n : H)), hmem⟩ : W l)
    have hval : ((W l).orthogonalProjectionOnto (A ((U†) (b l n : H))) : H) =
        A ((U†) (b l n : H)) := congrArg Subtype.val hproj
    rw [hval, hb_eq l n]
    have hUadj_val : (U†) (e (ψ (l, bilateralChain.symm n))) =
        e (ψ (l, bilateralChain.symm n - 1)) := by
      change ((permOp e σ)†) (e _) = _; rw [permOp_adjoint_apply_basis, hσ_symm]
    have hchain_symm : bilateralChain.symm (bilateralShiftPerm.symm n) =
        bilateralChain.symm n - 1 := by
      have h1 := bilateralShiftPerm_bilateralChain (bilateralChain.symm n - 1)
      rw [sub_add_cancel, bilateralChain.apply_symm_apply] at h1
      rw [bilateralShiftPerm.symm_apply_eq.mpr h1.symm, bilateralChain.symm_apply_apply]
    simp only [Submodule.coe_smul]
    rw [hUadj_val, hAe, hb_eq l (bilateralShiftPerm.symm n)]
    simp only [w_blk, hchain_symm]
  have hblk_pt : ∀ l : ℕ,
      (permOp (b l) bilateralShiftPerm ∘L diagOp (b l) (w_blk l) (hw_blk_bdd l)).pointSpectrum ℂ =
        ∅ ∧
      (diagOp (b l) (w_blk l) (hw_blk_bdd l) ∘L
        (permOp (b l) bilateralShiftPerm)†).pointSpectrum ℂ = ∅ := by
    intro l
    have hw_blk_ne : ∀ n : ℕ, w_blk l n ≠ 0 := fun _ ↦ hw_ne _
    have hw_blk_val : ∀ z : ℤ, w_blk l (bilateralChain z) = w (ψ (l, z)) := fun _ ↦ by
      simp [w_blk]
    by_cases ht₀ : t₀ = 0
    · have hlim_neg : Tendsto (fun k : ℕ ↦ w_blk l (bilateralChain (Int.negSucc k)))
          atTop (𝓝 0) := by
        simp_rw [hw_blk_val]
        have h0 := (hneg_sum l).tendsto_atTop_zero
        simp_rw [ht₀, sub_zero] at h0
        exact tendsto_zero_iff_norm_tendsto_zero.mpr h0
      have hlim_pos : Tendsto (fun k : ℕ ↦ w_blk l (bilateralChain (Int.ofNat k)))
          atTop (𝓝 0) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        have heq : (fun k : ℕ ↦ w_blk l (bilateralChain (Int.ofNat (k + 1)))) =
            fun k : ℕ ↦ w (ψ (l, Int.ofNat (k + 1))) := by
          ext k; exact hw_blk_val _
        rw [heq]
        have h0 := (hpos_sum l).tendsto_atTop_zero
        simp_rw [ht₀, sub_zero] at h0
        exact tendsto_zero_iff_norm_tendsto_zero.mpr h0
      exact ⟨pointSpectrum_permOp_comp_diagOp_eq_empty_of_tendsto_negSucc (b l) bilateralChain
        bilateralShiftPerm_bilateralChain (hw_blk_bdd l) hw_blk_ne hlim_neg,
        pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_tendsto_ofNat (b l) bilateralChain
          bilateralShiftPerm_bilateralChain (hw_blk_bdd l) hw_blk_ne hlim_pos⟩
    · let x_neg (k : ℕ) : ℂ := w (ψ (l, Int.negSucc k)) / t₀ - 1
      let x_pos (k : ℕ) : ℂ := w (ψ (l, Int.ofNat (k + 1))) / t₀ - 1
      have hx_neg_norm : ∀ k : ℕ, ‖x_neg k‖ = ‖w (ψ (l, Int.negSucc k)) - t₀‖ / ‖t₀‖ := fun k ↦ by
        dsimp only [x_neg]; rw [div_sub_one ht₀, norm_div]
      have hx_pos_norm : ∀ k : ℕ, ‖x_pos k‖ = ‖w (ψ (l, Int.ofNat (k + 1))) - t₀‖ / ‖t₀‖ :=
        fun k ↦ by dsimp only [x_pos]; rw [div_sub_one ht₀, norm_div]
      have hx_neg_sum : Summable (fun k : ℕ ↦ ‖x_neg k‖) := by
        simp_rw [hx_neg_norm]; exact (hneg_sum l).div_const _
      have hx_pos_sum : Summable (fun k : ℕ ↦ ‖x_pos k‖) := by
        simp_rw [hx_pos_norm]; exact (hpos_sum l).div_const _
      have hx_neg_le : ∀ k : ℕ, ‖x_neg k‖ ≤ 1 / 2 := fun k ↦ by
        rw [hx_neg_norm, div_le_iff₀ (norm_pos_iff.mpr ht₀)]
        have hle := hneg_le l k
        simp only [ite_eq_right ht₀] at hle
        linarith [norm_nonneg t₀]
      have hx_pos_le : ∀ k : ℕ, ‖x_pos k‖ ≤ 1 / 2 := fun k ↦ by
        rw [hx_pos_norm, div_le_iff₀ (norm_pos_iff.mpr ht₀)]
        have hle := hpos_le l k
        simp only [ite_eq_right ht₀] at hle
        linarith [norm_nonneg t₀]
      obtain ⟨c₁, C₁, hc₁, _, hprod_neg⟩ :=
        claim_partial_prod_bounds_of_summable hx_neg_sum hx_neg_le
      obtain ⟨c₂, C₂, hc₂, _, hprod_pos⟩ :=
        claim_partial_prod_bounds_of_summable hx_pos_sum hx_pos_le
      let r : ℝ := ‖w (ψ (l, 0)) / t₀‖
      have hr_pos : 0 < r := norm_pos_iff.mpr (div_ne_zero (hw_ne _) ht₀)
      let c : ℝ := min c₁ (min c₂ (min r (r * c₂)))
      let C : ℝ := max C₁ (max C₂ (max r (r * C₂)))
      have hc_pos : 0 < c := lt_min hc₁ (lt_min hc₂ (lt_min hr_pos (mul_pos hr_pos hc₂)))
      have hshift_pos : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
          ∏ j ∈ Finset.Icc a b, (w (ψ (l, Int.ofNat j)) / t₀) =
            ∏ j ∈ Finset.Icc (a - 1) (b - 1), (1 + x_pos j) := fun a b ha hab ↦
        Finset.prod_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun j hj ↦ by
            simp only [Finset.mem_Icc] at hj
            have hnat : Int.ofNat j = Int.ofNat (j - 1 + 1) := congrArg Int.ofNat (by omega)
            rw [hnat]; simp [x_pos])
      have hpos_all : ∀ a b : ℕ, a ≤ b →
          c ≤ ‖∏ j ∈ Finset.Icc a b, (w_blk l (bilateralChain (Int.ofNat j)) / t₀)‖ ∧
            ‖∏ j ∈ Finset.Icc a b, (w_blk l (bilateralChain (Int.ofNat j)) / t₀)‖ ≤ C := by
        intro a b hab
        simp_rw [hw_blk_val]
        rcases Nat.eq_zero_or_pos a with rfl | ha_pos
        · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
          · simp only [Finset.Icc_self, Finset.prod_singleton]
            exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
              (le_max_left r _).trans ((le_max_right C₂ _).trans (le_max_right C₁ _))⟩
          · have hIcc : Finset.Icc 0 b = insert 0 (Finset.Icc 1 b) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hsplit : ∏ j ∈ Finset.Icc 0 b, (w (ψ (l, Int.ofNat j)) / t₀) =
                (w (ψ (l, 0)) / t₀) * ∏ j ∈ Finset.Icc 0 (b - 1), (1 + x_pos j) := by
              rw [hIcc, Finset.prod_insert (by simp), hshift_pos 1 b le_rfl hb_pos]
              rfl
            rw [hsplit, norm_mul]
            obtain ⟨hlo, hhi⟩ := hprod_pos 0 (b - 1) (Nat.zero_le _)
            refine ⟨(min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlo hr_pos.le))), ?_⟩
            exact (mul_le_mul_of_nonneg_left hhi hr_pos.le).trans
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · rw [hshift_pos a b ha_pos hab]
          obtain ⟨hlo, hhi⟩ := hprod_pos (a - 1) (b - 1) (by omega)
          exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans hlo),
            hhi.trans ((le_max_left C₂ _).trans (le_max_right C₁ _))⟩
      have hneg_all : ∀ a b : ℕ, a ≤ b →
          c ≤ ‖∏ j ∈ Finset.Icc a b, (w_blk l (bilateralChain (Int.negSucc j)) / t₀)‖ ∧
            ‖∏ j ∈ Finset.Icc a b, (w_blk l (bilateralChain (Int.negSucc j)) / t₀)‖ ≤ C := by
        intro a b hab
        simp_rw [hw_blk_val]
        have h1 : ∀ j, w (ψ (l, Int.negSucc j)) / t₀ = 1 + x_neg j := fun j ↦ by simp [x_neg]
        simp_rw [h1]
        obtain ⟨hlo, hhi⟩ := hprod_neg a b hab
        exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_left _ _)⟩
      exact ⟨pointSpectrum_permOp_comp_diagOp_eq_empty_of_bounded_partial_prod (b l) bilateralChain
        bilateralShiftPerm_bilateralChain (hw_blk_bdd l) hw_blk_ne ht₀ hc_pos hpos_all hneg_all,
        pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_bounded_partial_prod (b l)
          bilateralChain bilateralShiftPerm_bilateralChain (hw_blk_bdd l) hw_blk_ne ht₀ hc_pos
          hpos_all hneg_all⟩
  refine ⟨e, σ, ?_, ?_⟩
  · refine pointSpectrum_eq_empty_of_orthogonal_blocks W hW_dense (U ∘L A) hUA_orth fun l ↦ ?_
    rw [hcomp_UA l]; exact (hblk_pt l).1
  · refine pointSpectrum_eq_empty_of_orthogonal_blocks W hW_dense (A ∘L U†) hAUadj_orth fun l ↦ ?_
    rw [hcomp_AUadj l]; exact (hblk_pt l).2

/-- **`Lemma: Point spectrum do have an Acc point` (`main.tex:726-736`)**: unitary-spread form. -/
theorem exists_unitarySpread_empty_pointSpectrum_of_accPt
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤)
    {t₀ : ℂ} (hacc : AccPt t₀ (𝓟 (spectrum ℂ A))) (hdense : DenseRange A) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp1, hp2⟩ :=
    exists_permOp_empty_pointSpectrum_of_accPt hinf hA hspan hacc hdense
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp1, hp2⟩

/-- **Repaired Similarity Theorem (`Theorem: in some case UA can be similarity as an infinite
copies of unitary spread`, `main.tex:837-848`)**: Adding the missing invertibility hypothesis
`0 ∉ σ(A)` (`IsUnit A`), if `t₀ ≠ 0` is an accumulation point of `σ(A)` and eigenspaces span `H`,
then there exist unitary spreads `U, V` (with `V` acting on a dense orthogonal direct sum `W k` as
a bilateral shift `σ₀`) and an invertible operator `X` such that `X ∘L (U ∘L A) = (t₀ • V) ∘L X`. -/
theorem exists_unitarySpread_similarity_of_accPt_ne_zero
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤)
    {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (hacc : AccPt t₀ (𝓟 (spectrum ℂ A)))
    (hdense : DenseRange A) (hA_unit : IsUnit A) :
    ∃ (U V X : H →L[ℂ] H) (W : ℕ → Submodule ℂ H) (b : ∀ k : ℕ, HilbertBasis ℕ ℂ (W k))
      (σ₀ : ℕ ≃ ℕ),
      IsUnitarySpread U ∧
      IsUnitarySpread V ∧
      IsUnit X ∧
      (∀ i j : ℕ, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0) ∧
      (⨆ k : ℕ, W k).topologicalClosure = ⊤ ∧
      (∀ k : ℕ, IsClosed (W k : Set H)) ∧
      (∀ (k n : ℕ), V (b k n).1 = (b k (σ₀ n)).1) ∧
      (∃ f : ℤ ≃ ℕ, ∀ z : ℤ, σ₀ (f z) = f (z + 1)) ∧
      X ∘L (U ∘L A) = (t₀ • V) ∘L X := by
  obtain ⟨e, ψ, w, hAe, _, hw_ne, hw_norm, hpos_sum, hpos_tsum, hpos_le, hneg_sum, hneg_tsum,
    hneg_le⟩ := eigenvector_bilateral_blocks_of_accPt hinf hA hspan hacc hdense
  obtain ⟨uA, huA⟩ := hA_unit
  let invA : H →L[ℂ] H := (↑uA⁻¹ : H →L[ℂ] H)
  let δ : ℝ := (‖invA‖ + 1)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith [norm_nonneg invA])
  have hw_low : ∀ n : ℕ, δ ≤ ‖w n‖ := fun n ↦ by
    have h1 : ‖e n‖ = ‖invA (A (e n))‖ := by
      rw [← huA]
      change ‖e n‖ = ‖((uA⁻¹ * uA : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) (e n)‖
      simp
    have h2 : 1 ≤ ‖w n‖ * ‖invA‖ := by
      calc (1 : ℝ) = ‖e n‖ := (e.orthonormal.1 n).symm
        _ = ‖invA (w n • e n)‖ := by rw [h1, hAe]
        _ = ‖w n‖ * ‖invA (e n)‖ := by rw [map_smul, norm_smul]
        _ ≤ ‖w n‖ * (‖invA‖ * ‖e n‖) :=
            mul_le_mul_of_nonneg_left (invA.le_opNorm _) (norm_nonneg _)
        _ = ‖w n‖ * ‖invA‖ := by rw [e.orthonormal.1 n, mul_one]
    have h3 : 1 ≤ ‖w n‖ * (‖invA‖ + 1) := by nlinarith [norm_nonneg (w n)]
    dsimp only [δ]
    rw [inv_le_iff_one_le_mul₀ (by linarith [norm_nonneg invA])]
    exact h3
  let W : ℕ → Submodule ℂ H := fun l ↦
    (Submodule.span ℂ (Set.range fun z : ℤ ↦ e (ψ (l, z)))).topologicalClosure
  let σ : ℕ ≃ ℕ :=
    ψ.symm.trans ((Equiv.prodCongr (Equiv.refl ℕ) (Equiv.addRight (1 : ℤ))).trans ψ)
  obtain ⟨b, _, hW_orth, hW_dense, hV_shift⟩ := bilateralBlocks_of_equiv e ψ
  let U : H →L[ℂ] H := permOp e σ
  have hU_spread : IsUnitarySpread U := isUnitarySpread_permOp e σ
  have hW_closed : ∀ k : ℕ, IsClosed (W k : Set H) := fun _ ↦
    Submodule.isClosed_topologicalClosure _
  let d_z (l : ℕ) : ℤ → ℂ
    | Int.ofNat 0 => 1
    | Int.ofNat (m + 1) =>
        (t₀ / w (ψ (l, 0))) *
          (∏ j ∈ Finset.range m, (w (ψ (l, Int.ofNat (j + 1))) / t₀))⁻¹
    | Int.negSucc m => ∏ j ∈ Finset.range (m + 1), (w (ψ (l, Int.negSucc j)) / t₀)
  let d (n : ℕ) : ℂ := d_z (ψ.symm n).1 (ψ.symm n).2
  have hd_psi : ∀ (l : ℕ) (z : ℤ), d (ψ (l, z)) = d_z l z := fun l z ↦ by simp [d]
  have hd_step : ∀ (l : ℕ) (z : ℤ), w (ψ (l, z)) * d_z l (z + 1) = t₀ * d_z l z := by
    intro l z
    cases z with
    | ofNat m =>
      cases m with
      | zero =>
        change w (ψ (l, 0)) * ((t₀ / w (ψ (l, 0))) * 1⁻¹) = t₀ * 1
        have hw0 : w (ψ (l, 0)) ≠ 0 := hw_ne _
        field_simp [hw0]
      | succ m =>
        change w (ψ (l, Int.ofNat (m + 1))) * ((t₀ / w (ψ (l, 0))) *
          (∏ j ∈ Finset.range (m + 1), (w (ψ (l, Int.ofNat (j + 1))) / t₀))⁻¹) =
          t₀ * ((t₀ / w (ψ (l, 0))) *
            (∏ j ∈ Finset.range m, (w (ψ (l, Int.ofNat (j + 1))) / t₀))⁻¹)
        rw [Finset.prod_range_succ, mul_inv]
        have hw0 : w (ψ (l, Int.ofNat (m + 1))) ≠ 0 := hw_ne _
        field_simp [hw0, ht₀]
    | negSucc m =>
      cases m with
      | zero =>
        change w (ψ (l, Int.negSucc 0)) * 1 = t₀ * (∏ j ∈ Finset.range 1, _)
        rw [Finset.prod_range_one]
        field_simp [ht₀]
      | succ m =>
        change w (ψ (l, Int.negSucc (m + 1))) *
          (∏ j ∈ Finset.range (m + 1), (w (ψ (l, Int.negSucc j)) / t₀)) =
          t₀ * (∏ j ∈ Finset.range (m + 2), (w (ψ (l, Int.negSucc j)) / t₀))
        rw [Finset.prod_range_succ _ (m + 1)]
        field_simp [ht₀]
  have ht₀_norm : 0 < ‖t₀‖ := norm_pos_iff.mpr ht₀
  have hprod_unif : ∀ l : ℕ,
      (∀ m : ℕ, Real.exp (-1) ≤ ‖∏ j ∈ Finset.range m, (w (ψ (l, Int.ofNat (j + 1))) / t₀)‖ ∧
        ‖∏ j ∈ Finset.range m, (w (ψ (l, Int.ofNat (j + 1))) / t₀)‖ ≤ Real.exp (1 / 2)) ∧
      (∀ m : ℕ, Real.exp (-1) ≤ ‖∏ j ∈ Finset.range m, (w (ψ (l, Int.negSucc j)) / t₀)‖ ∧
        ‖∏ j ∈ Finset.range m, (w (ψ (l, Int.negSucc j)) / t₀)‖ ≤ Real.exp (1 / 2)) := by
    have haux : ∀ f : ℕ → ℂ, Summable (fun j ↦ ‖f j - t₀‖) →
        (∑' j, ‖f j - t₀‖ ≤ ‖t₀‖ / 2) → (∀ j, ‖f j - t₀‖ ≤ ‖t₀‖ / 2) →
        ∀ m : ℕ, Real.exp (-1) ≤ ‖∏ j ∈ Finset.range m, (f j / t₀)‖ ∧
          ‖∏ j ∈ Finset.range m, (f j / t₀)‖ ≤ Real.exp (1 / 2) := fun f hf_s hf_t hf_l m ↦ by
      let x (j : ℕ) : ℂ := f j / t₀ - 1
      have hxn : ∀ j, ‖x j‖ = ‖f j - t₀‖ / ‖t₀‖ := fun j ↦ by
        dsimp only [x]; rw [div_sub_one ht₀, norm_div]
      have hS : ∑' j, ‖x j‖ ≤ 1 / 2 := by
        simp_rw [hxn, tsum_div_const, div_le_iff₀ ht₀_norm]; linarith
      have hle : ∀ j, ‖x j‖ ≤ 1 / 2 := fun j ↦ by
        rw [hxn, div_le_iff₀ ht₀_norm]; linarith [hf_l j]
      have h1 : ∀ j, f j / t₀ = 1 + x j := fun j ↦ by simp [x]
      simp_rw [h1]
      simpa [mul_one_div] using finset_prod_bounds_of_summable
        (by simp_rw [hxn]; exact hf_s.div_const _) hS hle (Finset.range m)
    have hht : (if t₀ = 0 then 1 else ‖t₀‖) = ‖t₀‖ := ite_eq_right ht₀
    intro l
    refine ⟨haux _ (hpos_sum l) (by have h := hpos_tsum l; rw [hht] at h; exact h)
        (fun j ↦ by have h := hpos_le l j; rw [hht] at h; linarith [norm_nonneg t₀]),
      haux _ (hneg_sum l) (by have h := hneg_tsum l; rw [hht] at h; exact h)
        (fun j ↦ by have h := hneg_le l j; rw [hht] at h; linarith [norm_nonneg t₀])⟩
  have hA_norm_pos : 0 < ‖A‖ := lt_of_lt_of_le hδ_pos ((hw_low 0).trans (hw_norm 0))
  let c_X : ℝ := min (Real.exp (-1)) (min 1 ((‖t₀‖ / ‖A‖) * (Real.exp (1 / 2))⁻¹))
  let C_X : ℝ := max (Real.exp (1 / 2)) (max 1 ((‖t₀‖ / δ) * (Real.exp (-1))⁻¹))
  have hc_X_pos : 0 < c_X :=
    lt_min (Real.exp_pos _)
      (lt_min zero_lt_one (mul_pos (div_pos ht₀_norm hA_norm_pos) (inv_pos.mpr (Real.exp_pos _))))
  have hd_bounds : ∀ n : ℕ, c_X ≤ ‖d n‖ ∧ ‖d n‖ ≤ C_X := by
    intro n
    dsimp only [d]
    rcases hz : (ψ.symm n).2 with m | m
    · cases m with
      | zero =>
        change c_X ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ C_X
        rw [norm_one]
        exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (le_max_left (1 : ℝ) _).trans (le_max_right (Real.exp (1 / 2)) _)⟩
      | succ m =>
        change c_X ≤ ‖(t₀ / w (ψ ((ψ.symm n).1, 0))) *
          (∏ j ∈ Finset.range m, (w (ψ ((ψ.symm n).1, Int.ofNat (j + 1))) / t₀))⁻¹‖ ∧ _
        rw [norm_mul, norm_inv, norm_div]
        obtain ⟨hlo, hhi⟩ := (hprod_unif (ψ.symm n).1).1 m
        have hlo0 : 0 < ‖∏ j ∈ Finset.range m, _‖ := lt_of_lt_of_le (Real.exp_pos _) hlo
        have hq_lo : ‖t₀‖ / ‖A‖ ≤ ‖t₀‖ / ‖w (ψ ((ψ.symm n).1, 0))‖ :=
          div_le_div_of_nonneg_left ht₀_norm.le
            (lt_of_lt_of_le hδ_pos (hw_low _)) (hw_norm _)
        have hq_hi : ‖t₀‖ / ‖w (ψ ((ψ.symm n).1, 0))‖ ≤ ‖t₀‖ / δ :=
          div_le_div_of_nonneg_left ht₀_norm.le hδ_pos (hw_low _)
        have hi_lo : (Real.exp (1 / 2))⁻¹ ≤ (‖∏ j ∈ Finset.range m, _‖)⁻¹ :=
          inv_anti₀ hlo0 hhi
        have hi_hi : (‖∏ j ∈ Finset.range m, _‖)⁻¹ ≤ (Real.exp (-1))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) hlo
        refine ⟨(min_le_right _ _).trans ((min_le_right _ _).trans
            (mul_le_mul hq_lo hi_lo (inv_nonneg.mpr (Real.exp_pos _).le) (by positivity))),
          (mul_le_mul hq_hi hi_hi (inv_nonneg.mpr hlo0.le) (by positivity)).trans
            ((le_max_right _ _).trans (le_max_right _ _))⟩
    · change c_X ≤ ‖∏ j ∈ Finset.range (m + 1), (w (ψ ((ψ.symm n).1, Int.negSucc j)) / t₀)‖ ∧ _
      obtain ⟨hlo, hhi⟩ := (hprod_unif (ψ.symm n).1).2 (m + 1)
      exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_left _ _)⟩
  have hd_inv_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖(d n)⁻¹‖ ≤ C :=
    ⟨c_X⁻¹, fun n ↦ by rw [norm_inv]; exact inv_anti₀ hc_X_pos (hd_bounds n).1⟩
  let X : H →L[ℂ] H := diagOp e d ⟨C_X, fun n ↦ (hd_bounds n).2⟩
  let X_inv : H →L[ℂ] H := diagOp e (fun n ↦ (d n)⁻¹) hd_inv_bdd
  have hX_mul1 : X * X_inv = 1 := by
    refine clm_ext_hilbertBasis e fun n ↦ ?_
    have hdn : d n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc_X_pos (hd_bounds n).1)
    change X (X_inv (e n)) = e n
    simp only [X, X_inv, diagOp_apply_basis, map_smul, smul_smul, inv_mul_cancel₀ hdn, one_smul]
  have hX_mul2 : X_inv * X = 1 := by
    refine clm_ext_hilbertBasis e fun n ↦ ?_
    have hdn : d n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc_X_pos (hd_bounds n).1)
    change X_inv (X (e n)) = e n
    simp only [X, X_inv, diagOp_apply_basis, map_smul, smul_smul, mul_inv_cancel₀ hdn, one_smul]
  have hX_unit : IsUnit X := ⟨⟨X, X_inv, hX_mul1, hX_mul2⟩, rfl⟩
  have hsim : X ∘L (U ∘L A) = (t₀ • U) ∘L X := by
    refine clm_ext_hilbertBasis e fun n ↦ ?_
    obtain ⟨⟨l, z⟩, rfl⟩ := ψ.surjective n
    have hσ_z : σ (ψ (l, z)) = ψ (l, z + 1) := by simp [σ]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hAe]
    change X (U (w (ψ (l, z)) • e (ψ (l, z)))) = t₀ • U (X (e (ψ (l, z))))
    simp only [map_smul, U, permOp_apply_basis, hσ_z, X, diagOp_apply_basis, smul_smul, hd_psi]
    rw [hd_step l z]
  exact ⟨U, U, X, W, b, bilateralShiftPerm, hU_spread, hU_spread, hX_unit, hW_orth, hW_dense,
    hW_closed, hV_shift, ⟨bilateralChain, bilateralShiftPerm_bilateralChain⟩, hsim⟩

end AccumulationPointAndSimilarity

section DiscreteMainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **`Theorem: Discrete case of 2nd main theorem` (`main.tex:850-858`)**: basis-permutation
form. If `A` is a self-adjoint operator on a separable infinite-dimensional complex Hilbert space
`H` whose eigenspaces span a dense subspace and whose range is dense, then there exist a Hilbert
basis `e` and bijection `σ` such that `σ_p(permOp e σ ∘L A) = σ_p(A ∘L (permOp e σ)†) = ∅`. -/
theorem discreteCase_main_permOp
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤)
    (hdense : DenseRange A) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  by_cases hp_fin : (A.pointSpectrum ℂ).Finite
  · exact exists_permOp_empty_pointSpectrum_of_finite_pointSpectrum_dense_eigenspaces
      hinf hA hp_fin hspan hdense
  · have hp_inf : (A.pointSpectrum ℂ).Infinite := hp_fin
    have : Nontrivial H := nontrivial_of_not_finiteDimensional hinf
    have hsub : A.pointSpectrum ℂ ⊆ Metric.closedBall (0 : ℂ) ‖A‖ := fun μ hμ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        spectrum.norm_le_norm_of_mem (A.pointSpectrum_subset_spectrum hμ)
    obtain ⟨t₀, _, hacc_pt⟩ :=
      hp_inf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 ‖A‖) hsub
    have hacc : AccPt t₀ (𝓟 (spectrum ℂ A)) :=
      hacc_pt.mono (Filter.principal_mono.mpr A.pointSpectrum_subset_spectrum)
    exact exists_permOp_empty_pointSpectrum_of_accPt hinf hA hspan hacc hdense

/-- **`Theorem: Discrete case of 2nd main theorem` (`main.tex:850-858`)**: unitary-spread form. -/
theorem discreteCase_main
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hspan : (⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
        ⊤)
    (hdense : DenseRange A) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧ (U ∘L A).pointSpectrum ℂ = ∅ ∧ (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp1, hp2⟩ := discreteCase_main_permOp hinf hA hspan hdense
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp1, hp2⟩

end DiscreteMainTheorem

end

end Papers.arxiv_1204_4232

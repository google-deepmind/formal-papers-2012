module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa Espínola, Miguel Lacruz, "Applications
   of fixed point theorems in the theory of invariant subspaces", arXiv:1210.5557v1,
   https://arxiv.org/abs/1210.5557v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InvariantSubspace.Universal
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Operator.Algebra.Transitive

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Section 1: Introduction, Terminology, and the Invariant Subspace Problem

Formalization of Section 1 (lines 168–205) of Rafa Espínola and Miguel Lacruz,
*Applications of fixed point theorems in the theory of invariant subspaces* (`arXiv:1210.5557v1`).

## Main declarations

* `Papers.arxiv_1210_5557.IsInvariantSubspace`: closed linear manifold invariant under `T`.
* `Papers.arxiv_1210_5557.IsSubalgebraInvariant`: closed subspace invariant under every operator
  in a subalgebra `ℛ`.
* `Papers.arxiv_1210_5557.IsTransitiveAlgebra` and
  `Papers.arxiv_1210_5557.isTransitiveAlgebra_iff_dense_orbit`: equivalence between having only
  trivial invariant subspaces (`{0}` and `E`) and having dense orbits `{R x | R ∈ ℛ}` for every
  `x ≠ 0`.
* `Papers.arxiv_1210_5557.commutant` and `Papers.arxiv_1210_5557.IsHyperinvariantSubspace`:
  commutant `𝒮'` (`Subalgebra.centralizer ℂ 𝒮`) and closed subspaces invariant under `{T}'`.
* `Papers.arxiv_1210_5557.InvariantSubspaceProblem` and
  `Papers.arxiv_1210_5557.invariantSubspaceProblem_iff_hilbertSpaceISP`: open Hilbert-space
  invariant subspace problem bridged to `ContinuousLinearMap.HilbertSpaceISP`.
* `Papers.arxiv_1210_5557.section1_lp2_witness`: non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

Corresponds to `espinola_lacruz.tex`, Section 1.
-/

@[expose] public section

open Filter Topology TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_1210_5557

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A subspace (closed linear manifold) `M` of `E` is *invariant* under `T : E →L[ℂ] E` when `M` is
closed in `E` and `T M ⊆ M`. -/
def IsInvariantSubspace (T : E →L[ℂ] E) (M : Submodule ℂ E) : Prop :=
  ContinuousLinearMap.IsClosedInvariantSubspace T M

/-- Definitional unfolding of `IsInvariantSubspace`. -/
lemma isInvariantSubspace_def (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsInvariantSubspace T M ↔
      IsClosed (M : Set E) ∧ M ∈ Module.End.invtSubmodule T.toLinearMap :=
  Iff.rfl

/-- Characterization of `IsInvariantSubspace` via set image `T '' M ⊆ M`. -/
theorem isInvariantSubspace_iff (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsInvariantSubspace T M ↔ IsClosed (M : Set E) ∧ T '' (M : Set E) ⊆ (M : Set E) := by
  refine and_congr Iff.rfl ⟨fun h y ⟨x, hx, hy⟩ ↦ hy ▸ h hx, fun h x hx ↦ h ⟨x, hx, rfl⟩⟩

/-- A subspace `M` of `E` is *invariant* under a unital operator subalgebra `ℛ` when it is closed
and invariant under every `R ∈ ℛ`. -/
def IsSubalgebraInvariant (ℛ : Subalgebra ℂ (E →L[ℂ] E)) (M : Submodule ℂ E) : Prop :=
  IsClosed (M : Set E) ∧ ∀ R ∈ ℛ, M ∈ Module.End.invtSubmodule R.toLinearMap

/-- Definitional unfolding of `IsSubalgebraInvariant`. -/
@[simp, grind =]
lemma isSubalgebraInvariant_iff (ℛ : Subalgebra ℂ (E →L[ℂ] E)) (M : Submodule ℂ E) :
    IsSubalgebraInvariant ℛ M ↔
      IsClosed (M : Set E) ∧ ∀ R ∈ ℛ, M ∈ Module.End.invtSubmodule R.toLinearMap :=
  Iff.rfl

/-- A unital subalgebra `ℛ` is *transitive* when the only closed `ℛ`-invariant subspaces are `{0}`
and `E`. -/
def IsTransitiveAlgebra (ℛ : Subalgebra ℂ (E →L[ℂ] E)) : Prop :=
  ∀ M : Submodule ℂ E, IsSubalgebraInvariant ℛ M → M = ⊥ ∨ M = ⊤

/-- Definitional unfolding of `IsTransitiveAlgebra`. -/
lemma isTransitiveAlgebra_def (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsTransitiveAlgebra ℛ ↔
      ∀ M : Submodule ℂ E, IsSubalgebraInvariant ℛ M → M = ⊥ ∨ M = ⊤ :=
  Iff.rfl

/-- Equivalence between `IsTransitiveAlgebra` and `Subalgebra.IsTransitive`. -/
theorem isTransitiveAlgebra_iff_subalgebraIsTransitive (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsTransitiveAlgebra ℛ ↔ ℛ.IsTransitive := by
  rw [isTransitiveAlgebra_def, Subalgebra.isTransitive_iff_forall_closed_invariant]
  constructor
  · intro h S hS hinv
    exact h S ⟨hS, fun R hR ↦ hinv ⟨R, hR⟩⟩
  · intro h S hS
    exact h S hS.1 fun a ↦ hS.2 a.1 a.2

/-- A subalgebra `ℛ` is transitive if and only if for every nonzero vector `x ∈ E`, the orbit
`{R x | R ∈ ℛ}` is dense in `E`. -/
theorem isTransitiveAlgebra_iff_dense_orbit (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsTransitiveAlgebra ℛ ↔ ∀ x : E, x ≠ 0 → Dense {y : E | ∃ R ∈ ℛ, R x = y} := by
  rw [isTransitiveAlgebra_iff_subalgebraIsTransitive,
    Subalgebra.isTransitive_iff_dense_operatorOrbit]
  refine forall₂_congr fun x _ ↦ ?_
  have heq : (ℛ.operatorOrbit x : Set E) = {y : E | ∃ R ∈ ℛ, R x = y} := by
    ext y
    simp [Subalgebra.coe_operatorOrbit]
  rw [heq]

/-- The *commutant* of a set of operators `𝒮` is the subalgebra of operators commuting with every
`S ∈ 𝒮`. -/
def commutant (𝒮 : Set (E →L[ℂ] E)) : Subalgebra ℂ (E →L[ℂ] E) :=
  Subalgebra.centralizer ℂ 𝒮

/-- Membership in the commutant `commutant 𝒮` means commuting with every `S ∈ 𝒮`. -/
@[simp, grind =]
lemma mem_commutant_iff (𝒮 : Set (E →L[ℂ] E)) (R : E →L[ℂ] E) :
    R ∈ commutant 𝒮 ↔ ∀ S ∈ 𝒮, S * R = R * S := by
  rw [commutant, Subalgebra.mem_centralizer_iff]

/-- A subspace `M` is *hyperinvariant* under `T : E →L[ℂ] E` when it is closed and invariant under
the commutant `{T}'`. -/
def IsHyperinvariantSubspace (T : E →L[ℂ] E) (M : Submodule ℂ E) : Prop :=
  IsSubalgebraInvariant (commutant ({T} : Set (E →L[ℂ] E))) M

/-- Definitional unfolding of `IsHyperinvariantSubspace`. -/
@[simp, grind =]
lemma isHyperinvariantSubspace_iff (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsHyperinvariantSubspace T M ↔
      IsClosed (M : Set E) ∧ ∀ R : E →L[ℂ] E, Commute R T →
        M ∈ Module.End.invtSubmodule R.toLinearMap := by
  refine and_congr Iff.rfl ⟨fun h R hRT ↦ h R ?_, fun h R hR ↦ h R ?_⟩
  · rw [mem_commutant_iff]
    rintro _ rfl
    exact hRT.symm.eq
  · rw [mem_commutant_iff] at hR
    exact (hR T rfl).symm

/-- Every `T`-hyperinvariant subspace is in particular `T`-invariant. -/
theorem IsHyperinvariantSubspace.isInvariantSubspace {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsHyperinvariantSubspace T M) : IsInvariantSubspace T M :=
  ⟨hM.1, ((isHyperinvariantSubspace_iff T M).1 hM).2 T (Commute.refl T)⟩

/-- **The Invariant Subspace Problem (open conjecture)**: does every bounded linear operator on an
infinite-dimensional separable complex Hilbert space admit a nontrivial closed invariant
subspace? -/
def InvariantSubspaceProblem.{u} : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H], ¬ FiniteDimensional ℂ H →
      ∀ T : H →L[ℂ] H, ∃ M : Submodule ℂ H, IsInvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤

/-- Definitional unfolding of `InvariantSubspaceProblem`. -/
theorem invariantSubspaceProblem_def.{u} :
    InvariantSubspaceProblem.{u} ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H], ¬ FiniteDimensional ℂ H →
          ∀ T : H →L[ℂ] H, ∃ M : Submodule ℂ H, IsInvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ :=
  Iff.rfl

/-- `InvariantSubspaceProblem` is equivalent to `ContinuousLinearMap.HilbertSpaceISP` on
`ℓ²(ℕ, ℂ)`. -/
theorem invariantSubspaceProblem_iff_hilbertSpaceISP.{u} :
    InvariantSubspaceProblem.{u} ↔ ContinuousLinearMap.HilbertSpaceISP := by
  simpa [InvariantSubspaceProblem, IsInvariantSubspace] using
    (ContinuousLinearMap.hilbertSpaceISP_iff_forall_separable.{u}).symm

end Definitions

section Witness

/-- Non-vacuity witness for Section 1 on the infinite-dimensional complex Banach/Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`: the diagonal operator `T eₙ = 2⁻ⁿ eₙ` admits the proper nonzero closed
hyperinvariant subspace `ker (T - 1)` (`ℂ · e₀`), so its commutant `{T}'` is not transitive. -/
theorem section1_lp2_witness :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
        IsHyperinvariantSubspace T M ∧ IsInvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ¬ IsTransitiveAlgebra (commutant ({T} : Set _)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have hinf : ¬ FiniteDimensional ℂ H := by
    intro hfin
    have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective
      (Finsupp.linearCombination ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))
      lp.linearIndependent_single_one
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
    exact not_finite ℕ
  let c : ℕ → NNReal := fun n ↦ ⟨(2⁻¹ : ℝ) ^ n, by positivity⟩
  have hc_anti : Antitone c := fun _ _ hmn ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  let d : lp (fun _ : ℕ ↦ ℂ) ∞ := lp.ofAntitone ℂ hc_anti
  let T : H →L[ℂ] H := lp.diagonalCLM (p := 2) d
  let M : Submodule ℂ H := LinearMap.ker (T - ContinuousLinearMap.id ℂ H).toLinearMap
  have hM_closed : IsClosed (M : Set H) := by
    have heq : (M : Set H) = (T - ContinuousLinearMap.id ℂ H) ⁻¹' {0} := by
      ext x
      simp [M]
    rw [heq]
    exact isClosed_singleton.preimage (T - ContinuousLinearMap.id ℂ H).continuous
  have he₀ : T (lp.single 2 0 1) = lp.single 2 0 1 := by
    ext k
    rw [show T = lp.diagonalCLM (p := 2) d from rfl, lp.diagonalCLM_apply]
    by_cases hk : k = 0
    · subst hk
      dsimp [d]
      rw [lp.ofAntitone_apply, show (c 0 : ℝ) = (2⁻¹ : ℝ) ^ 0 from rfl]
      simp
    · simp [lp.single_apply, hk]
  have he₁ : T (lp.single 2 1 1) = lp.single 2 1 (2⁻¹ : ℂ) := by
    ext k
    rw [show T = lp.diagonalCLM (p := 2) d from rfl, lp.diagonalCLM_apply]
    by_cases hk : k = 1
    · subst hk
      dsimp [d]
      rw [lp.ofAntitone_apply, show (c 1 : ℝ) = (2⁻¹ : ℝ) ^ 1 from rfl]
      simp
    · simp [lp.single_apply, hk]
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hmem : lp.single 2 0 (1 : ℂ) ∈ M := by
      change (T - ContinuousLinearMap.id ℂ H) (lp.single 2 0 1) = 0
      simp [he₀]
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : H ↦ v 0) hmem
    simp at h0
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    have hmem : lp.single 2 1 (1 : ℂ) ∈ M := htop ▸ trivial
    change T (lp.single 2 1 1) - lp.single 2 1 1 = 0 at hmem
    rw [he₁] at hmem
    have h1 := congrArg (fun v : H ↦ v 1) hmem
    simp at h1
    norm_num at h1
  have hM_hyper : IsHyperinvariantSubspace T M := by
    rw [isHyperinvariantSubspace_iff]
    refine ⟨hM_closed, fun R hRT ↦ ?_⟩
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    have hTx : T x = x := sub_eq_zero.mp (by simpa [M] using hx)
    change (T - ContinuousLinearMap.id ℂ H) (R x) = 0
    have hTR : T (R x) = R (T x) := (DFunLike.congr_fun hRT.eq x).symm
    simp [hTR, hTx]
  have hnot_trans : ¬ IsTransitiveAlgebra (commutant ({T} : Set (H →L[ℂ] H))) := by
    intro htr
    rcases htr M hM_hyper with hbot | htop
    · exact hM_ne_bot hbot
    · exact hM_ne_top htop
  exact ⟨T, hinf, M, hM_hyper, hM_hyper.isInvariantSubspace, hM_ne_bot, hM_ne_top, hnot_trans⟩

end Witness

end Papers.arxiv_1210_5557

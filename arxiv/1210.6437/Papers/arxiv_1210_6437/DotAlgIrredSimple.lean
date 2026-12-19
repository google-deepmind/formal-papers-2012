/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweDual

import Mathlib.RingTheory.SimpleModule.Basic
import PaperLib.RepresentationTheory.Algebra.Burnside

/-!
# The modules $V(\mu)$ of Lemma 4.4.2 are simple and pairwise non-isomorphic

Lemma 4.4.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`), identifies the quotient $\dot{U}_q(\mathfrak{gl}_m) / I_\lambda$ with
$\bigoplus_{\mu \le \lambda} \operatorname{End}(V(\mu))$, where $V(\mu)$ is the irreducible
representation of highest weight $\mu$. The file `DotyTheorem.lean` proves the isomorphism with
the cyclic modules `dotAlgIrred K u μ` in the role of $V(\mu)$. This file proves that these
modules are indeed nonzero, simple and pairwise non-isomorphic, for a dominant weight `μ`, a
field `K` of characteristic zero and a transcendental parameter `u`.

## Main results

* `nontrivial_dotAlgIrred`: `dotAlgIrred K u μ` is nonzero for dominant `μ`.
* `surjective_dotAlgIrredRep`: the algebra `DotAlgRing K u (dominatedFinset lam)` acts on
  `dotAlgIrred K u μ`, `μ ≤ lam` dominant, through all linear endomorphisms.
* `isSimpleModule_dotAlgIrred`: `dotAlgIrred K u μ` is a simple module over
  `DotAlgRing K u (dominatedFinset μ)`.
* `dotAlgIrred_intertwiner_eq_zero`: there is no nonzero intertwiner between the modules of two
  distinct dominant weights.
-/

public noncomputable section

universe u

open Finset

namespace Papers.arxiv_1210_6437

variable {K : Type u} [Field K] [CharZero K] {u : Kˣ} {m : ℕ}

/-- For transcendental $q$, the module `dotAlgIrred K u μ` of a dominant weight `μ` is nonzero:
translating the weight by a constant reduces to a weight with nonnegative entries, where the
module has the dimension of a Weyl module. -/
theorem nontrivial_dotAlgIrred (hq : Transcendental ℚ (u : K)) (μ : GlWeight m)
    (hdom : IsDominant μ) : Nontrivial (dotAlgIrred K u μ) := by
  let c : ℤ := ∑ j : Fin m, ((μ j).natAbs : ℤ)
  have hnonneg : ∀ j : Fin m, 0 ≤ shiftWeight c μ j := fun j ↦ by
    have hle : ((μ j).natAbs : ℤ) ≤ c :=
      Finset.single_le_sum (f := fun k : Fin m ↦ ((μ k).natAbs : ℤ))
        (fun k _ ↦ Int.natCast_nonneg _) (Finset.mem_univ j)
    simp only [shiftWeight_apply]
    omega
  have hpos := finrank_dotAlgIrred_pos hq (shiftWeight c μ)
    ((isDominant_shiftWeight c μ).mpr hdom) hnonneg
  rw [← (dotAlgIrredShiftEquiv K u μ c).finrank_eq] at hpos
  exact Module.finrank_pos_iff.mp hpos

/-- For transcendental $q$ and dominant weights `μ ≤ lam`, the algebra
`DotAlgRing K u (dominatedFinset lam)` acts on `dotAlgIrred K u μ` through all `K`-linear
endomorphisms: this is one factor of the isomorphism `dotAlgRingDominatedEquivPiEnd` of
Lemma 4.4.2. -/
theorem surjective_dotAlgIrredRep (hq : Transcendental ℚ (u : K)) {lam μ : GlWeight m}
    (hdom : IsDominant lam) (hμ : μ ∈ (dominatedFinset lam).filter IsDominant) :
    Function.Surjective (dotAlgIrredRep (K := K) u
      (dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp hμ).left)) := by
  classical
  intro g
  let e := dotAlgRingDominatedEquivPiEnd (K := K) hq lam hdom
  let μ' : (dominatedFinset lam).filter IsDominant := ⟨μ, hμ⟩
  refine ⟨e.symm (Pi.single μ' g), ?_⟩
  have h := congrFun (e.apply_symm_apply (Pi.single μ' g)) μ'
  rwa [dotAlgRingDominatedEquivPiEnd_apply, Pi.single_eq_same] at h

/-- **Lemma 4.4.2** (`arXiv:1210.6437v4`, §4.4), simplicity of $V(\mu)$: for a dominant weight
`μ`, a field `K` of characteristic zero and a transcendental parameter `u`, the module
`dotAlgIrred K u μ` over `DotAlgRing K u (dominatedFinset μ)` is simple. -/
theorem isSimpleModule_dotAlgIrred (hq : Transcendental ℚ (u : K)) (μ : GlWeight m)
    (hdom : IsDominant μ) :
    IsSimpleModule (DotAlgRing K u (dominatedFinset μ)) (dotAlgIrred K u μ) := by
  have _ := nontrivial_dotAlgIrred hq μ hdom
  have hμ : μ ∈ (dominatedFinset μ).filter IsDominant :=
    Finset.mem_filter.mpr ⟨(mem_dominatedFinset μ).mpr (dominates_refl hdom), hdom⟩
  refine PaperLib.isSimpleModule_of_lsmul_surjective (k := K) ?_
  intro g
  obtain ⟨a, ha⟩ := surjective_dotAlgIrredRep hq hdom hμ g
  exact ⟨DotAlgRing.restrictFinset u _ a, (dotAlgIrredRep_eq u _ a).symm.trans ha⟩

/-- **Lemma 4.4.2** (`arXiv:1210.6437v4`, §4.4), the modules $V(\mu)$ are pairwise
non-isomorphic: for transcendental $q$ and distinct dominant weights `μ, ν ≤ lam`, every
`K`-linear map `dotAlgIrred K u μ → dotAlgIrred K u ν` commuting with the action of
`DotAlgRing K u (dominatedFinset lam)` is zero. -/
theorem dotAlgIrred_intertwiner_eq_zero (hq : Transcendental ℚ (u : K)) {lam μ ν : GlWeight m}
    (hdom : IsDominant lam) (hμ : μ ∈ (dominatedFinset lam).filter IsDominant)
    (hν : ν ∈ (dominatedFinset lam).filter IsDominant) (hne : μ ≠ ν)
    (f : dotAlgIrred K u μ →ₗ[K] dotAlgIrred K u ν)
    (hf : ∀ a : DotAlgRing K u (dominatedFinset lam),
      f ∘ₗ dotAlgIrredRep u
          (dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp hμ).left) a =
        dotAlgIrredRep u
          (dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp hν).left) a ∘ₗ f) :
    f = 0 := by
  classical
  let e := dotAlgRingDominatedEquivPiEnd (K := K) hq lam hdom
  let μ' : (dominatedFinset lam).filter IsDominant := ⟨μ, hμ⟩
  let ν' : (dominatedFinset lam).filter IsDominant := ⟨ν, hν⟩
  have hne' : ν' ≠ μ' := fun h ↦ hne (congrArg Subtype.val h).symm
  -- The element acting by the identity on `dotAlgIrred K u μ` and by zero on the other factors.
  have hμ1 := congrFun (e.apply_symm_apply (Pi.single μ' 1)) μ'
  have hν0 := congrFun (e.apply_symm_apply (Pi.single μ' 1)) ν'
  rw [dotAlgRingDominatedEquivPiEnd_apply, Pi.single_eq_same] at hμ1
  rw [dotAlgRingDominatedEquivPiEnd_apply, Pi.single_eq_of_ne hne'] at hν0
  have h := hf (e.symm (Pi.single μ' 1))
  rw [hμ1, hν0] at h
  refine LinearMap.ext fun x ↦ ?_
  simpa using LinearMap.congr_fun h x

end Papers.arxiv_1210_6437

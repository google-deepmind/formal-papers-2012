/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgSl2
public import Papers.arxiv_1210_6437.DotyTensor
public import Papers.arxiv_1210_6437.SplitSemisimple
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuantumSchurDuality

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The Hecke centralizer and the bijection between partitions and dominant weights

Support module for Doty's semisimplicity theorem (`DotyTheorem.lean`), providing:

* `centralizer_lsmul_hecke_eq_jimbo`: the centralizer of the Hecke algebra action on tensor
  space is the centralizer of the Jimbo operators.
* `partitionBoundedEquivDomNonneg` (from PaperLib's `antitoneTupleEquivPartitionBounded`),
  `dominatedFinset_subset_nonnegSumFinset`, and `dominatedFinset_subset_dominatedFinset`.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct HeckeAlgebra
open Finset MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra HeckeAlgebra

namespace Papers.arxiv_1210_6437

universe u

/-! ### Centralizers of the Hecke algebra and of the Jimbo action -/

section CentralizerDecomposition

open DotAlgRing

/-- Identification of the centralizer of `Algebra.lsmul (TypeAHeckeAlgebra K u r)ᵐᵒᵖ` with the
centralizer of `jimbo (Fin m) u`. -/
theorem centralizer_lsmul_hecke_eq_jimbo {K : Type u} [Field K] (u : Kˣ) (m r : ℕ) :
    Subalgebra.centralizer K
        (Set.range (Algebra.lsmul K K ((Fin r → Fin m) →₀ K) (A := (TypeAHeckeAlgebra K u r)ᵐᵒᵖ))) =
      Subalgebra.centralizer K (Set.range (jimbo (Fin m) u (n := r))) := by
  ext T
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hT h
    have h1 := hT (reverseOpEquiv u r h)
    have h2 : Algebra.lsmul K K ((Fin r → Fin m) →₀ K) (reverseOpEquiv u r h) =
        jimbo (Fin m) u h := by
      apply LinearMap.ext; intro v
      exact reverseOp_smul_eq_jimbo u m r h v
    rwa [h2] at h1
  · intro hT h
    have h1 := hT ((reverseOpEquiv u r).symm h)
    have h2 : jimbo (Fin m) u ((reverseOpEquiv u r).symm h) =
        Algebra.lsmul K K ((Fin r → Fin m) →₀ K) h := by
      apply LinearMap.ext; intro v
      rw [← reverseOp_smul_eq_jimbo, AlgEquiv.apply_symm_apply]; rfl
    rwa [h2] at h1

end CentralizerDecomposition

/-! ### The bijection between partitions and dominant weights -/

section PartitionWeightEquiv

open DotAlgRing

/-- Dominant nonnegative weights of sum `r` are the weakly decreasing `m`-tuples of natural
numbers of sum `r`. -/
private def domNonnegEquivAntitoneTuple (m r : ℕ) :
    domNonnegSumFinset m r ≃ {lam : Fin m → ℕ // Antitone lam ∧ ∑ i, lam i = r} where
  toFun μ :=
    ⟨fun j ↦ (μ.val j).toNat,
      fun _ _ hab ↦ Int.toNat_le_toNat
        (isDominant_antitone (mem_domNonnegSumFinset.mp μ.property).left hab), by
      obtain ⟨-, hnn, hsum⟩ := mem_domNonnegSumFinset.mp μ.property
      have h : ((∑ j, (μ.val j).toNat : ℕ) : ℤ) = r := by
        rw [Nat.cast_sum, ← hsum, weightSum]
        exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hnn j)
      exact_mod_cast h⟩
  invFun lam :=
    ⟨fun j ↦ (lam.val j : ℤ), mem_domNonnegSumFinset.mpr
      ⟨isDominant_iff_antitone.mpr fun _ _ hab ↦ Int.ofNat_le.mpr (lam.property.left hab),
        fun j ↦ Int.natCast_nonneg _, by rw [weightSum, ← Nat.cast_sum, lam.property.right]⟩⟩
  left_inv μ := Subtype.ext <| funext fun j ↦
    Int.toNat_of_nonneg ((mem_domNonnegSumFinset.mp μ.property).right.left j)
  right_inv lam := Subtype.ext <| funext fun j ↦ Int.toNat_natCast _

/-- Bijection between partitions of `r` with at most `m` parts and dominant nonnegative
`gl_m`-weights of sum `r`, sending a partition to its parts in decreasing order padded by
zeros. -/
def partitionBoundedEquivDomNonneg (m r : ℕ) :
    PartitionBounded m r ≃ domNonnegSumFinset m r :=
  (antitoneTupleEquivPartitionBounded m r).symm.trans (domNonnegEquivAntitoneTuple m r).symm

/-- Partitions of $r$ with at most $m$ parts are equinumerous with dominant nonnegative weights
of sum $r$. -/
theorem card_partitionBounded_eq_card_domNonneg (m r : ℕ) :
    Fintype.card (PartitionBounded m r) = (domNonnegSumFinset m r).card := by
  simpa using Fintype.card_congr (partitionBoundedEquivDomNonneg m r)

/-- If `μ ∈ domNonnegSumFinset m r`, then `dominatedFinset μ ⊆ nonnegSumFinset m r`. -/
theorem dominatedFinset_subset_nonnegSumFinset {m r : ℕ} {μ : GlWeight m}
    (hμ : μ ∈ domNonnegSumFinset m r) :
    dominatedFinset μ ⊆ nonnegSumFinset m r := by
  intro ν hν
  have hdom := (mem_dominatedFinset μ).mp hν
  obtain ⟨-, hnn, hsum⟩ := mem_domNonnegSumFinset.mp hμ
  exact mem_nonnegSumFinset.mpr ⟨fun j ↦ (hnn _).trans (coord_bounds_of_dominates hdom j).left,
    (weightSum_eq_of_dominates hdom).trans hsum⟩

/-- Transitivity of `dominatedFinset`: if `μ ∈ dominatedFinset lam`, then
`dominatedFinset μ ⊆ dominatedFinset lam`. -/
theorem dominatedFinset_subset_dominatedFinset {m : ℕ} {lam μ : GlWeight m}
    (hμ : μ ∈ dominatedFinset lam) : dominatedFinset μ ⊆ dominatedFinset lam := fun _ hν ↦
  (mem_dominatedFinset lam).mpr
    (dominates_trans ((mem_dominatedFinset lam).mp hμ) ((mem_dominatedFinset μ).mp hν))

/-- For $d \le mn$, the weights dominated by a dominant $n$-bounded weight of sum $d$ are
$n$-bounded of sum $d$. -/
theorem dominatedFinset_subset_nBoundedSumFinset {m n d : ℕ} (hK : d ≤ m * n)
    {μ : GlWeight m} (hμ : μ ∈ (nBoundedSumFinset m n d).filter IsDominant) :
    dominatedFinset μ ⊆ nBoundedSumFinset m n d := by
  have hμS := (Finset.mem_filter.mp hμ).left
  rw [nBoundedSumFinset_eq_dominatedFinset hK] at hμS ⊢
  exact dominatedFinset_subset_dominatedFinset hμS

end PartitionWeightEquiv

end Papers.arxiv_1210_6437

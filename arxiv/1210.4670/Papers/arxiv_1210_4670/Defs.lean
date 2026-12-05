module

/- Source paper attribution (adapted work):
   Creators/Authors: Shanwen Hu and Yifeng Xue.
   Title: Completeness of $n$--tuple of projections in $C^*$--algebras.
   Source: https://arxiv.org/abs/1210.4670 (arXiv:1210.4670v1, 2012-10-17).
   Copyright: Copyright (c) 2012 Shanwen Hu and Yifeng Xue, retained under CC BY 3.0.
   License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
   https://creativecommons.org/licenses/by/3.0/ and
   https://creativecommons.org/licenses/by/3.0/legalcode.
   Disclaimer of warranties: Distributed without warranties (Sections 5--6 of CC BY 3.0).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: Provided without endorsement by the original authors or arXiv. -/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Projection

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Complete $n$-Tuples of Projections in Unital $C^*$-Algebras: Definitions and Basic API

This module introduces the fundamental objects from Sections 0, 1, and 4 of Shanwen Hu and
Yifeng Xue, *Completeness of $n$--tuple of projections in $C^*$--algebras* (`arXiv:1210.4670v1`,
`main.tex`):

* Nontrivial projections (`Papers.arxiv_1210_4670.IsNontrivialProjection`) and $n$-tuples of
  nontrivial projections $\mathbf{P}_n(\mathcal{A})$
  (`Papers.arxiv_1210_4670.IsProjectionTuple`, `Papers.arxiv_1210_4670.projectionTupleSet`).
* Right ideals $a \mathcal{A}$ (`Papers.arxiv_1210_4670.rightIdealSubmodule`), internal linear
  direct-sum decompositions (`Papers.arxiv_1210_4670.IsDirectSumDecomposition`), and completeSpace
  $n$-tuples of projections $\mathbf{PC}_n(\mathcal{A})$ (`Papers.arxiv_1210_4670.IsComplete`,
  `Papers.arxiv_1210_4670.completeProjectionSet`).
* Invertible-sum tuples $\mathbf{PI}_n(\mathcal{A})$ (`Papers.arxiv_1210_4670.HasInvertibleSum`,
  `Papers.arxiv_1210_4670.invertibleSumSet`) and mutually orthogonal resolutions of the identity
  $\mathbf{PO}_n(\mathcal{A})$ (`Papers.arxiv_1210_4670.IsOrthogonalResolution`,
  `Papers.arxiv_1210_4670.orthogonalResolutionSet`), together with the inclusions
  $\mathbf{PO}_n(\mathcal{A}) \subseteq \mathbf{PC}_n(\mathcal{A})$ and
  $\mathbf{PI}_n(\mathcal{A}) \subseteq \mathbf{P}_n(\mathcal{A})$.
* Concrete `[Nontrivial]` inhabitation and non-orthogonal completeness witnesses in
  $\mathrm{M}_2(\mathbb{C})$ and $\mathrm{M}_3(\mathbb{C})$.

## Main declarations

- `Papers.arxiv_1210_4670.IsNontrivialProjection`,
  `Papers.arxiv_1210_4670.IsProjectionTuple`,
  `Papers.arxiv_1210_4670.rightIdealSubmodule`,
  `Papers.arxiv_1210_4670.IsDirectSumDecomposition`,
  `Papers.arxiv_1210_4670.IsComplete`, `Papers.arxiv_1210_4670.HasInvertibleSum`,
  `Papers.arxiv_1210_4670.IsOrthogonalResolution`.
- `Papers.arxiv_1210_4670.projectionTupleSet`,
  `Papers.arxiv_1210_4670.completeProjectionSet`,
  `Papers.arxiv_1210_4670.invertibleSumSet`,
  `Papers.arxiv_1210_4670.orthogonalResolutionSet`.
- `Papers.arxiv_1210_4670.IsOrthogonalResolution.isComplete`,
  `Papers.arxiv_1210_4670.isDirectSumDecomposition_of_exists_idempotent`,
  `Papers.arxiv_1210_4670.isDirectSumDecomposition_of_unit_mul`.
- `Papers.arxiv_1210_4670.witness_finTwo_orthogonal_and_oblique_complete`,
  `Papers.arxiv_1210_4670.witness_finThree_complete_nonorthogonal`.

## Source correspondence

- `main.tex`:
  - Introduction (`\mathbf{P}_n(\mathcal{A})`, `\mathbf{PC}_n(\mathcal{A})`, lines 93–96):
    `Papers.arxiv_1210_4670.IsNontrivialProjection`,
    `Papers.arxiv_1210_4670.IsProjectionTuple`,
    `Papers.arxiv_1210_4670.projectionTupleSet`,
    `Papers.arxiv_1210_4670.completeProjectionSet`.
  - Section 1 (`\label{1da}`, Definition 1.1): `Papers.arxiv_1210_4670.IsComplete`.
  - Section 4 (`\mathbf{PI}_n(\mathcal{A})`, `\mathbf{PO}_n(\mathcal{A})`, lines 784–785):
    `Papers.arxiv_1210_4670.HasInvertibleSum`, `Papers.arxiv_1210_4670.invertibleSumSet`,
    `Papers.arxiv_1210_4670.IsOrthogonalResolution`,
    `Papers.arxiv_1210_4670.orthogonalResolutionSet`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped CStarAlgebra

namespace Papers.arxiv_1210_4670

open CStarAlgebra

/-! ### Section 1: Nontrivial Projections and Right Ideals $a \mathcal{A}$ -/

section NontrivialProj

variable {A : Type*} [Ring A] [StarRing A]

/-- A projection `p : A` in a unital $*$-ring is **nontrivial** if `IsStarProjection p`,
`p ≠ 0`, and `p ≠ 1`. -/
def IsNontrivialProjection (p : A) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1

/-- Definitional unfolding of `IsNontrivialProjection`. -/
theorem isNontrivialProjection_def (p : A) :
    IsNontrivialProjection p = (IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1) := rfl

/-- Characterization of `IsNontrivialProjection`. -/
@[simp, grind =]
theorem isNontrivialProjection_iff {p : A} :
    IsNontrivialProjection p ↔ IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := Iff.rfl

/-- Extract `IsStarProjection p` from `IsNontrivialProjection p`. -/
theorem IsNontrivialProjection.isStarProjection {p : A} (hp : IsNontrivialProjection p) :
    IsStarProjection p := hp.1

/-- A nontrivial projection is nonzero. -/
theorem IsNontrivialProjection.ne_zero {p : A} (hp : IsNontrivialProjection p) : p ≠ 0 := hp.2.1

/-- A nontrivial projection is not `1`. -/
theorem IsNontrivialProjection.ne_one {p : A} (hp : IsNontrivialProjection p) : p ≠ 1 := hp.2.2

/-- The complement `1 - p` of a nontrivial projection is a nontrivial projection. -/
theorem IsNontrivialProjection.one_sub {p : A} (hp : IsNontrivialProjection p) :
    IsNontrivialProjection (1 - p) :=
  ⟨hp.1.one_sub, sub_ne_zero.mpr hp.2.2.symm, fun h ↦ hp.2.1 (by
    have h' := congrArg (1 - ·) h
    simpa using h')⟩

/-- Any nontrivial projection inhabits `Nontrivial A`. -/
theorem IsNontrivialProjection.nontrivial {p : A} (hp : IsNontrivialProjection p) : Nontrivial A :=
  ⟨p, 0, hp.ne_zero⟩

/-- Injective unital $*$-homomorphisms preserve `IsNontrivialProjection`. -/
theorem IsNontrivialProjection.map {B F : Type*} [Ring B] [StarRing B] [FunLike F A B]
    [RingHomClass F A B] [StarHomClass F A B] {p : A} (hp : IsNontrivialProjection p)
    (φ : F) (hφ : Function.Injective φ) : IsNontrivialProjection (φ p) :=
  ⟨hp.1.map φ, fun h ↦ hp.2.1 (hφ (h.trans (map_zero φ).symm)),
    fun h ↦ hp.2.2 (hφ (h.trans (map_one φ).symm))⟩

/-- Conjugating a nontrivial projection by a unitary yields a nontrivial projection. -/
theorem IsNontrivialProjection.unitary_conj {p : A} (hp : IsNontrivialProjection p)
    (u : unitary A) : IsNontrivialProjection ((u : A) * p * star (u : A)) := by
  refine ⟨⟨?_, ?_⟩, fun h ↦ hp.2.1 ?_, fun h ↦ hp.2.2 ?_⟩
  · change ((u : A) * p * star (u : A)) * ((u : A) * p * star (u : A)) = (u : A) * p * star (u : A)
    calc (u : A) * p * star (u : A) * ((u : A) * p * star (u : A))
        = (u : A) * p * (star (u : A) * (u : A)) * p * star (u : A) := by simp only [mul_assoc]
      _ = (u : A) * (p * p) * star (u : A) := by
          rw [Unitary.coe_star_mul_self, mul_one, mul_assoc (u : A) p p]
      _ = (u : A) * p * star (u : A) := by rw [hp.1.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_mul, star_mul, star_star, hp.1.isSelfAdjoint.star_eq, mul_assoc]
  · calc p = star (u : A) * ((u : A) * p * star (u : A)) * (u : A) := by
          simp only [mul_assoc, Unitary.coe_star_mul_self, mul_one]
          rw [← mul_assoc (star (u : A)) (u : A), Unitary.coe_star_mul_self, one_mul]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · calc p = star (u : A) * ((u : A) * p * star (u : A)) * (u : A) := by
          simp only [mul_assoc, Unitary.coe_star_mul_self, mul_one]
          rw [← mul_assoc (star (u : A)) (u : A), Unitary.coe_star_mul_self, one_mul]
      _ = star (u : A) * 1 * (u : A) := by rw [h]
      _ = 1 := by rw [mul_one, Unitary.coe_star_mul_self]

/-- Conjugating a nontrivial projection `p` by an invertible element `d : Aˣ` such that
`star (d : A) * p * (d : A)` is idempotent yields a nontrivial projection. -/
theorem isNontrivialProjection_conj_unit_of_idem {p : A} (hp : IsNontrivialProjection p)
    (d : Aˣ) (hidem : IsIdempotentElem (star (d : A) * p * (d : A))) :
    IsNontrivialProjection (star (d : A) * p * (d : A)) := by
  have hd_inv : (↑d⁻¹ : A) * (d : A) = 1 := d.inv_mul
  have hds_inv : star (↑d⁻¹ : A) * star (d : A) = 1 := by
    rw [← star_mul, d.mul_inv, star_one]
  refine ⟨⟨hidem, ?_⟩, fun h0 ↦ hp.2.1 ?_, fun h1 ↦ hp.2.2 ?_⟩
  · rw [IsSelfAdjoint, star_mul, star_mul, star_star, hp.1.isSelfAdjoint.star_eq, mul_assoc]
  · calc p = (star (↑d⁻¹ : A) * star (d : A)) * p * ((d : A) * (↑d⁻¹ : A)) := by
          rw [hds_inv, one_mul, d.mul_inv, mul_one]
      _ = star (↑d⁻¹ : A) * (star (d : A) * p * (d : A)) * (↑d⁻¹ : A) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · have hp_eq : p = star (↑d⁻¹ : A) * (↑d⁻¹ : A) := calc
      p = (star (↑d⁻¹ : A) * star (d : A)) * p * ((d : A) * (↑d⁻¹ : A)) := by
          rw [hds_inv, one_mul, d.mul_inv, mul_one]
      _ = star (↑d⁻¹ : A) * (star (d : A) * p * (d : A)) * (↑d⁻¹ : A) := by
          simp only [mul_assoc]
      _ = star (↑d⁻¹ : A) * (↑d⁻¹ : A) := by rw [h1, mul_one]
    have hp_unit : IsUnit p := by
      rw [hp_eq]
      exact (d⁻¹.isUnit.star).mul d⁻¹.isUnit
    exact hp_unit.mul_left_cancel (by rw [hp.1.isIdempotentElem.eq, mul_one])

end NontrivialProj

section RightIdeal

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The right ideal $a \mathcal{A} = \{a y : y \in \mathcal{A}\}$ viewed as a $\mathbb{C}$-linear
subspace of $\mathcal{A}$. -/
def rightIdealSubmodule (a : A) : Submodule ℂ A where
  carrier := {x : A | ∃ y : A, a * y = x}
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, mul_add a y₁ y₂⟩
  zero_mem' := ⟨0, mul_zero a⟩
  smul_mem' := by rintro c _ ⟨y, rfl⟩; exact ⟨c • y, mul_smul_comm c a y⟩

/-- Definitional unfolding of `rightIdealSubmodule`. -/
theorem rightIdealSubmodule_def (a : A) :
    (rightIdealSubmodule a : Set A) = {x : A | ∃ y : A, a * y = x} := rfl

/-- Membership characterization for `rightIdealSubmodule a`: `x ∈ a A ↔ ∃ y, a * y = x`. -/
@[simp, grind =]
theorem mem_rightIdealSubmodule_iff {a x : A} :
    x ∈ rightIdealSubmodule a ↔ ∃ y : A, a * y = x := Iff.rfl

/-- Every element `a * y` belongs to `rightIdealSubmodule a`. -/
theorem mul_mem_rightIdealSubmodule (a y : A) : a * y ∈ rightIdealSubmodule a := ⟨y, rfl⟩

/-- `a` itself belongs to `rightIdealSubmodule a`. -/
theorem self_mem_rightIdealSubmodule (a : A) : a ∈ rightIdealSubmodule a := ⟨1, mul_one a⟩

/-- For an idempotent element `e : A`, `x ∈ rightIdealSubmodule e ↔ e * x = x`. -/
theorem mem_rightIdealSubmodule_iff_of_isIdempotentElem {e : A} (he : IsIdempotentElem e)
    {x : A} : x ∈ rightIdealSubmodule e ↔ e * x = x :=
  ⟨by rintro ⟨y, rfl⟩; rw [← mul_assoc, he.eq], fun h ↦ ⟨x, h⟩⟩

/-- Two elements `e, p : A` satisfying `e * p = p` and `p * e = e` generate the same right ideal
`rightIdealSubmodule e = rightIdealSubmodule p`. -/
theorem rightIdealSubmodule_eq_of_mul_eq {e p : A} (hep : e * p = p) (hpe : p * e = e) :
    rightIdealSubmodule e = rightIdealSubmodule p := by
  ext x
  simp only [mem_rightIdealSubmodule_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨e * y, by rw [← mul_assoc, hpe, hy]⟩,
    fun ⟨y, hy⟩ ↦ ⟨p * y, by rw [← mul_assoc, hep, hy]⟩⟩

/-- Multiplying on the left by a unit `u : Aˣ` scales `rightIdealSubmodule a` onto
`rightIdealSubmodule ((u : A) * a)` via the linear automorphism `(u : A) * ·`. -/
theorem map_mul_rightIdealSubmodule (u : Aˣ) (a : A) :
    (rightIdealSubmodule a).map (LinearMap.mul ℂ A (u : A)) =
      rightIdealSubmodule ((u : A) * a) := by
  ext x
  simp only [Submodule.mem_map, mem_rightIdealSubmodule_iff, LinearMap.mul_apply']
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, mul_assoc (u : A) a y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨a * y, ⟨y, rfl⟩, (mul_assoc (u : A) a y).symm⟩

end RightIdeal

section RightIdealClosed

/-- For any idempotent `e` in a unital complex $C^*$-algebra `A`, `rightIdealSubmodule e` is
norm-closed in `A`. -/
theorem isClosed_rightIdealSubmodule_of_isIdempotentElem {A : Type*} [CStarAlgebra A]
    {e : A} (he : IsIdempotentElem e) : IsClosed (rightIdealSubmodule e : Set A) := by
  have hset : (rightIdealSubmodule e : Set A) = {x : A | e * x = x} := by
    ext x
    exact mem_rightIdealSubmodule_iff_of_isIdempotentElem he
  rw [hset]
  exact isClosed_eq (continuous_const_mul e) continuous_id

end RightIdealClosed

/-! ### Section 2: Spaces $\mathbf{P}_n(\mathcal{A})$, $\mathbf{PC}_n(\mathcal{A})$,
$\mathbf{PI}_n(\mathcal{A})$, and $\mathbf{PO}_n(\mathcal{A})$ -/

section Tuples

section TuplesImplicit

variable {A : Type*} [Ring A] [StarRing A]

/-- Predicate for `(P 0, ..., P (n-1))` belonging to $\mathbf{P}_n(\mathcal{A})$: `2 ≤ n` and
each `P i` is a nontrivial projection. -/
def IsProjectionTuple {n : ℕ} (P : Fin n → A) : Prop :=
  2 ≤ n ∧ ∀ i : Fin n, IsNontrivialProjection (P i)

/-- Definitional unfolding of `IsProjectionTuple`. -/
theorem isProjectionTuple_def {n : ℕ} (P : Fin n → A) :
    IsProjectionTuple P = (2 ≤ n ∧ ∀ i : Fin n, IsNontrivialProjection (P i)) := rfl

/-- Characterization of `IsProjectionTuple`. -/
@[simp, grind =]
theorem isProjectionTuple_iff {n : ℕ} {P : Fin n → A} :
    IsProjectionTuple P ↔ 2 ≤ n ∧ ∀ i : Fin n, IsNontrivialProjection (P i) := Iff.rfl

/-- Extract `2 ≤ n` from `IsProjectionTuple P`. -/
theorem IsProjectionTuple.two_le {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P) : 2 ≤ n :=
  hP.1

/-- Extract `IsNontrivialProjection (P i)` from `IsProjectionTuple P`. -/
theorem IsProjectionTuple.isNontrivialProjection {n : ℕ} {P : Fin n → A}
    (hP : IsProjectionTuple P) (i : Fin n) : IsNontrivialProjection (P i) := hP.2 i

/-- Extract `IsStarProjection (P i)` from `IsProjectionTuple P`. -/
theorem IsProjectionTuple.isStarProjection {n : ℕ} {P : Fin n → A}
    (hP : IsProjectionTuple P) (i : Fin n) : IsStarProjection (P i) := (hP.2 i).1

/-- Every component of `IsProjectionTuple P` is nonzero. -/
theorem IsProjectionTuple.ne_zero {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P) (i : Fin n) :
    P i ≠ 0 := (hP.2 i).2.1

/-- Every component of `IsProjectionTuple P` is not `1`. -/
theorem IsProjectionTuple.ne_one {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P) (i : Fin n) :
    P i ≠ 1 := (hP.2 i).2.2

/-- Any `IsProjectionTuple P` implies `Nontrivial A`. -/
theorem IsProjectionTuple.nontrivial {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P) :
    Nontrivial A :=
  (hP.isNontrivialProjection ⟨0, by have := hP.1; omega⟩).nontrivial

/-- Injective unital $*$-homomorphisms preserve `IsProjectionTuple`. -/
theorem IsProjectionTuple.map {B F : Type*} [Ring B] [StarRing B] [FunLike F A B]
    [RingHomClass F A B] [StarHomClass F A B] {n : ℕ} {P : Fin n → A}
    (hP : IsProjectionTuple P) (φ : F) (hφ : Function.Injective φ) :
    IsProjectionTuple (fun i ↦ φ (P i)) :=
  ⟨hP.1, fun i ↦ (hP.2 i).map φ hφ⟩

/-- Conjugating a projection tuple componentwise by a unitary preserves `IsProjectionTuple`. -/
theorem IsProjectionTuple.unitary_conj {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P)
    (u : unitary A) : IsProjectionTuple (fun i ↦ (u : A) * P i * star (u : A)) :=
  ⟨hP.1, fun i ↦ (hP.2 i).unitary_conj u⟩

/-- Predicate for `(P 0, ..., P (n-1))` belonging to $\mathbf{PI}_n(\mathcal{A})$:
`(P 0, ..., P (n-1)) ∈ P_n(A)` and `∑ i, P i` is invertible in `A`. -/
def HasInvertibleSum {n : ℕ} (P : Fin n → A) : Prop :=
  IsProjectionTuple P ∧ IsUnit (∑ i, P i)

/-- Definitional unfolding of `HasInvertibleSum`. -/
theorem hasInvertibleSum_def {n : ℕ} (P : Fin n → A) :
    HasInvertibleSum P = (IsProjectionTuple P ∧ IsUnit (∑ i, P i)) := rfl

/-- Characterization of `HasInvertibleSum`. -/
@[simp, grind =]
theorem hasInvertibleSum_iff {n : ℕ} {P : Fin n → A} :
    HasInvertibleSum P ↔ IsProjectionTuple P ∧ IsUnit (∑ i, P i) := Iff.rfl

/-- Predicate for `(P 0, ..., P (n-1))` belonging to $\mathbf{PO}_n(\mathcal{A})$:
`(P 0, ..., P (n-1)) ∈ P_n(A)`, `∑ i, P i = 1`, and `P i * P j = 0` for `i ≠ j`. -/
def IsOrthogonalResolution {n : ℕ} (P : Fin n → A) : Prop :=
  IsProjectionTuple P ∧ ∑ i, P i = 1 ∧ ∀ i j, i ≠ j → P i * P j = 0

/-- Definitional unfolding of `IsOrthogonalResolution`. -/
theorem isOrthogonalResolution_def {n : ℕ} (P : Fin n → A) :
    IsOrthogonalResolution P =
      (IsProjectionTuple P ∧ ∑ i, P i = 1 ∧ ∀ i j, i ≠ j → P i * P j = 0) := rfl

/-- Characterization of `IsOrthogonalResolution`. -/
@[simp, grind =]
theorem isOrthogonalResolution_iff {n : ℕ} {P : Fin n → A} :
    IsOrthogonalResolution P ↔
      IsProjectionTuple P ∧ ∑ i, P i = 1 ∧ ∀ i j, i ≠ j → P i * P j = 0 := Iff.rfl

/-- Every `IsOrthogonalResolution` satisfies `HasInvertibleSum`. -/
theorem IsOrthogonalResolution.hasInvertibleSum {n : ℕ} {P : Fin n → A}
    (hP : IsOrthogonalResolution P) : HasInvertibleSum P :=
  ⟨hP.1, hP.2.1 ▸ isUnit_one⟩

end TuplesImplicit

/-- The subset $\mathbf{P}_n(\mathcal{A}) \subseteq \mathcal{A}^n$ of $n$-tuples of
nontrivial projections. -/
def projectionTupleSet (n : ℕ) (A : Type*) [Ring A] [StarRing A] : Set (Fin n → A) :=
  {P | IsProjectionTuple P}

/-- Definitional unfolding of `projectionTupleSet`. -/
theorem projectionTupleSet_def (n : ℕ) (A : Type*) [Ring A] [StarRing A] :
    projectionTupleSet n A = {P : Fin n → A | IsProjectionTuple P} := rfl

/-- Membership characterization for `projectionTupleSet`. -/
@[simp, grind =]
theorem mem_projectionTupleSet_iff {A : Type*} [Ring A] [StarRing A] {n : ℕ} {P : Fin n → A} :
    P ∈ projectionTupleSet n A ↔ IsProjectionTuple P := Iff.rfl

/-- The subset $\mathbf{PI}_n(\mathcal{A}) \subseteq \mathcal{A}^n$ of $n$-tuples of
nontrivial projections with invertible sum. -/
def invertibleSumSet (n : ℕ) (A : Type*) [Ring A] [StarRing A] : Set (Fin n → A) :=
  {P | HasInvertibleSum P}

/-- Definitional unfolding of `invertibleSumSet`. -/
theorem invertibleSumSet_def (n : ℕ) (A : Type*) [Ring A] [StarRing A] :
    invertibleSumSet n A = {P : Fin n → A | HasInvertibleSum P} := rfl

/-- Membership characterization for `invertibleSumSet`. -/
@[simp, grind =]
theorem mem_invertibleSumSet_iff {A : Type*} [Ring A] [StarRing A] {n : ℕ} {P : Fin n → A} :
    P ∈ invertibleSumSet n A ↔ HasInvertibleSum P := Iff.rfl

/-- Inclusion $\mathbf{PI}_n(\mathcal{A}) \subseteq \mathbf{P}_n(\mathcal{A})$. -/
theorem invertibleSumSet_subset_projectionTupleSet (n : ℕ) (A : Type*) [Ring A] [StarRing A] :
    invertibleSumSet n A ⊆ projectionTupleSet n A := fun _ h ↦ h.1

/-- The subset $\mathbf{PO}_n(\mathcal{A}) \subseteq \mathcal{A}^n$ of mutually orthogonal
nontrivial projections summing to `1`. -/
def orthogonalResolutionSet (n : ℕ) (A : Type*) [Ring A] [StarRing A] : Set (Fin n → A) :=
  {P | IsOrthogonalResolution P}

/-- Definitional unfolding of `orthogonalResolutionSet`. -/
theorem orthogonalResolutionSet_def (n : ℕ) (A : Type*) [Ring A] [StarRing A] :
    orthogonalResolutionSet n A = {P : Fin n → A | IsOrthogonalResolution P} := rfl

/-- Membership characterization for `orthogonalResolutionSet`. -/
@[simp, grind =]
theorem mem_orthogonalResolutionSet_iff {A : Type*} [Ring A] [StarRing A] {n : ℕ} {P : Fin n → A} :
    P ∈ orthogonalResolutionSet n A ↔ IsOrthogonalResolution P := Iff.rfl

/-- Inclusion $\mathbf{PO}_n(\mathcal{A}) \subseteq \mathbf{PI}_n(\mathcal{A})$. -/
theorem orthogonalResolutionSet_subset_invertibleSumSet (n : ℕ) (A : Type*)
    [Ring A] [StarRing A] : orthogonalResolutionSet n A ⊆ invertibleSumSet n A :=
  fun _ h ↦ h.hasInvertibleSum

end Tuples

section CompleteDefs

section DirectSumDecomposition

open scoped DirectSum

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Internal linear direct-sum decomposition condition
$\mathcal{A} = P_1\mathcal{A} \dotplus \cdots \dotplus P_n\mathcal{A}$. -/
def IsDirectSumDecomposition {n : ℕ} (P : Fin n → A) : Prop :=
  DirectSum.IsInternal (fun i : Fin n ↦ rightIdealSubmodule (P i))

/-- Definitional unfolding of `IsDirectSumDecomposition`. -/
theorem isDirectSumDecomposition_def {n : ℕ} (P : Fin n → A) :
    IsDirectSumDecomposition P =
      DirectSum.IsInternal (fun i : Fin n ↦ rightIdealSubmodule (P i)) := rfl

/-- Equivalence characterization of `IsDirectSumDecomposition` via independence and
spanning of the right ideals `rightIdealSubmodule (P i)`. -/
@[grind =]
theorem isDirectSumDecomposition_iff {n : ℕ} {P : Fin n → A} :
    IsDirectSumDecomposition P ↔
      iSupIndep (fun i : Fin n ↦ rightIdealSubmodule (P i)) ∧
        iSup (fun i : Fin n ↦ rightIdealSubmodule (P i)) = ⊤ :=
  DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _

/-- An orthogonal family of idempotents `E` summing to `1` and generating the same right ideals
as `P` yields `IsDirectSumDecomposition P`. -/
theorem isDirectSumDecomposition_of_exists_idempotent {n : ℕ} {P : Fin n → A}
    (hE : ∃ E : Fin n → A,
      (∀ i, IsIdempotentElem (E i)) ∧
      (∀ i, E i * P i = P i ∧ P i * E i = E i) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      ∑ i, E i = 1) :
    IsDirectSumDecomposition P := by
  obtain ⟨E, hE_idem, hEP, hE_orth, hE_sum⟩ := hE
  have hsub (i : Fin n) : rightIdealSubmodule (P i) = rightIdealSubmodule (E i) :=
    (rightIdealSubmodule_eq_of_mul_eq (hEP i).1 (hEP i).2).symm
  have hE_eq : (fun i : Fin n ↦ rightIdealSubmodule (P i)) =
      (fun i : Fin n ↦ rightIdealSubmodule (E i)) := funext hsub
  rw [isDirectSumDecomposition_def, hE_eq]
  change Function.Bijective (DirectSum.coeAddMonoidHom (fun i : Fin n ↦ rightIdealSubmodule (E i)))
  let invFun : A → ⨁ i : Fin n, rightIdealSubmodule (E i) :=
    fun x ↦ ∑ i : Fin n, DirectSum.of (fun j ↦ rightIdealSubmodule (E j)) i
      ⟨E i * x, mul_mem_rightIdealSubmodule (E i) x⟩
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ⟨invFun x, ?_⟩⟩
  · have hcoe : ∀ z : ⨁ i : Fin n, rightIdealSubmodule (E i),
        invFun (DirectSum.coeAddMonoidHom (fun i : Fin n ↦ rightIdealSubmodule (E i)) z) = z := by
      intro z
      induction z using DirectSum.induction_on with
      | zero =>
        simp only [invFun, map_zero, mul_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by
          convert (DirectSum.of (fun j ↦ rightIdealSubmodule (E j)) i).map_zero
      | of i u =>
        have hcomp (j : Fin n) : E j * (u : A) = if j = i then (u : A) else 0 := by
          obtain ⟨w, hw⟩ := u.2
          by_cases hji : j = i
          · subst hji; simp [← hw, ← mul_assoc, (hE_idem j).eq]
          · simp [hji, ← hw, ← mul_assoc, hE_orth j i hji]
        dsimp only [invFun]
        rw [DirectSum.coeAddMonoidHom_of, Finset.sum_eq_single i]
        · congr 1; apply Subtype.ext; simpa using hcomp i
        · intro j _ hji
          have h0 : (⟨E j * (u : A), mul_mem_rightIdealSubmodule (E j) (u : A)⟩ :
              rightIdealSubmodule (E j)) = 0 := Subtype.ext (by simpa [hji] using hcomp j)
          rw [h0, map_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | add z₁ z₂ ih₁ ih₂ =>
        have hinv_add : ∀ a b : A, invFun (a + b) = invFun a + invFun b := fun a b ↦ by
          dsimp only [invFun]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmem : (⟨E j * (a + b), mul_mem_rightIdealSubmodule (E j) (a + b)⟩ :
              rightIdealSubmodule (E j)) =
              ⟨E j * a, mul_mem_rightIdealSubmodule (E j) a⟩ +
              ⟨E j * b, mul_mem_rightIdealSubmodule (E j) b⟩ :=
            Subtype.ext (mul_add (E j) a b)
          rw [hmem, map_add]
        rw [map_add, hinv_add, ih₁, ih₂]
    rw [← hcoe x, hxy, hcoe y]
  · dsimp only [invFun]
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← Finset.sum_mul, hE_sum, one_mul]

/-- Left-multiplication by a unit `u : Aˣ` preserves `IsDirectSumDecomposition`: if
`P` gives an internal direct sum decomposition of `A` and `Q` has `Q i * A = u * (P i * A)`,
then `Q` also gives an internal direct sum decomposition of `A`. -/
theorem isDirectSumDecomposition_of_unit_mul {n : ℕ} {P Q : Fin n → A}
    (hP : IsDirectSumDecomposition P) (u : Aˣ) (hQ : ∀ i, rightIdealSubmodule (Q i) =
      (rightIdealSubmodule (P i)).map (LinearMap.mul ℂ A (u : A))) :
    IsDirectSumDecomposition Q := by
  let L : A ≃ₗ[ℂ] A :=
    { toFun := fun x ↦ (u : A) * x
      invFun := fun x ↦ (↑u⁻¹ : A) * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c x ↦ mul_smul_comm c _ x
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc] }
  let L_ord : Submodule ℂ A ≃o Submodule ℂ A :=
    { toFun := Submodule.map L.toLinearMap
      invFun := Submodule.map L.symm.toLinearMap
      left_inv := fun S ↦ by ext x; simp
      right_inv := fun S ↦ by ext x; simp
      map_rel_iff' := fun {S T} ↦
        ⟨fun h x hx ↦ by
          have := h (Submodule.mem_map_of_mem hx)
          simpa [L.injective.eq_iff] using this,
         fun h ↦ Submodule.map_mono h⟩ }
  have hQ' (i : Fin n) : rightIdealSubmodule (Q i) = L_ord (rightIdealSubmodule (P i)) :=
    hQ i
  rw [isDirectSumDecomposition_iff] at hP ⊢
  refine ⟨?_, ?_⟩
  · have heq : (fun i : Fin n ↦ rightIdealSubmodule (Q i)) =
        (fun i : Fin n ↦ L_ord (rightIdealSubmodule (P i))) := funext hQ'
    rw [heq]
    exact hP.1.map_orderIso L_ord
  · have heq : (fun i : Fin n ↦ rightIdealSubmodule (Q i)) =
        (fun i : Fin n ↦ (rightIdealSubmodule (P i)).map L.toLinearMap) := funext hQ'
    rw [heq]
    calc (⨆ i, (rightIdealSubmodule (P i)).map L.toLinearMap)
        = (⨆ i, rightIdealSubmodule (P i)).map L.toLinearMap := (Submodule.map_iSup _ _).symm
      _ = (⊤ : Submodule ℂ A).map L.toLinearMap := by rw [hP.2]
      _ = ⊤ := by rw [Submodule.map_top, L.range]

end DirectSumDecomposition

section CompleteImplicit

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- **Definition 1.1**: an $n$-tuple of nontrivial projections
`(P 0, ..., P (n-1)) ∈ P_n(A)` is **completeSpace** in $\mathcal{A}$ if
$\mathcal{A} = P_1\mathcal{A} \dotplus \cdots \dotplus P_n\mathcal{A}$. -/
def IsComplete {n : ℕ} (P : Fin n → A) : Prop :=
  IsProjectionTuple P ∧ IsDirectSumDecomposition P

/-- Definitional unfolding of `IsComplete`. -/
theorem isComplete_def {n : ℕ} (P : Fin n → A) :
    IsComplete P = (IsProjectionTuple P ∧ IsDirectSumDecomposition P) := rfl

/-- Characterization of `IsComplete`. -/
@[simp, grind =]
theorem isComplete_iff {n : ℕ} {P : Fin n → A} :
    IsComplete P ↔ IsProjectionTuple P ∧ IsDirectSumDecomposition P := Iff.rfl

/-- Extract `IsProjectionTuple P` from `IsComplete P`. -/
theorem IsComplete.isProjectionTuple {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    IsProjectionTuple P := hP.1

/-- Extract `IsDirectSumDecomposition P` from `IsComplete P`. -/
theorem IsComplete.isDirectSumDecomposition {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    IsDirectSumDecomposition P := hP.2

/-- Every orthogonal resolution of the identity `(P_0, ..., P_{n-1}) ∈ PO_n(A)` is completeSpace:
$\mathbf{PO}_n(\mathcal{A}) \subseteq \mathbf{PC}_n(\mathcal{A})$. -/
theorem IsOrthogonalResolution.isComplete {n : ℕ} {P : Fin n → A}
    (hP : IsOrthogonalResolution P) : IsComplete P :=
  ⟨hP.1, isDirectSumDecomposition_of_exists_idempotent ⟨P,
    fun i ↦ (hP.1.isStarProjection i).isIdempotentElem,
    fun i ↦ ⟨(hP.1.isStarProjection i).isIdempotentElem.eq,
      (hP.1.isStarProjection i).isIdempotentElem.eq⟩,
    hP.2.2, hP.2.1⟩⟩

end CompleteImplicit

/-- The subset $\mathbf{PC}_n(\mathcal{A}) \subseteq \mathcal{A}^n$ of completeSpace $n$-tuples of
nontrivial projections in $\mathcal{A}$. -/
def completeProjectionSet (n : ℕ) (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] :
    Set (Fin n → A) :=
  {P | IsComplete P}

/-- Definitional unfolding of `completeProjectionSet`. -/
theorem completeProjectionSet_def (n : ℕ) (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] :
    completeProjectionSet n A = {P : Fin n → A | IsComplete P} := rfl

/-- Membership characterization for `completeProjectionSet`. -/
@[simp, grind =]
theorem mem_completeProjectionSet_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {n : ℕ}
    {P : Fin n → A} : P ∈ completeProjectionSet n A ↔ IsComplete P := Iff.rfl

/-- Inclusion $\mathbf{PC}_n(\mathcal{A}) \subseteq \mathbf{P}_n(\mathcal{A})$. -/
theorem completeProjectionSet_subset_projectionTupleSet (n : ℕ) (A : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] :
    completeProjectionSet n A ⊆ projectionTupleSet n A := fun _ h ↦ h.1

/-- Inclusion $\mathbf{PO}_n(\mathcal{A}) \subseteq \mathbf{PC}_n(\mathcal{A})$. -/
theorem orthogonalResolutionSet_subset_completeProjectionSet (n : ℕ) (A : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] :
    orthogonalResolutionSet n A ⊆ completeProjectionSet n A :=
  fun _ h ↦ h.isComplete

end CompleteDefs

/-! ### Section 3: Concrete `[Nontrivial]` Inhabitation Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` inhabitation witnesses in $\mathrm{M}_2(\mathbb{C})$:
both the standard diagonal orthogonal pair and a non-orthogonal completeSpace pair `(P₀, P₁)` with
`P₀ * P₁ ≠ 0` belong to $\mathbf{PC}_2(\mathrm{M}_2(\mathbb{C}))$. -/
theorem witness_finTwo_orthogonal_and_oblique_complete :
    ∃ (O P : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsOrthogonalResolution O ∧
      IsComplete O ∧
      IsComplete P ∧
      P 0 * P 1 ≠ 0 ∧
      P 0 + P 1 ≠ 1 := by
  let O₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 1 0 0 0
  let O₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 0 0 1
  let P₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  let O : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ := ![O₀, O₁]
  let P : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ := ![O₀, P₁]
  have hO₀_proj : IsStarProjection O₀ :=
    ⟨by rw [IsIdempotentElem]; dsimp only [O₀]; simp,
     by rw [IsSelfAdjoint]; dsimp only [O₀]; simp⟩
  have hO₁_proj : IsStarProjection O₁ :=
    ⟨by rw [IsIdempotentElem]; dsimp only [O₁]; simp,
     by rw [IsSelfAdjoint]; dsimp only [O₁]; simp⟩
  have hP₁_proj : IsStarProjection P₁ :=
    ⟨by rw [IsIdempotentElem]; dsimp only [P₁]; rw [CStarMatrix.twoByTwo_mul]; norm_num,
     by rw [IsSelfAdjoint]; dsimp only [P₁]; simp⟩
  have hO₀_ne0 : O₀ ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [O₀] at h00
  have hO₀_ne1 : O₀ ≠ 1 := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1; simp [O₀] at h11
  have hO₁_ne0 : O₁ ≠ 0 := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1; simp [O₁] at h11
  have hO₁_ne1 : O₁ ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [O₁] at h00
  have hP₁_ne0 : P₁ ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [P₁, CStarMatrix.twoByTwo_apply, Fin.isValue, ↓reduceIte,
      CStarMatrix.zero_apply] at h00
    norm_num at h00
  have hP₁_ne1 : P₁ ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [P₁, CStarMatrix.twoByTwo_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      CStarMatrix.one_apply] at h01
    norm_num at h01
  have hO_orth : IsOrthogonalResolution O := by
    refine ⟨⟨le_rfl, fun i ↦ ?_⟩, ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact ⟨hO₀_proj, hO₀_ne0, hO₀_ne1⟩
      · exact ⟨hO₁_proj, hO₁_ne0, hO₁_ne1⟩
    · rw [Fin.sum_univ_two]
      change O₀ + O₁ = 1
      dsimp only [O₀, O₁]
      rw [CStarMatrix.twoByTwo_add, ← CStarMatrix.twoByTwo_one]; simp
    · fin_cases i <;> fin_cases j <;> simp_all [O, O₀, O₁]
  let E₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 1 (-1) 0 0
  let E₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 1 0 1
  let E : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ := ![E₀, E₁]
  have hP_comp : IsComplete P := by
    refine ⟨⟨le_rfl, fun i ↦ ?_⟩, isDirectSumDecomposition_of_exists_idempotent ⟨E, ?_, ?_, ?_, ?_⟩⟩
    · fin_cases i
      · exact ⟨hO₀_proj, hO₀_ne0, hO₀_ne1⟩
      · exact ⟨hP₁_proj, hP₁_ne0, hP₁_ne1⟩
    · intro i; fin_cases i
      · rw [IsIdempotentElem]; dsimp only [E, E₀]; simp
      · rw [IsIdempotentElem]; dsimp only [E, E₁]; simp
    · intro i; fin_cases i
      · exact ⟨by dsimp only [E, P, E₀, O₀]; simp, by dsimp only [E, P, E₀, O₀]; simp⟩
      · constructor
        · change E₁ * P₁ = P₁; dsimp only [E₁, P₁]; rw [CStarMatrix.twoByTwo_mul]; norm_num
        · change P₁ * E₁ = E₁; dsimp only [E₁, P₁]; rw [CStarMatrix.twoByTwo_mul]; norm_num
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [E, E₀, E₁]
    · rw [Fin.sum_univ_two]
      change E₀ + E₁ = 1
      dsimp only [E₀, E₁]
      rw [CStarMatrix.twoByTwo_add, ← CStarMatrix.twoByTwo_one]; simp
  have hmul_ne : P 0 * P 1 ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    dsimp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, O₀, P₁] at h00
    rw [CStarMatrix.twoByTwo_mul] at h00
    simp only [CStarMatrix.twoByTwo_apply, Fin.isValue, ↓reduceIte, CStarMatrix.zero_apply] at h00
    norm_num at h00
  have hsum_ne : P 0 + P 1 ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    dsimp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, O₀, P₁] at h01
    rw [CStarMatrix.twoByTwo_add] at h01
    simp only [CStarMatrix.twoByTwo_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      CStarMatrix.one_apply] at h01
    norm_num at h01
  exact ⟨O, P, hO_orth, hO_orth.isComplete, hP_comp, hmul_ne, hsum_ne⟩

/-- Concrete `[Nontrivial]` inhabitation witness for `n = 3` in $\mathrm{M}_3(\mathbb{C})$:
there exists a non-orthogonal completeSpace $3$-tuple `P ∈ PC_3(M_3(ℂ))`. -/
theorem witness_finThree_complete_nonorthogonal :
    ∃ P : Fin 3 → CStarMatrix (Fin 3) (Fin 3) ℂ,
      IsComplete P ∧ P 0 * P 1 ≠ 0 := by
  let p₀ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix <|
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0
  let p₁ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix <|
    Matrix.of fun i j ↦ if i.val ≤ 1 ∧ j.val ≤ 1 then (1 / 2 : ℂ) else 0
  let p₂ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix <|
    Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then (1 : ℂ) else 0
  let P : Fin 3 → CStarMatrix (Fin 3) (Fin 3) ℂ := ![p₀, p₁, p₂]
  let e₀ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix <|
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 0 ∧ j = 1 then -1 else 0
  let e₁ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix <|
    Matrix.of fun i j ↦ if i.val ≤ 1 ∧ j = 1 then (1 : ℂ) else 0
  let e₂ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix <|
    Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then (1 : ℂ) else 0
  let E : Fin 3 → CStarMatrix (Fin 3) (Fin 3) ℂ := ![e₀, e₁, e₂]
  have hp_proj : ∀ i : Fin 3, IsStarProjection (P i) := by
    intro i; fin_cases i <;>
    · refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]; apply CStarMatrix.ofMatrix.symm.injective
        rw [CStarMatrix.ofMatrix_symm_mul]; ext a b
        fin_cases a <;> fin_cases b <;>
          simp [P, p₀, p₁, p₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
      · rw [IsSelfAdjoint]; apply CStarMatrix.ofMatrix.symm.injective
        rw [CStarMatrix.ofMatrix_symm_star]; ext a b
        fin_cases a <;> fin_cases b <;> simp [P, p₀, p₁, p₂]
  have hP_nt : IsProjectionTuple P := by
    refine ⟨by norm_num, fun i ↦ ⟨hp_proj i, ?_, ?_⟩⟩
    · intro h0; fin_cases i
      · have h := congr_fun (congr_fun h0 0) 0; simp [P, p₀] at h
      · have h := congr_fun (congr_fun h0 0) 0; simp [P, p₁] at h
      · have h := congr_fun (congr_fun h0 2) 2; simp [P, p₂] at h
    · intro h1; fin_cases i
      · have h := congr_fun (congr_fun h1 2) 2; simp [P, p₀] at h
      · have h := congr_fun (congr_fun h1 2) 2; simp [P, p₁] at h
      · have h := congr_fun (congr_fun h1 0) 0; simp [P, p₂] at h
  have hP_comp : IsComplete P := by
    refine ⟨hP_nt, isDirectSumDecomposition_of_exists_idempotent ⟨E, ?_, ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i <;>
      · rw [IsIdempotentElem]; apply CStarMatrix.ofMatrix.symm.injective
        rw [CStarMatrix.ofMatrix_symm_mul]; ext a b
        fin_cases a <;> fin_cases b <;>
          simp [E, e₀, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three]
    · intro i; fin_cases i <;>
      · refine ⟨?_, ?_⟩ <;>
        · apply CStarMatrix.ofMatrix.symm.injective
          rw [CStarMatrix.ofMatrix_symm_mul]; ext a b
          fin_cases a <;> fin_cases b <;>
            simp [E, P, e₀, e₁, e₂, p₀, p₁, p₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j hij
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul]; ext a b
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals fin_cases a <;> fin_cases b <;>
        simp [E, e₀, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three]
    · apply CStarMatrix.ofMatrix.symm.injective
      ext a b; rw [Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [E, e₀, e₁, e₂]
  have hmul : P 0 * P 1 ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    have hmul' : (CStarMatrix.ofMatrix.symm (P 0 * P 1)) 0 0 = 0 := by simpa using h00
    rw [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply, Fin.sum_univ_three] at hmul'
    simp [P, p₀, p₁] at hmul'
  exact ⟨P, hP_comp, hmul⟩

end Witnesses

end Papers.arxiv_1210_4670

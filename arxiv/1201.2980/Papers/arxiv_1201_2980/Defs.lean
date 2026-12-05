module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuechong Guan, Yongming Li, "Information
   algebra system of soft sets", arXiv:1201.2980 (v1), https://arxiv.org/abs/1201.2980v1. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic
public import PaperLib.Data.Set.SoftSet

import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite-Parameter Soft Sets (`arXiv:1201.2980`, Section 4 Definitions)

Defines the carriers for Section 4 (`L474–486`) of Xuechong Guan and Yongming Li, *"Information
algebra system of soft sets"* (`arXiv:1201.2980v1`):

- `Papers.arxiv_1201_2980.FiniteSet`: the lattice $\mathcal{P}_f(E) = \{A \subseteq E \mid
  A \text{ finite}\}$ of finite parameter subsets without requiring `[DecidableEq E]`, together
  with its `Lattice` structure, `OrderTop` when `[Fintype E]`, and canonical order isomorphism
  `FiniteSet.orderIsoFinset : FiniteSet E ≃o Finset E`.
- `Papers.arxiv_1201_2980.FiniteSoftSet`: the subtype $\mathcal{S}_{\mathcal{F}} \subseteq
  \mathcal{S}$ of soft sets `(F, A)` over `U` with finite parameter domain `A ∈ \mathcal{P}_f(E)`,
  inheriting operations directly from `Set.SoftSet`.
- `Papers.arxiv_1201_2980.FiniteSoftSet.finitePart`,
  `Papers.arxiv_1201_2980.FiniteSoftSet.totalFinitePart`: the domain-indexed finite parts
  $\mathcal{S}_{f, A}$ and their union $\mathcal{S}_f = \bigcup_{A \in \mathcal{P}_f(E)}
  \mathcal{S}_{f, A}$.

## Source correspondence

From `Information_algebra_system_of_soft_sets.tex`
(`arXiv:1201.2980v1`):
- Section 4 (`L474–486`): `FiniteSet`, `FiniteSoftSet`, `FiniteSoftSet.finitePart`,
  `FiniteSoftSet.totalFinitePart`

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_1201_2980

open Set PaperLib

/-- The lattice $\mathcal{P}_f(E) = \{A \subseteq E \mid A \text{ finite}\}$ of finite subsets of
`E`, modeled as a sublattice of `Set E` so that `Lattice (FiniteSet E)` holds for an arbitrary
parameter type `E` without an extra `[DecidableEq E]` assumption. `FiniteSet.orderIsoFinset`
identifies it order-isomorphically with `Finset E`. -/
@[ext]
structure FiniteSet (E : Type v) where
  /-- Underlying subset of `E`. -/
  carrier : Set E
  /-- Finiteness witness. -/
  finite : carrier.Finite

namespace FiniteSet

variable {E : Type v}

instance instLattice : Lattice (FiniteSet E) where
  le A B := A.carrier ⊆ B.carrier
  lt A B := A.carrier ⊆ B.carrier ∧ ¬ B.carrier ⊆ A.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := FiniteSet.ext (Subset.antisymm h1 h2)
  sup A B := ⟨A.carrier ∪ B.carrier, A.finite.union B.finite⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 := Set.union_subset h1 h2
  inf A B := ⟨A.carrier ∩ B.carrier, A.finite.subset Set.inter_subset_left⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2

@[simp]
theorem le_iff {A B : FiniteSet E} : A ≤ B ↔ A.carrier ⊆ B.carrier := by rfl

@[simp]
theorem carrier_sup (A B : FiniteSet E) : (A ⊔ B).carrier = A.carrier ∪ B.carrier := by rfl

@[simp]
theorem carrier_inf (A B : FiniteSet E) : (A ⊓ B).carrier = A.carrier ∩ B.carrier := by rfl

instance instOrderTop [Fintype E] : OrderTop (FiniteSet E) where
  top := ⟨Set.univ, Set.finite_univ⟩
  le_top A := Set.subset_univ A.carrier

@[simp]
theorem carrier_top [Fintype E] : (⊤ : FiniteSet E).carrier = Set.univ := by rfl

/-- Canonical order isomorphism identifying `FiniteSet E` with `Finset E`. -/
noncomputable def orderIsoFinset : FiniteSet E ≃o Finset E where
  toFun A := A.finite.toFinset
  invFun s := ⟨(s : Set E), s.finite_toSet⟩
  left_inv A := FiniteSet.ext (A.finite.coe_toFinset)
  right_inv s := by simp
  map_rel_iff' {A B} := by
    dsimp
    rw [← Finset.coe_subset, A.finite.coe_toFinset, B.finite.coe_toFinset, le_iff]

@[simp]
theorem coe_orderIsoFinset (A : FiniteSet E) :
    ((orderIsoFinset A : Finset E) : Set E) = A.carrier := by
  exact A.finite.coe_toFinset

@[simp]
theorem orderIsoFinset_symm_carrier (s : Finset E) :
    (orderIsoFinset.symm s).carrier = (s : Set E) := by rfl

end FiniteSet

/-- Soft sets over `U` with a finite parameter domain ($\mathcal{S}_{\mathcal{F}} \subseteq
\mathcal{S}$ in Section 4 / Theorem 4.1), represented directly as soft sets
`toSoftSet : Set.SoftSet U E` whose domain is finite. -/
@[ext]
structure FiniteSoftSet (U : Type u) (E : Type v) where
  /-- Underlying soft set in `Set.SoftSet U E`. -/
  toSoftSet : Set.SoftSet U E
  /-- Finiteness of the parameter domain. -/
  finite_domain : toSoftSet.domain.Finite

namespace FiniteSoftSet

variable {U : Type u} {E : Type v}

/-- Coercion of `FiniteSoftSet U E` into `Set.SoftSet U E` is injective. -/
theorem toSoftSet_injective :
    Function.Injective (toSoftSet : FiniteSoftSet U E → Set.SoftSet U E) :=
  fun _ _ h ↦ FiniteSoftSet.ext h

/-- The finite parameter domain of `S : FiniteSoftSet U E` as an element of `FiniteSet E`. -/
def domain (S : FiniteSoftSet U E) : FiniteSet E :=
  ⟨S.toSoftSet.domain, S.finite_domain⟩

/-- Unfolding equation for `FiniteSoftSet.domain`. -/
theorem domain_def (S : FiniteSoftSet U E) :
    S.domain = ⟨S.toSoftSet.domain, S.finite_domain⟩ := by rfl

@[simp]
theorem carrier_domain (S : FiniteSoftSet U E) : S.domain.carrier = S.toSoftSet.domain := by rfl

/-- Evaluate the approximation map of `S : FiniteSoftSet U E` on its domain. -/
def approx (S : FiniteSoftSet U E) (e : S.domain.carrier) : Set U :=
  S.toSoftSet.approx ⟨e.1, by rw [← carrier_domain]; exact e.2⟩

/-- Unfolding equation for `FiniteSoftSet.approx`. -/
theorem approx_def (S : FiniteSoftSet U E) (e : S.domain.carrier) :
    S.approx e = S.toSoftSet.approx ⟨e.1, by rw [← carrier_domain]; exact e.2⟩ := by rfl

/-- The absolute finite-domain soft set `Ã` for `A : FiniteSet E`. -/
def absolute (U : Type u) {E : Type v} (A : FiniteSet E) : FiniteSoftSet U E where
  toSoftSet := Set.SoftSet.absolute U A.carrier
  finite_domain := by rw [Set.SoftSet.domain_absolute]; exact A.finite

@[simp]
theorem toSoftSet_absolute (A : FiniteSet E) :
    (absolute U A).toSoftSet = Set.SoftSet.absolute U A.carrier := by rfl

@[simp]
theorem domain_absolute (A : FiniteSet E) : (absolute U A).domain = A := by
  exact FiniteSet.ext (Set.SoftSet.domain_absolute A.carrier)

@[simp]
theorem approx_absolute (A : FiniteSet E) (e : (absolute U A).domain.carrier) :
    (absolute U A).approx e = Set.univ := by
  rw [approx_def]
  exact Set.SoftSet.approx_absolute A.carrier e.1 _

/-- Restriction of a `FiniteSoftSet` to a finite subdomain `B ≤ S.domain`. -/
def restrict (S : FiniteSoftSet U E) (B : FiniteSet E) (hBA : B ≤ S.domain) :
    FiniteSoftSet U E where
  toSoftSet := S.toSoftSet.restrict B.carrier (by rw [← carrier_domain]; exact hBA)
  finite_domain := by rw [Set.SoftSet.domain_restrict]; exact B.finite

@[simp]
theorem toSoftSet_restrict (S : FiniteSoftSet U E) (B : FiniteSet E) (hBA : B ≤ S.domain) :
    (S.restrict B hBA).toSoftSet =
      S.toSoftSet.restrict B.carrier (by rw [← carrier_domain]; exact hBA) := by rfl

@[simp]
theorem domain_restrict (S : FiniteSoftSet U E) (B : FiniteSet E) (hBA : B ≤ S.domain) :
    (S.restrict B hBA).domain = B := by
  exact FiniteSet.ext (Set.SoftSet.domain_restrict _ _ _)

/-- Extended intersection of two `FiniteSoftSet`s on `S.domain ⊔ T.domain`. -/
noncomputable def extInter (S T : FiniteSoftSet U E) : FiniteSoftSet U E where
  toSoftSet := S.toSoftSet.extInter T.toSoftSet
  finite_domain := by
    rw [Set.SoftSet.domain_extInter]
    exact S.finite_domain.union T.finite_domain

@[simp]
theorem toSoftSet_extInter (S T : FiniteSoftSet U E) :
    (S.extInter T).toSoftSet = S.toSoftSet.extInter T.toSoftSet := by rfl

@[simp]
theorem domain_extInter (S T : FiniteSoftSet U E) :
    (S.extInter T).domain = S.domain ⊔ T.domain := by
  exact FiniteSet.ext (Set.SoftSet.domain_extInter S.toSoftSet T.toSoftSet)

/-- The finite part `S_{f,A}` of `FiniteSoftSet U E`: soft sets with domain `A` whose values
have finite complement in `U` (`\mathcal{S}_{f,A}`, `L483–485`). -/
def finitePart (A : FiniteSet E) : Set (FiniteSoftSet U E) :=
  {S : FiniteSoftSet U E | S.domain = A ∧ ∀ e : S.domain.carrier, (S.approx e)ᶜ.Finite}

/-- Unfolding equation for `FiniteSoftSet.finitePart`. -/
theorem finitePart_def (A : FiniteSet E) :
    finitePart (U := U) A =
      {S : FiniteSoftSet U E | S.domain = A ∧ ∀ e : S.domain.carrier, (S.approx e)ᶜ.Finite} := by
  rfl

@[simp]
theorem mem_finitePart_iff {A : FiniteSet E} {S : FiniteSoftSet U E} :
    S ∈ finitePart A ↔ S.domain = A ∧ ∀ e : S.domain.carrier, (S.approx e)ᶜ.Finite := by rfl

/-- The total set `S_f = ⋃_{A ∈ P_f(E)} S_{f, A}` of finite elements across all finite parameter
domains (`L484–485`). -/
def totalFinitePart (U : Type u) (E : Type v) : Set (FiniteSoftSet U E) :=
  ⋃ A : FiniteSet E, finitePart A

/-- Unfolding equation for `FiniteSoftSet.totalFinitePart`. -/
theorem totalFinitePart_def (U : Type u) (E : Type v) :
    totalFinitePart U E = ⋃ A : FiniteSet E, finitePart A := by rfl

@[simp]
theorem mem_totalFinitePart_iff {S : FiniteSoftSet U E} :
    S ∈ totalFinitePart U E ↔ ∀ e : S.domain.carrier, (S.approx e)ᶜ.Finite := by
  rw [totalFinitePart_def, Set.mem_iUnion]
  constructor
  · rintro ⟨A, hA⟩
    exact hA.2
  · intro h
    exact ⟨S.domain, rfl, h⟩

end FiniteSoftSet

end Papers.arxiv_1201_2980

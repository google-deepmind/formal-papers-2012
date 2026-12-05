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
public import Mathlib.Order.CompleteLattice.Defs
public import PaperLib.Order.Lattice.InformationAlgebra
public import Papers.arxiv_1201_2980.SoftInformationAlgebra

import Mathlib.Data.Set.Finite.Lattice

/-!
# Complete-Lattice Structure and Way-Below Relation on Soft Sets (`arXiv:1201.2980`, Section 4)

Formalizes the lattice-theoretic and approximation results of Section 4 of Xuechong Guan and
Yongming Li, *"Information algebra system of soft sets"* (`arXiv:1201.2980v1`):

- **Lemma 4.1**: general compact information algebra characterization
  `compactInfoAlgebra_mem_finitePart_iff_wayBelow_self`.
- **Proposition 4.2**: explicit supremum formula
  $\bigvee_{i \in I} (F_i, A_i) = (H, \bigcup_{i \in I} A_i)$ with
  $H(e) = \bigcap_{i \in J^{(e)}} F_i(e)$ (`softSet_familySup`, `isLUB_softSet_family`,
  `softSet_setSup`, `isLUB_softSet_setSup`).
- **Proposition 4.3**: complete lattice structure on each fixed-domain
  fiber $\mathcal{S}_A$ (`fiberCompleteLattice`, with top `Set.SoftSet.null U A` and bottom
  `Set.SoftSet.absolute U A`).
- **Lemma 4.2**: for a finite parameter subset `A : Set E` (`A.Finite`),
  a soft set `(F, A)` in $\mathcal{S}_A$ satisfies $(F, A) \ll (F, A)$ iff `(F e)ᶜ` is finite for
  all `e ∈ A` (`wayBelow_self_fiber_iff_forall_compl_finite`).

## Source correspondence

From `Information_algebra_system_of_soft_sets.tex`
(`arXiv:1201.2980v1`):
- Lemma 4.1 (`\label{lemma:3}`, `L359–363`):
  `compactInfoAlgebra_mem_finitePart_iff_wayBelow_self`
- Proposition 4.2 (`\label{proposition:3}`, `L392–412`): `softSet_familySup`,
  `isLUB_softSet_family`, `softSet_setSup`, `isLUB_softSet_setSup`
- Proposition 4.3 (`\label{proposition:2}`, `L414–428`): `fiberCompleteLattice`,
  `fiber_top_eq_null`, `fiber_bot_eq_absolute`, `sSup_fiber_val_eq_familySup`
- Lemma 4.2 (`\label{lemma:2}`, `L429–471`): `wayBelow_self_fiber_iff_forall_compl_finite`

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_1201_2980

open Order Set PaperLib PaperLib.Order
open scoped Papers.arxiv_1201_2980

private lemma directedOn_finset_upper_bound {α : Type*} [Preorder α] {S : Set α}
    (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S) (F : Finset α)
    (hF : (F : Set α) ⊆ S) : ∃ u ∈ S, ∀ x ∈ F, x ≤ u := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu⟩ := hSne
    exact ⟨u, hu, fun x hx ↦ False.elim (Finset.notMem_empty x hx)⟩
  | @insert a s _ ih =>
    have hs_sub : (s : Set α) ⊆ S := fun x hx ↦ hF (Finset.mem_insert_of_mem hx)
    obtain ⟨u₀, hu₀S, hu₀_ub⟩ := ih hs_sub
    have haS : a ∈ S := hF (Finset.mem_insert_self a s)
    obtain ⟨u, huS, hau, hu₀u⟩ := hSdir a haS u₀ hu₀S
    refine ⟨u, huS, fun x hx ↦ ?_⟩
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxs
    · exact hau
    · exact (hu₀_ub x hxs).trans hu₀u

section ArbitrarySuprema

variable {U : Type u} {E : Type v}

/-- **Lemma 4.1**: In any compact information algebra `(Φ, Φ_f, D)`, an
element `φ` of domain `x` lies in `Φ_{f,x}` iff `φ ≪ φ` in the domain fiber `Φ_x`. -/
theorem compactInfoAlgebra_mem_finitePart_iff_wayBelow_self {Φ : Type u} {D : Type v}
    [Lattice D] [CompactInformationAlgebra Φ D] {x : D}
    (φ : InformationAlgebra.Fiber Φ x) :
    φ.val ∈ CompactInformationAlgebra.finitePart x ↔ Order.WayBelow φ φ :=
  CompactInformationAlgebra.mem_finitePart_iff_wayBelow_self φ

/-- The explicit join `(H, ⋃_{i ∈ I} A_i)` of a family of soft sets `F : ι → Set.SoftSet U E`,
defined at each `e ∈ ⋃ i, (F i).domain` by `⋂ i ∈ {i | e ∈ (F i).domain}, (F i).approx ⟨e, hi⟩`. -/
def softSet_familySup {ι : Type w} (F : ι → Set.SoftSet U E) : Set.SoftSet U E where
  domain := ⋃ i : ι, (F i).domain
  approx e := ⋂ (i : ι) (hi : e.1 ∈ (F i).domain), (F i).approx ⟨e.1, hi⟩

@[simp]
theorem domain_softSet_familySup {ι : Type w} (F : ι → Set.SoftSet U E) :
    (softSet_familySup F).domain = ⋃ i : ι, (F i).domain := by rfl

theorem mem_approx_softSet_familySup_iff {ι : Type w} (F : ι → Set.SoftSet U E)
    {e : E} (he : e ∈ (softSet_familySup F).domain) {x : U} :
    x ∈ (softSet_familySup F).approx ⟨e, he⟩ ↔
      ∀ (i : ι) (hi : e ∈ (F i).domain), x ∈ (F i).approx ⟨e, hi⟩ := by
  change x ∈ (⋂ (i : ι) (hi : e ∈ (F i).domain), (F i).approx ⟨e, hi⟩) ↔ _
  simp only [Set.mem_iInter]

/-- **Proposition 4.2**: In `(Set.SoftSet U E, infoLe)`, the soft set
`softSet_familySup F` is the least upper bound of `{F i | i : ι}` for any family `F`. -/
theorem isLUB_softSet_family {ι : Type w} (F : ι → Set.SoftSet U E) :
    @IsLUB (Set.SoftSet U E) (InformationAlgebra.partialOrder (Set.SoftSet U E) (Set E)).toLE
      (Set.range F) (softSet_familySup F) := by
  let _ : PartialOrder (Set.SoftSet U E) :=
    InformationAlgebra.partialOrder (Set.SoftSet U E) (Set E)
  constructor
  · rintro _ ⟨i, rfl⟩
    change InformationAlgebra.infoLe (F i) (softSet_familySup F)
    rw [softSet_infoLe_iff]
    refine ⟨Set.subset_iUnion (fun j ↦ (F j).domain) i, fun e he _ hx ↦ ?_⟩
    exact (mem_approx_softSet_familySup_iff F _).mp hx i he
  · intro G hG
    change InformationAlgebra.infoLe (softSet_familySup F) G
    rw [softSet_infoLe_iff]
    have hdom : (softSet_familySup F).domain ⊆ G.domain := by
      rw [domain_softSet_familySup, Set.iUnion_subset_iff]
      intro i
      have hFiG : InformationAlgebra.infoLe (F i) G := hG ⟨i, rfl⟩
      rw [softSet_infoLe_iff] at hFiG
      exact hFiG.1
    refine ⟨hdom, fun e he x hx ↦ ?_⟩
    rw [mem_approx_softSet_familySup_iff]
    intro i hi
    have hFiG : InformationAlgebra.infoLe (F i) G := hG ⟨i, rfl⟩
    rw [softSet_infoLe_iff] at hFiG
    obtain ⟨_, hvali⟩ := hFiG
    exact hvali e hi hx

/-- Least upper bound of an arbitrary set `S : Set (Set.SoftSet U E)` in `(Set.SoftSet U E,
infoLe)`. -/
def softSet_setSup (S : Set (Set.SoftSet U E)) : Set.SoftSet U E :=
  softSet_familySup (fun s : S ↦ s.1)

/-- Unfolding equation for `softSet_setSup`. -/
theorem softSet_setSup_def (S : Set (Set.SoftSet U E)) :
    softSet_setSup S = softSet_familySup (fun s : S ↦ s.1) := by rfl

/-- `softSet_setSup S` is the least upper bound of `S` in `(Set.SoftSet U E, infoLe)`. -/
theorem isLUB_softSet_setSup (S : Set (Set.SoftSet U E)) :
    @IsLUB (Set.SoftSet U E) (InformationAlgebra.partialOrder (Set.SoftSet U E) (Set E)).toLE
      S (softSet_setSup S) := by
  rw [softSet_setSup_def]
  have h := isLUB_softSet_family (fun s : S ↦ s.1)
  rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at h

private lemma fiber_mem_domain {A : Set E} (φ : InformationAlgebra.Fiber (Set.SoftSet U E) A)
    {e : E} (he : e ∈ A) : e ∈ φ.val.domain := by
  rw [← softSet_label_eq, φ.label_val]
  exact he

private lemma mem_of_fiber_domain {A : Set E} (φ : InformationAlgebra.Fiber (Set.SoftSet U E) A)
    {e : E} (he : e ∈ φ.val.domain) : e ∈ A := by
  rw [← softSet_label_eq, φ.label_val] at he
  exact he

/-- **Proposition 4.3**: For any fixed parameter subset `A : Set E`, the
fiber `S_A = InformationAlgebra.Fiber (Set.SoftSet U E) A` is a complete lattice under the
combination-induced order, with top element `(∅, A)` and bottom element `Ã`. -/
@[expose, instance_reducible]
noncomputable def fiberCompleteLattice (A : Set E) :
    CompleteLattice (InformationAlgebra.Fiber (Set.SoftSet U E) A) where
  sup := InformationAlgebra.Fiber.combine
  le_sup_left := fun φ ψ ↦ InformationAlgebra.infoLe_combine_left φ.val ψ.val
  le_sup_right := fun φ ψ ↦ InformationAlgebra.infoLe_combine_right φ.val ψ.val
  sup_le := fun _ _ _ h₁ h₂ ↦ InformationAlgebra.combine_infoLe h₁ h₂
  inf φ ψ :=
    ⟨⟨A, fun e ↦ φ.val.approx ⟨e.1, by rw [← softSet_label_eq, φ.label_val]; exact e.2⟩ ∪
        ψ.val.approx ⟨e.1, by rw [← softSet_label_eq, ψ.label_val]; exact e.2⟩⟩,
      rfl⟩
  inf_le_left φ ψ := by
    change InformationAlgebra.infoLe _ _
    rw [softSet_infoLe_iff]
    refine ⟨φ.label_val.symm.subset, fun e he x hx ↦ ?_⟩
    exact Or.inl hx
  inf_le_right φ ψ := by
    change InformationAlgebra.infoLe _ _
    rw [softSet_infoLe_iff]
    refine ⟨ψ.label_val.symm.subset, fun e he x hx ↦ ?_⟩
    exact Or.inr hx
  le_inf φ ψ χ h₁ h₂ := by
    change InformationAlgebra.infoLe _ _ at h₁ h₂ ⊢
    rw [softSet_infoLe_iff] at h₁ h₂ ⊢
    refine ⟨φ.label_val.le, fun e he x hx ↦ ?_⟩
    rcases h₁ with ⟨_, h1v⟩
    rcases h₂ with ⟨_, h2v⟩
    rcases hx with hxψ | hxχ
    · exact h1v e he hxψ
    · exact h2v e he hxχ
  top := ⟨Set.SoftSet.null U A, Set.SoftSet.domain_null A⟩
  le_top φ := by
    change InformationAlgebra.infoLe _ _
    rw [softSet_infoLe_iff]
    refine ⟨by rw [Set.SoftSet.domain_null]; exact φ.label_val.le, fun e he x hx ↦ ?_⟩
    rw [Set.SoftSet.approx_null] at hx
    exact False.elim hx
  bot := InformationAlgebra.Fiber.neutral (Set.SoftSet U E) A
  bot_le φ := InformationAlgebra.neutral_infoLe_of_label_eq φ.label_val
  sSup S :=
    ⟨⟨A, fun e ↦ ⋂ (ψ ∈ S),
        ψ.val.approx ⟨e.1, by rw [← softSet_label_eq, ψ.label_val]; exact e.2⟩⟩, rfl⟩
  isLUB_sSup S := by
    refine ⟨fun φ hφ ↦ ?_, fun φ hS ↦ ?_⟩
    · change InformationAlgebra.infoLe _ _
      rw [softSet_infoLe_iff]
      refine ⟨fun e he ↦ mem_of_fiber_domain φ he, fun e he x hx ↦ ?_⟩
      change x ∈ ⋂ (ψ ∈ S), ψ.val.approx ⟨e, _⟩ at hx
      simp only [Set.mem_iInter] at hx
      exact hx φ hφ
    · change InformationAlgebra.infoLe _ _
      rw [softSet_infoLe_iff]
      refine ⟨fun e he ↦ fiber_mem_domain φ he, fun e he x hx ↦ ?_⟩
      change x ∈ φ.val.approx ⟨e, fiber_mem_domain φ he⟩ at hx
      change x ∈ ⋂ (ψ ∈ S), ψ.val.approx ⟨e, _⟩
      simp only [Set.mem_iInter]
      intro ψ hψ
      have hψφ : InformationAlgebra.infoLe ψ.val φ.val := hS hψ
      rw [softSet_infoLe_iff] at hψφ
      exact hψφ.2 e (fiber_mem_domain ψ he) hx
  sInf S :=
    ⟨⟨A, fun e ↦ ⋃ (ψ : InformationAlgebra.Fiber (Set.SoftSet U E) A) (_ : ψ ∈ S),
        ψ.val.approx ⟨e.1, by rw [← softSet_label_eq, ψ.label_val]; exact e.2⟩⟩, rfl⟩
  isGLB_sInf S := by
    refine ⟨fun φ hφ ↦ ?_, fun φ hS ↦ ?_⟩
    · change InformationAlgebra.infoLe _ _
      rw [softSet_infoLe_iff]
      refine ⟨fun e he ↦ fiber_mem_domain φ he, fun e he x hx ↦ ?_⟩
      change x ∈ ⋃ (ψ : InformationAlgebra.Fiber (Set.SoftSet U E) A) (_ : ψ ∈ S),
        ψ.val.approx ⟨e, _⟩
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨φ, hφ, hx⟩
    · change InformationAlgebra.infoLe _ _
      rw [softSet_infoLe_iff]
      refine ⟨fun e he ↦ mem_of_fiber_domain φ he, fun e he x hx ↦ ?_⟩
      change x ∈ ⋃ (ψ : InformationAlgebra.Fiber (Set.SoftSet U E) A) (_ : ψ ∈ S),
        ψ.val.approx ⟨e, _⟩ at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨ψ, hψ, hxψ⟩
      have hφψ : InformationAlgebra.infoLe φ.val ψ.val := hS hψ
      rw [softSet_infoLe_iff] at hφψ
      exact hφψ.2 e he hxψ

/-- The `PartialOrder` underlying `fiberCompleteLattice A` agrees definitionally with
`InformationAlgebra.Fiber.instPartialOrder`. -/
theorem fiberCompleteLattice_toPartialOrder_eq (A : Set E) :
    (fiberCompleteLattice (U := U) A).toPartialOrder =
      InformationAlgebra.Fiber.instPartialOrder := rfl

/-- The top element of `fiberCompleteLattice A` is the null soft set `(∅, A)`. -/
theorem fiber_top_eq_null (A : Set E) :
    (@Top.top _ (fiberCompleteLattice (U := U) A).toTop).val = Set.SoftSet.null U A := rfl

/-- The bottom element of `fiberCompleteLattice A` is the absolute soft set `Ã`. -/
theorem fiber_bot_eq_absolute (A : Set E) :
    (@Bot.bot _ (fiberCompleteLattice (U := U) A).toBot).val = Set.SoftSet.absolute U A := rfl

/-- In `fiberCompleteLattice A`, `sSup S` evaluates at `e ∈ A` to `⋂ φ ∈ S, φ.val.approx e`. -/
theorem mem_approx_sSup_fiber {A : Set E} (S : Set (InformationAlgebra.Fiber (Set.SoftSet U E) A))
    {e : E} (he : e ∈ (@sSup _ (fiberCompleteLattice (U := U) A).toSupSet S).val.domain)
    {x : U} :
    x ∈ (@sSup _ (fiberCompleteLattice (U := U) A).toSupSet S).val.approx ⟨e, he⟩ ↔
      ∀ φ ∈ S, x ∈ φ.val.approx ⟨e, by rw [← softSet_label_eq, φ.label_val]; exact he⟩ := by
  change x ∈ (⋂ (φ ∈ S), φ.val.approx ⟨e, _⟩) ↔ _
  simp only [Set.mem_iInter]

/-- For every nonempty subset `S` of a fixed-domain fiber `S_A`, the fiber supremum in
`fiberCompleteLattice A` coincides with the ambient soft-set supremum `softSet_familySup` of
Proposition 4.2 (`L420–425`). -/
theorem sSup_fiber_val_eq_familySup {A : Set E}
    {S : Set (InformationAlgebra.Fiber (Set.SoftSet U E) A)} (hSne : S.Nonempty) :
    (@sSup _ (fiberCompleteLattice (U := U) A).toSupSet S).val =
      softSet_familySup (fun s : S ↦ s.1.val) := by
  have hdom : A = (softSet_familySup (fun s : S ↦ s.1.val)).domain := by
    rw [domain_softSet_familySup]
    ext e
    simp only [Set.mem_iUnion]
    constructor
    · intro heA
      obtain ⟨φ₀, hφ₀⟩ := hSne
      exact ⟨⟨φ₀, hφ₀⟩, fiber_mem_domain φ₀ heA⟩
    · rintro ⟨⟨φ, _⟩, heφ⟩
      exact mem_of_fiber_domain φ heφ
  refine Set.SoftSet.ext hdom fun e he1 he2 ↦ ?_
  ext x
  rw [mem_approx_sSup_fiber S he1, mem_approx_softSet_familySup_iff]
  constructor
  · intro h ⟨φ, hφ⟩ _
    exact h φ hφ
  · intro h φ hφ
    exact h ⟨φ, hφ⟩ (fiber_mem_domain φ he1)

/-- **Lemma 4.2**: Let `(F, A)` be a soft set over `U` with `A` finite. Then
`(F, A) ≪ (F, A)` in `S_A` if and only if `U \ F(e)` is finite for every `e ∈ A`. -/
theorem wayBelow_self_fiber_iff_forall_compl_finite {A : Set E} (hAfin : A.Finite)
    (φ : InformationAlgebra.Fiber (Set.SoftSet U E) A) :
    Order.WayBelow φ φ ↔ ∀ (e : E) (he : e ∈ φ.val.domain), (φ.val.approx ⟨e, he⟩)ᶜ.Finite := by
  classical
  constructor
  · intro hwb e he
    let B : Set (Set U) := {b : Set U | b.Finite ∧ b ⊆ (φ.val.approx ⟨e, he⟩)ᶜ}
    let H : B → InformationAlgebra.Fiber (Set.SoftSet U E) A := fun b ↦
      ⟨⟨A, fun ε ↦ if ε.1 = e then b.1ᶜ else φ.val.approx ⟨ε.1, fiber_mem_domain φ ε.2⟩⟩, rfl⟩
    let ℋ : Set (InformationAlgebra.Fiber (Set.SoftSet U E) A) := Set.range H
    have hℋne : ℋ.Nonempty := by
      refine ⟨H ⟨∅, Set.finite_empty, Set.empty_subset _⟩, ⟨_, rfl⟩⟩
    have hℋdir : DirectedOn (· ≤ ·) ℋ := by
      rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩
      have hb₁₂ : b₁.1 ∪ b₂.1 ∈ B :=
        ⟨b₁.2.1.union b₂.2.1, Set.union_subset b₁.2.2 b₂.2.2⟩
      refine ⟨H ⟨b₁.1 ∪ b₂.1, hb₁₂⟩, ⟨_, rfl⟩, ?_, ?_⟩
      · change InformationAlgebra.infoLe _ _
        rw [softSet_infoLe_iff]
        refine ⟨Subset.rfl, fun ε hε x hx ↦ ?_⟩
        by_cases hεe : ε = e
        · subst hεe
          have hx' : x ∈ (b₁.1 ∪ b₂.1)ᶜ := by simpa [H] using hx
          have hb1 : x ∈ b₁.1ᶜ := fun hx1 ↦ hx' (Or.inl hx1)
          simpa [H] using hb1
        · have hx' : x ∈ φ.val.approx ⟨ε, fiber_mem_domain φ hε⟩ := by simpa [H, hεe] using hx
          simpa [H, hεe] using hx'
      · change InformationAlgebra.infoLe _ _
        rw [softSet_infoLe_iff]
        refine ⟨Subset.rfl, fun ε hε x hx ↦ ?_⟩
        by_cases hεe : ε = e
        · subst hεe
          have hx' : x ∈ (b₁.1 ∪ b₂.1)ᶜ := by simpa [H] using hx
          have hb2 : x ∈ b₂.1ᶜ := fun hx2 ↦ hx' (Or.inr hx2)
          simpa [H] using hb2
        · have hx' : x ∈ φ.val.approx ⟨ε, fiber_mem_domain φ hε⟩ := by simpa [H, hεe] using hx
          simpa [H, hεe] using hx'
    have hℋlub : IsLUB ℋ φ := by
      constructor
      · rintro _ ⟨b, rfl⟩
        change InformationAlgebra.infoLe _ _
        rw [softSet_infoLe_iff]
        refine ⟨fun ε hε ↦ fiber_mem_domain φ hε, fun ε hε x hx ↦ ?_⟩
        by_cases hεe : ε = e
        · subst hεe
          have hxb : x ∉ b.1 := fun hxb ↦ b.2.2 hxb hx
          simpa [H] using hxb
        · simpa [H, hεe] using hx
      · intro ψ hψ
        change InformationAlgebra.infoLe _ _
        rw [softSet_infoLe_iff]
        refine ⟨fun ε hε ↦ fiber_mem_domain ψ (mem_of_fiber_domain φ hε), fun ε hε x hx ↦ ?_⟩
        by_cases hεe : ε = e
        · subst hεe
          by_contra hxnot
          have hmemB : ({x} : Set U) ∈ B :=
            ⟨Set.finite_singleton x, Set.singleton_subset_iff.mpr hxnot⟩
          have hHψ : InformationAlgebra.infoLe (H ⟨{x}, hmemB⟩).val ψ.val :=
            hψ ⟨⟨{x}, hmemB⟩, rfl⟩
          rw [softSet_infoLe_iff] at hHψ
          have hεH : ε ∈ (H ⟨{x}, hmemB⟩).val.domain := mem_of_fiber_domain φ he
          have hxH := hHψ.2 ε hεH hx
          simp [H] at hxH
        · have hb0 : (∅ : Set U) ∈ B := ⟨Set.finite_empty, Set.empty_subset _⟩
          have hHψ : InformationAlgebra.infoLe (H ⟨∅, hb0⟩).val ψ.val :=
            hψ ⟨⟨∅, hb0⟩, rfl⟩
          rw [softSet_infoLe_iff] at hHψ
          have hεH : ε ∈ (H ⟨∅, hb0⟩).val.domain := mem_of_fiber_domain φ hε
          have hxH := hHψ.2 ε hεH hx
          have hx' : x ∈ φ.val.approx ⟨ε, hε⟩ := by simpa [H, hεe] using hxH
          exact hx'
    obtain ⟨ψ, ⟨b, rfl⟩, hφψ⟩ := hwb φ hℋne hℋdir hℋlub le_rfl
    change InformationAlgebra.infoLe φ.val (H b).val at hφψ
    rw [softSet_infoLe_iff] at hφψ
    have hsub : (φ.val.approx ⟨e, he⟩)ᶜ ⊆ b.1 := by
      intro x hx
      by_contra hxb
      have hxH : x ∈ (H b).val.approx ⟨e, mem_of_fiber_domain φ he⟩ := by
        simpa [H] using hxb
      exact hx (hφψ.2 e he hxH)
    exact b.2.1.subset hsub
  · intro hcofin 𝒢 u h𝒢ne h𝒢dir h𝒢lub hφu
    let _ : CompleteLattice (InformationAlgebra.Fiber (Set.SoftSet U E) A) :=
      fiberCompleteLattice A
    have hu_eq : u = sSup 𝒢 := isLUB_iff_sSup_eq.mp h𝒢lub |>.symm
    have he_choice : ∀ (e : E) (he : e ∈ φ.val.domain),
        ∃ g ∈ 𝒢,
          g.val.approx ⟨e, fiber_mem_domain g (mem_of_fiber_domain φ he)⟩ ⊆
            φ.val.approx ⟨e, he⟩ := by
      intro e he
      have hx_exists : ∀ x ∈ (φ.val.approx ⟨e, he⟩)ᶜ,
          ∃ g ∈ 𝒢, x ∉ g.val.approx ⟨e, fiber_mem_domain g (mem_of_fiber_domain φ he)⟩ := by
        intro x hx
        by_contra hforall
        push Not at hforall
        have hesSup : e ∈ (sSup 𝒢).val.domain := mem_of_fiber_domain φ he
        have hxsSup : x ∈ (sSup 𝒢).val.approx ⟨e, hesSup⟩ := by
          rw [mem_approx_sSup_fiber]
          exact hforall
        have hxu : x ∈ u.val.approx ⟨e, fiber_mem_domain u (mem_of_fiber_domain φ he)⟩ := by
          rw [hu_eq]
          exact hxsSup
        change InformationAlgebra.infoLe φ.val u.val at hφu
        rw [softSet_infoLe_iff] at hφu
        exact hx (hφu.2 e he hxu)
      choose gx hgx using hx_exists
      let Sx : Finset (InformationAlgebra.Fiber (Set.SoftSet U E) A) :=
        ((hcofin e he).toFinset).attach.image fun x ↦ gx x.1 ((hcofin e he).mem_toFinset.mp x.2)
      have hSx_sub : (Sx : Set (InformationAlgebra.Fiber (Set.SoftSet U E) A)) ⊆ 𝒢 := by
        rintro g hg
        rw [Finset.mem_coe, Finset.mem_image] at hg
        rcases hg with ⟨x, _, rfl⟩
        exact (hgx x.1 ((hcofin e he).mem_toFinset.mp x.2)).1
      obtain ⟨ge, hge𝒢, hge_ub⟩ := directedOn_finset_upper_bound h𝒢ne h𝒢dir Sx hSx_sub
      obtain ⟨g₀, hg₀⟩ := h𝒢ne
      by_cases hSx_ne : Sx.Nonempty
      · refine ⟨ge, hge𝒢, fun x hxg ↦ ?_⟩
        by_contra hxnot
        have hxmem : x ∈ (hcofin e he).toFinset := (hcofin e he).mem_toFinset.mpr hxnot
        have hgx_mem : gx x hxnot ∈ Sx := by
          rw [Finset.mem_image]
          exact ⟨⟨x, hxmem⟩, Finset.mem_attach _ _, rfl⟩
        have hle : gx x hxnot ≤ ge := hge_ub _ hgx_mem
        change InformationAlgebra.infoLe _ _ at hle
        rw [softSet_infoLe_iff] at hle
        have h1 : x ∈ (gx x hxnot).val.approx
            ⟨e, fiber_mem_domain (gx x hxnot) (mem_of_fiber_domain φ he)⟩ :=
          hle.2 e (fiber_mem_domain (gx x hxnot) (mem_of_fiber_domain φ he)) hxg
        exact (hgx x hxnot).2 h1
      · refine ⟨g₀, hg₀, fun x hxg ↦ ?_⟩
        by_contra hxnot
        have hxmem : x ∈ (hcofin e he).toFinset := (hcofin e he).mem_toFinset.mpr hxnot
        exact hSx_ne ⟨gx x hxnot, Finset.mem_image.mpr ⟨⟨x, hxmem⟩, Finset.mem_attach _ _, rfl⟩⟩
    choose g_e hg_e using he_choice
    let SA : Finset (InformationAlgebra.Fiber (Set.SoftSet U E) A) :=
      hAfin.toFinset.attach.image fun e ↦
        g_e e.1 (fiber_mem_domain φ (hAfin.mem_toFinset.mp e.2))
    have hSA_sub : (SA : Set (InformationAlgebra.Fiber (Set.SoftSet U E) A)) ⊆ 𝒢 := by
      rintro g hg
      rw [Finset.mem_coe, Finset.mem_image] at hg
      rcases hg with ⟨e, _, rfl⟩
      exact (hg_e e.1 (fiber_mem_domain φ (hAfin.mem_toFinset.mp e.2))).1
    obtain ⟨gmax, hgmax𝒢, hgmax_ub⟩ := directedOn_finset_upper_bound h𝒢ne h𝒢dir SA hSA_sub
    refine ⟨gmax, hgmax𝒢, ?_⟩
    change InformationAlgebra.infoLe φ.val gmax.val
    rw [softSet_infoLe_iff]
    refine ⟨fun e he ↦ fiber_mem_domain gmax (mem_of_fiber_domain φ he), fun e he x hxgmax ↦ ?_⟩
    have heA : e ∈ hAfin.toFinset := hAfin.mem_toFinset.mpr (mem_of_fiber_domain φ he)
    have hge_mem : g_e e he ∈ SA := by
      rw [Finset.mem_image]
      exact ⟨⟨e, heA⟩, Finset.mem_attach _ _, rfl⟩
    have hle : g_e e he ≤ gmax := hgmax_ub _ hge_mem
    change InformationAlgebra.infoLe _ _ at hle
    rw [softSet_infoLe_iff] at hle
    have hxge := hle.2 e (fiber_mem_domain (g_e e he) (mem_of_fiber_domain φ he)) hxgmax
    exact (hg_e e he).2 hxge

end ArbitrarySuprema

end Papers.arxiv_1201_2980

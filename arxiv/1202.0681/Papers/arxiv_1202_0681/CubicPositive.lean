module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan,
"On maximum matchings in almost regular graphs", arXiv:1202.0681 (v1),
https://arxiv.org/abs/1202.0681v1. Original paper copyright (c) 2012 Petros A. Petrosyan,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1202_0681.Defs

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Maximum Matchings in Cubic and Subquadratic Multigraphs

This module establishes the positive low-degree matching theorems for Petros A. Petrosyan,
*"On maximum matchings in almost regular graphs"* (`arXiv:1202.0681v1`):
1. Every finite loopless multigraph with `maxDegree G ≤ 2` (and hence every `2`-regular multigraph)
   satisfies `AlmostRegularMatchingProperty G` via any maximum matching.
2. Every finite loopless `3`-regular (cubic) multigraph satisfies `AlmostRegularMatchingProperty G`,
   proved via Tutte's `1`-factor theorem, Hall's marriage theorem, a Gallai–Edmonds near-perfect
   barrier, and a `3`-regular edge double-count, plus the `3 ≤ minDegree G ∧ maxDegree G ≤ 3` case.

## Main declarations

In `namespace Papers.arxiv_1202_0681`:
* `almostRegularMatchingProperty_of_maxDegree_le_two`,
  `almostRegularMatchingProperty_of_isRegularOfDegree_two`.
* `almostRegularMatchingProperty_of_isRegularOfDegree_three`,
  `almostRegularMatchingProperty_of_minDegree_ge_three_maxDegree_le_three`.

## Source correspondence

Source file: `Newnote.tex` (`arXiv:1202.0681v1`):
* `\label{mycorollary1}` (`Newnote.tex`, lines 139–142):
  `Papers.arxiv_1202_0681.almostRegularMatchingProperty_of_isRegularOfDegree_three`.
* `\label{mytheorem1}` & Abstract (`Newnote.tex`, lines 98–102, 133–137):
  `almostRegularMatchingProperty_of_minDegree_ge_three_maxDegree_le_three`,
  `almostRegularMatchingProperty_of_maxDegree_le_two`.

## Formalization Notes

* `\label{mytheorem1}` (`Newnote.tex`, lines 98–102, 133–137; `arXiv:1202.0681v1`): the literal
  condition `2 ≤ δ(G) ≤ Δ(G) ≤ 3` fails for `δ(G) = 2`, `Δ(G) = 3` even on finite, simple,
  connected `(3, 2)`-biregular bipartite graphs
  (`Papers.arxiv_1202_0681.subcubicCounterexampleGraph` in
  `Papers/arxiv_1202_0681/ConjectureRefutations.lean`, `README.md#formalization-notes`). Both
  pure-degree endpoints and `\label{mycorollary1}` hold unconditionally.
-/

public section

universe u v

namespace Papers.arxiv_1202_0681

open Set Finset
open scoped Graph Sym2

/-! ### Subquadratic Maximum Degree (`maxDegree G ≤ 2`) and `2`-Regular Multigraphs -/

section MaxDegreeLeTwo

/-- Every finite loopless multigraph with `maxDegree G ≤ 2` satisfies
`AlmostRegularMatchingProperty`: every maximum matching of `G` has common-neighbor-free unsaturated
vertices. -/
theorem almostRegularMatchingProperty_of_maxDegree_le_two
    {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hmax : maxDegree G ≤ 2) : AlmostRegularMatchingProperty G := by
  obtain ⟨M, hM⟩ := exists_isMaximumMatching G
  rw [almostRegularMatchingProperty_def]; refine ⟨M, hM, ?_⟩
  rw [unsaturatedCommonNeighborFree_def]; intro u hu v hv huv hcommon
  rw [hasCommonNeighbor_def] at hcommon; obtain ⟨w, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hcommon
  have hwV : w ∈ V(G) := he₁.right_mem
  have huw : u ≠ w := fun h ↦ G.not_isLoopAt e₁ w (h ▸ he₁)
  obtain ⟨e₃, he₃M, he₃w⟩ : ∃ e₃ ∈ M, G.Inc e₃.1 w := by
    by_contra hnot
    exact not_adj_of_mem_unsaturatedVerts hM hu (mem_unsaturatedVerts_iff.mpr ⟨hwV, hnot⟩) huw
      ⟨e₁, he₁⟩
  have he₁₂ : e₁ ≠ e₂ := fun h ↦ by
    rcases G.eq_or_eq_of_isLink_of_isLink he₁ (h ▸ he₂) with rfl | rfl; exacts [huv rfl, huw rfl]
  have he₁₃ : e₁ ≠ e₃.1 := fun h ↦ (mem_unsaturatedVerts_iff.mp hu).2 ⟨e₃, he₃M, h ▸ he₁.inc_left⟩
  have he₂₃ : e₂ ≠ e₃.1 := fun h ↦ (mem_unsaturatedVerts_iff.mp hv).2 ⟨e₃, he₃M, h ▸ he₂.inc_left⟩
  have hsub : ({e₁, e₂, e₃.1} : Set β) ⊆ G.incidenceSet w := by
    rintro e (rfl | rfl | rfl); exacts [he₁.inc_right, he₂.inc_right, he₃w]
  have hdeg3 : 3 ≤ G.degree w := by
    rw [G.degree_eq_incidenceCount, Graph.incidenceCount_def,
      show (3 : ℕ) = ({e₁, e₂, e₃.1} : Set β).ncard by
        rw [Set.ncard_insert_of_notMem (by simp [he₁₂, he₁₃]),
          Set.ncard_insert_of_notMem (by simp [he₂₃]), Set.ncard_singleton]]
    exact Set.ncard_le_ncard hsub (G.finite_incidenceSet w)
  exact absurd ((degree_le_maxDegree (Set.toFinite V(G)) hwV).trans hmax) (by omega)

/-- Every finite loopless `2`-regular multigraph satisfies `AlmostRegularMatchingProperty`. -/
theorem almostRegularMatchingProperty_of_isRegularOfDegree_two
    {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hreg : G.IsRegularOfDegree 2) : AlmostRegularMatchingProperty G := by
  by_cases hV : V(G).Nonempty
  · exact almostRegularMatchingProperty_of_maxDegree_le_two G
      (maxDegree_eq_of_isRegularOfDegree hV hreg).le
  · rw [Set.not_nonempty_iff_eq_empty] at hV
    exact almostRegularMatchingProperty_of_maxDegree_le_two G (by simp [maxDegree_def, hV])
end MaxDegreeLeTwo

/-! ### Gallai–Edmonds Near-Perfect Barrier on Finite Simple Graphs -/

section SimpleGraphBarrier
private lemma reachable_induce_of_clopen {V₀ : Type*} {H₀ : SimpleGraph V₀} {K S : Finset V₀}
    (hclopen : ∀ x ∈ K, ∀ y ∈ S, H₀.Adj x y → y ∈ K)
    {u v : ↑(S : Set V₀)} (hp : (H₀.induce (S : Set V₀)).Reachable u v) (hu : u.1 ∈ K) :
    ∃ hv : v.1 ∈ K, (H₀.induce (K : Set V₀)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  obtain ⟨p⟩ := hp; induction p with
  | nil => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
  | @cons a b _ hab _ ih =>
    have hb : b.1 ∈ K := hclopen a.1 hu b.1 b.2 hab; obtain ⟨hc, hreach⟩ := ih hb
    have habK : (H₀.induce (K : Set V₀)).Adj ⟨a.1, hu⟩ ⟨b.1, hb⟩ := hab
    exact ⟨hc, habK.reachable.trans hreach⟩
private lemma iso_ncard_oddComponents_eq {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  let eC : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
    ⟨SimpleGraph.ConnectedComponent.map φ.toHom, SimpleGraph.ConnectedComponent.map φ.symm.toHom,
      fun c ↦ c.ind fun _ ↦ by simp, fun c ↦ c.ind fun _ ↦ by simp⟩
  have hsupp : ∀ c : G₁.ConnectedComponent, (eC c).supp.ncard = c.supp.ncard := fun c ↦ by
    have himg : (eC c).supp = φ '' c.supp := by
      ext y; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
      refine ⟨fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
      · simpa [eC] using congrArg (SimpleGraph.ConnectedComponent.map φ.symm.toHom) hy
      · subst hxy; subst hx; simp [eC]
    rw [himg, Set.ncard_image_of_injective _ φ.injective]
  let eOdd : G₁.oddComponents ≃ G₂.oddComponents :=
    ⟨fun c ↦ ⟨eC c.1, by change Odd _; rw [hsupp]; exact c.2⟩,
      fun d ↦ ⟨eC.symm d.1, by
        change Odd _; have hs := hsupp (eC.symm d.1); rw [eC.apply_symm_apply] at hs
        rw [← hs]; exact d.2⟩,
      fun c ↦ Subtype.ext (eC.symm_apply_apply c.1), fun d ↦ Subtype.ext (eC.apply_symm_apply d.1)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr eOdd
section WithGraph
variable {V₀ : Type*} (H₀ : SimpleGraph V₀)
private noncomputable def indCompFinset (S : Finset V₀)
    (C : (H₀.induce (S : Set V₀)).ConnectedComponent) : Finset V₀ := by
  classical
  exact (S.attach.filter fun (x : ↥S) ↦
    (H₀.induce (S : Set V₀)).connectedComponentMk ⟨x.1, x.2⟩ = C).map
      ⟨Subtype.val, Subtype.val_injective⟩
private lemma mem_indCompFinset {S : Finset V₀}
    {C : (H₀.induce (S : Set V₀)).ConnectedComponent} {v : V₀} :
    v ∈ indCompFinset H₀ S C ↔
      ∃ hv : v ∈ S, (H₀.induce (S : Set V₀)).connectedComponentMk ⟨v, hv⟩ = C := by
  classical
  unfold indCompFinset; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨_, hv, hC, rfl⟩ ↦ ⟨hv, hC⟩, fun ⟨hv, hC⟩ ↦ ⟨v, hv, hC, rfl⟩⟩
private lemma indCompFinset_nonempty {S : Finset V₀}
    (C : (H₀.induce (S : Set V₀)).ConnectedComponent) : (indCompFinset H₀ S C).Nonempty := by
  obtain ⟨⟨v, hvS⟩, hvC⟩ := C.nonempty_supp
  exact ⟨v, (mem_indCompFinset H₀).mpr
    ⟨hvS, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hvC⟩⟩
private lemma indCompFinset_injective (S : Finset V₀) :
    Function.Injective (indCompFinset H₀ S) := fun C₁ _ h ↦ by
  obtain ⟨v, hv₁⟩ := indCompFinset_nonempty H₀ C₁
  exact ((mem_indCompFinset H₀).mp hv₁).2.symm.trans ((mem_indCompFinset H₀).mp (h ▸ hv₁)).2
private lemma card_indCompFinset {S : Finset V₀}
    (C : (H₀.induce (S : Set V₀)).ConnectedComponent) :
    (indCompFinset H₀ S C).card = C.supp.ncard := by
  let e : ↑(indCompFinset H₀ S C) ≃ ↑C.supp :=
    ⟨fun x ↦ ⟨⟨x.1, ((mem_indCompFinset H₀).mp x.2).1⟩,
        (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr ((mem_indCompFinset H₀).mp x.2).2⟩,
      fun y ↦ ⟨y.1.1, (mem_indCompFinset H₀).mpr
        ⟨y.1.2, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp y.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e

variable [Finite V₀]

private noncomputable def comps (S : Finset V₀) : Finset (Finset V₀) := by
  classical
  let _ : Fintype (H₀.induce (S : Set V₀)).ConnectedComponent := Fintype.ofFinite _
  exact Finset.univ.image (indCompFinset H₀ S)
private noncomputable def oddComps (S : Finset V₀) : Finset (Finset V₀) :=
  (comps H₀ S).filter fun K ↦ Odd K.card
private noncomputable def evenComps (S : Finset V₀) : Finset (Finset V₀) :=
  (comps H₀ S).filter fun K ↦ Even K.card
private lemma mem_comps_image_iff {S K : Finset V₀} :
    K ∈ comps H₀ S ↔ ∃ C, indCompFinset H₀ S C = K := by
  classical
  let _ : Fintype (H₀.induce (S : Set V₀)).ConnectedComponent := Fintype.ofFinite _
  unfold comps; simp only [Finset.mem_image, Finset.mem_univ, true_and]
private lemma comps_subset {S K : Finset V₀} (hK : K ∈ comps H₀ S) : K ⊆ S := by
  obtain ⟨C, rfl⟩ := (mem_comps_image_iff H₀).mp hK
  exact fun _ hv ↦ ((mem_indCompFinset H₀).mp hv).1
private lemma comps_nonempty {S K : Finset V₀} (hK : K ∈ comps H₀ S) : K.Nonempty := by
  obtain ⟨C, rfl⟩ := (mem_comps_image_iff H₀).mp hK; exact indCompFinset_nonempty H₀ C
private lemma comps_clopen {S K : Finset V₀} (hK : K ∈ comps H₀ S)
    {x y : V₀} (hx : x ∈ K) (hy : y ∈ S) (hxy : H₀.Adj x y) : y ∈ K := by
  obtain ⟨C, rfl⟩ := (mem_comps_image_iff H₀).mp hK
  obtain ⟨hxS, hxC⟩ := (mem_indCompFinset H₀).mp hx
  have hadj : (H₀.induce (S : Set V₀)).Adj ⟨y, hy⟩ ⟨x, hxS⟩ := hxy.symm
  exact (mem_indCompFinset H₀).mpr
    ⟨hy, (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hxC⟩
private lemma comps_disjoint {S K₁ K₂ : Finset V₀}
    (h₁ : K₁ ∈ comps H₀ S) (h₂ : K₂ ∈ comps H₀ S) (hne : K₁ ≠ K₂) : Disjoint K₁ K₂ := by
  classical
  rw [Finset.disjoint_left]; intro v hv₁ hv₂
  obtain ⟨C₁, rfl⟩ := (mem_comps_image_iff H₀).mp h₁
  obtain ⟨C₂, rfl⟩ := (mem_comps_image_iff H₀).mp h₂
  exact hne (congrArg (indCompFinset H₀ S)
    (((mem_indCompFinset H₀).mp hv₁).2.symm.trans ((mem_indCompFinset H₀).mp hv₂).2))
private lemma disjoint_of_oddComps_evenComps {S K E : Finset V₀}
    (hK : K ∈ oddComps H₀ S) (hE : E ∈ evenComps H₀ S) : Disjoint K E := by
  obtain ⟨hKc, hKo⟩ := Finset.mem_filter.mp hK; obtain ⟨hEc, hEe⟩ := Finset.mem_filter.mp hE
  exact comps_disjoint H₀ hKc hEc fun h ↦ (Nat.not_even_iff_odd.mpr hKo) (h ▸ hEe)
private lemma biUnion_comps [DecidableEq V₀] (S : Finset V₀) : (comps H₀ S).biUnion id = S := by
  ext v; simp only [Finset.mem_biUnion, id_eq]
  refine ⟨fun ⟨K, hK, hvK⟩ ↦ comps_subset H₀ hK hvK, fun hvS ↦ ?_⟩
  let C := (H₀.induce (S : Set V₀)).connectedComponentMk ⟨v, hvS⟩
  exact ⟨indCompFinset H₀ S C, (mem_comps_image_iff H₀).mpr ⟨C, rfl⟩,
    (mem_indCompFinset H₀).mpr ⟨hvS, rfl⟩⟩

private lemma mem_comps_iff {S K : Finset V₀} :
    K ∈ comps H₀ S ↔ K ⊆ S ∧ K.Nonempty ∧ (H₀.induce (K : Set V₀)).Connected ∧
      ∀ x ∈ K, ∀ y ∈ S, H₀.Adj x y → y ∈ K := by
  refine ⟨fun hK ↦ ⟨comps_subset H₀ hK, comps_nonempty H₀ hK, ?_,
    fun x hx y hy hxy ↦ comps_clopen H₀ hK hx hy hxy⟩, fun ⟨hKS, ⟨x₀, hx₀⟩, hconn, hcl⟩ ↦ ?_⟩
  · obtain ⟨v₀, hv₀⟩ := comps_nonempty H₀ hK
    refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v₀, hv₀⟩⟩⟩
    obtain ⟨C, rfl⟩ := (mem_comps_image_iff H₀).mp hK
    exact (reachable_induce_of_clopen (fun x hx y hy hxy ↦ comps_clopen H₀ hK hx hy hxy)
      (SimpleGraph.ConnectedComponent.exact
        (((mem_indCompFinset H₀).mp a.2).2.trans ((mem_indCompFinset H₀).mp b.2).2.symm)) a.2).2
  · let C := (H₀.induce (S : Set V₀)).connectedComponentMk ⟨x₀, hKS hx₀⟩
    refine (mem_comps_image_iff H₀).mpr ⟨C, le_antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)⟩
    · exact (reachable_induce_of_clopen hcl
        (SimpleGraph.ConnectedComponent.exact ((mem_indCompFinset H₀).mp hv).2.symm) hx₀).1
    · let hom : H₀.induce (K : Set V₀) →g H₀.induce (S : Set V₀) :=
        ⟨fun z ↦ ⟨z.1, hKS z.2⟩, fun h ↦ h⟩
      exact (mem_indCompFinset H₀).mpr ⟨hKS hv,
        SimpleGraph.ConnectedComponent.sound ((hconn ⟨x₀, hx₀⟩ ⟨v, hv⟩).map hom).symm⟩

private lemma mem_comps_left_of_union [DecidableEq V₀] {S₁ S₂ K : Finset V₀}
    (hno : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ H₀.Adj x y) (hK : K ∈ comps H₀ (S₁ ∪ S₂))
    {x₀ : V₀} (hx₀ : x₀ ∈ K) (hx₁ : x₀ ∈ S₁) : K ∈ comps H₀ S₁ := by
  obtain ⟨hKsub, -, hKconn, hKcl⟩ := (mem_comps_iff H₀).mp hK
  have hKS₁ : K ⊆ S₁ := fun v hv ↦ by
    have hcl₁ : ∀ a ∈ K ∩ S₁, ∀ b ∈ K, H₀.Adj a b → b ∈ K ∩ S₁ := fun a ha b hb hab ↦ by
      rcases Finset.mem_union.mp (hKsub hb) with hb₁ | hb₂
      exacts [Finset.mem_inter.mpr ⟨hb, hb₁⟩, absurd hab (hno a (Finset.mem_inter.mp ha).2 b hb₂)]
    exact (Finset.mem_inter.mp (reachable_induce_of_clopen hcl₁ (hKconn ⟨x₀, hx₀⟩ ⟨v, hv⟩)
      (Finset.mem_inter.mpr ⟨hx₀, hx₁⟩)).1).2
  exact (mem_comps_iff H₀).mpr ⟨hKS₁, ⟨x₀, hx₀⟩, hKconn,
    fun x hx y hy hxy ↦ hKcl x hx y (Finset.mem_union_left _ hy) hxy⟩
private lemma comps_subset_union_left [DecidableEq V₀] {S₁ S₂ : Finset V₀}
    (hno : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ H₀.Adj x y) : comps H₀ S₁ ⊆ comps H₀ (S₁ ∪ S₂) := by
  intro K hK; obtain ⟨hKS₁, hKne, hKconn, hKcl⟩ := (mem_comps_iff H₀).mp hK
  refine (mem_comps_iff H₀).mpr ⟨hKS₁.trans Finset.subset_union_left, hKne, hKconn, ?_⟩
  intro x hx y hy hxy; rcases Finset.mem_union.mp hy with hy₁ | hy₂
  exacts [hKcl x hx y hy₁ hxy, absurd hxy (hno x (hKS₁ hx) y hy₂)]
private lemma oddComps_union_of_no_edges [DecidableEq V₀] {S₁ S₂ : Finset V₀}
    (hdisj : Disjoint S₁ S₂) (hno : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ H₀.Adj x y) :
    oddComps H₀ (S₁ ∪ S₂) = oddComps H₀ S₁ ∪ oddComps H₀ S₂ ∧
      Disjoint (oddComps H₀ S₁) (oddComps H₀ S₂) := by
  have hno' : ∀ x ∈ S₂, ∀ y ∈ S₁, ¬ H₀.Adj x y := fun x hx y hy h ↦ hno y hy x hx h.symm
  have heq : comps H₀ (S₁ ∪ S₂) = comps H₀ S₁ ∪ comps H₀ S₂ := by
    refine le_antisymm (fun K hK ↦ ?_) (Finset.union_subset (comps_subset_union_left H₀ hno)
      (Finset.union_comm S₁ S₂ ▸ comps_subset_union_left H₀ hno'))
    obtain ⟨x₀, hx₀⟩ := comps_nonempty H₀ hK
    rcases Finset.mem_union.mp (comps_subset H₀ hK hx₀) with hx₁ | hx₂
    exacts [Finset.mem_union_left _ (mem_comps_left_of_union H₀ hno hK hx₀ hx₁),
      Finset.mem_union_right _
        (mem_comps_left_of_union H₀ hno' (Finset.union_comm S₁ S₂ ▸ hK) hx₀ hx₂)]
  have hd : Disjoint (comps H₀ S₁) (comps H₀ S₂) := Finset.disjoint_left.mpr fun K h₁ h₂ ↦ by
    obtain ⟨v, hv⟩ := comps_nonempty H₀ h₁
    exact Finset.disjoint_left.mp hdisj (comps_subset H₀ h₁ hv) (comps_subset H₀ h₂ hv)
  exact ⟨by rw [oddComps, oddComps, oddComps, heq, Finset.filter_union],
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
private lemma comps_eq_singleton_of_connected {K : Finset V₀}
    (hKne : K.Nonempty) (hconn : (H₀.induce (K : Set V₀)).Connected) : comps H₀ K = {K} := by
  have hmem : K ∈ comps H₀ K :=
    (mem_comps_iff H₀).mpr ⟨Finset.Subset.rfl, hKne, hconn, fun _ _ _ hy _ ↦ hy⟩
  refine le_antisymm (fun K' hK' ↦ Finset.mem_singleton.mpr ?_)
    (Finset.singleton_subset_iff.mpr hmem)
  by_contra hne; obtain ⟨v, hv⟩ := comps_nonempty H₀ hK'
  exact Finset.disjoint_left.mp (comps_disjoint H₀ hK' hmem hne) hv (comps_subset H₀ hK' hv)
private lemma card_oddComps_eq_ncard_oddComponents (S : Finset V₀) :
    (oddComps H₀ S).card = (H₀.induce (S : Set V₀)).oddComponents.ncard := by
  classical
  let G_S := H₀.induce (S : Set V₀)
  let _ : Fintype G_S.ConnectedComponent := Fintype.ofFinite _
  let oddF := Finset.univ.filter fun C : G_S.ConnectedComponent ↦ Odd C.supp.ncard
  have himg : oddComps H₀ S = oddF.image (indCompFinset H₀ S) := by
    ext K; simp only [oddComps, Finset.mem_filter, mem_comps_image_iff, Finset.mem_image,
      Finset.mem_univ, true_and, oddF]
    exact ⟨fun ⟨⟨C, hCK⟩, hodd⟩ ↦ ⟨C, by rw [← card_indCompFinset H₀ C, hCK]; exact hodd, hCK⟩,
      fun ⟨C, hodd, hCK⟩ ↦ ⟨⟨C, hCK⟩, by rw [← hCK, card_indCompFinset H₀ C]; exact hodd⟩⟩
  rw [himg, Finset.card_image_of_injective _ (indCompFinset_injective H₀ S)]
  have hcoe : (oddF : Set G_S.ConnectedComponent) = G_S.oddComponents := by ext C; simp [oddF]
  rw [← hcoe, Set.ncard_coe_finset]
private lemma odd_card_oddComps_iff (S : Finset V₀) :
    Odd (oddComps H₀ S).card ↔ Odd S.card := by
  rw [card_oddComps_eq_ncard_oddComponents, SimpleGraph.odd_ncard_oddComponents,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]
private lemma comps_biUnion_of_subset [DecidableEq V₀] {S : Finset V₀} {𝒰 : Finset (Finset V₀)}
    (h𝒰 : 𝒰 ⊆ oddComps H₀ S) : oddComps H₀ (𝒰.biUnion id) = 𝒰 := by
  induction 𝒰 using Finset.induction with
  | empty =>
    rw [Finset.biUnion_empty]; refine Finset.eq_empty_of_forall_notMem fun K hK ↦ ?_
    obtain ⟨v, hv⟩ := comps_nonempty H₀ (Finset.mem_filter.mp hK).1
    exact Finset.notMem_empty v (comps_subset H₀ (Finset.mem_filter.mp hK).1 hv)
  | @insert K 𝒰' hKnot ih =>
    have hKodd : K ∈ oddComps H₀ S := h𝒰 (Finset.mem_insert_self K 𝒰')
    have hKcomp : K ∈ comps H₀ S := (Finset.mem_filter.mp hKodd).1
    have h𝒰'_sub : 𝒰' ⊆ oddComps H₀ S := (Finset.subset_insert K 𝒰').trans h𝒰
    have hdisj : Disjoint K (𝒰'.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun K' hK' ↦ comps_disjoint H₀ hKcomp
        (Finset.mem_filter.mp (h𝒰'_sub hK')).1 (fun h ↦ hKnot (h ▸ hK'))
    have hno : ∀ x ∈ K, ∀ y ∈ 𝒰'.biUnion id, ¬ H₀.Adj x y := fun x hx y hy hxy ↦ by
      obtain ⟨K', hK', hyK'⟩ := Finset.mem_biUnion.mp hy
      have hyS : y ∈ S := comps_subset H₀ (Finset.mem_filter.mp (h𝒰'_sub hK')).1 hyK'
      exact Finset.disjoint_left.mp hdisj (comps_clopen H₀ hKcomp hx hyS hxy) hy
    obtain ⟨hodds, -⟩ := oddComps_union_of_no_edges H₀ hdisj hno
    have hoddsK : oddComps H₀ K = {K} := by
      rw [oddComps, comps_eq_singleton_of_connected H₀ (comps_nonempty H₀ hKcomp)
          ((mem_comps_iff H₀).mp hKcomp).2.2.1,
        Finset.filter_true_of_mem
          (fun _ h ↦ Finset.mem_singleton.mp h ▸ (Finset.mem_filter.mp hKodd).2)]
    rw [Finset.biUnion_insert, id_eq, hodds, hoddsK, ih h𝒰'_sub, Finset.singleton_union]
end WithGraph

section BarrierProof

variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {H₀ : SimpleGraph V₀}

private noncomputable def barrierScore (H₀ : SimpleGraph V₀) (Z : Finset V₀) : ℕ :=
  ((oddComps H₀ (Finset.univ \ Z)).biUnion id).card * (Fintype.card V₀ + 1) + Z.card

private lemma notMem_of_mem_comps_sdiff {Z K : Finset V₀} (hK : K ∈ comps H₀ (Finset.univ \ Z))
    {v : V₀} (hv : v ∈ K) : v ∉ Z :=
  (Finset.mem_sdiff.mp (comps_subset H₀ hK hv)).2

private lemma near_perfect_tight_props {u₀ : V₀} {M₀ : H₀.Subgraph}
    (hM₀ : M₀.IsMatching) (hM₀_verts : M₀.verts = ({u₀}ᶜ : Set V₀)) :
    (∀ Z : Finset V₀, (oddComps H₀ (Finset.univ \ Z)).card ≤ Z.card + 1) ∧
    (oddComps H₀ (Finset.univ \ ∅)).card = (∅ : Finset V₀).card + 1 ∧
    (∀ Z : Finset V₀, (oddComps H₀ (Finset.univ \ Z)).card = Z.card + 1 →
      ∃ M_even : H₀.Subgraph, M_even.IsMatching ∧
        M_even.verts = (((evenComps H₀ (Finset.univ \ Z)).biUnion id : Finset V₀) : Set V₀)) := by
  have hex_exit : ∀ (Z : Finset V₀) {K : Finset V₀},
      K ∈ oddComps H₀ (Finset.univ \ Z) → u₀ ∉ K → ∃ x ∈ K, ∃ z ∈ Z, M₀.Adj x z := by
    intro Z K hKodd hu₀K; obtain ⟨hKcomp, hOdd⟩ := Finset.mem_filter.mp hKodd; by_contra! hno
    let SK : Set V₀ := (K : Set V₀)
    have hind : (M₀.induce SK).IsMatching := fun x hx ↦ by
      have hxK : x ∈ K := hx
      have hxM₀ : x ∈ M₀.verts := by
        rw [hM₀_verts]; exact fun h ↦ hu₀K (Set.mem_singleton_iff.mp h ▸ hxK)
      obtain ⟨w, hxw, hw_uniq⟩ := hM₀ hxM₀
      have hwK : w ∈ K := comps_clopen H₀ hKcomp hxK
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwZ ↦ hno x hxK w hwZ hxw⟩) (M₀.adj_sub hxw)
      exact ⟨w, ⟨hx, hwK, hxw⟩, fun y hy ↦ hw_uniq y hy.2.2⟩
    classical
    let _ : Fintype (M₀.induce SK).verts := Fintype.ofFinite _
    have heven := hind.even_card
    have hcard_eq : (M₀.induce SK).verts.toFinset.card = K.card := by
      rw [← Set.ncard_eq_toFinset_card', SimpleGraph.Subgraph.induce_verts, Set.ncard_coe_finset]
    exact (Nat.not_even_iff_odd.mpr hOdd) (hcard_eq ▸ heven)
  have hub_and_sat : ∀ Z : Finset V₀, (oddComps H₀ (Finset.univ \ Z)).card ≤ Z.card + 1 ∧
      ((oddComps H₀ (Finset.univ \ Z)).card = Z.card + 1 →
        ∃ M_even : H₀.Subgraph, M_even.IsMatching ∧
          M_even.verts = (((evenComps H₀ (Finset.univ \ Z)).biUnion id : Finset V₀) : Set V₀)) := by
    intro Z; let ℱ := (oddComps H₀ (Finset.univ \ Z)).filter fun K ↦ u₀ ∉ K
    let 𝒢 := (oddComps H₀ (Finset.univ \ Z)).filter fun K ↦ u₀ ∈ K
    have hsplit := (oddComps H₀ (Finset.univ \ Z)).card_filter_add_card_filter_not (fun K ↦ u₀ ∈ K)
    have h𝒢_le : 𝒢.card ≤ 1 := Finset.card_le_one.mpr fun K₁ h₁ K₂ h₂ ↦ by
      by_contra hne; exact Finset.disjoint_left.mp
        (comps_disjoint H₀ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 hne)
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    choose xK hxK zK hzKZ hMz using fun K : ℱ ↦
      hex_exit Z (Finset.mem_filter.mp K.2).1 (Finset.mem_filter.mp K.2).2
    let fZ : ℱ → ↥Z := fun K ↦ ⟨zK K, hzKZ K⟩
    have hfZ_inj : Function.Injective fZ := fun K₁ K₂ heq ↦ by
      have h₂ : M₀.Adj (zK K₁) (xK K₂) := by
        rw [show zK K₁ = zK K₂ from congrArg Subtype.val heq]; exact (hMz K₂).symm
      by_contra hne; exact Finset.disjoint_left.mp
        (comps_disjoint H₀ (Finset.mem_filter.mp (Finset.mem_filter.mp K₁.2).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp K₂.2).1).1 (Subtype.coe_ne_coe.mpr hne))
        (hxK K₁) (hM₀.eq_of_adj_left (hMz K₁).symm h₂ ▸ hxK K₂)
    have hℱ_le : ℱ.card ≤ Z.card := by simpa using Fintype.card_le_of_injective fZ hfZ_inj
    refine ⟨by change 𝒢.card + ℱ.card = _ at hsplit; omega, fun htight ↦ ?_⟩
    change 𝒢.card + ℱ.card = _ at hsplit
    have hfZ_surj := ((Fintype.bijective_iff_injective_and_card fZ).mpr
      ⟨hfZ_inj, by simp only [Fintype.card_coe]; omega⟩).surjective
    obtain ⟨Ku, hKu𝒢⟩ := Finset.card_eq_one.mp (by omega : 𝒢.card = 1)
    have hKu_mem : Ku ∈ 𝒢 := hKu𝒢.symm ▸ Finset.mem_singleton_self Ku
    let evenU : Finset V₀ := (evenComps H₀ (Finset.univ \ Z)).biUnion id
    refine ⟨M₀.induce (evenU : Set V₀), fun v hv ↦ ?_, rfl⟩
    obtain ⟨E, hEeven, hvE⟩ := Finset.mem_biUnion.mp (hv : v ∈ evenU)
    have hv_ne : v ≠ u₀ := fun h ↦ Finset.disjoint_left.mp
      (disjoint_of_oddComps_evenComps H₀ (Finset.mem_filter.mp hKu_mem).1 hEeven)
      (h ▸ (Finset.mem_filter.mp hKu_mem).2) hvE
    obtain ⟨w, hvw, hw_uniq⟩ := hM₀ (by rw [hM₀_verts]; exact hv_ne)
    have hw_not_Z : w ∉ Z := fun hwZ ↦ by
      obtain ⟨K, hKf⟩ := hfZ_surj ⟨w, hwZ⟩
      have h₂ : M₀.Adj w (xK K) := by
        rw [← show zK K = w from congrArg Subtype.val hKf]; exact (hMz K).symm
      exact Finset.disjoint_left.mp
        (disjoint_of_oddComps_evenComps H₀ (Finset.mem_filter.mp K.2).1 hEeven)
        (hM₀.eq_of_adj_left hvw.symm h₂ ▸ hxK K) hvE
    exact ⟨w, ⟨hv, Finset.mem_biUnion.mpr ⟨E, hEeven, comps_clopen H₀
      (Finset.mem_filter.mp hEeven).1 hvE (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not_Z⟩)
      (M₀.adj_sub hvw)⟩, hvw⟩, fun y hy ↦ hw_uniq y hy.2.2⟩
  refine ⟨fun Z ↦ (hub_and_sat Z).1, ?_, fun Z hZ ↦ (hub_and_sat Z).2 hZ⟩
  have hle := (hub_and_sat ∅).1
  have hOddV₀ : Odd (Finset.univ \ (∅ : Finset V₀)).card := by
    classical
    let _ : Fintype M₀.verts := Fintype.ofFinite _
    have hmcard : M₀.verts.toFinset.card = Fintype.card V₀ - 1 := by
      rw [← Set.ncard_eq_toFinset_card', hM₀_verts]
      have hadd := Set.ncard_add_ncard_compl ({u₀} : Set V₀)
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hadd; omega
    have hpos : 1 ≤ Fintype.card V₀ := Fintype.card_pos_iff.mpr ⟨u₀⟩
    obtain ⟨k, hk⟩ := hmcard ▸ hM₀.even_card
    rw [Finset.sdiff_empty, Finset.card_univ]; exact ⟨k, by omega⟩
  obtain ⟨m, hm⟩ := (odd_card_oddComps_iff H₀ (Finset.univ \ ∅)).mpr hOddV₀
  simp only [Finset.card_empty, zero_add] at hle ⊢; omega
private lemma factor_critical_of_min_tight
    (hub : ∀ Z : Finset V₀, (oddComps H₀ (Finset.univ \ Z)).card ≤ Z.card + 1)
    {Z : Finset V₀} (htight : (oddComps H₀ (Finset.univ \ Z)).card = Z.card + 1)
    (hmin : ∀ Z' : Finset V₀, (oddComps H₀ (Finset.univ \ Z')).card = Z'.card + 1 →
      barrierScore H₀ Z ≤ barrierScore H₀ Z')
    {K : Finset V₀} (hK : K ∈ oddComps H₀ (Finset.univ \ Z)) {b : V₀} (hb : b ∈ K) :
    ∃ M_K : H₀.Subgraph, M_K.IsMatching ∧ M_K.verts = ((K.erase b : Finset V₀) : Set V₀) := by
  let SKb : Set V₀ := ((K.erase b : Finset V₀) : Set V₀)
  let G_sub := H₀.induce SKb
  by_cases hPM : ∃ N : G_sub.Subgraph, N.IsPerfectMatching
  · obtain ⟨N, hN⟩ := hPM; let emb : G_sub →g H₀ := ⟨Subtype.val, fun h ↦ h⟩
    refine ⟨N.map emb, hN.1.map emb Subtype.val_injective, ?_⟩
    rw [SimpleGraph.Subgraph.map_verts, hN.2.verts_eq_univ, Set.image_univ]; exact Subtype.range_coe
  · push Not at hPM; obtain ⟨hKcomp, hKodd⟩ := Finset.mem_filter.mp hK
    obtain ⟨Y, hY⟩ := SimpleGraph.exists_isTutteViolator hPM (by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_erase_of_mem hb]
      obtain ⟨m, hm⟩ := hKodd; exact ⟨m, by omega⟩)
    classical
    let Y₀ : Finset V₀ := Y.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
    have hY₀_sub : Y₀ ⊆ K.erase b := fun v hv ↦ by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hv; exact y.2
    have hb_not_Y₀ : b ∉ Y₀ := fun hbY ↦ (Finset.mem_erase.mp (hY₀_sub hbY)).1 rfl
    let R : Finset V₀ := K \ insert b Y₀
    let φ : ((⊤ : G_sub.Subgraph).deleteVerts Y).coe ≃g H₀.induce (R : Set V₀) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp x.1.2).2, fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with hxb | hY₀; · exact (Finset.mem_erase.mp x.1.2).1 hxb
          · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_map.mp hY₀
            exact x.2.2 (Subtype.ext hy_eq ▸ Set.mem_toFinset.mp hy)⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_sdiff.mp y.2).2 (h ▸ Finset.mem_insert_self b Y₀),
            (Finset.mem_sdiff.mp y.2).1⟩⟩, ⟨trivial, fun hyY ↦ (Finset.mem_sdiff.mp y.2).2
              (Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨⟨y.1, _⟩, Set.mem_toFinset.mpr hyY, rfl⟩))⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x₁ x₂} ↦ by
          change H₀.Adj x₁.1.1 x₂.1.1 ↔ ((⊤ : G_sub.Subgraph).deleteVerts Y).Adj x₁.1 x₂.1
          rw [SimpleGraph.Subgraph.deleteVerts_adj]
          exact ⟨fun h ↦ ⟨trivial, x₁.2.2, trivial, x₂.2.2, h⟩, fun h ↦ h.2.2.2.2⟩ }
    have hR_gt : Y₀.card < (oddComps H₀ R).card := by
      rw [Finset.card_map, ← Set.ncard_eq_toFinset_card', card_oddComps_eq_ncard_oddComponents,
        ← iso_ncard_oddComponents_eq φ]; exact hY
    have hsub_ins : insert b Y₀ ⊆ K :=
      Finset.insert_subset_iff.mpr ⟨hb, hY₀_sub.trans (Finset.erase_subset b K)⟩
    have hle_K : Y₀.card + 1 ≤ K.card :=
      Finset.card_insert_of_notMem hb_not_Y₀ ▸ Finset.card_le_card hsub_ins
    have hR_parity : Odd (oddComps H₀ R).card ↔ Odd Y₀.card := by
      rw [odd_card_oddComps_iff, Finset.card_sdiff_of_subset hsub_ins,
        Finset.card_insert_of_notMem hb_not_Y₀]; obtain ⟨m, hm⟩ := hKodd
      exact ⟨fun ⟨q, _⟩ ↦ ⟨m - q - 1, by omega⟩, fun ⟨q, _⟩ ↦ ⟨m - q - 1, by omega⟩⟩
    have hR_ge : Y₀.card + 2 ≤ (oddComps H₀ R).card := by
      by_cases hpar : Odd Y₀.card
      · obtain ⟨a, ha⟩ := hpar; obtain ⟨c, hc⟩ := hR_parity.mpr ⟨a, ha⟩; omega
      · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hpar
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp (mt hR_parity.mp hpar); omega
    let Z' : Finset V₀ := Z ∪ insert b Y₀
    have hZ'_card : Z'.card = Z.card + Y₀.card + 1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hzZ hzI ↦
        notMem_of_mem_comps_sdiff hKcomp (hsub_ins hzI) hzZ),
        Finset.card_insert_of_notMem hb_not_Y₀]; omega
    let W₂ : Finset V₀ := (Finset.univ \ Z) \ K
    have hsplit_Z : Finset.univ \ Z = K ∪ W₂ :=
      (Finset.union_sdiff_of_subset (comps_subset H₀ hKcomp)).symm
    have hno_KW₂ : ∀ x ∈ K, ∀ y ∈ W₂, ¬ H₀.Adj x y := fun x hx y hy hxy ↦
      (Finset.mem_sdiff.mp hy).2 (comps_clopen H₀ hKcomp hx (Finset.mem_sdiff.mp hy).1 hxy)
    obtain ⟨hodds_Z, hdisj_odds_Z⟩ := oddComps_union_of_no_edges H₀ Finset.disjoint_sdiff hno_KW₂
    have hodds_K : oddComps H₀ K = {K} := by
      rw [oddComps, comps_eq_singleton_of_connected H₀ ⟨b, hb⟩ ((mem_comps_iff H₀).mp hKcomp).2.2.1,
        Finset.filter_true_of_mem (fun _ h ↦ Finset.mem_singleton.mp h ▸ hKodd)]
    have hW₂_card : (oddComps H₀ W₂).card = Z.card := by
      have hc : (oddComps H₀ (Finset.univ \ Z)).card =
          (oddComps H₀ K).card + (oddComps H₀ W₂).card := by
        rw [hsplit_Z, hodds_Z, Finset.card_union_of_disjoint hdisj_odds_Z]
      rw [htight, hodds_K, Finset.card_singleton] at hc; omega
    have hsplit_Z' : Finset.univ \ Z' = R ∪ W₂ := by
      ext v; simp only [Z', R, W₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
        not_or]
      refine ⟨fun ⟨hvZ, hvI⟩ ↦ ?_, fun hv ↦ ?_⟩
      · by_cases hvK : v ∈ K; exacts [.inl ⟨hvK, hvI⟩, .inr ⟨hvZ, hvK⟩]
      · rcases hv with ⟨hvK, hvI⟩ | ⟨hvZ, hvK⟩
        exacts [⟨notMem_of_mem_comps_sdiff hKcomp hvK, hvI⟩, ⟨hvZ, fun hvI ↦ hvK (hsub_ins hvI)⟩]
    obtain ⟨hodds_Z', hdisj_odds_Z'⟩ := oddComps_union_of_no_edges H₀
      (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset)
      (fun x hx y hy ↦ hno_KW₂ x (Finset.mem_sdiff.mp hx).1 y hy)
    have hZ'_card_odds : (oddComps H₀ (Finset.univ \ Z')).card =
        (oddComps H₀ R).card + (oddComps H₀ W₂).card := by
      rw [hsplit_Z', hodds_Z', Finset.card_union_of_disjoint hdisj_odds_Z']
    have hZ'_tight : (oddComps H₀ (Finset.univ \ Z')).card = Z'.card + 1 := by have := hub Z'; omega
    have hlt_union : ((oddComps H₀ (Finset.univ \ Z')).biUnion id).card <
        ((oddComps H₀ (Finset.univ \ Z)).biUnion id).card :=
      (Finset.card_le_card (s := (oddComps H₀ (Finset.univ \ Z')).biUnion id)
        (t := ((oddComps H₀ (Finset.univ \ Z)).biUnion id).erase b) fun v hv ↦ by
        rw [hsplit_Z', hodds_Z'] at hv; obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
        rcases Finset.mem_union.mp hC with hCR | hCW₂
        · have hvR := comps_subset H₀ (Finset.mem_filter.mp hCR).1 hvC
          exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hvR).2
            (h ▸ Finset.mem_insert_self b Y₀), Finset.mem_biUnion.mpr ⟨K, hK,
              (Finset.mem_sdiff.mp hvR).1⟩⟩
        · have hvW₂ := comps_subset H₀ (Finset.mem_filter.mp hCW₂).1 hvC
          have hCZ : C ∈ oddComps H₀ (Finset.univ \ Z) := by
            rw [hsplit_Z, hodds_Z]; exact Finset.mem_union_right _ hCW₂
          exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hvW₂).2 (h ▸ hb),
            Finset.mem_biUnion.mpr ⟨C, hCZ, hvC⟩⟩).trans_lt
        (Finset.card_erase_lt_of_mem (Finset.mem_biUnion.mpr ⟨K, hK, hb⟩))
    have hZ'_lt_N : Z'.card < Fintype.card V₀ + 1 := Nat.lt_succ_of_le (Finset.card_le_univ Z')
    have hmin_Z' := hmin Z' hZ'_tight; unfold barrierScore at hmin_Z'
    have hmul := Nat.mul_le_mul_right (Fintype.card V₀ + 1) hlt_union
    rw [Nat.succ_mul] at hmul; omega
private lemma hall_of_min_tight
    (hub : ∀ Z : Finset V₀, (oddComps H₀ (Finset.univ \ Z)).card ≤ Z.card + 1)
    {Z : Finset V₀} (htight : (oddComps H₀ (Finset.univ \ Z)).card = Z.card + 1)
    (hmin : ∀ Z' : Finset V₀, (oddComps H₀ (Finset.univ \ Z')).card = Z'.card + 1 →
      barrierScore H₀ Z ≤ barrierScore H₀ Z')
    (K₀ : Finset V₀) :
    ∃ (φ : ↥Z → Finset V₀) (r : ↥Z → V₀), Function.Injective φ ∧
      (∀ z : ↥Z, φ z ∈ (oddComps H₀ (Finset.univ \ Z)).erase K₀) ∧
      (∀ z : ↥Z, r z ∈ φ z ∧ H₀.Adj z.1 (r z)) := by
  classical
  let 𝒪' : Finset (Finset V₀) := (oddComps H₀ (Finset.univ \ Z)).erase K₀
  let t : ↥Z → Finset (Finset V₀) := fun z ↦ 𝒪'.filter fun K ↦ ∃ y ∈ K, H₀.Adj z.1 y
  have hHall : ∀ A : Finset ↥Z, A.card ≤ (A.biUnion t).card := fun A ↦ by
    by_cases hAne : A.Nonempty
    · by_contra! hlt
      let A₀ : Finset V₀ := A.map ⟨Subtype.val, Subtype.val_injective⟩
      have hA₀_sub : A₀ ⊆ Z := fun v hv ↦ by obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hv; exact z.2
      have hA₀_card : A₀.card = A.card := Finset.card_map _
      have hA₀_pos : 1 ≤ A₀.card := hA₀_card ▸ Finset.card_pos.mpr hAne
      let 𝒰 := (oddComps H₀ (Finset.univ \ Z)).filter fun K ↦ ∀ z ∈ A₀, ∀ y ∈ K, ¬ H₀.Adj z y
      have hdiff_sub : oddComps H₀ (Finset.univ \ Z) \ 𝒰 ⊆ insert K₀ (A.biUnion t) := fun K hK ↦ by
        rw [Finset.mem_sdiff, Finset.mem_filter] at hK; obtain ⟨hKodd, hnot⟩ := hK; push Not at hnot
        obtain ⟨z₀, hz₀A₀, y, hyK, hzy⟩ := hnot hKodd
        rcases eq_or_ne K K₀ with rfl | hKK₀; · exact Finset.mem_insert_self K _
        · obtain ⟨z, hzA, rfl⟩ := Finset.mem_map.mp hz₀A₀
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨z, hzA, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hKK₀, hKodd⟩, y, hyK, hzy⟩⟩)
      have hdiff_le : (oddComps H₀ (Finset.univ \ Z) \ 𝒰).card ≤ A₀.card :=
        (Finset.card_le_card hdiff_sub).trans ((Finset.card_insert_le _ _).trans (by omega))
      have h𝒰_sub : 𝒰 ⊆ oddComps H₀ (Finset.univ \ Z) := Finset.filter_subset _ _
      let Z' : Finset V₀ := Z \ A₀
      have hZ'_card : Z'.card = Z.card - A₀.card := Finset.card_sdiff_of_subset hA₀_sub
      have hZA_le : A₀.card ≤ Z.card := Finset.card_le_card hA₀_sub
      have h𝒰_card : Z'.card + 1 ≤ 𝒰.card := by
        have := Finset.card_sdiff_add_card_eq_card h𝒰_sub; omega
      let W₁ : Finset V₀ := 𝒰.biUnion id
      let W₂ : Finset V₀ := (Finset.univ \ Z') \ W₁
      have hW₁_sub : W₁ ⊆ Finset.univ \ Z' := fun v hv ↦ by
        obtain ⟨K, hK𝒰, hvK⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦
          notMem_of_mem_comps_sdiff (Finset.mem_filter.mp (h𝒰_sub hK𝒰)).1 hvK
            (Finset.mem_sdiff.mp h).1⟩
      have hsplit_Z' : Finset.univ \ Z' = W₁ ∪ W₂ := (Finset.union_sdiff_of_subset hW₁_sub).symm
      have hno_W : ∀ x ∈ W₁, ∀ y ∈ W₂, ¬ H₀.Adj x y := fun x hx y hy hxy ↦ by
        obtain ⟨K, hK𝒰, hxK⟩ := Finset.mem_biUnion.mp hx
        have hy_not_Z' : y ∉ Z' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
        by_cases hyZ : y ∈ Z
        · exact (Finset.mem_filter.mp hK𝒰).2 y
            (by by_contra hyA₀; exact hy_not_Z' (Finset.mem_sdiff.mpr ⟨hyZ, hyA₀⟩)) x hxK hxy.symm
        · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨K, hK𝒰,
            comps_clopen H₀ (Finset.mem_filter.mp (h𝒰_sub hK𝒰)).1 hxK
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyZ⟩) hxy⟩)
      obtain ⟨hodds_Z', hdisj_W⟩ := oddComps_union_of_no_edges H₀ Finset.disjoint_sdiff hno_W
      have hodds_W₁ : oddComps H₀ W₁ = 𝒰 := comps_biUnion_of_subset H₀ h𝒰_sub
      have hZ'_upper := hub Z'
      have hZ'_eq : (oddComps H₀ (Finset.univ \ Z')).card = 𝒰.card + (oddComps H₀ W₂).card := by
        rw [hsplit_Z', hodds_Z', Finset.card_union_of_disjoint hdisj_W, hodds_W₁]
      have hZ'_tight : (oddComps H₀ (Finset.univ \ Z')).card = Z'.card + 1 := by omega
      have hW₂_empty : oddComps H₀ W₂ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hodds_Z'_eq : oddComps H₀ (Finset.univ \ Z') = 𝒰 := by
        rw [hsplit_Z', hodds_Z', hodds_W₁, hW₂_empty, Finset.union_empty]
      have hunion_le : ((oddComps H₀ (Finset.univ \ Z')).biUnion id).card ≤
          ((oddComps H₀ (Finset.univ \ Z)).biUnion id).card :=
        hodds_Z'_eq ▸ Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left id h𝒰_sub)
      have hmin_Z' := hmin Z' hZ'_tight; unfold barrierScore at hmin_Z'
      have hmul := Nat.mul_le_mul_right (Fintype.card V₀ + 1) hunion_le; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  choose r hr_mem hr_adj using fun z : ↥Z ↦ (Finset.mem_filter.mp (hφ_mem z)).2
  exact ⟨φ, r, hφ_inj, fun z ↦ (Finset.mem_filter.mp (hφ_mem z)).1, fun z ↦ ⟨hr_mem z, hr_adj z⟩⟩
private lemma exists_gallai_edmonds_barrier {u₀ : V₀} {M₀ : H₀.Subgraph}
    (hM₀ : M₀.IsMatching) (hM₀_verts : M₀.verts = ({u₀}ᶜ : Set V₀)) :
    ∃ Z : Finset V₀, (oddComps H₀ (Finset.univ \ Z)).card = Z.card + 1 ∧
      ∀ K ∈ oddComps H₀ (Finset.univ \ Z), ∀ b ∈ K,
        ∃ N : H₀.Subgraph, N.IsMatching ∧ N.verts = ({b}ᶜ : Set V₀) := by
  classical
  obtain ⟨hub, hempty_tight, heven_sat⟩ := near_perfect_tight_props hM₀ hM₀_verts
  let tightSet := Finset.univ.filter fun Z : Finset V₀ ↦
    (oddComps H₀ (Finset.univ \ Z)).card = Z.card + 1
  obtain ⟨Z, hZ_mem, hZ_min⟩ := Finset.exists_min_image tightSet (barrierScore H₀)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, hempty_tight⟩⟩
  have htight : (oddComps H₀ (Finset.univ \ Z)).card = Z.card + 1 := (Finset.mem_filter.mp hZ_mem).2
  have hmin : ∀ Z' : Finset V₀, (oddComps H₀ (Finset.univ \ Z')).card = Z'.card + 1 →
      barrierScore H₀ Z ≤ barrierScore H₀ Z' :=
    fun Z' hZ' ↦ hZ_min Z' (Finset.mem_filter.mpr ⟨Finset.mem_univ Z', hZ'⟩)
  refine ⟨Z, htight, fun K₀ hK₀ b hb ↦ ?_⟩
  obtain ⟨M_even, hMeven, hMeven_v⟩ := heven_sat Z htight
  obtain ⟨M_K₀, hMK₀, hMK₀_v⟩ := factor_critical_of_min_tight hub htight hmin hK₀ hb
  obtain ⟨φ, r, hφ_inj, hφ_mem, hr⟩ := hall_of_min_tight hub htight hmin K₀
  have hφ_odd : ∀ z : ↥Z, φ z ∈ oddComps H₀ (Finset.univ \ Z) :=
    fun z ↦ Finset.erase_subset _ _ (hφ_mem z)
  have hφ_comp : ∀ z : ↥Z, φ z ∈ comps H₀ (Finset.univ \ Z) :=
    fun z ↦ (Finset.mem_filter.mp (hφ_odd z)).1
  choose M_z hMz hMz_v using fun z : ↥Z ↦
    factor_critical_of_min_tight hub htight hmin (hφ_odd z) (hr z).1
  let piece : ↥Z → H₀.Subgraph := fun z ↦ H₀.subgraphOfAdj (hr z).2 ⊔ M_z z
  have hpiece_verts : ∀ z : ↥Z, (piece z).verts = insert z.1 (φ z : Set V₀) := fun z ↦ by
    rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts, hMz_v z, Finset.coe_erase]
    ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      Finset.mem_coe]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (rfl | rfl) | ⟨hv, -⟩; exacts [.inl rfl, .inr (hr z).1, .inr hv]
    · rcases h with rfl | hv; · exact .inl (.inl rfl)
      · by_cases hvr : v = r z; exacts [.inl (.inr hvr), .inr ⟨hv, hvr⟩]
  have hpiece_match : ∀ z : ↥Z, (piece z).IsMatching := fun z ↦ by
    have hedge := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj (hr z).2
    refine hedge.sup (hMz z) ?_
    rw [hedge.support_eq_verts, (hMz z).support_eq_verts, SimpleGraph.subgraphOfAdj_verts,
      hMz_v z, Finset.coe_erase, Set.disjoint_left]
    intro v hv₁ hv₂; rcases Set.mem_insert_iff.mp hv₁ with rfl | hv₁
    exacts [notMem_of_mem_comps_sdiff (hφ_comp z) hv₂.1 z.2, hv₂.2 (Set.mem_singleton_iff.mp hv₁)]
  have hpiece_disj : Pairwise fun z₁ z₂ : ↥Z ↦ Disjoint (piece z₁).support (piece z₂).support := by
    intro z₁ z₂ hne; rw [(hpiece_match z₁).support_eq_verts, (hpiece_match z₂).support_eq_verts,
      hpiece_verts z₁, hpiece_verts z₂, Set.disjoint_left]
    intro v hv₁ hv₂
    rcases Set.mem_insert_iff.mp hv₁ with rfl | hv₁ <;>
      rcases Set.mem_insert_iff.mp hv₂ with h | hv₂
    exacts [hne (Subtype.ext h), notMem_of_mem_comps_sdiff (hφ_comp z₂) hv₂ z₁.2,
      notMem_of_mem_comps_sdiff (hφ_comp z₁) hv₁ (h ▸ z₂.2),
      Finset.disjoint_left.mp
        (comps_disjoint H₀ (hφ_comp z₁) (hφ_comp z₂) (hφ_inj.ne hne)) hv₁ hv₂]
  let M_Z : H₀.Subgraph := ⨆ z : ↥Z, piece z
  have hMZ_match : M_Z.IsMatching := SimpleGraph.Subgraph.IsMatching.iSup hpiece_match hpiece_disj
  have hMZ_verts : M_Z.verts = ⋃ z : ↥Z, insert z.1 (φ z : Set V₀) := by
    rw [SimpleGraph.Subgraph.verts_iSup]; exact Set.iUnion_congr hpiece_verts
  let φ' : ↥Z → ↥((oddComps H₀ (Finset.univ \ Z)).erase K₀) := fun z ↦ ⟨φ z, hφ_mem z⟩
  have hφ'_surj : Function.Surjective φ' := ((Fintype.bijective_iff_injective_and_card φ').mpr
    ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h),
      by simp only [Fintype.card_coe, Finset.card_erase_of_mem hK₀, htight]; omega⟩).surjective
  have hK₀_comp : K₀ ∈ comps H₀ (Finset.univ \ Z) := (Finset.mem_filter.mp hK₀).1
  have hModd_match : (M_Z ⊔ M_K₀).IsMatching := hMZ_match.sup hMK₀ (by
    rw [hMZ_match.support_eq_verts, hMK₀.support_eq_verts, hMZ_verts, hMK₀_v, Set.disjoint_left]
    rintro v hvZ hvK₀; obtain ⟨z, hvz⟩ := Set.mem_iUnion.mp hvZ
    have hvK₀' : v ∈ K₀ := (Finset.mem_erase.mp hvK₀).2
    rcases Set.mem_insert_iff.mp hvz with rfl | hvφ
    exacts [notMem_of_mem_comps_sdiff hK₀_comp hvK₀' z.2, Finset.disjoint_left.mp
      (comps_disjoint H₀ (hφ_comp z) hK₀_comp (Finset.mem_erase.mp (hφ_mem z)).1) hvφ hvK₀'])
  refine ⟨M_Z ⊔ M_K₀ ⊔ M_even, hModd_match.sup hMeven (by
    rw [hModd_match.support_eq_verts, hMeven.support_eq_verts, SimpleGraph.Subgraph.verts_sup,
      hMZ_verts, hMK₀_v, hMeven_v, Set.disjoint_left]
    intro v hv_odd hv_ev; obtain ⟨E, hEeven, hvE⟩ := Finset.mem_biUnion.mp hv_ev
    rcases hv_odd with hvZ | hvK₀
    · obtain ⟨z, hvz⟩ := Set.mem_iUnion.mp hvZ; rcases Set.mem_insert_iff.mp hvz with rfl | hvφ
      exacts [notMem_of_mem_comps_sdiff (Finset.mem_filter.mp hEeven).1 hvE z.2,
        Finset.disjoint_left.mp (disjoint_of_oddComps_evenComps H₀ (hφ_odd z) hEeven) hvφ hvE]
    · exact Finset.disjoint_left.mp (disjoint_of_oddComps_evenComps H₀ hK₀ hEeven)
        (Finset.mem_erase.mp hvK₀).2 hvE), ?_⟩
  rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.verts_sup, hMZ_verts, hMK₀_v, hMeven_v]
  ext v; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff, Finset.mem_coe,
    Finset.mem_erase, Finset.mem_biUnion, id_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hvb ↦ ?_⟩
  · rintro ((⟨z, rfl | hvφ⟩ | ⟨hvb, -⟩) | ⟨E, hE, hvE⟩)
    · exact fun h ↦ notMem_of_mem_comps_sdiff hK₀_comp (h ▸ hb) z.2
    · rintro rfl; exact Finset.disjoint_left.mp
        (comps_disjoint H₀ (hφ_comp z) hK₀_comp (Finset.mem_erase.mp (hφ_mem z)).1) hvφ hb
    · exact hvb
    · rintro rfl; exact Finset.disjoint_left.mp (disjoint_of_oddComps_evenComps H₀ hK₀ hE) hb hvE
  · by_cases hvZ : v ∈ Z; · exact .inl (.inl ⟨⟨v, hvZ⟩, .inl rfl⟩)
    · obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp (by
        rw [biUnion_comps]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvZ⟩ :
        v ∈ (comps H₀ (Finset.univ \ Z)).biUnion id)
      by_cases hCeven : Even C.card; · exact .inr ⟨C, Finset.mem_filter.mpr ⟨hC, hCeven⟩, hvC⟩
      · have hCodd : C ∈ oddComps H₀ (Finset.univ \ Z) :=
          Finset.mem_filter.mpr ⟨hC, Nat.not_even_iff_odd.mp hCeven⟩
        rcases eq_or_ne C K₀ with rfl | hCK₀; · exact .inl (.inr ⟨hvb, hvC⟩)
        · obtain ⟨z, hz⟩ := hφ'_surj ⟨C, Finset.mem_erase.mpr ⟨hCK₀, hCodd⟩⟩
          have hφz : φ z = C := congrArg Subtype.val hz
          exact .inl (.inl ⟨z, .inr (hφz ▸ hvC)⟩)
end BarrierProof
end SimpleGraphBarrier

/-! ### Cubic Multigraphs (`IsRegularOfDegree 3`) and Repaired Subcubic Bound -/

section CubicTheorem

private lemma lift_simpleGraph_matching {α : Type u} {β : Type v} (G : Graph α β)
    [G.Loopless] [Finite V(G)] {N : G.toSimpleGraph.Subgraph} (hN : N.IsMatching) :
    ∃ M : Set E(G), G.IsMatching M ∧ G.matchingSupport M = Subtype.val '' N.verts ∧
      2 * M.ncard = N.verts.ncard := by
  have hadj : ∀ p : N.edgeSet, G.Adj p.1.out.1.1 p.1.out.2.1 := fun p ↦
    (G.toSimpleGraph_adj_iff _ _).mp (N.adj_sub (by
      rw [← SimpleGraph.Subgraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact p.2))
  choose eFun heFun using hadj; let f : N.edgeSet → E(G) := fun p ↦ ⟨eFun p, (heFun p).edge_mem⟩
  have hinc_iff : ∀ (p : N.edgeSet) (x : V(G)),
      G.Inc (f p).1 x.1 ↔ x ∈ (p.1 : Sym2 V(G)) := fun p x ↦ by
    rw [← Sym2.mk_fst_out_snd_out p.1, Sym2.mem_iff]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx.eq_or_eq_of_isLink (heFun p) with h | h
      exacts [.inl (Subtype.ext h), .inr (Subtype.ext h)]
    · rcases hx with rfl | rfl; exacts [(heFun p).inc_left, (heFun p).inc_right]
  have hdisj : ∀ {p₁ p₂ : N.edgeSet} {w : α},
      G.Inc (f p₁).1 w → G.Inc (f p₂).1 w → p₁ = p₂ := fun {p₁ p₂ w} h₁ h₂ ↦ by
    let vw : V(G) := ⟨w, h₁.vertex_mem⟩
    obtain ⟨z₁, hz₁⟩ := Sym2.mem_iff_exists.mp ((hinc_iff p₁ vw).mp h₁)
    obtain ⟨z₂, hz₂⟩ := Sym2.mem_iff_exists.mp ((hinc_iff p₂ vw).mp h₂)
    exact Subtype.ext (hz₁.trans (hN.eq_of_adj_left
      (by rw [← SimpleGraph.Subgraph.mem_edgeSet, ← hz₁]; exact p₁.2)
      (by rw [← SimpleGraph.Subgraph.mem_edgeSet, ← hz₂]; exact p₂.2) ▸ hz₂.symm))
  have hM : G.IsMatching (Set.range f) := Graph.isMatching_def.mpr
    ⟨fun e _ x hloop ↦ G.not_isLoopAt e.1 x hloop, by
      rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne x ⟨h₁, h₂⟩; exact hne (congrArg f (hdisj h₁ h₂))⟩
  have hsupp : G.matchingSupport (Set.range f) = Subtype.val '' N.verts := by
    ext w; simp only [Graph.mem_matchingSupport, Set.mem_range, exists_exists_eq_and, Set.mem_image]
    refine ⟨fun ⟨p, hw⟩ ↦ ⟨⟨w, hw.vertex_mem⟩,
      SimpleGraph.Subgraph.mem_verts_of_mem_edge p.2 ((hinc_iff p ⟨w, hw.vertex_mem⟩).mp hw), rfl⟩,
      fun ⟨x, hxN, hw⟩ ↦ ?_⟩
    rw [hN.verts_eq_biUnion_edgeSet] at hxN; obtain ⟨e, heN, hxe⟩ := Set.mem_iUnion₂.mp hxN
    exact ⟨⟨e, heN⟩, hw ▸ (hinc_iff ⟨e, heN⟩ x).mpr hxe⟩
  exact ⟨Set.range f, hM, hsupp, by rw [← ncard_matchingSupport_eq_two_mul hM (Set.toFinite _),
    hsupp, Set.ncard_image_of_injective _ Subtype.val_injective]⟩
private lemma card_filter_inc_eq_of_isRegularOfDegree {α : Type u} {β : Type v}
    {G : Graph α β} [G.Loopless] [Fintype E(G)] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (v : V(G)) [DecidablePred fun e : E(G) ↦ G.Inc e.1 v.1] :
    (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1).card = d := by
  have heq : (Subtype.val '' ((Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1) : Set E(G))) =
      G.incidenceSet v.1 := by
    ext e_val; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Graph.mem_incidenceSet]
    exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ he, fun he ↦ ⟨⟨e_val, he.edge_mem⟩, he, rfl⟩⟩
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    heq, ← Graph.incidenceCount_def, ← G.degree_eq_incidenceCount,
    degree_eq_of_isRegularOfDegree hreg v.2]

/-- Every finite loopless `3`-regular (cubic) multigraph contains a maximum matching whose
unsaturated vertices do not share a common neighbor. -/
theorem almostRegularMatchingProperty_of_isRegularOfDegree_three
    {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hreg : G.IsRegularOfDegree 3) : AlmostRegularMatchingProperty G := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G); let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let H : SimpleGraph V(G) := G.toSimpleGraph
  let unsatF : Set E(G) → Finset V(G) := fun M ↦
    Finset.univ.filter fun x : V(G) ↦ x.1 ∈ unsaturatedVerts G M
  let badness : Finset V(G) → ℕ := fun U ↦ ∑ w : V(G), ((U.filter fun u ↦ H.Adj w u).card - 1)
  have hbad_zero_iff : ∀ M : Set E(G),
      badness (unsatF M) = 0 ↔ UnsaturatedCommonNeighborFree G M := fun M ↦ by
    rw [unsaturatedCommonNeighborFree_def, Finset.sum_eq_zero_iff]
    simp only [Finset.mem_univ, forall_true_left, Nat.sub_eq_zero_iff_le, Finset.card_le_one,
      Finset.mem_filter, true_and, unsatF]
    refine ⟨fun h u hu v hv huv hcomm ↦ ?_, fun h w u ⟨hu, hwu⟩ v ⟨hv, hwv⟩ ↦ ?_⟩
    · rw [hasCommonNeighbor_def] at hcomm; obtain ⟨w, huw, hvw⟩ := hcomm
      let vw : V(G) := ⟨w, huw.right_mem⟩
      let vu : V(G) := ⟨u, unsaturatedVerts_subset_vertexSet G M hu⟩
      let vv : V(G) := ⟨v, unsaturatedVerts_subset_vertexSet G M hv⟩
      exact huv (congrArg Subtype.val (h vw vu ⟨hu, (G.toSimpleGraph_adj_iff vw vu).mpr huw.symm⟩
        vv ⟨hv, (G.toSimpleGraph_adj_iff vw vv).mpr hvw.symm⟩))
    · by_contra hne; exact h u.1 hu v.1 hv (Subtype.coe_ne_coe.mpr hne)
        ((hasCommonNeighbor_def _ _ _).mpr ⟨w.1, ((G.toSimpleGraph_adj_iff w u).mp hwu).symm,
          ((G.toSimpleGraph_adj_iff w v).mp hwv).symm⟩)
  obtain ⟨M, hM, hM_min_eq⟩ := Nat.sInf_mem (s := {n | ∃ M, IsMaximumMatching G M ∧
    badness (unsatF M) = n}) (let ⟨M₀, hM₀⟩ := exists_isMaximumMatching G; ⟨_, M₀, hM₀, rfl⟩)
  have hM_min : ∀ M' : Set E(G), IsMaximumMatching G M' →
      badness (unsatF M) ≤ badness (unsatF M') :=
    fun M' hM' ↦ hM_min_eq ▸ Nat.sInf_le ⟨M', hM', rfl⟩
  by_cases hzero : badness (unsatF M) = 0
  · rw [almostRegularMatchingProperty_def]; exact ⟨M, hM, (hbad_zero_iff M).mp hzero⟩
  · exfalso
    obtain ⟨u₁_val, hu₁_unsat, u₂_val, hu₂_unsat, hu₁₂_ne, hcomm₀⟩ :=
      not_unsaturatedCommonNeighborFree_iff.mp (mt (hbad_zero_iff M).mpr hzero)
    rw [hasCommonNeighbor_def] at hcomm₀; obtain ⟨w₀_val, hu₁w₀, hu₂w₀⟩ := hcomm₀
    let U := unsatF M; let u₁ : V(G) := ⟨u₁_val, unsaturatedVerts_subset_vertexSet G M hu₁_unsat⟩
    let u₂ : V(G) := ⟨u₂_val, unsaturatedVerts_subset_vertexSet G M hu₂_unsat⟩
    let w₀ : V(G) := ⟨w₀_val, hu₁w₀.right_mem⟩; let U' : Finset V(G) := U.erase u₁
    have hu₁U : u₁ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁_unsat⟩
    have hu₂U : u₂ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, hu₂_unsat⟩
    have hu₁_not_U' : u₁ ∉ U' := Finset.notMem_erase u₁ U
    have hu₂_in_U' : u₂ ∈ U' :=
      Finset.mem_erase.mpr ⟨fun h ↦ hu₁₂_ne (congrArg Subtype.val h.symm), hu₂U⟩
    have hU_eq : insert u₁ U' = U := Finset.insert_erase hu₁U
    have hbad_formula : ∀ {b : V(G)}, b ∉ U' → badness (insert b U') =
        (∑ w : V(G), ((U'.filter fun u ↦ H.Adj w u).card - 1)) +
        (Finset.univ.filter fun w : V(G) ↦ H.Adj w b ∧ ∃ u' ∈ U', H.Adj w u').card := by
      intro b hbU'
      have hterm : ∀ w : V(G), ((insert b U').filter fun u ↦ H.Adj w u).card - 1 =
          ((U'.filter fun u ↦ H.Adj w u).card - 1) +
          (if H.Adj w b ∧ ∃ u' ∈ U', H.Adj w u' then 1 else 0) := fun w ↦ by
        let Fw := U'.filter fun u ↦ H.Adj w u
        have hbFw : b ∉ Fw := fun h ↦ hbU' (Finset.mem_filter.mp h).1
        have hex_iff : (∃ u' ∈ U', H.Adj w u') ↔ 1 ≤ Fw.card := by
          rw [Finset.one_le_card]
          exact ⟨fun ⟨u', hu', hwu'⟩ ↦ ⟨u', Finset.mem_filter.mpr ⟨hu', hwu'⟩⟩,
            fun ⟨u', hu'⟩ ↦ ⟨u', (Finset.mem_filter.mp hu').1, (Finset.mem_filter.mp hu').2⟩⟩
        rw [Finset.filter_insert]; by_cases hwb : H.Adj w b
        · simp only [hwb, ↓reduceIte, true_and]; rw [Finset.card_insert_of_notMem hbFw]
          change Fw.card + 1 - 1 = Fw.card - 1 + if ∃ u' ∈ U', H.Adj w u' then 1 else 0
          split_ifs with hex <;> [have hc := hex_iff.mp hex; have hc := mt hex_iff.mpr hex] <;>
            omega
        · simp only [hwb, ↓reduceIte, false_and, add_zero]
      simp only [badness, hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have hpos_u₁ : 1 ≤ (Finset.univ.filter fun w : V(G) ↦
        H.Adj w u₁ ∧ ∃ u' ∈ U', H.Adj w u').card :=
      Finset.one_le_card.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀,
        (G.toSimpleGraph_adj_iff w₀ u₁).mpr hu₁w₀.symm,
        u₂, hu₂_in_U', (G.toSimpleGraph_adj_iff w₀ u₂).mpr hu₂w₀.symm⟩⟩
    let V₀ := {x : V(G) // x ∉ U'}
    let H₀ : SimpleGraph V₀ := H.induce {x : V(G) | x ∉ U'}
    let u₀ : V₀ := ⟨u₁, hu₁_not_U'⟩
    let M₀ : H₀.Subgraph :=
      { verts := ({u₀}ᶜ : Set V₀), Adj := fun x y ↦ x ≠ y ∧ ∃ e ∈ M, G.IsLink e.1 x.1.1 y.1.1
        adj_sub := fun ⟨_, e, _, he⟩ ↦ (G.toSimpleGraph_adj_iff _ _).mpr ⟨e.1, he⟩
        edge_vert := fun {x _} ⟨_, e, heM, he⟩ hx_eq ↦ by
          have hx_u₁ : x.1.1 = u₁_val :=
            congrArg Subtype.val (congrArg Subtype.val (Set.mem_singleton_iff.mp hx_eq))
          rw [hx_u₁] at he; exact (mem_unsaturatedVerts_iff.mp hu₁_unsat).2 ⟨e, heM, he.inc_left⟩
        symm := ⟨fun _ _ ⟨hne, e, heM, he⟩ ↦ ⟨hne.symm, e, heM, he.symm⟩⟩ }
    have hM₀ : M₀.IsMatching := fun x hx ↦ by
      have hx_not_U : x.1 ∉ U := by
        rw [← hU_eq, Finset.mem_insert]; exact not_or.mpr ⟨fun h ↦ hx (Subtype.ext h), x.2⟩
      obtain ⟨e, heM, w_val, hew⟩ : ∃ e ∈ M, G.Inc e.1 x.1.1 := by
        by_contra hnot; exact hx_not_U (Finset.mem_filter.mpr
          ⟨Finset.mem_univ x.1, mem_unsaturatedVerts_iff.mpr ⟨x.1.2, hnot⟩⟩)
      let y : V₀ := ⟨⟨w_val, hew.right_mem⟩, fun h ↦
        (mem_unsaturatedVerts_iff.mp (Finset.mem_filter.mp (Finset.erase_subset u₁ U h)).2).2
          ⟨e, heM, hew.inc_right⟩⟩
      refine ⟨y, ⟨fun h ↦ G.not_isLoopAt e.1 x.1.1 (congrArg (fun z : V₀ ↦ z.1.1) h ▸ hew),
        e, heM, hew⟩, ?_⟩
      intro z hz; obtain ⟨hxz, f, hfM, hfz⟩ := hz
      rw [hM.isMatching.eq_of_inc hfM heM hfz.inc_left hew.inc_left] at hfz
      rcases G.eq_or_eq_of_isLink_of_isLink hfz.symm hew.symm with hzw | hzx
      exacts [Subtype.ext (Subtype.ext hzw), absurd (Subtype.ext (Subtype.ext hzx.symm)) hxz]
    obtain ⟨Z, htight, hbarrier⟩ := exists_gallai_edmonds_barrier hM₀ rfl
    have hlift_max : ∀ b : V₀, (∃ N : H₀.Subgraph, N.IsMatching ∧ N.verts = ({b}ᶜ : Set V₀)) →
        ∃ M_b : Set E(G), IsMaximumMatching G M_b ∧ unsatF M_b = insert b.1 U' := by
      rintro b ⟨N, hN, hNv⟩; let emb : H₀ →g H := ⟨Subtype.val, fun h ↦ h⟩
      let N' : H.Subgraph := N.map emb; have hN' : N'.IsMatching := hN.map emb Subtype.val_injective
      have hN'_verts : N'.verts = ((insert b.1 U' : Finset V(G)) : Set V(G))ᶜ := by
        ext v; simp only [N', emb, SimpleGraph.Subgraph.map_verts, hNv, Set.mem_image,
          Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert, not_or]
        exact ⟨fun ⟨x, hxb, hxv⟩ ↦ ⟨fun hvb ↦ hxb (Subtype.ext (hxv.trans hvb)), hxv ▸ x.2⟩,
          fun ⟨hvb, hvU'⟩ ↦ ⟨⟨v, hvU'⟩, fun h ↦ hvb (congrArg Subtype.val h), rfl⟩⟩
      obtain ⟨M_b, hMb_match, hMb_supp, hMb_card2⟩ := lift_simpleGraph_matching G hN'
      have hU_card : (insert b.1 U').card = U.card := by
        rw [Finset.card_insert_of_notMem b.2, ← hU_eq, Finset.card_insert_of_notMem hu₁_not_U']
      have hN'_ncard : N'.verts.ncard = 2 * M.ncard := by
        have hadd1 := Set.ncard_add_ncard_compl ((insert b.1 U' : Finset V(G)) : Set V(G))
        rw [← hN'_verts, Set.ncard_coe_finset, hU_card, Nat.card_eq_fintype_card] at hadd1
        have himg : Subtype.val '' (U : Set V(G)) = unsaturatedVerts G M := by
          ext w; simp only [U, unsatF, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx,
            fun hw ↦ ⟨⟨w, unsaturatedVerts_subset_vertexSet G M hw⟩, hw, rfl⟩⟩
        have hU_ncard : U.card = (unsaturatedVerts G M).ncard := by
          rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        have hadd2 := ncard_unsaturatedVerts_add_two_mul hM.isMatching
        have hVG : V(G).ncard = Fintype.card V(G) := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        omega
      refine ⟨M_b, (isMaximumMatching_def G M_b).mpr
        ⟨hMb_match, fun M' hM' ↦ (by omega : M_b.ncard = M.ncard) ▸ hM.ncard_le hM'⟩, ?_⟩
      ext v; simp only [unsatF, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [unsaturatedVerts_def, Set.mem_sdiff, and_iff_right v.2, hMb_supp, hN'_verts]
      simp only [Set.mem_image, Set.mem_compl_iff, Finset.mem_coe, not_exists, not_and]
      exact ⟨fun h ↦ by by_contra hv; exact h v hv rfl,
        fun hv x hx hxv ↦ hx (Subtype.ext hxv ▸ hv)⟩
    let S_star : Finset V₀ := (oddComps H₀ (Finset.univ \ Z)).biUnion id
    have hS_no_U' : ∀ b ∈ S_star, ∀ u' ∈ U', ¬ G.Adj b.1.1 u'.1 := fun b hb u' hu' ↦ by
      obtain ⟨K, hK, hbK⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨M_b, hMb_max, hMb_unsat⟩ := hlift_max b (hbarrier K hK b hbK)
      have hb_mem : b.1 ∈ unsatF M_b := hMb_unsat ▸ Finset.mem_insert_self b.1 U'
      have hu'_mem : u' ∈ unsatF M_b := hMb_unsat ▸ Finset.mem_insert_of_mem hu'
      exact not_adj_of_mem_unsaturatedVerts hMb_max (Finset.mem_filter.mp hb_mem).2
        (Finset.mem_filter.mp hu'_mem).2 (fun h ↦ b.2 (Subtype.ext h ▸ hu'))
    have hS_adj_Z : ∀ b ∈ S_star, ∃ z ∈ Z, G.Adj b.1.1 z.1.1 := fun b hb ↦ by
      obtain ⟨K, hK, hbK⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨M_b, hMb_max, hMb_unsat⟩ := hlift_max b (hbarrier K hK b hbK)
      have hle : badness U ≤ badness (unsatF M_b) := hM_min M_b hMb_max
      rw [← hU_eq, hMb_unsat, hbad_formula hu₁_not_U', hbad_formula b.2] at hle
      obtain ⟨w, hw_mem⟩ := Finset.one_le_card.mp (by omega :
        1 ≤ (Finset.univ.filter fun w : V(G) ↦ H.Adj w b.1 ∧ ∃ u' ∈ U', H.Adj w u').card)
      obtain ⟨-, hwb, u', hu', hwu'⟩ := Finset.mem_filter.mp hw_mem
      let w₀' : V₀ := ⟨w, fun hwU' ↦
        hS_no_U' b hb w hwU' ((G.toSimpleGraph_adj_iff w b.1).mp hwb).symm⟩
      have hw₀'_in_Z : w₀' ∈ Z := by
        by_contra hwZ
        have hw_in_K : w₀' ∈ K := comps_clopen H₀ (Finset.mem_filter.mp hK).1 hbK
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀', hwZ⟩) hwb.symm
        exact hS_no_U' w₀' (Finset.mem_biUnion.mpr ⟨K, hK, hw_in_K⟩) u' hu'
          ((G.toSimpleGraph_adj_iff w u').mp hwu')
      exact ⟨w₀', hw₀'_in_Z, (G.toSimpleGraph_adj_iff b.1 w).mp hwb.symm⟩
    let E_cut : Finset E(G) := Finset.univ.filter fun e : E(G) ↦
      (∃ b ∈ S_star, G.Inc e.1 b.1.1) ∧ (∃ z ∈ Z, G.Inc e.1 z.1.1)
    have hupper : E_cut.card ≤ 3 * Z.card := by
      calc E_cut.card
          ≤ (Z.biUnion fun z : V₀ ↦ Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 z.1.1).card :=
            Finset.card_le_card fun e he ↦ by
              obtain ⟨-, -, z, hzZ, hez⟩ := Finset.mem_filter.mp he
              exact Finset.mem_biUnion.mpr ⟨z, hzZ, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hez⟩⟩
        _ ≤ ∑ z ∈ Z, (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 z.1.1).card :=
            Finset.card_biUnion_le
        _ = ∑ _z ∈ Z, 3 := Finset.sum_congr rfl fun z _ ↦
            card_filter_inc_eq_of_isRegularOfDegree hreg z.1
        _ = 3 * Z.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    let E_comp : Finset V₀ → Finset E(G) := fun K ↦ Finset.univ.filter fun e : E(G) ↦
      (∃ b ∈ K, G.Inc e.1 b.1.1) ∧ (∃ z ∈ Z, G.Inc e.1 z.1.1)
    have hE_disj : (oddComps H₀ (Finset.univ \ Z) : Set (Finset V₀)).PairwiseDisjoint E_comp := by
      intro K₁ hK₁ K₂ hK₂ hne; apply Finset.disjoint_left.mpr; intro e he₁ he₂
      obtain ⟨-, ⟨b₁, hb₁, w₁, hl₁⟩, ⟨z, hzZ, hez⟩⟩ := Finset.mem_filter.mp he₁
      obtain ⟨-, ⟨b₂, hb₂, heb₂⟩, -⟩ := Finset.mem_filter.mp he₂
      have hb₁_not_Z := notMem_of_mem_comps_sdiff (Finset.mem_filter.mp hK₁).1 hb₁
      have hb₂_not_Z := notMem_of_mem_comps_sdiff (Finset.mem_filter.mp hK₂).1 hb₂
      have hb₁₂_ne : b₁ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp
        (comps_disjoint H₀ (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne)
        hb₁ (h ▸ hb₂)
      have hzb₁ : z.1.1 = w₁ := by
        rcases hez.eq_or_eq_of_isLink hl₁ with h | h
        exacts [absurd (Subtype.ext (Subtype.ext h) ▸ hzZ) hb₁_not_Z, h]
      rcases heb₂.eq_or_eq_of_isLink hl₁ with h | h
      exacts [hb₁₂_ne (Subtype.ext (Subtype.ext h)).symm,
        hb₂_not_Z (Subtype.ext (Subtype.ext (h.trans hzb₁.symm)) ▸ hzZ)]
    have hE_sub : (oddComps H₀ (Finset.univ \ Z)).biUnion E_comp ⊆ E_cut := fun e he ↦ by
      obtain ⟨K, hK, heK⟩ := Finset.mem_biUnion.mp he
      obtain ⟨-, ⟨b, hbK, heb⟩, hz⟩ := Finset.mem_filter.mp heK
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, ⟨b, Finset.mem_biUnion.mpr ⟨K, hK, hbK⟩, heb⟩, hz⟩
    have hE_ge_three : ∀ K ∈ oddComps H₀ (Finset.univ \ Z), 3 ≤ (E_comp K).card := fun K hK ↦ by
      obtain ⟨hKcomp, hKodd⟩ := Finset.mem_filter.mp hK
      by_cases hK1 : K.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hK1
        refine card_filter_inc_eq_of_isRegularOfDegree hreg b.1 ▸ Finset.card_le_card fun e he ↦ ?_
        obtain ⟨y_val, hey⟩ := (Finset.mem_filter.mp he).2; let vy : V(G) := ⟨y_val, hey.right_mem⟩
        have hb_S : b ∈ S_star := Finset.mem_biUnion.mpr ⟨{b}, hK, Finset.mem_singleton_self b⟩
        let y₀ : V₀ := ⟨vy, fun h ↦ hS_no_U' b hb_S vy h ⟨e.1, hey⟩⟩
        have hy₀_Z : y₀ ∈ Z := by
          by_contra hyZ
          exact G.not_isLoopAt e.1 b.1.1 (congrArg (fun x : V₀ ↦ x.1.1)
            (Finset.mem_singleton.mp (comps_clopen H₀ hKcomp (Finset.mem_singleton_self b)
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₀, hyZ⟩)
              ((G.toSimpleGraph_adj_iff b.1 vy).mpr ⟨e.1, hey⟩))).symm ▸ hey)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
          ⟨b, Finset.mem_singleton_self b, hey.inc_left⟩, ⟨y₀, hy₀_Z, hey.inc_right⟩⟩
      · have hK3 : 3 ≤ K.card := by obtain ⟨m, hm⟩ := hKodd; omega
        choose zb hzbZ hadj_bz using fun b : ↥K ↦
          hS_adj_Z b.1 (Finset.mem_biUnion.mpr ⟨K, hK, b.2⟩)
        choose eb heb using fun b : ↥K ↦ hadj_bz b
        let g : ↥K → ↥(E_comp K) := fun b ↦ ⟨⟨eb b, (heb b).edge_mem⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨b.1, b.2, (heb b).inc_left⟩, ⟨zb b, hzbZ b, (heb b).inc_right⟩⟩⟩
        have hg_inj : Function.Injective g := fun b₁ b₂ heq ↦ by
          have he_eq : eb b₁ = eb b₂ := congrArg (fun x : ↥(E_comp K) ↦ x.1.1) heq
          rcases G.eq_or_eq_of_isLink_of_isLink (he_eq ▸ heb b₁) (heb b₂) with h | h
          exacts [Subtype.ext (Subtype.ext (Subtype.ext h)),
            absurd (Subtype.ext (Subtype.ext h) ▸ hzbZ b₂) (notMem_of_mem_comps_sdiff hKcomp b₁.2)]
        have hle := Fintype.card_le_of_injective g hg_inj
        simp only [Fintype.card_coe] at hle; exact hK3.trans hle
    have hlower : 3 * (Z.card + 1) ≤ E_cut.card := calc
      3 * (Z.card + 1) = ∑ _K ∈ oddComps H₀ (Finset.univ \ Z), 3 := by
          rw [← htight, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ oddComps H₀ (Finset.univ \ Z), (E_comp K).card := Finset.sum_le_sum hE_ge_three
      _ = ((oddComps H₀ (Finset.univ \ Z)).biUnion E_comp).card :=
          (Finset.card_biUnion hE_disj).symm
      _ ≤ E_cut.card := Finset.card_le_card hE_sub
    omega

/-- Every finite loopless multigraph satisfying `3 ≤ minDegree G` and `maxDegree G ≤ 3` satisfies
`AlmostRegularMatchingProperty`. -/
theorem almostRegularMatchingProperty_of_minDegree_ge_three_maxDegree_le_three
    {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hmin : 3 ≤ minDegree G) (hmax : maxDegree G ≤ 3) : AlmostRegularMatchingProperty G := by
  have hV : V(G).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [minDegree_def, hemp] at hmin
  have hle : minDegree G ≤ maxDegree G := minDegree_le_maxDegree (Set.toFinite V(G)) hV
  exact almostRegularMatchingProperty_of_isRegularOfDegree_three G
    (isRegularOfDegree_of_maxDegree_eq_minDegree (Set.toFinite V(G))
      (le_antisymm hmax (hmin.trans hle)) (le_antisymm (hle.trans hmax) hmin))
end CubicTheorem
end Papers.arxiv_1202_0681
end

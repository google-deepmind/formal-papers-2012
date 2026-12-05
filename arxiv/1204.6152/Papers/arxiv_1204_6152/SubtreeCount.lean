module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Subtree Counting and Vertex-Deletion Decomposition

This module defines the subtree-counting invariants on finite simple graphs (and trees) over
canonical `Mathlib` `SimpleGraph V` carriers, together with isomorphism invariance, vertex-deletion
identities, connected-component sums, and two-vertex decompositions:

- `Papers.arxiv_1204_6152.IsSubtreeSet`: a nonempty subset `S ⊆ V` whose induced graph
  `G.induce S` is connected (equivalently, in a tree, a subtree of `G`).
- `Papers.arxiv_1204_6152.subtreeCount` (`F(G)`): total number of nonempty connected induced
  subgraphs (subtrees) of a finite graph `G`.
- `Papers.arxiv_1204_6152.subtreeCountAt` (`f_G(u)`): number of subtrees containing vertex `u`.
- `Papers.arxiv_1204_6152.subtreeCountContaining` (`f_G(u * v)`): number of subtrees containing
  both `u` and `v`.
- `Papers.arxiv_1204_6152.subtreeCountAvoiding` (`f_G(u / v)`): number of subtrees containing `u`
  and not containing `v`.

## Main declarations

- `IsSubtreeSet`, `subtreeSets`, `subtreeCount`, `subtreeCountAt`, `subtreeCountContaining`,
  `subtreeCountAvoiding`
- `Iso.subtreeCount_eq`, `Iso.subtreeCountAt_eq`, `Iso.subtreeCountContaining_eq`,
  `Iso.subtreeCountAvoiding_eq`
- `subtreeCountAt_eq_containing_add_avoiding`,
  `subtreeCount_induce_eq_card_filter`,
  `subtreeCountAt_induce_eq_card_filter`,
  `subtreeCount_eq_at_add_delete`,
  `subtreeCount_eq_sum_connectedComponent`,
  `subtreeCount_eq_add_of_disjoint_no_edges`,
  `subtreeCount_bot`,
  `subtreeCount_eq_two_vert_decomp`,
  `IsTree.card_le_subtreeCountAt`

## Source correspondence

Corresponds to the subtree notation and basic vertex-deletion decompositions in Section 2 of
`MS.tex` (`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Connected Induced Subsets (Subtrees) and Subtree Counts -/

section SubtreeDefs

variable {V W : Type*}

/-- A finset `S : Finset V` forms a *subtree vertex set* (nonempty connected induced subgraph) of
`G` if `S` is nonempty and `G.induce (S : Set V)` is connected. -/
def IsSubtreeSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected

lemma isSubtreeSet_def (G : SimpleGraph V) (S : Finset V) :
    IsSubtreeSet G S = (G.induce (S : Set V)).Connected := rfl

@[simp, grind =]
lemma isSubtreeSet_iff {G : SimpleGraph V} {S : Finset V} :
    IsSubtreeSet G S ↔ (G.induce (S : Set V)).Connected := Iff.rfl

/-- Every subtree vertex set is nonempty. -/
lemma IsSubtreeSet.nonempty {G : SimpleGraph V} {S : Finset V} (hS : IsSubtreeSet G S) :
    S.Nonempty := by
  have hne : Nonempty (S : Set V) := Connected.nonempty hS
  exact ⟨hne.some.1, Finset.mem_coe.mp hne.some.2⟩

/-- A singleton set `{u}` is always a subtree vertex set. -/
lemma isSubtreeSet_singleton (G : SimpleGraph V) (u : V) :
    IsSubtreeSet G {u} := by
  have : Nonempty (({u} : Finset V) : Set V) := ⟨⟨u, by simp⟩⟩
  refine Connected.mk (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_)
  have hab : a = b := by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  subst hab
  exact Reachable.refl _

/-- The full vertex set `Finset.univ` is a subtree vertex set iff `G` is connected. -/
lemma isSubtreeSet_univ_iff [Fintype V] (G : SimpleGraph V) :
    IsSubtreeSet G Finset.univ ↔ G.Connected := by
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, by simp⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff

/-- A graph isomorphism preserves `IsSubtreeSet`. -/
lemma Iso.isSubtreeSet_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Finset V) :
    IsSubtreeSet H (S.map e.toEquiv.toEmbedding) ↔ IsSubtreeSet G S := by
  let eS : G.induce (S : Set V) ≃g H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) :=
    { toEquiv :=
        { toFun := fun ⟨v, hv⟩ ↦
            ⟨e v, by
              have hv' : v ∈ S := Finset.mem_coe.mp hv
              exact Finset.mem_coe.mpr (Finset.mem_map_of_mem e.toEquiv.toEmbedding hv')⟩
          invFun := fun ⟨w, hw⟩ ↦
            ⟨e.symm w, by
              have hw' : w ∈ S.map e.toEquiv.toEmbedding := Finset.mem_coe.mp hw
              obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw'
              simpa using hv⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
      map_rel_iff' := fun {a b} ↦ by simp [e.map_adj_iff] }
  exact eS.connected_iff.symm

/-- The finset of all subtree vertex sets of a finite graph `G`. -/
noncomputable def subtreeSets (G : SimpleGraph V) [Fintype V] : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsSubtreeSet G)

/-- Total number `F(G)` of nonempty connected induced subgraphs (subtrees) of a finite graph `G`. -/
noncomputable def subtreeCount (G : SimpleGraph V) [Fintype V] : ℕ :=
  (subtreeSets G).card

/-- Number `f_G(u)` of subtrees of `G` containing vertex `u`. -/
noncomputable def subtreeCountAt (G : SimpleGraph V) [Fintype V] (u : V) : ℕ := by
  classical
  exact ((subtreeSets G).filter (fun S ↦ u ∈ S)).card

/-- Number `f_G(u * v)` of subtrees of `G` containing both vertices `u` and `v`. -/
noncomputable def subtreeCountContaining (G : SimpleGraph V) [Fintype V] (u v : V) : ℕ := by
  classical
  exact ((subtreeSets G).filter (fun S ↦ u ∈ S ∧ v ∈ S)).card

/-- Number `f_G(u / v)` of subtrees of `G` containing `u` and not containing `v`. -/
noncomputable def subtreeCountAvoiding (G : SimpleGraph V) [Fintype V] (u v : V) : ℕ := by
  classical
  exact ((subtreeSets G).filter (fun S ↦ u ∈ S ∧ v ∉ S)).card

lemma mem_subtreeSets_iff [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    S ∈ subtreeSets G ↔ IsSubtreeSet G S := by
  classical
  simp [subtreeSets]

lemma subtreeCount_def [Fintype V] (G : SimpleGraph V) :
    subtreeCount G = (subtreeSets G).card := rfl

lemma subtreeCountAt_def [Fintype V] (G : SimpleGraph V) (u : V) :
    subtreeCountAt G u = by classical exact ((subtreeSets G).filter (fun S ↦ u ∈ S)).card := rfl

lemma subtreeCountContaining_def [Fintype V] (G : SimpleGraph V) (u v : V) :
    subtreeCountContaining G u v =
      by classical exact ((subtreeSets G).filter (fun S ↦ u ∈ S ∧ v ∈ S)).card := rfl

lemma subtreeCountAvoiding_def [Fintype V] (G : SimpleGraph V) (u v : V) :
    subtreeCountAvoiding G u v =
      by classical exact ((subtreeSets G).filter (fun S ↦ u ∈ S ∧ v ∉ S)).card := rfl

/-- Every vertex lies in at least one subtree (the singleton `{u}`). -/
lemma one_le_subtreeCountAt [Fintype V] (G : SimpleGraph V) (u : V) :
    1 ≤ subtreeCountAt G u := by
  classical
  have hmem : ({u} : Finset V) ∈ (subtreeSets G).filter (fun S ↦ u ∈ S) := by
    rw [Finset.mem_filter, mem_subtreeSets_iff]
    exact ⟨isSubtreeSet_singleton G u, Finset.mem_singleton_self u⟩
  exact Finset.one_le_card.mpr ⟨{u}, hmem⟩

/-- Positive lower bound `0 < f_G(u)`. -/
lemma subtreeCountAt_pos [Fintype V] (G : SimpleGraph V) (u : V) :
    0 < subtreeCountAt G u :=
  one_le_subtreeCountAt G u

/-- Every finite graph has at least `|V|` subtrees (the singletons). -/
lemma card_le_subtreeCount [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ subtreeCount G := by
  classical
  have hinj : Function.Injective (fun u : V ↦ ({u} : Finset V)) := Finset.singleton_injective
  have hsub : Finset.univ.image (fun u : V ↦ ({u} : Finset V)) ⊆ subtreeSets G := by
    intro S hS
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hS
    exact mem_subtreeSets_iff.mpr (isSubtreeSet_singleton G u)
  calc
    Fintype.card V = (Finset.univ.image (fun u : V ↦ ({u} : Finset V))).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (subtreeSets G).card := Finset.card_le_card hsub

/-- `f_G(u) ≤ F(G)`. -/
lemma subtreeCountAt_le_subtreeCount [Fintype V] (G : SimpleGraph V) (u : V) :
    subtreeCountAt G u ≤ subtreeCount G := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- `f_G(u * v) = f_G(v * u)`. -/
lemma subtreeCountContaining_comm [Fintype V] (G : SimpleGraph V) (u v : V) :
    subtreeCountContaining G u v = subtreeCountContaining G v u := by
  classical
  simp only [subtreeCountContaining]
  exact congrArg Finset.card (by ext S; simp [and_comm])

/-- `f_G(u) = f_G(u * v) + f_G(u / v)`. -/
lemma subtreeCountAt_eq_containing_add_avoiding [Fintype V] (G : SimpleGraph V) (u v : V) :
    subtreeCountAt G u = subtreeCountContaining G u v + subtreeCountAvoiding G u v := by
  classical
  simp only [subtreeCountAt, subtreeCountContaining, subtreeCountAvoiding]
  rw [← Finset.card_union_of_disjoint]
  · exact congrArg Finset.card (by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto)
  · rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2

/-- If `u ≠ v`, then `1 ≤ f_G(u / v)` (witnessed by `{u}`). -/
lemma one_le_subtreeCountAvoiding [Fintype V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    1 ≤ subtreeCountAvoiding G u v := by
  classical
  have hmem : ({u} : Finset V) ∈ (subtreeSets G).filter (fun S ↦ u ∈ S ∧ v ∉ S) := by
    rw [Finset.mem_filter, mem_subtreeSets_iff]
    exact ⟨isSubtreeSet_singleton G u, Finset.mem_singleton_self u, by simp [huv.symm]⟩
  exact Finset.one_le_card.mpr ⟨{u}, hmem⟩

private lemma map_symm_map_eq {V W : Type*} (e : V ≃ W) (T : Finset W) :
    (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
    simpa using hw'
  · intro hw
    exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve `subtreeCount`. -/
lemma Iso.subtreeCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : subtreeCount G = subtreeCount H := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [mem_subtreeSets_iff] at hS ⊢
    exact (Iso.isSubtreeSet_map_iff e S).mpr hS
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective _ h
  · intro T hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_subtreeSets_iff] at hT ⊢
      exact (Iso.isSubtreeSet_map_iff e.symm T).mpr hT
    · exact map_symm_map_eq e.toEquiv T

/-- Graph isomorphisms preserve `subtreeCountAt`. -/
lemma Iso.subtreeCountAt_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : subtreeCountAt G u = subtreeCountAt H (e u) := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS ⊢
    exact ⟨(Iso.isSubtreeSet_map_iff e S).mpr hS.1,
      Finset.mem_map_of_mem e.toEquiv.toEmbedding hS.2⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective _ h
  · intro T hT
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, map_symm_map_eq e.toEquiv T⟩
    simp only [Finset.mem_filter, mem_subtreeSets_iff]
    refine ⟨(Iso.isSubtreeSet_map_iff e.symm T).mpr hT.1, ?_⟩
    simpa using Finset.mem_map_of_mem e.symm.toEquiv.toEmbedding hT.2

/-- Graph isomorphisms preserve `subtreeCountContaining`. -/
lemma Iso.subtreeCountContaining_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    subtreeCountContaining G u v = subtreeCountContaining H (e u) (e v) := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS ⊢
    exact ⟨(Iso.isSubtreeSet_map_iff e S).mpr hS.1,
      Finset.mem_map_of_mem e.toEquiv.toEmbedding hS.2.1,
      Finset.mem_map_of_mem e.toEquiv.toEmbedding hS.2.2⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective _ h
  · intro T hT
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, map_symm_map_eq e.toEquiv T⟩
    simp only [Finset.mem_filter, mem_subtreeSets_iff]
    refine ⟨(Iso.isSubtreeSet_map_iff e.symm T).mpr hT.1, ?_, ?_⟩
    · simpa using Finset.mem_map_of_mem e.symm.toEquiv.toEmbedding hT.2.1
    · simpa using Finset.mem_map_of_mem e.symm.toEquiv.toEmbedding hT.2.2

/-- Graph isomorphisms preserve `subtreeCountAvoiding`. -/
lemma Iso.subtreeCountAvoiding_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    subtreeCountAvoiding G u v = subtreeCountAvoiding H (e u) (e v) := by
  have h1 := Iso.subtreeCountAt_eq e u
  have h2 := Iso.subtreeCountContaining_eq e u v
  have h3 := subtreeCountAt_eq_containing_add_avoiding G u v
  have h4 := subtreeCountAt_eq_containing_add_avoiding H (e u) (e v)
  omega

/-- Subtree counts are invariant under changing the `Fintype` instance on `V`. -/
lemma subtreeCount_congr_fintype {V : Type*} (G : SimpleGraph V) (i₁ i₂ : Fintype V) :
    @subtreeCount V G i₁ = @subtreeCount V G i₂ := by
  have : i₁ = i₂ := Subsingleton.elim _ _
  subst this; rfl

/-- `subtreeCountAt` is invariant under changing the `Fintype` instance on `V`. -/
lemma subtreeCountAt_congr_fintype {V : Type*} (G : SimpleGraph V) (i₁ i₂ : Fintype V) (u : V) :
    @subtreeCountAt V G i₁ u = @subtreeCountAt V G i₂ u := by
  have : i₁ = i₂ := Subsingleton.elim _ _
  subst this; rfl

/-- Subtree count of a single-vertex graph is `1`. -/
lemma subtreeCount_of_subsingleton [Fintype V] [Nonempty V] [Subsingleton V] (G : SimpleGraph V) :
    subtreeCount G = 1 := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  have heq : subtreeSets G = {{u}} := by
    ext S
    rw [mem_subtreeSets_iff, Finset.mem_singleton]
    constructor
    · intro hS
      obtain ⟨v, hv⟩ := hS.nonempty
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim w u
      · intro hw; rw [hw, Subsingleton.elim u v]; exact hv
    · rintro rfl; exact isSubtreeSet_singleton G u
  simp [subtreeCount, heq]

/-- `f_G(u) = 1` on a single-vertex graph. -/
lemma subtreeCountAt_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) (u : V) :
    subtreeCountAt G u = 1 := by
  have : Nonempty V := ⟨u⟩
  have hle : subtreeCountAt G u ≤ subtreeCount G := subtreeCountAt_le_subtreeCount G u
  have h1 := one_le_subtreeCountAt G u
  have h2 := subtreeCount_of_subsingleton G
  omega

/-- If `G` has an edge `u ~ v`, then `2 ≤ f_G(u)`. -/
lemma two_le_subtreeCountAt_of_adj [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    2 ≤ subtreeCountAt G u := by
  classical
  have hpair : IsSubtreeSet G ({u, v} : Finset V) := by
    have : Nonempty (({u, v} : Finset V) : Set V) := ⟨⟨u, by simp⟩⟩
    refine Connected.mk (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_)
    have hadj : (G.induce (({u, v} : Finset V) : Set V)).Adj
        ⟨u, by simp⟩ ⟨v, by simp⟩ := huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact Reachable.refl _
  have hsub : ({({u} : Finset V), {u, v}} : Finset (Finset V)) ⊆
      (subtreeSets G).filter (fun S ↦ u ∈ S) := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · rw [Finset.mem_filter, mem_subtreeSets_iff]
      exact ⟨isSubtreeSet_singleton G u, by simp⟩
    · rw [Finset.mem_filter, mem_subtreeSets_iff]
      exact ⟨hpair, by simp⟩
  have hne : ({u} : Finset V) ≠ {u, v} := by
    intro h
    have hv : v ∈ ({u} : Finset V) := by rw [h]; simp
    exact huv.ne (Finset.mem_singleton.mp hv).symm
  calc
    2 = ({({u} : Finset V), {u, v}} : Finset (Finset V)).card := by
      rw [Finset.card_pair hne]
    _ ≤ subtreeCountAt G u := Finset.card_le_card hsub

/-- In a connected graph, `f_G(u) = 1` iff `V` is a subsingleton. -/
lemma subtreeCountAt_eq_one_iff_subsingleton [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    subtreeCountAt G u = 1 ↔ Subsingleton V := by
  constructor
  · intro h1
    refine ⟨fun a b ↦ ?_⟩
    by_contra hab
    have hne : ∃ w, w ≠ u := by
      by_cases hau : a = u
      · exact ⟨b, by rw [← hau]; exact Ne.symm hab⟩
      · exact ⟨a, hau⟩
    obtain ⟨w, hwu⟩ := hne
    obtain ⟨p⟩ := hG u w
    have hne_nil : ¬p.Nil := by
      intro hnil
      cases hnil
      exact hwu rfl
    have hadj : G.Adj u p.snd := p.adj_snd hne_nil
    have h2 := two_le_subtreeCountAt_of_adj hadj
    omega
  · intro _; exact subtreeCountAt_of_subsingleton G u

/-- Every vertex `u` in a finite tree `T` lies in at least `|V|` subtrees
(witnessed injectively by the unique paths `P_T(u, x)` for `x : V`). -/
theorem IsTree.card_le_subtreeCountAt [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    Fintype.card V ≤ subtreeCountAt T u := by
  classical
  let upath (x : V) : T.Path u x := ⟨(hT.existsUnique_path u x).choose,
    (hT.existsUnique_path u x).choose_spec.1⟩
  let pathSet (x : V) : Finset V := (upath x).val.support.toFinset
  have hsub : ∀ x : V, pathSet x ∈ (subtreeSets T).filter (fun S ↦ u ∈ S) := by
    intro x
    rw [Finset.mem_filter, mem_subtreeSets_iff]
    refine ⟨?_, List.mem_toFinset.mpr (Walk.start_mem_support (upath x).val)⟩
    have : Nonempty ((pathSet x : Finset V) : Set V) :=
      ⟨⟨u, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Walk.start_mem_support (upath x).val))⟩⟩
    refine Connected.mk (fun a b ↦ ?_)
    have hreach : ∀ z : ((pathSet x : Finset V) : Set V),
        (T.induce (pathSet x : Set V)).Reachable
          ⟨u, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Walk.start_mem_support (upath x).val))⟩
          z := by
      intro ⟨z, hz⟩
      have hzp : z ∈ (upath x).val.support := List.mem_toFinset.mp (Finset.mem_coe.mp hz)
      let q := (upath x).val.takeUntil z hzp
      have hq_sub : ∀ y ∈ q.support, y ∈ pathSet x := fun y hy ↦
        List.mem_toFinset.mpr (Walk.support_takeUntil_subset_support _ _ hy)
      have hwalk : ∀ {a b : V} (r : T.Walk a b), (∀ y ∈ r.support, y ∈ pathSet x) →
          (ha : a ∈ pathSet x) → (hb : b ∈ pathSet x) →
          (T.induce (pathSet x : Set V)).Reachable ⟨a, Finset.mem_coe.mpr ha⟩
            ⟨b, Finset.mem_coe.mpr hb⟩ := by
        intro a b r
        induction r with
        | nil => intro _ _ _; exact Reachable.refl _
        | @cons a₁ b₁ c₁ hadj r ih =>
          intro hr ha hc
          have hb : b₁ ∈ pathSet x := hr b₁ (by simp)
          have hstep : (T.induce (pathSet x : Set V)).Adj
              ⟨a₁, Finset.mem_coe.mpr ha⟩ ⟨b₁, Finset.mem_coe.mpr hb⟩ := hadj
          exact hstep.reachable.trans
            (ih (fun y hy ↦ hr y (by simp [hy])) hb hc)
      exact hwalk q hq_sub (List.mem_toFinset.mpr (Walk.start_mem_support (upath x).val))
        (Finset.mem_coe.mp hz)
    exact (hreach a).symm.trans (hreach b)
  have hdist_le : ∀ x z : V, z ∈ pathSet x → T.dist u z ≤ T.dist u x := by
    intro x z hz
    have hzp : z ∈ (upath x).val.support := List.mem_toFinset.mp hz
    let q := (upath x).val.takeUntil z hzp
    have hqp : q.IsPath := (upath x).property.takeUntil hzp
    have hq_eq : q = (upath z).val := by
      have h := (hT.isAcyclic.subsingleton_path u z).elim ⟨q, hqp⟩ (upath z)
      exact congrArg Subtype.val h
    have hlen_z : T.dist u z = q.length := by
      rw [hq_eq]
      obtain ⟨r, hr⟩ := hT.connected.exists_walk_length_eq_dist u z
      have hp : r = (upath z).val := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path u z).elim ⟨r, r.isPath_of_length_eq_dist hr⟩ (upath z))
      rw [← hr, hp]
    have hlen_x : T.dist u x = (upath x).val.length := by
      obtain ⟨r, hr⟩ := hT.connected.exists_walk_length_eq_dist u x
      have hp : r = (upath x).val := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path u x).elim ⟨r, r.isPath_of_length_eq_dist hr⟩ (upath x))
      rw [← hr, hp]
    have hspec := Walk.take_spec (upath x).val hzp
    have hlen_add := congrArg Walk.length hspec
    rw [Walk.length_append] at hlen_add
    change q.length + ((upath x).val.dropUntil z hzp).length = (upath x).val.length at hlen_add
    omega
  have hinj : Function.Injective pathSet := by
    intro x y hxy
    have hx_in_y : x ∈ pathSet y := hxy ▸ List.mem_toFinset.mpr (Walk.end_mem_support (upath x).val)
    have hy_in_x : y ∈ pathSet x :=
      hxy.symm ▸ List.mem_toFinset.mpr (Walk.end_mem_support (upath y).val)
    have hdx : T.dist u x = T.dist u y := le_antisymm (hdist_le y x hx_in_y) (hdist_le x y hy_in_x)
    have hxp : x ∈ (upath y).val.support := List.mem_toFinset.mp hx_in_y
    let q := (upath y).val.takeUntil x hxp
    let d := (upath y).val.dropUntil x hxp
    have hlen_sum := congrArg Walk.length (Walk.take_spec (upath y).val hxp)
    rw [Walk.length_append] at hlen_sum
    change q.length + d.length = (upath y).val.length at hlen_sum
    have hq_eq : q = (upath x).val := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path u x).elim ⟨q, (upath y).property.takeUntil hxp⟩ (upath x))
    have hlen_ux : q.length = T.dist u x := by
      rw [hq_eq]
      obtain ⟨r, hr⟩ := hT.connected.exists_walk_length_eq_dist u x
      have hp : r = (upath x).val := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path u x).elim ⟨r, r.isPath_of_length_eq_dist hr⟩ (upath x))
      rw [← hr, hp]
    have hlen_uy : (upath y).val.length = T.dist u y := by
      obtain ⟨r, hr⟩ := hT.connected.exists_walk_length_eq_dist u y
      have hp : r = (upath y).val := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path u y).elim ⟨r, r.isPath_of_length_eq_dist hr⟩ (upath y))
      rw [← hr, hp]
    have hd0 : d.length = 0 := by omega
    exact Walk.eq_of_length_eq_zero hd0
  calc
    Fintype.card V = (Finset.univ.image pathSet).card :=
      (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ subtreeCountAt T u := by
      refine Finset.card_le_card fun S hS ↦ ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hS
      exact hsub x

end SubtreeDefs

/-! ### 2. Induced Subgraphs, Vertex Deletion, and Connected Component Sums -/

section VertexDeletion

variable {V : Type*}

/-- For any subset `A : Set V`, a finset `S : Finset A` is a subtree set of `G.induce A` iff its
image `S.map (Function.Embedding.subtype _)` is a subtree set of `G`. -/
lemma isSubtreeSet_induce_iff (G : SimpleGraph V) (A : Set V) (S : Finset A) :
    IsSubtreeSet (G.induce A) S ↔ IsSubtreeSet G (S.map (Function.Embedding.subtype _)) := by
  let e : (G.induce A).induce (S : Set A) ≃g
      G.induce ((S.map (Function.Embedding.subtype _) : Finset V) : Set V) :=
    { toEquiv :=
        { toFun := fun ⟨⟨v, _⟩, hvS⟩ ↦
            ⟨v, by
              have hvS' : (⟨v, _⟩ : A) ∈ S := Finset.mem_coe.mp hvS
              exact Finset.mem_coe.mpr (Finset.mem_map_of_mem (Function.Embedding.subtype _) hvS')⟩
          invFun := fun ⟨v, hv⟩ ↦ by
            have hv' : v ∈ S.map (Function.Embedding.subtype _) := Finset.mem_coe.mp hv
            have hex : ∃ a : A, a ∈ S ∧ a.1 = v := by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv'
              exact ⟨a, ha, rfl⟩
            exact ⟨⟨v, hex.choose_spec.2 ▸ hex.choose.2⟩, by
              have hsub : (⟨v, hex.choose_spec.2 ▸ hex.choose.2⟩ : A) = hex.choose :=
                Subtype.ext hex.choose_spec.2.symm
              rw [hsub]
              exact Finset.mem_coe.mpr hex.choose_spec.1⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff

/-- The subtree sets of `G.induce A` correspond bijectively to the subtree sets of `G` contained in
`A`. -/
theorem subtreeCount_induce_eq_card_filter [Fintype V] (G : SimpleGraph V) (A : Set V)
    [Fintype A] :
    subtreeCount (G.induce A) = by
      classical exact ((subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ A)).card := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro S hS
    rw [mem_subtreeSets_iff] at hS
    rw [Finset.mem_filter, mem_subtreeSets_iff]
    refine ⟨(isSubtreeSet_induce_iff G A S).mp hS, ?_⟩
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
    exact a.2
  · intro _ _ _ _ h
    exact Finset.map_injective _ h
  · intro T hT
    rw [Finset.mem_filter, mem_subtreeSets_iff] at hT
    let S : Finset A := Finset.univ.filter (fun a : A ↦ a.1 ∈ T)
    have hmap : S.map (Function.Embedding.subtype _) = T := by
      ext v
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨a, _, haT, rfl⟩; exact haT
      · intro hvT; exact ⟨v, hT.2 v hvT, hvT, rfl⟩
    refine ⟨S, ?_, hmap⟩
    rw [mem_subtreeSets_iff, isSubtreeSet_induce_iff, hmap]
    exact hT.1

/-- The subtrees of `G.induce A` containing `u ∈ A` correspond bijectively to the subtrees of `G`
contained in `A` and containing `u`. -/
theorem subtreeCountAt_induce_eq_card_filter [Fintype V] (G : SimpleGraph V) (A : Set V)
    [Fintype A] (u : A) :
    subtreeCountAt (G.induce A) u = by
      classical exact ((subtreeSets G).filter (fun S ↦ u.1 ∈ S ∧ ∀ v ∈ S, v ∈ A)).card := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS ⊢
    refine ⟨(isSubtreeSet_induce_iff G A S).mp hS.1, ?_, ?_⟩
    · exact Finset.mem_map_of_mem (Function.Embedding.subtype _) hS.2
    · intro v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
      exact a.2
  · intro _ _ _ _ h
    exact Finset.map_injective _ h
  · intro T hT
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hT
    let S : Finset A := Finset.univ.filter (fun a : A ↦ a.1 ∈ T)
    have hmap : S.map (Function.Embedding.subtype _) = T := by
      ext v
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨a, _, haT, rfl⟩; exact haT
      · intro hvT; exact ⟨v, hT.2.2 v hvT, hvT, rfl⟩
    refine ⟨S, ?_, hmap⟩
    simp only [Finset.mem_filter, mem_subtreeSets_iff]
    refine ⟨(isSubtreeSet_induce_iff G A S).mpr (hmap ▸ hT.1), ?_⟩
    simp [S, hT.2.1]

/-- Decomposition `F(G) = f_G(u) + F(G - u)` for any vertex `u`. -/
theorem subtreeCount_eq_at_add_delete [Fintype V] (G : SimpleGraph V) (u : V)
    [Fintype ({u}ᶜ : Set V)] :
    subtreeCount G = subtreeCountAt G u + subtreeCount (G.induce ({u}ᶜ : Set V)) := by
  classical
  rw [subtreeCount_induce_eq_card_filter]
  simp only [subtreeCount, subtreeCountAt]
  let A := (subtreeSets G).filter (fun S ↦ u ∈ S)
  let B := (subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ ({u}ᶜ : Set V))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h2.2 u h1.2 rfl
  have hunion : A ∪ B = subtreeSets G := by
    ext S
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS
      by_cases hu : u ∈ S
      · exact Or.inl ⟨hS, hu⟩
      · exact Or.inr ⟨hS, fun v hv hvu ↦ hu (hvu ▸ hv)⟩
  have hcard : (subtreeSets G).card = A.card + B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hcard]
  dsimp only [A, B]
  convert rfl

/-- Every subtree set lies inside a single connected component of `G`. -/
lemma IsSubtreeSet.subset_connectedComponent {G : SimpleGraph V} {S : Finset V}
    (hS : IsSubtreeSet G S) {u : V} (hu : u ∈ S) :
    ∀ v ∈ S, G.connectedComponentMk v = G.connectedComponentMk u := by
  intro v hv
  have hreach : (G.induce (S : Set V)).Reachable ⟨v, Finset.mem_coe.mpr hv⟩
      ⟨u, Finset.mem_coe.mpr hu⟩ := hS.preconnected _ _
  exact ConnectedComponent.sound (hreach.map (Embedding.induce (S : Set V)).toHom)

/-- The total number of subtrees of a finite graph is the sum of the subtree counts of its
connected components. -/
theorem subtreeCount_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V) :
    subtreeCount G = by
      classical
      have : Fintype G.ConnectedComponent := Fintype.ofFinite _
      exact ∑ C : G.ConnectedComponent,
        @subtreeCount _ (G.induce C.supp) (Fintype.ofFinite _) := by
  classical
  have instC : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum : ∀ C : G.ConnectedComponent,
      @subtreeCount _ (G.induce C.supp) (Fintype.ofFinite _) =
        ((subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)).card := fun C ↦
    @subtreeCount_induce_eq_card_filter V _ G C.supp (Fintype.ofFinite _)
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset G.ConnectedComponent) :
      Set G.ConnectedComponent) (fun C : G.ConnectedComponent ↦
        (subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)) := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨u, hu⟩ := (mem_subtreeSets_iff.mp h1.1).nonempty
    have hc1 : G.connectedComponentMk u = C₁ := h1.2 u hu
    have hc2 : G.connectedComponentMk u = C₂ := h2.2 u hu
    exact hne (hc1.symm.trans hc2)
  have hunion :
      (Finset.univ.biUnion fun C : G.ConnectedComponent ↦
        (subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)) = subtreeSets G := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hS, _⟩; exact hS
    · intro hS
      have hS' : IsSubtreeSet G S := mem_subtreeSets_iff.mp hS
      obtain ⟨u, hu⟩ := hS'.nonempty
      refine ⟨G.connectedComponentMk u, hS, fun v hv ↦ ?_⟩
      exact hS'.subset_connectedComponent hu v hv
  have hbi :
      (Finset.univ.biUnion fun C : G.ConnectedComponent ↦
        (subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)).card =
      ∑ C : G.ConnectedComponent,
        ((subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)).card :=
    Finset.card_biUnion hdisj
  have hsum_eq :
      (∑ C : G.ConnectedComponent,
        ((subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)).card) =
      ∑ C : G.ConnectedComponent, @subtreeCount _ (G.induce C.supp) (Fintype.ofFinite _) :=
    Finset.sum_congr rfl fun C _ ↦ (hsum C).symm
  calc
    subtreeCount G = (subtreeSets G).card := rfl
    _ = (Finset.univ.biUnion fun C : G.ConnectedComponent ↦
          (subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)).card :=
        congrArg Finset.card hunion.symm
    _ = ∑ C : G.ConnectedComponent,
          ((subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ C.supp)).card := hbi
    _ = ∑ C : G.ConnectedComponent,
          @subtreeCount _ (G.induce C.supp) (Fintype.ofFinite _) := hsum_eq
    _ = _ := by
      refine Finset.sum_congr (by ext; simp) fun C _ ↦ ?_
      exact subtreeCount_congr_fintype _ _ _

private lemma walk_stay_in_part {G : SimpleGraph V} {A B : Set V}
    (hcov : A ∪ B = Set.univ) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) : v ∈ A := by
  induction p with
  | nil => exact hu
  | @cons a b _ hab _ ih =>
    apply ih
    have hb : b ∈ A ∪ B := hcov ▸ Set.mem_univ b
    rcases hb with hbA | hbB
    · exact hbA
    · exact (hno a hu b hbB hab).elim

/-- For a finite graph partitioned into two subsets `A` and `B` with no edges between them,
`F(G) = F(G[A]) + F(G[B])`. -/
theorem subtreeCount_eq_add_of_disjoint_no_edges [Fintype V] (G : SimpleGraph V)
    (A B : Set V) [Fintype A] [Fintype B]
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    subtreeCount G = subtreeCount (G.induce A) + subtreeCount (G.induce B) := by
  classical
  rw [subtreeCount_induce_eq_card_filter, subtreeCount_induce_eq_card_filter]
  have hdisjF : Disjoint ((subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ A))
      ((subtreeSets G).filter (fun S ↦ ∀ v ∈ S, v ∈ B)) := by
    rw [Finset.disjoint_left]
    intro S hA hB
    rw [Finset.mem_filter] at hA hB
    obtain ⟨u, hu⟩ := (mem_subtreeSets_iff.mp hA.1).nonempty
    exact Set.disjoint_left.mp hdisj (hA.2 u hu) (hB.2 u hu)
  rw [← Finset.card_union_of_disjoint hdisjF]
  refine congrArg Finset.card (by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hS
      have hS' := mem_subtreeSets_iff.mp hS
      obtain ⟨u, hu⟩ := hS'.nonempty
      have huAB : u ∈ A ∪ B := hcov ▸ Set.mem_univ u
      rcases huAB with huA | huB
      · left
        refine ⟨hS, fun v hv ↦ ?_⟩
        obtain ⟨p⟩ := hS'.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨v, Finset.mem_coe.mpr hv⟩
        exact walk_stay_in_part hcov hno (p.map (Embedding.induce (S : Set V)).toHom) huA
      · right
        refine ⟨hS, fun v hv ↦ ?_⟩
        obtain ⟨p⟩ := hS'.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨v, Finset.mem_coe.mpr hv⟩
        have hcov' : B ∪ A = Set.univ := Set.union_comm A B ▸ hcov
        have hno' : ∀ b ∈ B, ∀ a ∈ A, ¬G.Adj b a := fun b hb a ha hba ↦ hno a ha b hb hba.symm
        exact walk_stay_in_part hcov' hno' (p.map (Embedding.induce (S : Set V)).toHom) huB
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS)

/-- For the edgeless graph `⊥ : SimpleGraph V`, `F(⊥) = |V|`. -/
theorem subtreeCount_bot [Fintype V] : subtreeCount (⊥ : SimpleGraph V) = Fintype.card V := by
  classical
  have hsub : subtreeSets (⊥ : SimpleGraph V) =
      Finset.univ.image (fun u : V ↦ ({u} : Finset V)) := by
    ext S
    rw [mem_subtreeSets_iff, Finset.mem_image]
    constructor
    · intro hS
      obtain ⟨u, hu⟩ := hS.nonempty
      refine ⟨u, Finset.mem_univ u, ?_⟩
      ext v
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact hu
      · intro hv
        obtain ⟨p⟩ := hS.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨v, Finset.mem_coe.mpr hv⟩
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj
    · rintro ⟨u, -, rfl⟩
      exact isSubtreeSet_singleton ⊥ u
  rw [subtreeCount_def, hsub, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ]

/-- Two-vertex decomposition of `F(G)`:
`F(G) = f_G(u / v) + f_G(u * v) + f_G(v / u) + F(G - u - v)`. -/
theorem subtreeCount_eq_two_vert_decomp [Fintype V] (G : SimpleGraph V) (u v : V)
    [Fintype (({u, v} : Set V)ᶜ : Set V)] :
    subtreeCount G =
      subtreeCountAvoiding G u v + subtreeCountContaining G u v +
        subtreeCountAvoiding G v u + subtreeCount (G.induce (({u, v} : Set V)ᶜ)) := by
  classical
  rw [subtreeCount_induce_eq_card_filter]
  simp only [subtreeCount, subtreeCountAvoiding, subtreeCountContaining]
  let A := (subtreeSets G).filter (fun S ↦ u ∈ S ∧ v ∉ S)
  let B := (subtreeSets G).filter (fun S ↦ u ∈ S ∧ v ∈ S)
  let C := (subtreeSets G).filter (fun S ↦ v ∈ S ∧ u ∉ S)
  let D := (subtreeSets G).filter (fun S ↦ ∀ x ∈ S, x ∈ ({u, v} : Set V)ᶜ)
  have hdisj12 : Disjoint A B := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rw [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.2
  have hdisj123 : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hu, _⟩ | ⟨_, hu, _⟩ <;> exact h2.2.2 hu
  have hdisj_all : Disjoint ((A ∪ B) ∪ C) D := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [A, B, C, D, Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1 h2
    rcases h1 with (⟨_, hu, _⟩ | ⟨_, hu, _⟩) | ⟨_, hv, _⟩
    · exact (h2.2 u hu).1 rfl
    · exact (h2.2 u hu).1 rfl
    · exact (h2.2 v hv).2 rfl
  have hunion : ((A ∪ B) ∪ C) ∪ D = subtreeSets G := by
    ext S
    simp only [A, B, C, D, Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    · intro hS
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · exact Or.inl (Or.inl (Or.inr ⟨hS, hu, hv⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hS, hu, hv⟩))
      · exact Or.inl (Or.inr ⟨hS, hv, hu⟩)
      · exact Or.inr ⟨hS, fun x hx ↦ ⟨fun h ↦ hu (h ▸ hx), fun h ↦ hv (h ▸ hx)⟩⟩
  have hcard : (subtreeSets G).card = A.card + B.card + C.card + D.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj_all,
      Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
  rw [hcard]
  dsimp only [A, B, C, D]
  convert rfl

end VertexDeletion

end Papers.arxiv_1204_6152

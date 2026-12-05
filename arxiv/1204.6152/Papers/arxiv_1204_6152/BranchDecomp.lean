module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1204_6152.SubtreeCount
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.BranchComponents
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Tree Branch Decomposition, Path and Star Subtree Counts

This module establishes the tree branch decomposition (`Papers.arxiv_1204_6152.branchSet`) and
product/sum formulas for subtree counts (`f_T(u)`, `F(T - u)`, `f_T(u / w)`, `f_T(u * w)`),
together with closed-form subtree counts for path graphs `P_n` and star graphs `K_{1, n - 1}`.

## Main declarations

- `branchSet`, `IsTree.isTree_induce_branchSet`, `IsTree.branchSet_edge_partition`
- `IsTree.subtreeCountAt_eq_prod_branches`,
  `IsTree.subtreeCount_deleteVertex_eq_sum_branches`,
  `IsTree.subtreeCountAvoiding_of_adj`,
  `IsTree.subtreeCountContaining_of_adj`
- `subtreeCountAt_pathGraph`, `subtreeCount_pathGraph`
- `subtreeCountAt_starGraph_center`, `subtreeCount_starGraph`, `subtreeCountAt_starGraph_leaf`

## Source correspondence

Corresponds to the branch decomposition identities and Lemma 2.1 / Lemma 2.5 path-and-star
counts in Section 2 of `MS.tex` (`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 3. Tree Branch Decomposition and Product / Sum Formulas -/

section TreeBranches

variable {V : Type*}

/-- Helper: lift a walk in `G` avoiding vertex `u` to reachability in `G.induce {u}ᶜ`. -/
private lemma reachable_induce_compl_of_walk_notMem {G : SimpleGraph V} {u a b : V}
    (r : G.Walk a b) (hnot : u ∉ r.support) (ha : a ≠ u) (hb : b ≠ u) :
    (G.induce ({u}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction r with
  | nil => exact Reachable.refl _
  | @cons x y z hxy r ih =>
    have hy : y ≠ u := fun h ↦ hnot (by
      rw [Walk.support_cons, List.mem_cons]; right; rw [← h]; exact Walk.start_mem_support r)
    have hr : u ∉ r.support := fun h ↦
      hnot (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr h)
    exact (Adj.reachable (G := G.induce ({u}ᶜ : Set V))
      (u := ⟨x, ha⟩) (v := ⟨y, hy⟩) hxy).trans (ih hr hy hb)

/-- In a tree `T`, for any vertex `u` and neighbor `w` of `u`, `branchSet T u w` is the vertex set
of the connected component of `T - u` containing `w`. -/
def branchSet (T : SimpleGraph V) (u w : V) : Set V :=
  {v : V | ∃ hv : v ≠ u, ∃ hw : w ≠ u,
    (T.induce ({u}ᶜ : Set V)).Reachable ⟨w, hw⟩ ⟨v, hv⟩}

lemma mem_branchSet_iff {T : SimpleGraph V} {u w v : V} :
    v ∈ branchSet T u w ↔
      ∃ hv : v ≠ u, ∃ hw : w ≠ u, (T.induce ({u}ᶜ : Set V)).Reachable ⟨w, hw⟩ ⟨v, hv⟩ := Iff.rfl

/-- `u` does not belong to `branchSet T u w`. -/
lemma notMem_branchSet_self {T : SimpleGraph V} (u w : V) : u ∉ branchSet T u w := by
  rintro ⟨hu, _, _⟩
  exact hu rfl

/-- If `T.Adj u w`, then `w ∈ branchSet T u w`. -/
lemma mem_branchSet_self {T : SimpleGraph V} {u w : V} (huw : T.Adj u w) :
    w ∈ branchSet T u w :=
  ⟨huw.ne.symm, huw.ne.symm, Reachable.refl _⟩

/-- `branchSet T u w` is closed under adjacency in `T` outside `u`. -/
lemma mem_branchSet_of_adj {T : SimpleGraph V} {u w x y : V}
    (hx : x ∈ branchSet T u w) (hxy : T.Adj x y) (hyu : y ≠ u) :
    y ∈ branchSet T u w := by
  obtain ⟨hxu, hwu, hreach⟩ := hx
  refine ⟨hyu, hwu, hreach.trans ?_⟩
  exact Adj.reachable (G := T.induce ({u}ᶜ : Set V)) (u := ⟨x, hxu⟩) (v := ⟨y, hyu⟩) hxy

/-- In a tree `T`, the branch sets `{branchSet T u w | w ∈ N_T(u)}` are pairwise disjoint. -/
lemma IsTree.disjoint_branchSet {T : SimpleGraph V} (hT : T.IsTree) {u w₁ w₂ : V}
    (hw₁ : T.Adj u w₁) (hw₂ : T.Adj u w₂) (hne : w₁ ≠ w₂) :
    Disjoint (branchSet T u w₁) (branchSet T u w₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨hvu, hw₁u, hr₁⟩ := hv₁
  obtain ⟨_, hw₂u, hr₂⟩ := hv₂
  have heq : (T.induce ({u}ᶜ : Set V)).connectedComponentMk ⟨w₁, hw₁u⟩ =
      (T.induce ({u}ᶜ : Set V)).connectedComponentMk ⟨w₂, hw₂u⟩ :=
    ConnectedComponent.sound (hr₁.trans hr₂.symm)
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT u
  have heq' : e ⟨w₁, hw₁⟩ = e ⟨w₂, hw₂⟩ := by
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply,
      TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    exact heq
  have hsub : (⟨w₁, hw₁⟩ : T.neighborSet u) = ⟨w₂, hw₂⟩ := e.injective heq'
  exact hne (congrArg Subtype.val hsub)

/-- Every vertex `v ≠ u` in a tree `T` lies in `branchSet T u w` for a unique neighbor `w` of
`u`. -/
lemma IsTree.existsUnique_neighbor_mem_branchSet {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hvu : v ≠ u) :
    ∃! w : T.neighborSet u, v ∈ branchSet T u w.1 := by
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT u
  let C := (T.induce ({u}ᶜ : Set V)).connectedComponentMk ⟨v, hvu⟩
  refine ⟨e.symm C, ?_, ?_⟩
  · have hC : e (e.symm C) = C := e.apply_symm_apply C
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply] at hC
    exact ⟨hvu, (e.symm C).2.ne.symm, ConnectedComponent.exact hC⟩
  · intro w hw
    apply e.injective
    rw [e.apply_symm_apply, TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    obtain ⟨_, _, hreach⟩ := hw
    exact ConnectedComponent.sound hreach

/-- In a tree `T`, no edge joins two distinct branches of `u`. -/
lemma IsTree.not_adj_of_mem_branchSet_ne {T : SimpleGraph V} (hT : T.IsTree)
    {u w₁ w₂ x y : V} (hw₁ : T.Adj u w₁) (hw₂ : T.Adj u w₂) (hne : w₁ ≠ w₂)
    (hx : x ∈ branchSet T u w₁) (hy : y ∈ branchSet T u w₂) : ¬T.Adj x y := by
  intro hxy
  have hyu : y ≠ u := fun h ↦ notMem_branchSet_self u w₂ (h ▸ hy)
  have hy₁ : y ∈ branchSet T u w₁ := mem_branchSet_of_adj hx hxy hyu
  exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT hw₁ hw₂ hne) hy₁ hy

/-- In a tree `T`, the only vertex in `branchSet T u w` adjacent to `u` is `w`. -/
lemma IsTree.eq_of_mem_branchSet_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {u w x : V} (huw : T.Adj u w) (hx : x ∈ branchSet T u w) (hux : T.Adj u x) :
    x = w := by
  by_contra hne
  exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT hux huw hne) (mem_branchSet_self hux) hx

/-- For any neighbor `w` of `u` in a tree `T`, the induced graph on `branchSet T u w` is a tree. -/
lemma IsTree.isTree_induce_branchSet {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} (huw : T.Adj u w) :
    (T.induce (branchSet T u w)).IsTree := by
  let H := T.induce ({u}ᶜ : Set V)
  let C : H.ConnectedComponent := H.connectedComponentMk ⟨w, huw.ne.symm⟩
  have hHC : C.toSimpleGraph.IsTree :=
    (hT.isAcyclic.induce ({u}ᶜ : Set V)).isTree_connectedComponent C
  let e : C.toSimpleGraph ≃g T.induce (branchSet T u w) :=
    { toEquiv :=
        { toFun := fun ⟨⟨x, hxu⟩, hxC⟩ ↦
            ⟨x, ⟨hxu, huw.ne.symm, ConnectedComponent.exact hxC.symm⟩⟩
          invFun := fun ⟨x, hx⟩ ↦
            ⟨⟨x, hx.1⟩, ConnectedComponent.sound hx.2.2.symm⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact e.isTree_iff.mp hHC

/-- For an edge `u ~ w` in a tree `T`, the two complementary branch sets `branchSet T w u` and
`branchSet T u w` partition `V` with `u ∈ branchSet T w u` and `w ∈ branchSet T u w`. -/
lemma IsTree.branchSet_edge_partition {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} (huw : T.Adj u w) :
    Disjoint (branchSet T w u) (branchSet T u w) ∧
      branchSet T w u ∪ branchSet T u w = Set.univ := by
  classical
  constructor
  · rw [Set.disjoint_left]
    intro v hvu hvw
    obtain ⟨hvw_ne, _, hr₁⟩ := hvu
    obtain ⟨hvu_ne, _, hr₂⟩ := hvw
    let p₁ := hr₁.some.toPath.val.map (Embedding.induce ({w}ᶜ : Set V)).toHom
    have hp₁ : p₁.IsPath := hr₁.some.toPath.property.map (Embedding.induce (G := T) _).injective
    have hw_not : w ∉ p₁.support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
      exact z.2 hz
    let p₂ := hr₂.some.toPath.val.map (Embedding.induce ({u}ᶜ : Set V)).toHom
    have hp₂ : p₂.IsPath := hr₂.some.toPath.property.map (Embedding.induce (G := T) _).injective
    have hu_not : u ∉ p₂.support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
      exact z.2 hz
    let p₂' : T.Walk w v := p₂
    let q : T.Walk u v := Walk.cons huw p₂'
    have hq : q.IsPath := (Walk.cons_isPath_iff huw p₂').mpr ⟨hp₂, hu_not⟩
    have heq := (hT.isAcyclic.subsingleton_path u v).elim ⟨p₁, hp₁⟩ ⟨q, hq⟩
    have hsupp := congrArg (fun x : T.Path u v ↦ x.val.support) heq
    have hw_in : w ∈ q.support := by
      change w ∈ (Walk.cons huw p₂').support
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (Walk.start_mem_support p₂')
    rw [← hsupp] at hw_in
    exact hw_not hw_in
  · ext v
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hvu : v = u
    · left; subst hvu; exact mem_branchSet_self huw.symm
    · by_cases hvw : v = w
      · right; subst hvw; exact mem_branchSet_self huw
      · obtain ⟨p⟩ := hT.connected u v
        let q := p.toPath
        by_cases hwq : w ∈ q.val.support
        · right
          let q' := q.val.dropUntil w hwq
          have hu_not : u ∉ q'.support := by
            have hdecomp := Walk.take_spec q.val hwq
            have hnodup := q.property.support_nodup
            rw [← hdecomp, Walk.support_append] at hnodup
            intro hu_in
            have hu_mem_tail : u ∈ q'.support.tail := by
              cases hs : q'.support with
              | nil => exact (Walk.support_ne_nil q' hs).elim
              | cons a t =>
                have ha : a = w := by
                  have h0 := Walk.head_support q'
                  simpa [hs] using h0
                rw [hs] at hu_in
                simp only [List.mem_cons] at hu_in
                rcases hu_in with rfl | ht
                · exact (huw.ne ha).elim
                · exact ht
            have hu_mem_take : u ∈ (q.val.takeUntil w hwq).support := Walk.start_mem_support _
            exact List.disjoint_of_nodup_append hnodup hu_mem_take hu_mem_tail
          exact ⟨hvu, huw.ne.symm, reachable_induce_compl_of_walk_notMem q' hu_not huw.ne.symm hvu⟩
        · left
          exact ⟨hvw, huw.ne, reachable_induce_compl_of_walk_notMem q.val hwq huw.ne hvw⟩

/-- In a tree `T`, a finset `S` containing `u` is a subtree set of `T` iff for every neighbor `w`
of `u`, `S ∩ branchSet T u w` is either empty or a subtree set of `T[branchSet T u w]` containing
`w`. -/
lemma IsTree.isSubtreeSet_of_mem_iff_branches [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u : V} {S : Finset V} (hu : u ∈ S) :
    IsSubtreeSet T S ↔
      ∀ w : T.neighborSet u,
        (∃ v ∈ S, v ∈ branchSet T u w.1) →
          w.1 ∈ S ∧
            IsSubtreeSet (T.induce (branchSet T u w.1))
              (by classical exact Finset.univ.filter (fun x : branchSet T u w.1 ↦ x.1 ∈ S)) := by
  classical
  constructor
  · intro hS w ⟨v, hvS, hvw⟩
    obtain ⟨p⟩ := hS.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨v, Finset.mem_coe.mpr hvS⟩
    let q := p.toPath
    let qT := q.val.map (Embedding.induce (S : Set V)).toHom
    have hqT_path : qT.IsPath := q.property.map (Embedding.induce (G := T) _).injective
    have hvu : v ≠ u := fun h ↦ notMem_branchSet_self u w.1 (h ▸ hvw)
    have hne_nil : ¬qT.Nil := Walk.not_nil_of_ne hvu.symm
    have hadj_snd : T.Adj u qT.snd := qT.adj_snd hne_nil
    have hu_not_tail : u ∉ qT.tail.support := by
      have hnodup := hqT_path.support_nodup
      rw [← Walk.cons_tail_eq qT hne_nil, Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hsnd_br : v ∈ branchSet T u qT.snd :=
      ⟨hvu, hadj_snd.ne.symm, reachable_induce_compl_of_walk_notMem qT.tail hu_not_tail
        hadj_snd.ne.symm hvu⟩
    have hsnd_eq : qT.snd = w.1 :=
      congrArg Subtype.val ((IsTree.existsUnique_neighbor_mem_branchSet hT hvu).unique
        (y₁ := ⟨qT.snd, hadj_snd⟩) (y₂ := w) hsnd_br hvw)
    have hwS : w.1 ∈ S := by
      rw [← hsnd_eq]
      have hmem : qT.snd ∈ qT.support := Walk.getVert_mem_support qT 1
      rw [Walk.support_map] at hmem
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
      rw [← hz]
      exact Finset.mem_coe.mp z.2
    refine ⟨hwS, ?_⟩
    let Sw : Finset (branchSet T u w.1) :=
      Finset.univ.filter (fun x : branchSet T u w.1 ↦ x.1 ∈ S)
    have hw_Sw : (⟨w.1, mem_branchSet_self w.2⟩ : branchSet T u w.1) ∈ Sw := by
      simp [Sw, hwS]
    have : Nonempty (Sw : Set (branchSet T u w.1)) :=
      ⟨⟨⟨w.1, mem_branchSet_self w.2⟩, Finset.mem_coe.mpr hw_Sw⟩⟩
    refine Connected.mk (fun a b ↦ ?_)
    have reach_w : ∀ x : (Sw : Set (branchSet T u w.1)),
        ((T.induce (branchSet T u w.1)).induce (Sw : Set (branchSet T u w.1))).Reachable
          ⟨⟨w.1, mem_branchSet_self w.2⟩, Finset.mem_coe.mpr hw_Sw⟩ x := by
      intro ⟨⟨x, hx_br⟩, hx_Sw⟩
      have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx_Sw)).2
      obtain ⟨px⟩ := hS.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨x, Finset.mem_coe.mpr hxS⟩
      let qx := px.toPath
      let qxT := qx.val.map (Embedding.induce (S : Set V)).toHom
      have hqxT_path : qxT.IsPath := qx.property.map (Embedding.induce (G := T) _).injective
      have hxu : x ≠ u := fun h ↦ notMem_branchSet_self u w.1 (h ▸ hx_br)
      have hqx_ne : ¬qxT.Nil := Walk.not_nil_of_ne hxu.symm
      have hu_not_qx : u ∉ qxT.tail.support := by
        have hnodup := hqxT_path.support_nodup
        rw [← Walk.cons_tail_eq qxT hqx_ne, Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      have hqx_snd_adj : T.Adj u qxT.snd := qxT.adj_snd hqx_ne
      have hx_snd_br : x ∈ branchSet T u qxT.snd :=
        ⟨hxu, hqx_snd_adj.ne.symm, reachable_induce_compl_of_walk_notMem qxT.tail hu_not_qx
          hqx_snd_adj.ne.symm hxu⟩
      have hqx_snd_eq : qxT.snd = w.1 :=
        congrArg Subtype.val ((IsTree.existsUnique_neighbor_mem_branchSet hT hxu).unique
          (y₁ := ⟨qxT.snd, hqx_snd_adj⟩) (y₂ := w) hx_snd_br hx_br)
      have htail_in_S : ∀ z ∈ qxT.tail.support, z ∈ S := by
        intro z hz
        have hz' : z ∈ qxT.support := by
          rw [← Walk.cons_tail_eq qxT hqx_ne, Walk.support_cons]
          exact List.mem_cons_of_mem _ hz
        rw [Walk.support_map] at hz'
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz'
        exact Finset.mem_coe.mp y.2
      have hlift_Sw : ∀ {a b : V} (r : T.Walk a b),
          (∀ z ∈ r.support, z ∈ S) → u ∉ r.support →
          ∀ (ha : a ∈ branchSet T u w.1) (haS : a ∈ S)
            (hb : b ∈ branchSet T u w.1) (hbS : b ∈ S),
            ((T.induce (branchSet T u w.1)).induce (Sw : Set (branchSet T u w.1))).Reachable
              ⟨⟨a, ha⟩, Finset.mem_coe.mpr (by simp [Sw, haS])⟩
              ⟨⟨b, hb⟩, Finset.mem_coe.mpr (by simp [Sw, hbS])⟩ := by
        intro a b r
        induction r with
        | nil => intro _ _ _ _ _ _; exact Reachable.refl _
        | @cons x₁ y₁ z₁ hxy r ih =>
          intro hS_r hu_r hx_br hxS hz_br hzS
          have hyu : y₁ ≠ u := fun h ↦ hu_r (by
            rw [Walk.support_cons, List.mem_cons]; right; rw [← h]; exact Walk.start_mem_support r)
          have hy_br : y₁ ∈ branchSet T u w.1 := mem_branchSet_of_adj hx_br hxy hyu
          have hyS : y₁ ∈ S := hS_r y₁
            (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr (Walk.start_mem_support r))
          have hstep : ((T.induce (branchSet T u w.1)).induce (Sw : Set (branchSet T u w.1))).Adj
              ⟨⟨x₁, hx_br⟩, Finset.mem_coe.mpr (by simp [Sw, hxS])⟩
              ⟨⟨y₁, hy_br⟩, Finset.mem_coe.mpr (by simp [Sw, hyS])⟩ := hxy
          exact hstep.reachable.trans
            (ih (fun z hz ↦ hS_r z (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hz))
              (fun h ↦ hu_r (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr h))
              hy_br hyS hz_br hzS)
      have hsnd_br' : qxT.snd ∈ branchSet T u w.1 := by
        rw [hqx_snd_eq]; exact mem_branchSet_self w.2
      have hsnd_S' : qxT.snd ∈ S := by rw [hqx_snd_eq]; exact hwS
      have hres := hlift_Sw qxT.tail htail_in_S hu_not_qx hsnd_br' hsnd_S' hx_br hxS
      have hcast : (⟨⟨qxT.snd, hsnd_br'⟩, Finset.mem_coe.mpr
            (by simp only [Sw, Finset.mem_filter, Finset.mem_univ, true_and]; exact hsnd_S')⟩ :
          (Sw : Set (branchSet T u w.1))) =
          ⟨⟨w.1, mem_branchSet_self w.2⟩, Finset.mem_coe.mpr hw_Sw⟩ := by
        ext; exact hqx_snd_eq
      rw [hcast] at hres
      exact hres
    exact (reach_w a).symm.trans (reach_w b)
  · intro hall
    have : Nonempty (S : Set V) := ⟨⟨u, Finset.mem_coe.mpr hu⟩⟩
    refine Connected.mk (fun a b ↦ ?_)
    have reach_u : ∀ x : (S : Set V),
        (T.induce (S : Set V)).Reachable ⟨u, Finset.mem_coe.mpr hu⟩ x := by
      intro ⟨x, hx⟩
      have hxS : x ∈ S := Finset.mem_coe.mp hx
      by_cases hxu : x = u
      · subst hxu; exact Reachable.refl _
      · obtain ⟨w, hxw, _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT hxu
        obtain ⟨hwS, hconn⟩ := hall w ⟨x, hxS, hxw⟩
        let Sw : Finset (branchSet T u w.1) :=
          Finset.univ.filter (fun y : branchSet T u w.1 ↦ y.1 ∈ S)
        have hstep : (T.induce (S : Set V)).Adj ⟨u, Finset.mem_coe.mpr hu⟩
            ⟨w.1, Finset.mem_coe.mpr hwS⟩ := w.2
        have hw_Sw : (⟨w.1, mem_branchSet_self w.2⟩ : branchSet T u w.1) ∈ Sw := by
          simp [Sw, hwS]
        have hx_Sw : (⟨x, hxw⟩ : branchSet T u w.1) ∈ Sw := by
          simp [Sw, hxS]
        have hreach_Sw := hconn.preconnected
          ⟨⟨w.1, mem_branchSet_self w.2⟩, Finset.mem_coe.mpr hw_Sw⟩
          ⟨⟨x, hxw⟩, Finset.mem_coe.mpr hx_Sw⟩
        let emb : (T.induce (branchSet T u w.1)).induce (Sw : Set (branchSet T u w.1)) →g
            T.induce (S : Set V) :=
          { toFun := fun y ↦ ⟨y.1.1, Finset.mem_coe.mpr
              (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2⟩
            map_rel' := fun h ↦ h }
        exact hstep.reachable.trans (hreach_Sw.map emb)
    exact (reach_u a).symm.trans (reach_u b)

/-- Product formula for `f_T(u)` in a finite tree `T`:
`f_T(u) = ∏_{w ∈ N_T(u)} (f_{T_w}(w) + 1)`, where `T_w = T[branchSet T u w]`. -/
theorem IsTree.subtreeCountAt_eq_prod_branches [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (u : V) :
    subtreeCountAt T u = by
      classical
      exact ∏ w : T.neighborSet u,
        (@subtreeCountAt _ (T.induce (branchSet T u w.1)) (Fintype.ofFinite _)
          ⟨w.1, mem_branchSet_self w.2⟩ + 1) := by
  classical
  let Choice (w : T.neighborSet u) : Finset (Option (Finset (branchSet T u w.1))) :=
    insert none (((subtreeSets (T.induce (branchSet T u w.1))).filter
      (fun A ↦ (⟨w.1, mem_branchSet_self w.2⟩ : branchSet T u w.1) ∈ A)).image some)
  have hcard_choice : ∀ w : T.neighborSet u,
      (Choice w).card =
        @subtreeCountAt _ (T.induce (branchSet T u w.1)) (Fintype.ofFinite _)
          ⟨w.1, mem_branchSet_self w.2⟩ + 1 := by
    intro w
    have hnot : (none : Option (Finset (branchSet T u w.1))) ∉
        (((subtreeSets (T.induce (branchSet T u w.1))).filter
          (fun A ↦ (⟨w.1, mem_branchSet_self w.2⟩ : branchSet T u w.1) ∈ A)).image some) := by
      simp
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Option.some_injective _)]
    rw [@subtreeCountAt_def (branchSet T u w.1) (Fintype.ofFinite _) (T.induce (branchSet T u w.1))
      ⟨w.1, mem_branchSet_self w.2⟩]
    convert rfl
  have hprod : (∏ w : T.neighborSet u,
      (@subtreeCountAt _ (T.induce (branchSet T u w.1)) (Fintype.ofFinite _)
        ⟨w.1, mem_branchSet_self w.2⟩ + 1)) = (Fintype.piFinset Choice).card := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun w _ ↦ (hcard_choice w).symm
  rw [hprod]
  let restrict (S : Finset V) (w : T.neighborSet u) : Option (Finset (branchSet T u w.1)) :=
    let A : Finset (branchSet T u w.1) := Finset.univ.filter (fun x ↦ x.1 ∈ S)
    if A.Nonempty then some A else none
  let assemble (f : ∀ w : T.neighborSet u, Option (Finset (branchSet T u w.1))) : Finset V :=
    insert u (Finset.univ.biUnion fun w : T.neighborSet u ↦
      match f w with
      | none => ∅
      | some A => A.map (Function.Embedding.subtype _))
  have hfilt_assemble : ∀ (f : ∀ w : T.neighborSet u, Option (Finset (branchSet T u w.1)))
      (w : T.neighborSet u),
      Finset.univ.filter (fun x : branchSet T u w.1 ↦ x.1 ∈ assemble f) =
        match f w with | none => ∅ | some A => A := by
    intro f w
    ext ⟨x, hxw⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, assemble, Finset.mem_insert,
      Finset.mem_biUnion]
    have hxu : x ≠ u := fun h ↦ notMem_branchSet_self u w.1 (h ▸ hxw)
    simp only [hxu, false_or]
    constructor
    · rintro ⟨w', hw'x⟩
      cases hfw' : f w' with
      | none => simp [hfw'] at hw'x
      | some A' =>
        rw [hfw'] at hw'x
        obtain ⟨⟨y, hyw'⟩, hyA', rfl⟩ := Finset.mem_map.mp hw'x
        have hw_eq : w' = w :=
          (IsTree.existsUnique_neighbor_mem_branchSet hT hxu).unique hyw' hxw
        subst hw_eq
        rw [hfw']
        exact hyA'
    · intro hx
      refine ⟨w, ?_⟩
      cases hfw : f w with
      | none => simp [hfw] at hx
      | some A =>
        simp only [hfw] at hx ⊢
        exact Finset.mem_map.mpr ⟨⟨x, hxw⟩, hx, rfl⟩
  refine Finset.card_bij (fun S _ ↦ restrict S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS
    rw [Fintype.mem_piFinset]
    intro w
    simp only [restrict, Choice]
    set A : Finset (branchSet T u w.1) := Finset.univ.filter (fun x ↦ x.1 ∈ S)
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceIte]
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      refine ⟨A, ?_, rfl⟩
      obtain ⟨⟨v, hvw⟩, hvA⟩ := hA
      have hvS : v ∈ S := (Finset.mem_filter.mp hvA).2
      have hbr := (IsTree.isSubtreeSet_of_mem_iff_branches hT hS.2).mp hS.1 w ⟨v, hvS, hvw⟩
      rw [Finset.mem_filter, mem_subtreeSets_iff]
      refine ⟨hbr.2, ?_⟩
      simp [A, hbr.1]
    · simp only [hA, ↓reduceIte]
      exact Finset.mem_insert_self _ _
  · intro S₁ hS₁ S₂ hS₂ hEq
    simp only [Finset.mem_filter] at hS₁ hS₂
    ext v
    by_cases hvu : v = u
    · subst hvu; exact iff_of_true hS₁.2 hS₂.2
    · obtain ⟨w, hvw, _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT hvu
      have hEqw := congrFun hEq w
      simp only [restrict] at hEqw
      set A₁ : Finset (branchSet T u w.1) := Finset.univ.filter (fun x ↦ x.1 ∈ S₁)
      set A₂ : Finset (branchSet T u w.1) := Finset.univ.filter (fun x ↦ x.1 ∈ S₂)
      have hAeq : A₁ = A₂ := by
        by_cases h1 : A₁.Nonempty <;> by_cases h2 : A₂.Nonempty
        · simp only [h1, h2, ↓reduceIte] at hEqw
          exact Option.some_injective _ hEqw
        · simp only [h1, h2, ↓reduceIte] at hEqw; exact absurd hEqw (by simp)
        · simp only [h1, h2, ↓reduceIte] at hEqw; exact absurd hEqw (by simp)
        · rw [Finset.not_nonempty_iff_eq_empty] at h1 h2; exact h1.trans h2.symm
      have hmem : (⟨v, hvw⟩ : branchSet T u w.1) ∈ A₁ ↔ (⟨v, hvw⟩ : branchSet T u w.1) ∈ A₂ := by
        rw [hAeq]
      simpa [A₁, A₂] using hmem
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    refine ⟨assemble f, ?_, ?_⟩
    · have hu_in : u ∈ assemble f := Finset.mem_insert_self _ _
      simp only [Finset.mem_filter, mem_subtreeSets_iff]
      refine ⟨?_, hu_in⟩
      rw [IsTree.isSubtreeSet_of_mem_iff_branches hT hu_in]
      intro w ⟨v, hv_ass, hvw⟩
      have hfilt := hfilt_assemble f w
      cases hfw : f w with
      | none =>
        have hv_filt : (⟨v, hvw⟩ : branchSet T u w.1) ∈
            Finset.univ.filter (fun x : branchSet T u w.1 ↦ x.1 ∈ assemble f) := by
          simp [hv_ass]
        rw [hfilt, hfw] at hv_filt
        simp at hv_filt
      | some A =>
        have hfw_mem := hf w
        rw [hfw] at hfw_mem
        simp only [Choice, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
          Option.some.injEq, false_or] at hfw_mem
        obtain ⟨A', hA', rfl⟩ := hfw_mem
        rw [Finset.mem_filter, mem_subtreeSets_iff] at hA'
        rw [hfilt, hfw]
        refine ⟨?_, hA'.1⟩
        simp only [assemble, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
        right
        refine ⟨w, ?_⟩
        rw [hfw]
        exact Finset.mem_map.mpr ⟨⟨w.1, mem_branchSet_self w.2⟩, hA'.2, rfl⟩
    · funext w
      simp only [restrict, hfilt_assemble f w]
      cases hfw : f w with
      | none => simp
      | some A =>
        have hfw_mem := hf w
        rw [hfw] at hfw_mem
        simp only [Choice, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
          Option.some.injEq, false_or] at hfw_mem
        obtain ⟨A', hA', rfl⟩ := hfw_mem
        rw [Finset.mem_filter, mem_subtreeSets_iff] at hA'
        simp [hA'.1.nonempty]

/-- Sum formula for `F(T - u)` over the branches attached to `u` in a finite tree `T`. -/
theorem IsTree.subtreeCount_deleteVertex_eq_sum_branches [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) [Fintype ({u}ᶜ : Set V)] :
    subtreeCount (T.induce ({u}ᶜ : Set V)) = by
      classical
      exact ∑ w : T.neighborSet u,
        @subtreeCount _ (T.induce (branchSet T u w.1)) (Fintype.ofFinite _) := by
  classical
  rw [subtreeCount_eq_sum_connectedComponent]
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT u
  let _ : Fintype (T.induce ({u}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  rw [← Equiv.sum_comp e (fun C ↦ @subtreeCount _ ((T.induce ({u}ᶜ : Set V)).induce C.supp)
    (Fintype.ofFinite _))]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    let iso : (T.induce ({u}ᶜ : Set V)).induce (e w).supp ≃g T.induce (branchSet T u w.1) :=
      { toEquiv :=
          { toFun := fun ⟨⟨x, hxu⟩, hxC⟩ ↦
              ⟨x, by
                rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply] at hxC
                exact ⟨hxu, w.2.ne.symm, ConnectedComponent.exact hxC.symm⟩⟩
            invFun := fun ⟨x, hx⟩ ↦
              ⟨⟨x, hx.1⟩, by
                rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
                exact ConnectedComponent.sound hx.2.2.symm⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact @Iso.subtreeCount_eq _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) _ _ iso

/-- For an edge `u ~ w` in a tree `T`, `f_T(u / w) = f_{T[branchSet T w u]}(u)`. -/
theorem IsTree.subtreeCountAvoiding_of_adj [Fintype V] {T : SimpleGraph V} (_hT : T.IsTree)
    {u w : V} (huw : T.Adj u w) [Fintype (branchSet T w u)] :
    subtreeCountAvoiding T u w =
      subtreeCountAt (T.induce (branchSet T w u)) ⟨u, mem_branchSet_self huw.symm⟩ := by
  classical
  rw [subtreeCountAt_induce_eq_card_filter]
  rw [subtreeCountAvoiding_def]
  congr 1
  ext S
  simp only [Finset.mem_filter, mem_subtreeSets_iff]
  constructor
  · rintro ⟨hS, huS, hwS⟩
    refine ⟨hS, huS, fun v hvS ↦ ?_⟩
    obtain ⟨p⟩ := hS.preconnected ⟨u, Finset.mem_coe.mpr huS⟩ ⟨v, Finset.mem_coe.mpr hvS⟩
    have hw_not : w ∉ (p.map (Embedding.induce (S : Set V)).toHom).support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
      exact hwS (hz ▸ Finset.mem_coe.mp z.2)
    have hvw : v ≠ w := fun h ↦ hwS (h ▸ hvS)
    exact ⟨hvw, huw.ne, reachable_induce_compl_of_walk_notMem
      (p.map (Embedding.induce (S : Set V)).toHom) hw_not huw.ne hvw⟩
  · rintro ⟨hS, huS, hsub⟩
    exact ⟨hS, huS, fun hwS ↦ notMem_branchSet_self w u (hsub w hwS)⟩

/-- For an edge `u ~ w` in a tree `T`, `f_T(u * w) = f_T(u / w) * f_T(w / u)`. -/
theorem IsTree.subtreeCountContaining_of_adj [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} (huw : T.Adj u w) :
    subtreeCountContaining T u w = subtreeCountAvoiding T u w * subtreeCountAvoiding T w u := by
  classical
  have hpart := IsTree.branchSet_edge_partition hT huw
  let F₁ := (subtreeSets T).filter (fun S ↦ u ∈ S ∧ w ∉ S)
  let F₂ := (subtreeSets T).filter (fun S ↦ w ∈ S ∧ u ∉ S)
  rw [subtreeCountContaining_def, subtreeCountAvoiding_def, subtreeCountAvoiding_def]
  change ((subtreeSets T).filter (fun S ↦ u ∈ S ∧ w ∈ S)).card = F₁.card * F₂.card
  rw [← Finset.card_product]
  have hsub₁ : ∀ S ∈ F₁, ∀ v ∈ S, v ∈ branchSet T w u := by
    intro S hS v hv
    simp only [F₁, Finset.mem_filter, mem_subtreeSets_iff] at hS
    have hvw : v ≠ w := fun h ↦ hS.2.2 (h ▸ hv)
    obtain ⟨p⟩ := hS.1.preconnected ⟨u, Finset.mem_coe.mpr hS.2.1⟩ ⟨v, Finset.mem_coe.mpr hv⟩
    have hw_not : w ∉ (p.map (Embedding.induce (S : Set V)).toHom).support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
      exact hS.2.2 (hz ▸ Finset.mem_coe.mp z.2)
    exact ⟨hvw, huw.ne, reachable_induce_compl_of_walk_notMem
      (p.map (Embedding.induce (S : Set V)).toHom) hw_not huw.ne hvw⟩
  have hsub₂ : ∀ S ∈ F₂, ∀ v ∈ S, v ∈ branchSet T u w := by
    intro S hS v hv
    simp only [F₂, Finset.mem_filter, mem_subtreeSets_iff] at hS
    have hvu : v ≠ u := fun h ↦ hS.2.2 (h ▸ hv)
    obtain ⟨p⟩ := hS.1.preconnected ⟨w, Finset.mem_coe.mpr hS.2.1⟩ ⟨v, Finset.mem_coe.mpr hv⟩
    have hu_not : u ∉ (p.map (Embedding.induce (S : Set V)).toHom).support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
      exact hS.2.2 (hz ▸ Finset.mem_coe.mp z.2)
    exact ⟨hvu, huw.ne.symm, reachable_induce_compl_of_walk_notMem
      (p.map (Embedding.induce (S : Set V)).toHom) hu_not huw.ne.symm hvu⟩
  refine (Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_).symm
  · intro ⟨S₁, S₂⟩ hp
    rw [Finset.mem_product] at hp
    have h1 := hp.1
    have h2 := hp.2
    simp only [F₁, F₂, Finset.mem_filter, mem_subtreeSets_iff] at h1 h2
    rw [Finset.mem_filter, mem_subtreeSets_iff]
    refine ⟨?_, Finset.mem_union_left _ h1.2.1, Finset.mem_union_right _ h2.2.1⟩
    have : Nonempty ((S₁ ∪ S₂ : Finset V) : Set V) :=
      ⟨⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ h1.2.1)⟩⟩
    refine Connected.mk (fun a b ↦ ?_)
    have reach_u : ∀ x : ((S₁ ∪ S₂ : Finset V) : Set V),
        (T.induce ((S₁ ∪ S₂ : Finset V) : Set V)).Reachable
          ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ h1.2.1)⟩ x := by
      intro ⟨x, hx⟩
      have hx' : x ∈ S₁ ∨ x ∈ S₂ := Finset.mem_union.mp (Finset.mem_coe.mp hx)
      rcases hx' with hx1 | hx2
      · let emb : T.induce (S₁ : Set V) →g T.induce ((S₁ ∪ S₂ : Finset V) : Set V) :=
          { toFun := fun y ↦ ⟨y.1, Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_coe.mp y.2))⟩
            map_rel' := fun h ↦ h }
        exact (h1.1.preconnected ⟨u, Finset.mem_coe.mpr h1.2.1⟩
          ⟨x, Finset.mem_coe.mpr hx1⟩).map emb
      · let emb : T.induce (S₂ : Set V) →g T.induce ((S₁ ∪ S₂ : Finset V) : Set V) :=
          { toFun := fun y ↦ ⟨y.1, Finset.mem_coe.mpr
              (Finset.mem_union_right _ (Finset.mem_coe.mp y.2))⟩
            map_rel' := fun h ↦ h }
        have huw' : (T.induce ((S₁ ∪ S₂ : Finset V) : Set V)).Adj
            ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ h1.2.1)⟩
            ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ h2.2.1)⟩ := huw
        exact huw'.reachable.trans
          ((h2.1.preconnected ⟨w, Finset.mem_coe.mpr h2.2.1⟩ ⟨x, Finset.mem_coe.mpr hx2⟩).map emb)
    exact (reach_u a).symm.trans (reach_u b)
  · intro ⟨S₁, S₂⟩ hp ⟨T₁, T₂⟩ hq hEq
    rw [Finset.mem_product] at hp hq
    have hdisj : ∀ x ∈ S₁ ∪ T₁, ∀ y ∈ S₂ ∪ T₂, x ≠ y := by
      intro x hx y hy hxy
      have hx' : x ∈ branchSet T w u := by
        rcases Finset.mem_union.mp hx with hx1 | hx1
        · exact hsub₁ S₁ hp.1 x hx1
        · exact hsub₁ T₁ hq.1 x hx1
      have hy' : y ∈ branchSet T u w := by
        rcases Finset.mem_union.mp hy with hy2 | hy2
        · exact hsub₂ S₂ hp.2 y hy2
        · exact hsub₂ T₂ hq.2 y hy2
      exact Set.disjoint_left.mp hpart.1 hx' (hxy ▸ hy')
    ext x
    · constructor
      · intro hx
        have : x ∈ T₁ ∪ T₂ := hEq ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.mp this with hx1 | hx2
        · exact hx1
        · exact (hdisj x (Finset.mem_union_left _ hx) x (Finset.mem_union_right _ hx2) rfl).elim
      · intro hx
        have : x ∈ S₁ ∪ S₂ := hEq.symm ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.mp this with hx1 | hx2
        · exact hx1
        · exact (hdisj x (Finset.mem_union_right _ hx) x (Finset.mem_union_left _ hx2) rfl).elim
    · constructor
      · intro hx
        have : x ∈ T₁ ∪ T₂ := hEq ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp this with hx1 | hx2
        · exact (hdisj x (Finset.mem_union_right _ hx1) x (Finset.mem_union_left _ hx) rfl).elim
        · exact hx2
      · intro hx
        have : x ∈ S₁ ∪ S₂ := hEq.symm ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp this with hx1 | hx2
        · exact (hdisj x (Finset.mem_union_left _ hx1) x (Finset.mem_union_right _ hx) rfl).elim
        · exact hx2
  · intro S hS
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS
    let S₁ : Finset V := S.filter (fun v ↦ v ∈ branchSet T w u)
    let S₂ : Finset V := S.filter (fun v ↦ v ∈ branchSet T u w)
    have hunion : S₁ ∪ S₂ = S := by
      ext v
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      have hv : v ∈ branchSet T w u ∪ branchSet T u w := hpart.2 ▸ Set.mem_univ v
      rcases hv with h1 | h2 <;> tauto
    have hS₁ : S₁ ∈ F₁ := by
      simp only [F₁, Finset.mem_filter, mem_subtreeSets_iff]
      refine ⟨?_, ?_, ?_⟩
      · have hbr := (IsTree.isSubtreeSet_of_mem_iff_branches hT hS.2.2).mp hS.1 ⟨u, huw.symm⟩
          ⟨u, hS.2.1, mem_branchSet_self huw.symm⟩
        have hmap : (Finset.univ.filter (fun x : branchSet T w u ↦ x.1 ∈ S)).map
            (Function.Embedding.subtype _) = S₁ := by
          ext v
          simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
            Finset.mem_filter, Finset.mem_univ, true_and, S₁]
          exact ⟨fun ⟨a, ha, haS, heq⟩ ↦ ⟨heq ▸ haS, heq ▸ ha⟩, fun ⟨hvS, hv⟩ ↦ ⟨v, hv, hvS, rfl⟩⟩
        rw [← hmap]
        exact (isSubtreeSet_induce_iff T (branchSet T w u) _).mp hbr.2
      · simp [S₁, hS.2.1, mem_branchSet_self huw.symm]
      · simp [S₁, notMem_branchSet_self]
    have hS₂ : S₂ ∈ F₂ := by
      simp only [F₂, Finset.mem_filter, mem_subtreeSets_iff]
      refine ⟨?_, ?_, ?_⟩
      · have hbr := (IsTree.isSubtreeSet_of_mem_iff_branches hT hS.2.1).mp hS.1 ⟨w, huw⟩
          ⟨w, hS.2.2, mem_branchSet_self huw⟩
        have hmap : (Finset.univ.filter (fun x : branchSet T u w ↦ x.1 ∈ S)).map
            (Function.Embedding.subtype _) = S₂ := by
          ext v
          simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
            Finset.mem_filter, Finset.mem_univ, true_and, S₂]
          exact ⟨fun ⟨a, ha, haS, heq⟩ ↦ ⟨heq ▸ haS, heq ▸ ha⟩, fun ⟨hvS, hv⟩ ↦ ⟨v, hv, hvS, rfl⟩⟩
        rw [← hmap]
        exact (isSubtreeSet_induce_iff T (branchSet T u w) _).mp hbr.2
      · simp [S₂, hS.2.2, mem_branchSet_self huw]
      · simp [S₂, notMem_branchSet_self]
    exact ⟨(S₁, S₂), Finset.mem_product.mpr ⟨hS₁, hS₂⟩, hunion⟩

end TreeBranches

/-! ### 4. Path Graphs and Star Graphs -/

section PathAndStar

/-- A nonempty subset `S : Finset (Fin n)` is a subtree set of `pathGraph n` iff it is a nonempty
interval `[a, b]` (i.e., `∀ x, a ≤ x → x ≤ b → x ∈ S`). -/
lemma isSubtreeSet_pathGraph_iff {n : ℕ} (S : Finset (Fin n)) :
    IsSubtreeSet (pathGraph n) S ↔
      ∃ (a b : Fin n), a ≤ b ∧ ∀ x : Fin n, x ∈ S ↔ a ≤ x ∧ x ≤ b := by
  constructor
  · intro hS
    have hne := hS.nonempty
    let a := S.min' hne
    let b := S.max' hne
    refine ⟨a, b, S.min'_le b (S.max'_mem hne), fun x ↦ ?_⟩
    constructor
    · intro hx; exact ⟨S.min'_le x hx, S.le_max' x hx⟩
    · rintro ⟨hax, hxb⟩
      by_contra hxS
      obtain ⟨p⟩ := hS.preconnected ⟨a, Finset.mem_coe.mpr (S.min'_mem hne)⟩
        ⟨b, Finset.mem_coe.mpr (S.max'_mem hne)⟩
      have hit : ∀ {u v : (S : Set (Fin n))}
          (r : ((pathGraph n).induce (S : Set (Fin n))).Walk u v),
          u.1 ≤ x → x ≤ v.1 → ∃ z ∈ r.support, z.1 = x := by
        intro u v r
        induction r with
        | @nil u₀ =>
          intro hux hxv
          exact ⟨u₀, by simp, le_antisymm hux hxv⟩
        | @cons c d e hcd r ih =>
          intro hcx hxe
          by_cases hdx : d.1 ≤ x
          · obtain ⟨z, hz, hzx⟩ := ih hdx hxe
            exact ⟨z, by simp [hz], hzx⟩
          · push Not at hdx
            have hadj : (pathGraph n).Adj c.1 d.1 := hcd
            rw [pathGraph_adj] at hadj
            have hcx_eq : c.1 = x := by
              apply Fin.ext
              have : c.1.val ≤ x.val := hcx
              have : x.val < d.1.val := hdx
              omega
            exact ⟨c, by simp, hcx_eq⟩
      obtain ⟨z, -, hzx⟩ := hit p hax hxb
      exact hxS (hzx ▸ Finset.mem_coe.mp z.2)
  · rintro ⟨a, b, hab, hS⟩
    have haS : a ∈ S := (hS a).mpr ⟨le_rfl, hab⟩
    have : Nonempty (S : Set (Fin n)) := ⟨⟨a, Finset.mem_coe.mpr haS⟩⟩
    refine Connected.mk (fun u v ↦ ?_)
    have reach_up : ∀ (k : ℕ) (x : Fin n) (hx : x ∈ S), x.val = a.val + k →
        ((pathGraph n).induce (S : Set (Fin n))).Reachable
          ⟨a, Finset.mem_coe.mpr haS⟩ ⟨x, Finset.mem_coe.mpr hx⟩ := by
      intro k
      induction k with
      | zero =>
        intro x hx hval
        have hxa : x = a := Fin.ext (by omega)
        subst hxa
        exact Reachable.refl _
      | succ k ih =>
        intro x hx hval
        have hxb : x ≤ b := ((hS x).mp hx).2
        let y : Fin n := ⟨a.val + k, by omega⟩
        have hyS : y ∈ S := (hS y).mpr ⟨by change a.val ≤ a.val + k; omega,
          by change a.val + k ≤ b.val; have : x.val ≤ b.val := hxb; omega⟩
        have hadj : ((pathGraph n).induce (S : Set (Fin n))).Adj
            ⟨y, Finset.mem_coe.mpr hyS⟩ ⟨x, Finset.mem_coe.mpr hx⟩ := by
          change (pathGraph n).Adj y x
          rw [pathGraph_adj]
          left
          change a.val + k + 1 = x.val
          omega
        exact (ih y hyS rfl).trans hadj.reachable
    have hu_ge : a ≤ u.1 := ((hS u.1).mp (Finset.mem_coe.mp u.2)).1
    have hv_ge : a ≤ v.1 := ((hS v.1).mp (Finset.mem_coe.mp v.2)).1
    exact (reach_up (u.1.val - a.val) u.1 (Finset.mem_coe.mp u.2) (by omega)).symm.trans
      (reach_up (v.1.val - a.val) v.1 (Finset.mem_coe.mp v.2) (by omega))

/-- Lemma 2.5 formula: on the `n`-vertex path `P_n`, the number of subtrees containing vertex `k`
(0-indexed, `k : Fin n`) is `(k + 1) * (n - k)`. -/
theorem subtreeCountAt_pathGraph (n : ℕ) (k : Fin n) :
    subtreeCountAt (pathGraph n) k = (k.val + 1) * (n - k.val) := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter (fun a : Fin n ↦ a ≤ k)
  let R : Finset (Fin n) := Finset.univ.filter (fun b : Fin n ↦ k ≤ b)
  have hL : L.card = k.val + 1 := by
    let e : Fin (k.val + 1) ↪ Fin n := ⟨fun i ↦ ⟨i.val, by omega⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hEq : L = Finset.univ.map e := by
      ext a
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro ha; exact ⟨⟨a.val, by change a.val ≤ k.val at ha; omega⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; change i.val ≤ k.val; omega
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hR : R.card = n - k.val := by
    let e : Fin (n - k.val) ↪ Fin n :=
      ⟨fun i ↦ ⟨k.val + i.val, by omega⟩, fun a b h ↦ by
        have hval : k.val + a.val = k.val + b.val := congrArg Fin.val h
        exact Fin.ext (Nat.add_left_cancel hval)⟩
    have hEq : R = Finset.univ.map e := by
      ext b
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hb; exact ⟨⟨b.val - k.val, by change k.val ≤ b.val at hb; omega⟩,
          Fin.ext (by
            change k.val + (b.val - k.val) = b.val
            change k.val ≤ b.val at hb
            omega)⟩
      · rintro ⟨i, rfl⟩; change k.val ≤ k.val + i.val; omega
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hAt : subtreeCountAt (pathGraph n) k =
      ((subtreeSets (pathGraph n)).filter (fun S ↦ k ∈ S)).card := by
    rw [subtreeCountAt_def]; convert rfl
  rw [hAt, ← hL, ← hR, ← Finset.card_product]
  let interval (a b : Fin n) : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ a ≤ x ∧ x ≤ b)
  refine (Finset.card_bij (fun p _ ↦ interval p.1 p.2) ?_ ?_ ?_).symm
  · intro ⟨a, b⟩ hp
    rw [Finset.mem_product] at hp
    have ha : a ≤ k := (Finset.mem_filter.mp hp.1).2
    have hb : k ≤ b := (Finset.mem_filter.mp hp.2).2
    rw [Finset.mem_filter, mem_subtreeSets_iff, isSubtreeSet_pathGraph_iff]
    exact ⟨⟨a, b, ha.trans hb, fun x ↦ by simp [interval]⟩, by simp [interval, ha, hb]⟩
  · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
    rw [Finset.mem_product] at hp₁ hp₂
    have hab₁ : a₁ ≤ b₁ := (Finset.mem_filter.mp hp₁.1).2.trans (Finset.mem_filter.mp hp₁.2).2
    have hab₂ : a₂ ≤ b₂ := (Finset.mem_filter.mp hp₂.1).2.trans (Finset.mem_filter.mp hp₂.2).2
    have ha1_in : a₁ ∈ interval a₂ b₂ := hEq ▸ by simp [interval, hab₁]
    have ha2_in : a₂ ∈ interval a₁ b₁ := hEq.symm ▸ by simp [interval, hab₂]
    have hb1_in : b₁ ∈ interval a₂ b₂ := hEq ▸ by simp [interval, hab₁]
    have hb2_in : b₂ ∈ interval a₁ b₁ := hEq.symm ▸ by simp [interval, hab₂]
    simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and] at ha1_in ha2_in
    simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and] at hb1_in hb2_in
    exact Prod.ext (le_antisymm ha2_in.1 ha1_in.1) (le_antisymm hb1_in.2 hb2_in.2)
  · intro S hS
    rw [Finset.mem_filter, mem_subtreeSets_iff, isSubtreeSet_pathGraph_iff] at hS
    obtain ⟨⟨a, b, _, hS_iff⟩, hkS⟩ := hS
    have hka := (hS_iff k).mp hkS
    refine ⟨(a, b), Finset.mem_product.mpr ⟨by simp [L, hka.1], by simp [R, hka.2]⟩, ?_⟩
    ext x
    simp [interval, hS_iff x]

/-- Lemma 2.1 count: the `n`-vertex path `P_n` has `Nat.choose (n + 1) 2` subtrees. -/
theorem subtreeCount_pathGraph (n : ℕ) :
    subtreeCount (pathGraph n) = (n + 1).choose 2 := by
  induction n with
  | zero =>
    classical
    have hempty : subtreeSets (pathGraph 0) = ∅ := by
      ext S
      simp only [mem_subtreeSets_iff, Finset.notMem_empty, iff_false]
      intro hS
      obtain ⟨u, _⟩ := hS.nonempty
      exact Fin.elim0 u
    rw [subtreeCount_def, hempty]; simp
  | succ n ih =>
    classical
    have hdel := subtreeCount_eq_at_add_delete (pathGraph (n + 1)) (0 : Fin (n + 1))
    have hat := subtreeCountAt_pathGraph (n + 1) (0 : Fin (n + 1))
    let e : (pathGraph (n + 1)).induce ({(0 : Fin (n + 1))}ᶜ : Set (Fin (n + 1))) ≃g pathGraph n :=
      { toEquiv :=
          { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val - 1, by
              have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
              omega⟩
            invFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
            left_inv := fun ⟨i, hi⟩ ↦ by
              apply Subtype.ext; apply Fin.ext
              have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
              change (i.val - 1) + 1 = i.val
              omega
            right_inv := fun j ↦ by apply Fin.ext; simp }
        map_rel_iff' := fun {a b} ↦ by
          change (pathGraph n).Adj ⟨a.1.val - 1, _⟩ ⟨b.1.val - 1, _⟩ ↔
            (pathGraph (n + 1)).Adj a.1 b.1
          simp only [pathGraph_adj]
          have ha : a.1.val ≠ 0 := fun h ↦ a.2 (Fin.ext h)
          have hb : b.1.val ≠ 0 := fun h ↦ b.2 (Fin.ext h)
          omega }
    have hchoose : (n + 2).choose 2 = (n + 1) + (n + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hdel, hat, Iso.subtreeCount_eq e, ih, hchoose]
    simp

/-- Number of subtrees of `starGraph r` (centered at `r : V`) containing the center `r` is
`2 ^ (|V| - 1)`. -/
theorem subtreeCountAt_starGraph_center {V : Type*} [Fintype V] (r : V) :
    subtreeCountAt (starGraph r) r = 2 ^ (Fintype.card V - 1) := by
  classical
  let leaves : Finset V := Finset.univ.erase r
  have hcard : leaves.card = Fintype.card V - 1 := by
    simp [leaves, Finset.card_erase_of_mem]
  rw [← hcard]
  have hsub : (subtreeSets (starGraph r)).filter (fun S ↦ r ∈ S) =
      leaves.powerset.image (fun A ↦ insert r A) := by
    ext S
    simp only [Finset.mem_filter, mem_subtreeSets_iff, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨_, hr⟩
      refine ⟨S.erase r, ?_, Finset.insert_erase hr⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rintro ⟨A, hA, rfl⟩
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      have : Nonempty ((insert r A : Finset V) : Set V) :=
        ⟨⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩⟩
      refine Connected.mk (fun a b ↦ ?_)
      have reach : ∀ x : ((insert r A : Finset V) : Set V),
          ((starGraph r).induce _).Reachable
            ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩ x := by
        intro ⟨x, hx⟩
        by_cases hxr : x = r
        · subst hxr; exact Reachable.refl _
        · have hadj : ((starGraph r).induce _).Adj
              ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩ ⟨x, hx⟩ := by
            change (starGraph r).Adj r x
            exact starGraph_center_adj (Ne.symm hxr)
          exact hadj.reachable
      exact (reach a).symm.trans (reach b)
  rw [subtreeCountAt_def, hsub, Finset.card_image_of_injOn]
  · exact Finset.card_powerset leaves
  · intro A hA B hB hEq
    have hrA : r ∉ A := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h)).1 rfl
    have hrB : r ∉ B := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).1 rfl
    ext x
    by_cases hxr : x = r
    · subst hxr; exact iff_of_false hrA hrB
    · have hm : x ∈ insert r A ↔ x ∈ insert r B := Finset.ext_iff.mp hEq x
      simpa [hxr] using hm

/-- Total number of subtrees of `starGraph r` on a finite type `V` is
`2 ^ (|V| - 1) + (|V| - 1)`. -/
theorem subtreeCount_starGraph {V : Type*} [Fintype V] (r : V) :
    subtreeCount (starGraph r) = 2 ^ (Fintype.card V - 1) + (Fintype.card V - 1) := by
  classical
  rw [subtreeCount_eq_at_add_delete (starGraph r) r, subtreeCountAt_starGraph_center]
  congr 1
  have hbot : (starGraph r).induce ({r}ᶜ : Set V) = ⊥ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [induce_adj, starGraph_adj, bot_adj, iff_false, not_and, not_or]
    intro _
    exact ⟨ha, hb⟩
  rw [hbot, subtreeCount_bot, show Fintype.card ({r}ᶜ : Set V) = Fintype.card V - 1 from by
    change Fintype.card {x : V // ¬ x = r} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl,
      show Fintype.card {x : V // x = r} = 1 from Fintype.card_unique]]

/-- Number of subtrees of `starGraph r` containing a leaf `u ≠ r` is `2 ^ (|V| - 2) + 1`. -/
theorem subtreeCountAt_starGraph_leaf {V : Type*} [Fintype V] {r u : V} (hur : u ≠ r) :
    subtreeCountAt (starGraph r) u = 2 ^ (Fintype.card V - 2) + 1 := by
  classical
  have hT : (starGraph r).IsTree := isTree_starGraph r
  have hadj : (starGraph r).Adj r u := starGraph_center_adj hur.symm
  rw [subtreeCountAt_eq_containing_add_avoiding (starGraph r) u r,
    subtreeCountContaining_comm, IsTree.subtreeCountContaining_of_adj hT hadj]
  have hav_leaf : subtreeCountAvoiding (starGraph r) u r = 1 := by
    have heq : (subtreeSets (starGraph r)).filter (fun S ↦ u ∈ S ∧ r ∉ S) = {{u}} := by
      ext S
      simp only [Finset.mem_filter, mem_subtreeSets_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hS, hu, hr⟩
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          obtain ⟨p⟩ := hS.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨x, Finset.mem_coe.mpr hx⟩
          cases p with
          | nil => rfl
          | @cons _ y _ hadj_y _ =>
            have hy : (starGraph r).Adj u y.1 := hadj_y
            rw [starGraph_adj] at hy
            rcases hy.2 with h1 | h2
            · exact (hur h1).elim
            · exact (hr (h2 ▸ Finset.mem_coe.mp y.2)).elim
        · rintro rfl; exact hu
      · rintro rfl
        exact ⟨isSubtreeSet_singleton _ _, Finset.mem_singleton_self _, by simp [hur.symm]⟩
    rw [subtreeCountAvoiding_def, heq]; simp
  have hav_center : subtreeCountAvoiding (starGraph r) r u = 2 ^ (Fintype.card V - 2) := by
    rw [IsTree.subtreeCountAvoiding_of_adj hT hadj]
    have hbr_eq : branchSet (starGraph r) u r = ({u}ᶜ : Set V) := by
      ext x
      simp only [mem_branchSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxu, _, _⟩; exact hxu
      · intro hxu
        refine ⟨hxu, hur.symm, ?_⟩
        by_cases hxr : x = r
        · subst hxr; exact Reachable.refl _
        · exact (Adj.reachable (G := (starGraph r).induce ({u}ᶜ : Set V))
            (u := ⟨r, hur.symm⟩) (v := ⟨x, hxu⟩) (starGraph_center_adj (Ne.symm hxr)))
    let e : (starGraph r).induce (branchSet (starGraph r) u r) ≃g
        starGraph (⟨r, hur.symm⟩ : ({u}ᶜ : Set V)) :=
      { toEquiv :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hbr_eq ▸ hx⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, hbr_eq.symm ▸ hx⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        map_rel_iff' := fun {a b} ↦ by
          change (starGraph (⟨r, hur.symm⟩ : ({u}ᶜ : Set V))).Adj ⟨a.1, _⟩ ⟨b.1, _⟩ ↔
            (starGraph r).Adj a.1 b.1
          simp [starGraph_adj, Subtype.ext_iff] }
    rw [Iso.subtreeCountAt_eq e ⟨r, mem_branchSet_self hadj.symm⟩]
    have hcenter := subtreeCountAt_starGraph_center (⟨r, hur.symm⟩ : ({u}ᶜ : Set V))
    have hcard : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
      change Fintype.card {x : V // ¬ x = u} = Fintype.card V - 1
      rw [Fintype.card_subtype_compl,
        show Fintype.card {x : V // x = u} = 1 from Fintype.card_unique]
    change subtreeCountAt (starGraph (⟨r, hur.symm⟩ : ({u}ᶜ : Set V))) ⟨r, hur.symm⟩ = _
    rw [hcenter, hcard]
    congr 1
  rw [hav_leaf, hav_center, mul_one]

end PathAndStar
end Papers.arxiv_1204_6152

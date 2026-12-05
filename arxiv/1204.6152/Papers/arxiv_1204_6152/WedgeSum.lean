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

/-!
# Vertex Identification (Wedge Sum) of Finite Graphs and Trees

This module defines the vertex-identification (wedge sum) construction
`Papers.arxiv_1204_6152.wedgeGraph` for two finite graphs `G₁` and `G₂` at vertices `u₁` and
`u₂`, proves that the wedge of two trees is a tree
(`Papers.arxiv_1204_6152.isTree_wedgeGraph`), and establishes the subtree-counting formulas for
`f_W(u)`, `F(W)`, and `f_W(v)` along with the cut-vertex splitting isomorphism
`Papers.arxiv_1204_6152.isoWedgeGraphOfSplit`.

## Main declarations

- `WedgeVert`, `wedgeGraph`, `wedgeGraphInlEmb`, `wedgeGraphInrEmb`
- `isTree_wedgeGraph`
- `subtreeCountAt_wedgeGraph_root`, `subtreeCount_wedgeGraph`,
  `subtreeCountAt_wedgeGraph_inl`, `isoWedgeGraphOfSplit`

## Source correspondence

Corresponds to the vertex-identification subtree-counting identities in Section 2 of
`MS.tex` (`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 5. Vertex Identification (Wedge Sum) of Two Trees -/

section WedgeTree

variable {V₁ V₂ : Type*}

/-- Vertex type of the wedge sum obtained by identifying `u₁ : V₁` with `u₂ : V₂`, represented
canonically as `V₁ ⊕ {y : V₂ // y ≠ u₂}`. -/
abbrev WedgeVert (V₁ V₂ : Type*) (u₂ : V₂) := V₁ ⊕ {y : V₂ // y ≠ u₂}

/-- The graph obtained from `G₁` and `G₂` by identifying vertex `u₁` of `G₁` with vertex `u₂` of
`G₂`. -/
def wedgeGraph (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    SimpleGraph (WedgeVert V₁ V₂ u₂) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => G₁.Adj x y
    | Sum.inr x, Sum.inr y => G₂.Adj x.1 y.1
    | Sum.inl x, Sum.inr y => x = u₁ ∧ G₂.Adj u₂ y.1
    | Sum.inr x, Sum.inl y => y = u₁ ∧ G₂.Adj u₂ x.1
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl x => exact G₁.loopless.irrefl x h
    | inr x => exact G₂.loopless.irrefl x.1 h⟩

/-- Definitional unfolding of adjacency in `wedgeGraph G₁ G₂ u₁ u₂`. -/
lemma wedgeGraph_adj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (a b : WedgeVert V₁ V₂ u₂) :
    (wedgeGraph G₁ G₂ u₁ u₂).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G₁.Adj x y
      | Sum.inr x, Sum.inr y => G₂.Adj x.1 y.1
      | Sum.inl x, Sum.inr y => x = u₁ ∧ G₂.Adj u₂ y.1
      | Sum.inr x, Sum.inl y => y = u₁ ∧ G₂.Adj u₂ x.1 :=
  Iff.rfl

/-- Canonical embedding of `G₁` into `wedgeGraph G₁ G₂ u₁ u₂`. -/
def wedgeGraphInlEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    G₁ ↪g wedgeGraph G₁ G₂ u₁ u₂ where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Canonical embedding of `G₂` into `wedgeGraph G₁ G₂ u₁ u₂` sending `u₂ ↦ Sum.inl u₁`. -/
noncomputable def wedgeGraphInrEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁)
    (u₂ : V₂) : G₂ ↪g wedgeGraph G₁ G₂ u₁ u₂ := by
  classical
  exact
    { toFun := fun y ↦ if hy : y = u₂ then Sum.inl u₁ else Sum.inr ⟨y, hy⟩
      inj' := fun a b h ↦ by
        by_cases ha : a = u₂ <;> by_cases hb : b = u₂
        · exact ha.trans hb.symm
        · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at h
        · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at h
        · simp only [ha, hb, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h
          exact h
      map_rel_iff' := fun {a b} ↦ by
        by_cases ha : a = u₂ <;> by_cases hb : b = u₂
        · subst ha hb; simp [wedgeGraph]
        · subst ha; simp [hb, wedgeGraph]
        · subst hb; simp [ha, wedgeGraph, adj_comm]
        · simp [ha, hb, wedgeGraph] }

/-- The wedge of two trees is a tree. -/
theorem isTree_wedgeGraph {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (u₁ : V₁) (u₂ : V₂) :
    (wedgeGraph T₁ T₂ u₁ u₂).IsTree := by
  classical
  let W := wedgeGraph T₁ T₂ u₁ u₂
  have hconn : W.Connected := by
    have : Nonempty (WedgeVert V₁ V₂ u₂) := ⟨Sum.inl u₁⟩
    refine Connected.mk (fun a b ↦ ?_)
    have reach_u : ∀ z : WedgeVert V₁ V₂ u₂, W.Reachable (Sum.inl u₁) z := by
      intro z
      cases z with
      | inl x =>
        exact (hT₁.connected u₁ x).map (wedgeGraphInlEmb T₁ T₂ u₁ u₂).toHom
      | inr y =>
        have hr := (hT₂.connected u₂ y.1).map (wedgeGraphInrEmb T₁ T₂ u₁ u₂).toHom
        have h1 : wedgeGraphInrEmb T₁ T₂ u₁ u₂ u₂ = Sum.inl u₁ := by simp [wedgeGraphInrEmb]
        have h2 : wedgeGraphInrEmb T₁ T₂ u₁ u₂ y.1 = Sum.inr y := by
          simp [wedgeGraphInrEmb, y.2]
        change W.Reachable (wedgeGraphInrEmb T₁ T₂ u₁ u₂ u₂)
          (wedgeGraphInrEmb T₁ T₂ u₁ u₂ y.1) at hr
        rw [h1, h2] at hr
        exact hr
    exact (reach_u a).symm.trans (reach_u b)
  refine ⟨hconn, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [isBridge_iff]
  intro hreach
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      let proj : WedgeVert V₁ V₂ u₂ → V₁ := fun z ↦ match z with | Sum.inl v => v | Sum.inr _ => u₁
      have hwalk : ∀ {p q : WedgeVert V₁ V₂ u₂}
          (r : (W.deleteEdges {s(Sum.inl x, Sum.inl y)}).Walk p q),
          (T₁.deleteEdges {s(x, y)}).Reachable (proj p) (proj q) := by
        intro p q r
        induction r with
        | nil => exact Reachable.refl _
        | @cons c d e hcd _ ih =>
          refine Reachable.trans ?_ ih
          obtain ⟨hW, hne⟩ := deleteEdges_adj.mp hcd
          cases c with
          | inl c₁ =>
            cases d with
            | inl d₁ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW, ?_⟩
              intro heq
              apply hne
              simp only [Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq] at heq ⊢
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [proj]
            | inr d₂ =>
              have hc : c₁ = u₁ := hW.1
              simp [proj, hc]
          | inr c₂ =>
            cases d with
            | inl d₁ =>
              have hd : d₁ = u₁ := hW.1
              simp [proj, hd]
            | inr d₂ => simp [proj]
      exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₁.isAcyclic hab)
        (hwalk hreach.some)
    | inr y =>
      have hx : x = u₁ := hab.1
      subst x
      let proj : WedgeVert V₁ V₂ u₂ → V₂ := fun z ↦
        match z with | Sum.inl _ => u₂ | Sum.inr v => v.1
      have hwalk : ∀ {p q : WedgeVert V₁ V₂ u₂}
          (r : (W.deleteEdges {s(Sum.inl u₁, Sum.inr y)}).Walk p q),
          (T₂.deleteEdges {s(u₂, y.1)}).Reachable (proj p) (proj q) := by
        intro p q r
        induction r with
        | nil => exact Reachable.refl _
        | @cons c d e hcd _ ih =>
          refine Reachable.trans ?_ ih
          obtain ⟨hW, hne⟩ := deleteEdges_adj.mp hcd
          cases c with
          | inl c₁ =>
            cases d with
            | inl d₁ => simp [proj]
            | inr d₂ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW.2, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨_, hd⟩ | ⟨hu, _⟩
              · simp only [proj] at hd
                apply hne; simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                left; exact ⟨congrArg Sum.inl hW.1, congrArg Sum.inr (Subtype.ext hd)⟩
              · simp only [proj] at hu; exact (y.2 hu.symm).elim
          | inr c₂ =>
            cases d with
            | inl d₁ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW.2.symm, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨hc, _⟩ | ⟨hc, _⟩
              · simp only [proj] at hc; exact (c₂.2 hc).elim
              · simp only [proj] at hc
                apply hne; simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                right; exact ⟨congrArg Sum.inr (Subtype.ext hc), congrArg Sum.inl hW.1⟩
            | inr d₂ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨hc, _⟩ | ⟨_, hd⟩
              · simp only [proj] at hc; exact (c₂.2 hc).elim
              · simp only [proj] at hd; exact (d₂.2 hd).elim
      exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₂.isAcyclic hab.2)
        (hwalk hreach.some)
  | inr x =>
    cases b with
    | inl y =>
      have hy : y = u₁ := hab.1
      subst y
      let proj : WedgeVert V₁ V₂ u₂ → V₂ := fun z ↦
        match z with | Sum.inl _ => u₂ | Sum.inr v => v.1
      have hwalk : ∀ {p q : WedgeVert V₁ V₂ u₂}
          (r : (W.deleteEdges {s(Sum.inr x, Sum.inl u₁)}).Walk p q),
          (T₂.deleteEdges {s(x.1, u₂)}).Reachable (proj p) (proj q) := by
        intro p q r
        induction r with
        | nil => exact Reachable.refl _
        | @cons c d e hcd _ ih =>
          refine Reachable.trans ?_ ih
          obtain ⟨hW, hne⟩ := deleteEdges_adj.mp hcd
          cases c with
          | inl c₁ =>
            cases d with
            | inl d₁ => simp [proj]
            | inr d₂ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW.2, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨hx, _⟩ | ⟨_, hd⟩
              · simp only [proj] at hx; exact (x.2 hx.symm).elim
              · simp only [proj] at hd
                apply hne; simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                right; exact ⟨congrArg Sum.inl hW.1, congrArg Sum.inr (Subtype.ext hd)⟩
          | inr c₂ =>
            cases d with
            | inl d₁ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW.2.symm, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨hc, _⟩ | ⟨_, hx⟩
              · simp only [proj] at hc
                apply hne; simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                left; exact ⟨congrArg Sum.inr (Subtype.ext hc), congrArg Sum.inl hW.1⟩
              · simp only [proj] at hx; exact (x.2 hx.symm).elim
            | inr d₂ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨_, hd⟩ | ⟨hc, _⟩
              · simp only [proj] at hd; exact (d₂.2 hd).elim
              · simp only [proj] at hc; exact (c₂.2 hc).elim
      exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₂.isAcyclic hab.2.symm)
        (hwalk hreach.some)
    | inr y =>
      let proj : WedgeVert V₁ V₂ u₂ → V₂ := fun z ↦
        match z with | Sum.inl _ => u₂ | Sum.inr v => v.1
      have hwalk : ∀ {p q : WedgeVert V₁ V₂ u₂}
          (r : (W.deleteEdges {s(Sum.inr x, Sum.inr y)}).Walk p q),
          (T₂.deleteEdges {s(x.1, y.1)}).Reachable (proj p) (proj q) := by
        intro p q r
        induction r with
        | nil => exact Reachable.refl _
        | @cons c d e hcd _ ih =>
          refine Reachable.trans ?_ ih
          obtain ⟨hW, hne⟩ := deleteEdges_adj.mp hcd
          cases c with
          | inl c₁ =>
            cases d with
            | inl d₁ => simp [proj]
            | inr d₂ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW.2, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨hx, _⟩ | ⟨hy, _⟩
              · exact (x.2 hx.symm).elim
              · exact (y.2 hy.symm).elim
          | inr c₂ =>
            cases d with
            | inl d₁ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW.2.symm, ?_⟩
              intro heq
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨_, hy⟩ | ⟨_, hx⟩
              · exact (y.2 hy.symm).elim
              · exact (x.2 hx.symm).elim
            | inr d₂ =>
              apply Adj.reachable
              rw [deleteEdges_adj]
              refine ⟨hW, ?_⟩
              intro heq
              apply hne
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨hc, hd⟩ | ⟨hc, hd⟩
              · simp only [proj] at hc hd
                left; exact ⟨congrArg Sum.inr (Subtype.ext hc), congrArg Sum.inr (Subtype.ext hd)⟩
              · simp only [proj] at hc hd
                right; exact ⟨congrArg Sum.inr (Subtype.ext hc), congrArg Sum.inr (Subtype.ext hd)⟩
      exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₂.isAcyclic hab)
        (hwalk hreach.some)

/-- For the wedge of two graphs `G₁` and `G₂` at `u₁` and `u₂`, the number of subtrees containing
the identified vertex `Sum.inl u₁` is `f_{G₁}(u₁) * f_{G₂}(u₂)`. -/
theorem subtreeCountAt_wedgeGraph_root [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    [Fintype {y : V₂ // y ≠ u₂}] :
    subtreeCountAt (wedgeGraph G₁ G₂ u₁ u₂) (Sum.inl u₁) =
      subtreeCountAt G₁ u₁ * subtreeCountAt G₂ u₂ := by
  classical
  let W := wedgeGraph G₁ G₂ u₁ u₂
  let F₁ := (subtreeSets G₁).filter (fun S ↦ u₁ ∈ S)
  let F₂ := (subtreeSets G₂).filter (fun S ↦ u₂ ∈ S)
  have hW_eq : subtreeCountAt W (Sum.inl u₁) =
      ((subtreeSets W).filter (fun S ↦ Sum.inl u₁ ∈ S)).card := by
    rw [subtreeCountAt_def]; convert rfl
  have h1_eq : subtreeCountAt G₁ u₁ = F₁.card := by rw [subtreeCountAt_def]
  have h2_eq : subtreeCountAt G₂ u₂ = F₂.card := by rw [subtreeCountAt_def]
  rw [hW_eq, h1_eq, h2_eq, ← Finset.card_product]
  let glue : Finset V₁ × Finset V₂ → Finset (WedgeVert V₁ V₂ u₂) := fun p ↦
    p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter (fun y : {y : V₂ // y ≠ u₂} ↦ y.1 ∈ p.2)).map
        ⟨Sum.inr, Sum.inr_injective⟩
  refine (Finset.card_bij (fun p _ ↦ glue p) ?_ ?_ ?_).symm
  · intro ⟨S₁, S₂⟩ hp
    rw [Finset.mem_product] at hp
    simp only [F₁, F₂, Finset.mem_filter, mem_subtreeSets_iff] at hp
    rw [Finset.mem_filter, mem_subtreeSets_iff]
    have hu_in : Sum.inl u₁ ∈ glue (S₁, S₂) :=
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u₁, hp.1.2, rfl⟩)
    refine ⟨?_, hu_in⟩
    have : Nonempty ((glue (S₁, S₂) : Finset (WedgeVert V₁ V₂ u₂)) : Set (WedgeVert V₁ V₂ u₂)) :=
      ⟨⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩⟩
    refine Connected.mk (fun a b ↦ ?_)
    have reach_u : ∀ z : ((glue (S₁, S₂) : Finset (WedgeVert V₁ V₂ u₂)) :
        Set (WedgeVert V₁ V₂ u₂)),
        (W.induce (glue (S₁, S₂) : Set (WedgeVert V₁ V₂ u₂))).Reachable
          ⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩ z := by
      intro ⟨z, hz⟩
      have hz' := Finset.mem_coe.mp hz
      cases z with
      | inl x =>
        have hx : x ∈ S₁ := by simpa [glue] using hz'
        let emb : G₁.induce (S₁ : Set V₁) →g W.induce (glue (S₁, S₂) : Set (WedgeVert V₁ V₂ u₂)) :=
          { toFun := fun v ↦ ⟨Sum.inl v.1, Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v.1, Finset.mem_coe.mp v.2, rfl⟩))⟩
            map_rel' := fun h ↦ h }
        exact (hp.1.1.preconnected ⟨u₁, Finset.mem_coe.mpr hp.1.2⟩
          ⟨x, Finset.mem_coe.mpr hx⟩).map emb
      | inr y =>
        have hy : y.1 ∈ S₂ := by simpa [glue] using hz'
        let emb : G₂.induce (S₂ : Set V₂) →g W.induce (glue (S₁, S₂) : Set (WedgeVert V₁ V₂ u₂)) :=
          { toFun := fun v ↦
              if hv : v.1 = u₂ then ⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩
              else ⟨Sum.inr ⟨v.1, hv⟩, Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨⟨v.1, hv⟩, by simp [Finset.mem_coe.mp v.2], rfl⟩))⟩
            map_rel' := fun {p q} hpq ↦ by
              by_cases hp' : p.1 = u₂ <;> by_cases hq' : q.1 = u₂
              · exact (G₂.ne_of_adj hpq (hp'.trans hq'.symm)).elim
              · simp only [hp', hq', ↓reduceDIte]
                exact ⟨rfl, hp' ▸ hpq⟩
              · simp only [hp', hq', ↓reduceDIte]
                exact ⟨rfl, hq' ▸ hpq.symm⟩
              · simp only [hp', hq', ↓reduceDIte]
                exact hpq }
        have hr := (hp.2.1.preconnected ⟨u₂, Finset.mem_coe.mpr hp.2.2⟩
          ⟨y.1, Finset.mem_coe.mpr hy⟩).map emb
        have h1 : emb ⟨u₂, Finset.mem_coe.mpr hp.2.2⟩ =
            ⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩ := by simp [emb]
        have h2 : emb ⟨y.1, Finset.mem_coe.mpr hy⟩ = ⟨Sum.inr y, hz⟩ := by
          apply Subtype.ext; simp [emb, y.2]
        rw [h1, h2] at hr
        exact hr
    exact (reach_u a).symm.trans (reach_u b)
  · intro ⟨S₁, S₂⟩ hp ⟨T₁, T₂⟩ hq hEq
    rw [Finset.mem_product] at hp hq
    simp only [F₁, F₂, Finset.mem_filter] at hp hq
    apply Prod.ext
    · ext x
      have hm : (Sum.inl x : WedgeVert V₁ V₂ u₂) ∈ glue (S₁, S₂) ↔
          (Sum.inl x : WedgeVert V₁ V₂ u₂) ∈ glue (T₁, T₂) := by rw [hEq]
      simpa [glue] using hm
    · ext y
      by_cases hy : y = u₂
      · subst hy; exact iff_of_true hp.2.2 hq.2.2
      · have hm : (Sum.inr ⟨y, hy⟩ : WedgeVert V₁ V₂ u₂) ∈ glue (S₁, S₂) ↔
            (Sum.inr ⟨y, hy⟩ : WedgeVert V₁ V₂ u₂) ∈ glue (T₁, T₂) := by rw [hEq]
        simpa [glue] using hm
  · intro S hS
    simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS
    let S₁ : Finset V₁ := Finset.univ.filter (fun x ↦ Sum.inl x ∈ S)
    let S₂ : Finset V₂ := insert u₂
      (Finset.univ.filter (fun y ↦ ∃ hy : y ≠ u₂, Sum.inr ⟨y, hy⟩ ∈ S))
    have hglue : glue (S₁, S₂) = S := by
      ext z
      cases z with
      | inl x => simp [glue, S₁]
      | inr y => simp [glue, S₂, y.2]
    have hS₁ : S₁ ∈ F₁ := by
      simp only [F₁, Finset.mem_filter, mem_subtreeSets_iff]
      have hu₁ : u₁ ∈ S₁ := by simp [S₁, hS.2]
      refine ⟨?_, hu₁⟩
      have : Nonempty (S₁ : Set V₁) := ⟨⟨u₁, Finset.mem_coe.mpr hu₁⟩⟩
      refine Connected.mk (fun a b ↦ ?_)
      have reach_u₁ : ∀ x : (S₁ : Set V₁),
          (G₁.induce (S₁ : Set V₁)).Reachable ⟨u₁, Finset.mem_coe.mpr hu₁⟩ x := by
        intro ⟨x, hx⟩
        have hxS : Sum.inl x ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        obtain ⟨p⟩ := hS.1.preconnected ⟨Sum.inl u₁, Finset.mem_coe.mpr hS.2⟩
          ⟨Sum.inl x, Finset.mem_coe.mpr hxS⟩
        let proj : ↥(S : Set (WedgeVert V₁ V₂ u₂)) → ↥(S₁ : Set V₁) := fun v ↦
          match v with
          | ⟨Sum.inl w, hw⟩ => ⟨w, Finset.mem_coe.mpr (by
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Finset.mem_coe.mp hw)⟩
          | ⟨Sum.inr _, _⟩ => ⟨u₁, Finset.mem_coe.mpr hu₁⟩
        have hwalk : ∀ {p₁ p₂ : ↥(S : Set (WedgeVert V₁ V₂ u₂))}
            (r : (W.induce (S : Set (WedgeVert V₁ V₂ u₂))).Walk p₁ p₂),
            (G₁.induce (S₁ : Set V₁)).Reachable (proj p₁) (proj p₂) := by
          intro p₁ p₂ r
          induction r with
          | nil => exact Reachable.refl _
          | @cons c d e hcd _ ih =>
            refine Reachable.trans ?_ ih
            rcases c with ⟨c₁ | c₂, hc⟩ <;> rcases d with ⟨d₁ | d₂, hd⟩
            · exact (Adj.reachable (G := G₁.induce (S₁ : Set V₁)) hcd)
            · have : c₁ = u₁ := hcd.1
              subst this; exact Reachable.refl _
            · have : d₁ = u₁ := hcd.1
              subst this; exact Reachable.refl _
            · exact Reachable.refl _
        exact hwalk p
      exact (reach_u₁ a).symm.trans (reach_u₁ b)
    have hS₂ : S₂ ∈ F₂ := by
      simp only [F₂, Finset.mem_filter, mem_subtreeSets_iff]
      have hu₂ : u₂ ∈ S₂ := Finset.mem_insert_self _ _
      refine ⟨?_, hu₂⟩
      have : Nonempty (S₂ : Set V₂) := ⟨⟨u₂, Finset.mem_coe.mpr hu₂⟩⟩
      refine Connected.mk (fun a b ↦ ?_)
      have reach_u₂ : ∀ y : (S₂ : Set V₂),
          (G₂.induce (S₂ : Set V₂)).Reachable ⟨u₂, Finset.mem_coe.mpr hu₂⟩ y := by
        intro ⟨y, hy⟩
        by_cases hyu : y = u₂
        · subst hyu; exact Reachable.refl _
        · have hyS : Sum.inr ⟨y, hyu⟩ ∈ S := by
            have hy' := Finset.mem_coe.mp hy
            simp only [S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
              true_and] at hy'
            rcases hy' with rfl | ⟨hy', hmem⟩
            · exact (hyu rfl).elim
            · exact hmem
          obtain ⟨p⟩ := hS.1.preconnected ⟨Sum.inl u₁, Finset.mem_coe.mpr hS.2⟩
            ⟨Sum.inr ⟨y, hyu⟩, Finset.mem_coe.mpr hyS⟩
          let proj : ↥(S : Set (WedgeVert V₁ V₂ u₂)) → ↥(S₂ : Set V₂) := fun v ↦
            match v with
            | ⟨Sum.inl _, _⟩ => ⟨u₂, Finset.mem_coe.mpr hu₂⟩
            | ⟨Sum.inr w, hw⟩ => ⟨w.1, Finset.mem_coe.mpr (by
                simp only [S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                right; exact ⟨w.2, Finset.mem_coe.mp hw⟩)⟩
          have hwalk : ∀ {p₁ p₂ : ↥(S : Set (WedgeVert V₁ V₂ u₂))}
              (r : (W.induce (S : Set (WedgeVert V₁ V₂ u₂))).Walk p₁ p₂),
              (G₂.induce (S₂ : Set V₂)).Reachable (proj p₁) (proj p₂) := by
            intro p₁ p₂ r
            induction r with
            | nil => exact Reachable.refl _
            | @cons c d e hcd _ ih =>
              refine Reachable.trans ?_ ih
              rcases c with ⟨c₁ | c₂, hc⟩ <;> rcases d with ⟨d₁ | d₂, hd⟩
              · exact Reachable.refl _
              · exact (Adj.reachable (G := G₂.induce (S₂ : Set V₂)) hcd.2)
              · exact (Adj.reachable (G := G₂.induce (S₂ : Set V₂)) hcd.2.symm)
              · exact (Adj.reachable (G := G₂.induce (S₂ : Set V₂)) hcd)
          exact hwalk p
      exact (reach_u₂ a).symm.trans (reach_u₂ b)
    exact ⟨(S₁, S₂), Finset.mem_product.mpr ⟨hS₁, hS₂⟩, hglue⟩

/-- Total subtree count of the wedge graph `wedgeGraph G₁ G₂ u₁ u₂`:
`F(W) + f_{G₁}(u₁) + f_{G₂}(u₂) = F(G₁) + F(G₂) + f_{G₁}(u₁) * f_{G₂}(u₂)`. -/
theorem subtreeCount_wedgeGraph [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    [Fintype {y : V₂ // y ≠ u₂}] :
    subtreeCount (wedgeGraph G₁ G₂ u₁ u₂) + subtreeCountAt G₁ u₁ + subtreeCountAt G₂ u₂ =
      subtreeCount G₁ + subtreeCount G₂ + subtreeCountAt G₁ u₁ * subtreeCountAt G₂ u₂ := by
  classical
  let W := wedgeGraph G₁ G₂ u₁ u₂
  have hW := subtreeCount_eq_at_add_delete W (Sum.inl u₁)
  have h1 := subtreeCount_eq_at_add_delete G₁ u₁
  have h2 := subtreeCount_eq_at_add_delete G₂ u₂
  have hroot := subtreeCountAt_wedgeGraph_root G₁ G₂ u₁ u₂
  let A : Set ({(Sum.inl u₁ : WedgeVert V₁ V₂ u₂)}ᶜ : Set (WedgeVert V₁ V₂ u₂)) :=
    {z | ∃ x, z.1 = Sum.inl x}
  let B : Set ({(Sum.inl u₁ : WedgeVert V₁ V₂ u₂)}ᶜ : Set (WedgeVert V₁ V₂ u₂)) :=
    {z | ∃ y, z.1 = Sum.inr y}
  have hdel : subtreeCount (W.induce ({(Sum.inl u₁ : WedgeVert V₁ V₂ u₂)}ᶜ : Set _)) =
      subtreeCount (G₁.induce ({u₁}ᶜ : Set V₁)) + subtreeCount (G₂.induce ({u₂}ᶜ : Set V₂)) := by
    rw [subtreeCount_eq_add_of_disjoint_no_edges _ A B]
    · congr 1
      · let e₁ : (W.induce ({(Sum.inl u₁ : WedgeVert V₁ V₂ u₂)}ᶜ : Set _)).induce A ≃g
            G₁.induce ({u₁}ᶜ : Set V₁) :=
          { toEquiv :=
              { toFun := fun ⟨⟨z, hz⟩, hA⟩ ↦
                  match z with
                  | Sum.inl x => ⟨x, fun h ↦ hz (by rw [Set.mem_singleton_iff] at h; simp [h])⟩
                  | Sum.inr _ => False.elim (by obtain ⟨_, h⟩ := hA; simp at h)
                invFun := fun ⟨x, hx⟩ ↦ ⟨⟨Sum.inl x, fun h ↦ hx (Sum.inl.inj h)⟩, ⟨x, rfl⟩⟩
                left_inv := fun ⟨⟨z, hz⟩, hA⟩ ↦ by
                  rcases z with x | y
                  · rfl
                  · obtain ⟨_, h⟩ := hA; exact absurd h (by simp)
                right_inv := fun ⟨_, _⟩ ↦ rfl }
            map_rel_iff' := fun {a b} ↦ by
              rcases a with ⟨⟨a₁ | _, _⟩, ⟨_, ha⟩⟩
              · rcases b with ⟨⟨b₁ | _, _⟩, ⟨_, hb⟩⟩
                · rfl
                · exact absurd hb (by simp)
              · exact absurd ha (by simp) }
        exact Iso.subtreeCount_eq e₁
      · let e₂ : (W.induce ({(Sum.inl u₁ : WedgeVert V₁ V₂ u₂)}ᶜ : Set _)).induce B ≃g
            G₂.induce ({u₂}ᶜ : Set V₂) :=
          { toEquiv :=
              { toFun := fun ⟨⟨z, hz⟩, hB⟩ ↦
                  match z with
                  | Sum.inr y => ⟨y.1, y.2⟩
                  | Sum.inl _ => False.elim (by obtain ⟨_, h⟩ := hB; simp at h)
                invFun := fun ⟨y, hy⟩ ↦ ⟨⟨Sum.inr ⟨y, hy⟩, by simp⟩, ⟨⟨y, hy⟩, rfl⟩⟩
                left_inv := fun ⟨⟨z, hz⟩, hB⟩ ↦ by
                  rcases z with x | y
                  · obtain ⟨_, h⟩ := hB; exact absurd h (by simp)
                  · rfl
                right_inv := fun ⟨_, _⟩ ↦ rfl }
            map_rel_iff' := fun {a b} ↦ by
              rcases a with ⟨⟨_ | a₂, _⟩, ⟨_, ha⟩⟩
              · exact absurd ha (by simp)
              · rcases b with ⟨⟨_ | b₂, _⟩, ⟨_, hb⟩⟩
                · exact absurd hb (by simp)
                · rfl }
        exact Iso.subtreeCount_eq e₂
    · rw [Set.disjoint_left]
      rintro z ⟨x, hx⟩ ⟨y, hy⟩
      have : (Sum.inl x : WedgeVert V₁ V₂ u₂) = Sum.inr y := hx.symm.trans hy
      exact absurd this (by simp)
    · ext ⟨z, hz⟩
      simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_ofPred_eq]
      cases z with
      | inl x => left; exact ⟨x, rfl⟩
      | inr y => right; exact ⟨y, rfl⟩
    · rintro ⟨a, ha⟩ ⟨_, ha'⟩ ⟨b, hb⟩ ⟨_, hb'⟩ hadj
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
      · exact absurd hb' (by simp)
      · exact ha (by simp [hadj.1])
      · exact absurd ha' (by simp)
      · exact absurd ha' (by simp)
  dsimp only [W] at hW hdel
  rw [hW, hdel, hroot, h1, h2]
  omega

/-- Number of subtrees of `wedgeGraph G₁ G₂ u₁ u₂` containing a vertex `Sum.inl v` of `G₁`:
`f_W(v) = f_{G₁}(v / u₁) + f_{G₁}(v * u₁) * f_{G₂}(u₂)`. -/
theorem subtreeCountAt_wedgeGraph_inl [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ v : V₁) (u₂ : V₂)
    [Fintype {y : V₂ // y ≠ u₂}] :
    subtreeCountAt (wedgeGraph G₁ G₂ u₁ u₂) (Sum.inl v) =
      subtreeCountAvoiding G₁ v u₁ + subtreeCountContaining G₁ v u₁ * subtreeCountAt G₂ u₂ := by
  classical
  let W := wedgeGraph G₁ G₂ u₁ u₂
  rw [subtreeCountAt_eq_containing_add_avoiding W (Sum.inl v) (Sum.inl u₁)]
  have hav : subtreeCountAvoiding W (Sum.inl v) (Sum.inl u₁) = subtreeCountAvoiding G₁ v u₁ := by
    refine Finset.card_bij (fun S _ ↦ Finset.univ.filter (fun x : V₁ ↦ Sum.inl x ∈ S)) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS ⊢
      have h_inl : ∀ z ∈ S, ∃ x, z = Sum.inl x := by
        intro z hz
        obtain ⟨p⟩ := hS.1.preconnected ⟨Sum.inl v, Finset.mem_coe.mpr hS.2.1⟩
          ⟨z, Finset.mem_coe.mpr hz⟩
        have hstep : ∀ {a b : ↥(S : Set (WedgeVert V₁ V₂ u₂))}
            (r : (W.induce (S : Set (WedgeVert V₁ V₂ u₂))).Walk a b),
            (∃ x, a.1 = Sum.inl x) → ∃ x, b.1 = Sum.inl x := by
          intro a b r
          induction r with
          | nil => exact id
          | @cons c d e hcd _ ih =>
            rintro ⟨xc, hxc⟩
            apply ih
            rcases hd : d.1 with xd | yd
            · exact ⟨xd, rfl⟩
            · have hW : W.Adj (Sum.inl xc) (Sum.inr yd) := by
                simpa [hxc, hd] using hcd
              have hcu : xc = u₁ := hW.1
              exact (hS.2.2 (by rw [← hcu, ← hxc]; exact Finset.mem_coe.mp c.2)).elim
        exact hstep p ⟨v, rfl⟩
      refine ⟨?_, by simp [hS.2.1], by simp [hS.2.2]⟩
      let eS : G₁.induce ((Finset.univ.filter (fun x : V₁ ↦ Sum.inl x ∈ S) : Finset V₁) : Set V₁) ≃g
          W.induce (S : Set (WedgeVert V₁ V₂ u₂)) :=
        { toEquiv :=
            { toFun := fun ⟨x, hx⟩ ↦ ⟨Sum.inl x, Finset.mem_coe.mpr
                (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2⟩
              invFun := fun ⟨z, hz⟩ ↦
                let hex := h_inl z (Finset.mem_coe.mp hz)
                ⟨hex.choose, Finset.mem_coe.mpr (by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [← hex.choose_spec]; exact Finset.mem_coe.mp hz)⟩
              left_inv := fun ⟨x, hx⟩ ↦ by
                apply Subtype.ext
                have h := (h_inl (Sum.inl x)
                  (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2).choose_spec
                exact Sum.inl_injective h.symm
              right_inv := fun ⟨z, hz⟩ ↦ by
                apply Subtype.ext
                exact (h_inl z (Finset.mem_coe.mp hz)).choose_spec.symm }
          map_rel_iff' := Iff.rfl }
      exact eS.connected_iff.mpr hS.1
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS₁ hS₂
      have h_inl : ∀ {S : Finset (WedgeVert V₁ V₂ u₂)},
          IsSubtreeSet W S → Sum.inl v ∈ S → Sum.inl u₁ ∉ S → ∀ z ∈ S, ∃ x, z = Sum.inl x := by
        intro S hS hv hu z hz
        obtain ⟨p⟩ := hS.preconnected ⟨Sum.inl v, Finset.mem_coe.mpr hv⟩ ⟨z, Finset.mem_coe.mpr hz⟩
        have hstep : ∀ {a b : ↥(S : Set (WedgeVert V₁ V₂ u₂))}
            (r : (W.induce (S : Set (WedgeVert V₁ V₂ u₂))).Walk a b),
            (∃ x, a.1 = Sum.inl x) → ∃ x, b.1 = Sum.inl x := by
          intro a b r
          induction r with
          | nil => exact id
          | @cons c d e hcd _ ih =>
            rintro ⟨xc, hxc⟩
            apply ih
            rcases hd : d.1 with xd | yd
            · exact ⟨xd, rfl⟩
            · have hW : W.Adj (Sum.inl xc) (Sum.inr yd) := by
                simpa [hxc, hd] using hcd
              exact (hu (by rw [← hW.1, ← hxc]; exact Finset.mem_coe.mp c.2)).elim
        exact hstep p ⟨v, rfl⟩
      ext z
      cases z with
      | inl x =>
        have h := Finset.ext_iff.mp hEq x
        simpa using h
      | inr y =>
        constructor
        · intro hy; obtain ⟨_, h⟩ := h_inl hS₁.1 hS₁.2.1 hS₁.2.2 _ hy; exact absurd h (by simp)
        · intro hy; obtain ⟨_, h⟩ := h_inl hS₂.1 hS₂.2.1 hS₂.2.2 _ hy; exact absurd h (by simp)
    · intro T hT
      simp only [Finset.mem_filter, mem_subtreeSets_iff] at hT
      refine ⟨T.map ⟨Sum.inl, Sum.inl_injective⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_subtreeSets_iff]
        refine ⟨?_, Finset.mem_map.mpr ⟨v, hT.2.1, rfl⟩, by simp [hT.2.2]⟩
        let eT : G₁.induce (T : Set V₁) ≃g
            W.induce ((T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (WedgeVert V₁ V₂ u₂)) :
              Set (WedgeVert V₁ V₂ u₂)) :=
          { toEquiv :=
              { toFun := fun ⟨x, hx⟩ ↦ ⟨Sum.inl x, Finset.mem_coe.mpr
                  (Finset.mem_map.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)⟩
                invFun := fun ⟨z, hz⟩ ↦
                  match z with
                  | Sum.inl x => ⟨x, Finset.mem_coe.mpr (by
                      have := Finset.mem_coe.mp hz; simpa using this)⟩
                  | Sum.inr _ => ⟨v, Finset.mem_coe.mpr hT.2.1⟩
                left_inv := fun ⟨_, _⟩ ↦ rfl
                right_inv := fun ⟨z, hz⟩ ↦ by
                  cases z with
                  | inl _ => rfl
                  | inr _ => exact absurd (Finset.mem_coe.mp hz) (by simp) }
            map_rel_iff' := Iff.rfl }
        exact eT.connected_iff.mp hT.1
      · ext x; simp
  have hcont : subtreeCountContaining W (Sum.inl v) (Sum.inl u₁) =
      subtreeCountContaining G₁ v u₁ * subtreeCountAt G₂ u₂ := by
    let F₁ := (subtreeSets G₁).filter (fun S ↦ v ∈ S ∧ u₁ ∈ S)
    let F₂ := (subtreeSets G₂).filter (fun S ↦ u₂ ∈ S)
    have hW_eq : subtreeCountContaining W (Sum.inl v) (Sum.inl u₁) =
        ((subtreeSets W).filter (fun S ↦ Sum.inl v ∈ S ∧ Sum.inl u₁ ∈ S)).card := by
      rw [subtreeCountContaining_def]; convert rfl
    have h1_eq : subtreeCountContaining G₁ v u₁ = F₁.card := by rw [subtreeCountContaining_def]
    have h2_eq : subtreeCountAt G₂ u₂ = F₂.card := by rw [subtreeCountAt_def]
    rw [hW_eq, h1_eq, h2_eq, ← Finset.card_product]
    let glue : Finset V₁ × Finset V₂ → Finset (WedgeVert V₁ V₂ u₂) := fun p ↦
      p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter (fun y : {y : V₂ // y ≠ u₂} ↦ y.1 ∈ p.2)).map
          ⟨Sum.inr, Sum.inr_injective⟩
    refine (Finset.card_bij (fun p _ ↦ glue p) ?_ ?_ ?_).symm
    · intro ⟨S₁, S₂⟩ hp
      rw [Finset.mem_product] at hp
      simp only [F₁, F₂, Finset.mem_filter, mem_subtreeSets_iff] at hp
      rw [Finset.mem_filter, mem_subtreeSets_iff]
      have hu_in : Sum.inl u₁ ∈ glue (S₁, S₂) :=
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u₁, hp.1.2.2, rfl⟩)
      have hv_in : Sum.inl v ∈ glue (S₁, S₂) :=
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hp.1.2.1, rfl⟩)
      refine ⟨?_, hv_in, hu_in⟩
      have : Nonempty ((glue (S₁, S₂) : Finset (WedgeVert V₁ V₂ u₂)) : Set (WedgeVert V₁ V₂ u₂)) :=
        ⟨⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩⟩
      refine Connected.mk (fun a b ↦ ?_)
      have reach_u : ∀ z : ((glue (S₁, S₂) : Finset (WedgeVert V₁ V₂ u₂)) :
          Set (WedgeVert V₁ V₂ u₂)),
          (W.induce (glue (S₁, S₂) : Set (WedgeVert V₁ V₂ u₂))).Reachable
            ⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩ z := by
        intro ⟨z, hz⟩
        have hz' := Finset.mem_coe.mp hz
        cases z with
        | inl x =>
          have hx : x ∈ S₁ := by simpa [glue] using hz'
          let emb : G₁.induce (S₁ : Set V₁) →g W.induce (glue (S₁, S₂) : Set _) :=
            { toFun := fun w ↦ ⟨Sum.inl w.1, Finset.mem_coe.mpr
                (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w.1, Finset.mem_coe.mp w.2, rfl⟩))⟩
              map_rel' := fun h ↦ h }
          exact (hp.1.1.preconnected ⟨u₁, Finset.mem_coe.mpr hp.1.2.2⟩
            ⟨x, Finset.mem_coe.mpr hx⟩).map emb
        | inr y =>
          have hy : y.1 ∈ S₂ := by simpa [glue] using hz'
          let emb : G₂.induce (S₂ : Set V₂) →g W.induce (glue (S₁, S₂) : Set _) :=
            { toFun := fun w ↦
                if hw : w.1 = u₂ then ⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩
                else ⟨Sum.inr ⟨w.1, hw⟩, Finset.mem_coe.mpr (Finset.mem_union_right _
                  (Finset.mem_map.mpr ⟨⟨w.1, hw⟩, by simp [Finset.mem_coe.mp w.2], rfl⟩))⟩
              map_rel' := fun {p q} hpq ↦ by
                by_cases hp' : p.1 = u₂ <;> by_cases hq' : q.1 = u₂
                · exact (G₂.ne_of_adj hpq (hp'.trans hq'.symm)).elim
                · simp only [hp', hq', ↓reduceDIte]; exact ⟨rfl, hp' ▸ hpq⟩
                · simp only [hp', hq', ↓reduceDIte]; exact ⟨rfl, hq' ▸ hpq.symm⟩
                · simp only [hp', hq', ↓reduceDIte]; exact hpq }
          have hr := (hp.2.1.preconnected ⟨u₂, Finset.mem_coe.mpr hp.2.2⟩
            ⟨y.1, Finset.mem_coe.mpr hy⟩).map emb
          have h1 : emb ⟨u₂, Finset.mem_coe.mpr hp.2.2⟩ =
              ⟨Sum.inl u₁, Finset.mem_coe.mpr hu_in⟩ := by simp [emb]
          have h2 : emb ⟨y.1, Finset.mem_coe.mpr hy⟩ = ⟨Sum.inr y, hz⟩ := by
            apply Subtype.ext; simp [emb, y.2]
          rw [h1, h2] at hr
          exact hr
      exact (reach_u a).symm.trans (reach_u b)
    · intro ⟨S₁, S₂⟩ hp ⟨T₁, T₂⟩ hq hEq
      rw [Finset.mem_product] at hp hq
      simp only [F₁, F₂, Finset.mem_filter] at hp hq
      apply Prod.ext
      · ext x
        have hm : (Sum.inl x : WedgeVert V₁ V₂ u₂) ∈ glue (S₁, S₂) ↔
            (Sum.inl x : WedgeVert V₁ V₂ u₂) ∈ glue (T₁, T₂) := by rw [hEq]
        simpa [glue] using hm
      · ext y
        by_cases hy : y = u₂
        · subst hy; exact iff_of_true hp.2.2 hq.2.2
        · have hm : (Sum.inr ⟨y, hy⟩ : WedgeVert V₁ V₂ u₂) ∈ glue (S₁, S₂) ↔
              (Sum.inr ⟨y, hy⟩ : WedgeVert V₁ V₂ u₂) ∈ glue (T₁, T₂) := by rw [hEq]
          simpa [glue] using hm
    · intro S hS
      simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS
      let S₁ : Finset V₁ := Finset.univ.filter (fun x ↦ Sum.inl x ∈ S)
      let S₂ : Finset V₂ := insert u₂
        (Finset.univ.filter (fun y ↦ ∃ hy : y ≠ u₂, Sum.inr ⟨y, hy⟩ ∈ S))
      have hglue : glue (S₁, S₂) = S := by
        ext z
        cases z with
        | inl x => simp [glue, S₁]
        | inr y => simp [glue, S₂, y.2]
      have hS₁ : S₁ ∈ F₁ := by
        simp only [F₁, Finset.mem_filter, mem_subtreeSets_iff]
        have hu₁ : u₁ ∈ S₁ := by simp [S₁, hS.2.2]
        have hv₁ : v ∈ S₁ := by simp [S₁, hS.2.1]
        refine ⟨?_, hv₁, hu₁⟩
        have : Nonempty (S₁ : Set V₁) := ⟨⟨u₁, Finset.mem_coe.mpr hu₁⟩⟩
        refine Connected.mk (fun a b ↦ ?_)
        have reach_u₁ : ∀ x : (S₁ : Set V₁),
            (G₁.induce (S₁ : Set V₁)).Reachable ⟨u₁, Finset.mem_coe.mpr hu₁⟩ x := by
          intro ⟨x, hx⟩
          have hxS : Sum.inl x ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          obtain ⟨p⟩ := hS.1.preconnected ⟨Sum.inl u₁, Finset.mem_coe.mpr hS.2.2⟩
            ⟨Sum.inl x, Finset.mem_coe.mpr hxS⟩
          let proj : ↥(S : Set (WedgeVert V₁ V₂ u₂)) → ↥(S₁ : Set V₁) := fun w ↦
            match w with
            | ⟨Sum.inl t, ht⟩ => ⟨t, Finset.mem_coe.mpr (by
                simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Finset.mem_coe.mp ht)⟩
            | ⟨Sum.inr _, _⟩ => ⟨u₁, Finset.mem_coe.mpr hu₁⟩
          have hwalk : ∀ {p₁ p₂ : ↥(S : Set (WedgeVert V₁ V₂ u₂))}
              (r : (W.induce (S : Set (WedgeVert V₁ V₂ u₂))).Walk p₁ p₂),
              (G₁.induce (S₁ : Set V₁)).Reachable (proj p₁) (proj p₂) := by
            intro p₁ p₂ r
            induction r with
            | nil => exact Reachable.refl _
            | @cons c d e hcd _ ih =>
              refine Reachable.trans ?_ ih
              rcases c with ⟨c₁ | c₂, hc⟩ <;> rcases d with ⟨d₁ | d₂, hd⟩
              · exact (Adj.reachable (G := G₁.induce (S₁ : Set V₁)) hcd)
              · have : c₁ = u₁ := hcd.1; subst this; exact Reachable.refl _
              · have : d₁ = u₁ := hcd.1; subst this; exact Reachable.refl _
              · exact Reachable.refl _
          exact hwalk p
        exact (reach_u₁ a).symm.trans (reach_u₁ b)
      have hS₂ : S₂ ∈ F₂ := by
        simp only [F₂, Finset.mem_filter, mem_subtreeSets_iff]
        have hu₂ : u₂ ∈ S₂ := Finset.mem_insert_self _ _
        refine ⟨?_, hu₂⟩
        have : Nonempty (S₂ : Set V₂) := ⟨⟨u₂, Finset.mem_coe.mpr hu₂⟩⟩
        refine Connected.mk (fun a b ↦ ?_)
        have reach_u₂ : ∀ y : (S₂ : Set V₂),
            (G₂.induce (S₂ : Set V₂)).Reachable ⟨u₂, Finset.mem_coe.mpr hu₂⟩ y := by
          intro ⟨y, hy⟩
          by_cases hyu : y = u₂
          · subst hyu; exact Reachable.refl _
          · have hyS : Sum.inr ⟨y, hyu⟩ ∈ S := by
              have hy' := Finset.mem_coe.mp hy
              simp only [S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                true_and] at hy'
              rcases hy' with rfl | ⟨hy', hmem⟩
              · exact (hyu rfl).elim
              · exact hmem
            obtain ⟨p⟩ := hS.1.preconnected ⟨Sum.inl u₁, Finset.mem_coe.mpr hS.2.2⟩
              ⟨Sum.inr ⟨y, hyu⟩, Finset.mem_coe.mpr hyS⟩
            let proj : ↥(S : Set (WedgeVert V₁ V₂ u₂)) → ↥(S₂ : Set V₂) := fun w ↦
              match w with
              | ⟨Sum.inl _, _⟩ => ⟨u₂, Finset.mem_coe.mpr hu₂⟩
              | ⟨Sum.inr t, ht⟩ => ⟨t.1, Finset.mem_coe.mpr (by
                  simp only [S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                  right; exact ⟨t.2, Finset.mem_coe.mp ht⟩)⟩
            have hwalk : ∀ {p₁ p₂ : ↥(S : Set (WedgeVert V₁ V₂ u₂))}
                (r : (W.induce (S : Set (WedgeVert V₁ V₂ u₂))).Walk p₁ p₂),
                (G₂.induce (S₂ : Set V₂)).Reachable (proj p₁) (proj p₂) := by
              intro p₁ p₂ r
              induction r with
              | nil => exact Reachable.refl _
              | @cons c d e hcd _ ih =>
                refine Reachable.trans ?_ ih
                rcases c with ⟨c₁ | c₂, hc⟩ <;> rcases d with ⟨d₁ | d₂, hd⟩
                · exact Reachable.refl _
                · exact (Adj.reachable (G := G₂.induce (S₂ : Set V₂)) hcd.2)
                · exact (Adj.reachable (G := G₂.induce (S₂ : Set V₂)) hcd.2.symm)
                · exact (Adj.reachable (G := G₂.induce (S₂ : Set V₂)) hcd)
            exact hwalk p
        exact (reach_u₂ a).symm.trans (reach_u₂ b)
      exact ⟨(S₁, S₂), Finset.mem_product.mpr ⟨hS₁, hS₂⟩, hglue⟩
  omega

/-- A graph `G` is isomorphic to the wedge of any two complementary subgraphs sharing a cut-vertex
`u` (i.e. `A ∪ B = Set.univ`, `A ∩ B = {u}`, and no edges between `A \ {u}` and `B \ {u}`). -/
noncomputable def isoWedgeGraphOfSplit (G : SimpleGraph V₁) (u : V₁) (A B : Set V₁)
    (hcov : A ∪ B = Set.univ) (hinter : A ∩ B = {u})
    (hno : ∀ a ∈ A, a ≠ u → ∀ b ∈ B, b ≠ u → ¬G.Adj a b) :
    G ≃g wedgeGraph (G.induce A) (G.induce B)
      ⟨u, (hinter ▸ Set.mem_singleton u).1⟩ ⟨u, (hinter ▸ Set.mem_singleton u).2⟩ := by
  classical
  have huA : u ∈ A := (hinter ▸ Set.mem_singleton u).1
  have huB : u ∈ B := (hinter ▸ Set.mem_singleton u).2
  exact
    { toEquiv :=
        { toFun := fun x ↦
            if hxA : x ∈ A then Sum.inl ⟨x, hxA⟩
            else Sum.inr ⟨⟨x, (hcov ▸ Set.mem_univ x).resolve_left hxA⟩,
              fun h ↦ hxA (by have h' : x = u := congrArg Subtype.val h; exact h' ▸ huA)⟩
          invFun := fun z ↦
            match z with
            | Sum.inl x => x.1
            | Sum.inr y => y.1.1
          left_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
          right_inv := fun z ↦ by
            cases z with
            | inl x => simp [x.2]
            | inr y =>
              have hnotA : y.1.1 ∉ A := fun hA ↦ by
                have hmem : y.1.1 ∈ ({u} : Set V₁) :=
                  (Set.ext_iff.mp hinter y.1.1).mp (Set.mem_inter hA y.1.2)
                exact y.2 (Subtype.ext (Set.mem_singleton_iff.mp hmem))
              simp [hnotA] }
      map_rel_iff' := fun {a b} ↦ by
        by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
        · simp [ha, hb, wedgeGraph]
        · have hbB : b ∈ B := (hcov ▸ Set.mem_univ b).resolve_left hb
          have hbu : b ≠ u := fun h ↦ hb (h ▸ huA)
          dsimp only [Equiv.coe_fn_mk]
          simp only [ha, hb, ↓reduceDIte, wedgeGraph, induce_adj]
          constructor
          · rintro ⟨hau, hab⟩
            have hau' : a = u := Subtype.mk.inj hau
            exact hau'.symm ▸ hab
          · intro hab
            have hau : a = u := by
              by_contra hau
              exact hno a ha hau b hbB hbu hab
            exact ⟨Subtype.ext hau, hau ▸ hab⟩
        · have haB : a ∈ B := (hcov ▸ Set.mem_univ a).resolve_left ha
          have hau : a ≠ u := fun h ↦ ha (h ▸ huA)
          dsimp only [Equiv.coe_fn_mk]
          simp only [ha, hb, ↓reduceDIte, wedgeGraph, induce_adj]
          constructor
          · rintro ⟨hbu, hab⟩
            have hbu' : b = u := Subtype.mk.inj hbu
            exact hbu'.symm ▸ hab.symm
          · intro hab
            have hbu : b = u := by
              by_contra hbu
              exact hno b hb hbu a haB hau hab.symm
            exact ⟨Subtype.ext hbu, hbu ▸ hab.symm⟩
        · simp [ha, hb, wedgeGraph] }

end WedgeTree
end Papers.arxiv_1204_6152

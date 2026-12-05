module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Bipartite

/-!
# Extremal Tree Families and Graph Classes for Subtree Enumeration

This module defines the graph classes and explicit extremal tree families studied in Li and Wang,
*Further analysis on the total number of subtrees of trees* (`arXiv:1204.6152v1`), on canonical
`Mathlib` `SimpleGraph` carriers, reusing `SimpleGraph.leafFinset`, `SimpleGraph.IsLeaf`,
`SimpleGraph.IsNonLeaf`, `SimpleGraph.doubleStar` (`PaperLib.Combinatorics.Caterpillar.Basic`),
and `SimpleGraph.spiderGraph` (`PaperLib.Combinatorics.DistanceSpectrum.Starlike`):

- **Graph classes**:
  - `nonLeafFinset`, leaf/non-leaf partition identities, and `Iso` invariance.
  - `HasBipartitionSize` (`\mathscr{P}_n^{p,q}`): connected bipartite graph with
    bipartition of sizes `p` and `q`, and bipartition-size uniqueness for connected graphs.
  - `IsCompleteQAryTree` (`\mathscr{A}_n^q`): tree in which every non-leaf vertex has
    degree `q`, plus the handshaking leaf count `(q - 2) * n + 2`.
  - `IsNLeafBinaryTree`: `n`-leaf binary tree (`n` leaves and every non-leaf vertex of
    degree `3`), and its equivalence for `n ≥ 2` with `IsCompleteQAryTree T (n - 2) 3` on
    `≥ 2` vertices.
- **Extremal tree families**:
  - `balancedSpider` (`T_n^k`): `spiderGraph (balancedLegLengths n k)`.
  - `dumbbellTree` (`P_m(a, b)`): path of `m` vertices (`m ≥ 1`) with `a` pendant
    vertices attached to one endpoint and `b` pendant vertices attached to the other endpoint.
  - `pathStarTree` (`\hat{T}_{n, k}^d`): path `P_{d+1}` with `r = n - d - 1` pendant
    edges attached to vertex `k` (0-indexed), with its diameter evaluation.
  - `doubleStarTree` (`D(p, q)`): `dumbbellTree 2 (p - 1) (q - 1)` (with an explicit
    isomorphism to `SimpleGraph.doubleStar (p - 1) (q - 1)`).
  - `threeInternalTree x y z` (`T(x, y, z)`): 3-vertex spine `0 - 1 - 2` with `x, y, z`
    pendant leaves, and `secondDoubleStarTree` (`B(p, q)`).
  - `qAryCaterpillar` (`\hat{T}_n^q`): `q`-ary caterpillar obtained from `P_{n+2}` by
    attaching `q - 2` pendant edges to each of the `n` internal vertices.

## Main declarations

- `nonLeafFinset`, `HasBipartitionSize`, `IsCompleteQAryTree`, `IsNLeafBinaryTree`,
  `isNLeafBinaryTree_iff_isCompleteQAryTree`
- `balancedLegLengths`, `balancedSpider`, `card_balancedSpider`
- `dumbbellTree`, `isTree_dumbbellTree`
- `pathStarTree`, `isTree_pathStarTree`, `diam_pathStarTree`
- `doubleStarTree`, `doubleStarTreeIsoDoubleStar`, `threeInternalTree`,
  `isTree_threeInternalTree`, `secondDoubleStarTree`,
  `not_nonempty_iso_secondDoubleStarTree_doubleStarTree`
- `qAryCaterpillar`, `isTree_qAryCaterpillar`, `isCompleteQAryTree_qAryCaterpillar`,
  `isNLeafBinaryTree_binaryCaterpillar`

## Source correspondence

Corresponds to the graph-class and extremal-tree definitions in Section 1 and Section 5 of
`MS.tex` (`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Non-Leaves, Bipartition Sizes, and Complete `q`-ary Trees -/

section TreeClasses

variable {V W : Type*}

/-- The finset of non-leaf (internal) vertices of a finite graph (`degree v ≥ 2`). -/
noncomputable def nonLeafFinset (G : SimpleGraph V) [Fintype V] : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.IsNonLeaf v

lemma nonLeafFinset_def (G : SimpleGraph V) [Fintype V] :
    nonLeafFinset G = by classical exact Finset.univ.filter fun v ↦ G.IsNonLeaf v := rfl

@[simp, grind =]
lemma mem_nonLeafFinset [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ nonLeafFinset G ↔ G.IsNonLeaf v := by
  classical simp [nonLeafFinset]

lemma disjoint_leafFinset_nonLeafFinset [Fintype V] (G : SimpleGraph V) :
    Disjoint G.leafFinset (nonLeafFinset G) := by
  rw [Finset.disjoint_left]
  intro v hl hnl
  exact (mem_nonLeafFinset.mp hnl).not_isLeaf (mem_leafFinset.mp hl)

lemma IsTree.mem_nonLeafFinset_iff_degree_ne_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) {v : V} :
    v ∈ nonLeafFinset T ↔ by classical exact T.degree v ≠ 1 := by
  classical
  have h1 := hT.one_le_degree hcard v
  rw [mem_nonLeafFinset, isNonLeaf_iff_two_le_degree]
  omega

lemma IsTree.card_leafFinset_add_card_nonLeafFinset [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    T.leafFinset.card + (nonLeafFinset T).card = Fintype.card V := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← Finset.card_union_of_disjoint (disjoint_leafFinset_nonLeafFinset T)]
  have hunion : T.leafFinset ∪ nonLeafFinset T = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_leafFinset, mem_nonLeafFinset, Finset.mem_univ, iff_true]
    rw [isNonLeaf_iff_not_isLeaf hT.connected]
    exact em _
  rw [hunion, Finset.card_univ]

lemma Iso.card_leafFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.leafFinset.card = H.leafFinset.card := by
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    exact mem_leafFinset.mpr ((e.isLeaf_iff v).mp (mem_leafFinset.mp hv))
  · intro _ _ _ _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, mem_leafFinset.mpr ?_, e.apply_symm_apply w⟩
    exact (e.isLeaf_iff (e.symm w)).mpr (by simpa using mem_leafFinset.mp hw)

lemma Iso.card_nonLeafFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (nonLeafFinset G).card = (nonLeafFinset H).card := by
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    exact mem_nonLeafFinset.mpr ((e.isNonLeaf_iff v).mp (mem_nonLeafFinset.mp hv))
  · intro _ _ _ _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, mem_nonLeafFinset.mpr ?_, e.apply_symm_apply w⟩
    exact (e.isNonLeaf_iff (e.symm w)).mpr (by simpa using mem_nonLeafFinset.mp hw)

/-- A finite graph `G` has a `(p, q)`-bipartition if its vertex set can be partitioned into two
disjoint sets `V₁, V₂` with `|V₁| = p`, `|V₂| = q`, `V₁ ∪ V₂ = univ`, and every edge joining a
vertex in `V₁` to a vertex in `V₂`. -/
def HasBipartitionSize (G : SimpleGraph V) (p q : ℕ) : Prop :=
  ∃ (V₁ V₂ : Finset V),
    Disjoint V₁ V₂ ∧ (V₁ : Set V) ∪ (V₂ : Set V) = Set.univ ∧
      V₁.card = p ∧ V₂.card = q ∧ G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)

lemma hasBipartitionSize_comm {G : SimpleGraph V} {p q : ℕ} :
    HasBipartitionSize G p q ↔ HasBipartitionSize G q p := by
  constructor <;>
  · rintro ⟨V₁, V₂, hdisj, hcov, h1, h2, hbip⟩
    exact ⟨V₂, V₁, hdisj.symm, Set.union_comm (V₁ : Set V) (V₂ : Set V) ▸ hcov, h2, h1, hbip.symm⟩

lemma HasBipartitionSize.card_eq [Fintype V] {G : SimpleGraph V} {p q : ℕ}
    (h : HasBipartitionSize G p q) : Fintype.card V = p + q := by
  classical
  obtain ⟨V₁, V₂, hdisj, hcov, h1, h2, _⟩ := h
  have hcov' : V₁ ∪ V₂ = Finset.univ := by
    ext v
    have hv : v ∈ (V₁ : Set V) ∪ (V₂ : Set V) := hcov ▸ Set.mem_univ v
    simpa [Finset.mem_union] using hv
  rw [← Finset.card_univ, ← hcov', Finset.card_union_of_disjoint hdisj, h1, h2]

lemma Iso.hasBipartitionSize_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {p q : ℕ} : HasBipartitionSize G p q ↔ HasBipartitionSize H p q := by
  constructor
  · rintro ⟨V₁, V₂, hdisj, hcov, h1, h2, hbip⟩
    refine ⟨V₁.map e.toEquiv.toEmbedding, V₂.map e.toEquiv.toEmbedding, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Finset.disjoint_map _).mpr hdisj
    · ext w
      simp only [Set.mem_union, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Equiv.coe_toEmbedding, Set.mem_univ, iff_true]
      have hw : e.symm w ∈ (V₁ : Set V) ∪ (V₂ : Set V) := hcov ▸ Set.mem_univ _
      rcases hw with h | h
      · exact Or.inl ⟨e.symm w, h, e.apply_symm_apply w⟩
      · exact Or.inr ⟨e.symm w, h, e.apply_symm_apply w⟩
    · simp [h1]
    · simp [h2]
    · refine ⟨?_, ?_⟩
      · rw [Set.disjoint_iff]
        intro w ⟨hw1, hw2⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hw1 hw2
        obtain ⟨v₁, hv₁, rfl⟩ := hw1
        obtain ⟨v₂, hv₂, hEq⟩ := hw2
        exact Finset.disjoint_left.mp hdisj hv₁ (e.injective hEq ▸ hv₂)
      · intro w₁ w₂ hadj
        have hadj' : G.Adj (e.symm w₁) (e.symm w₂) := e.symm.map_adj_iff.mpr hadj
        rcases hbip.mem_of_adj hadj' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · left
          exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e.symm w₁, h1', e.apply_symm_apply w₁⟩),
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e.symm w₂, h2', e.apply_symm_apply w₂⟩)⟩
        · right
          exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e.symm w₁, h1', e.apply_symm_apply w₁⟩),
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e.symm w₂, h2', e.apply_symm_apply w₂⟩)⟩
  · rintro ⟨V₁, V₂, hdisj, hcov, h1, h2, hbip⟩
    refine ⟨V₁.map e.symm.toEquiv.toEmbedding, V₂.map e.symm.toEquiv.toEmbedding,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (Finset.disjoint_map _).mpr hdisj
    · ext v
      simp only [Set.mem_union, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Equiv.coe_toEmbedding, Set.mem_univ, iff_true]
      have hv : e v ∈ (V₁ : Set W) ∪ (V₂ : Set W) := hcov ▸ Set.mem_univ _
      rcases hv with h | h
      · exact Or.inl ⟨e v, h, e.symm_apply_apply v⟩
      · exact Or.inr ⟨e v, h, e.symm_apply_apply v⟩
    · simp [h1]
    · simp [h2]
    · refine ⟨?_, ?_⟩
      · rw [Set.disjoint_iff]
        intro v ⟨hv1, hv2⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hv1 hv2
        obtain ⟨w₁, hw₁, rfl⟩ := hv1
        obtain ⟨w₂, hw₂, hEq⟩ := hv2
        exact Finset.disjoint_left.mp hdisj hw₁ (e.symm.injective hEq ▸ hw₂)
      · intro v₁ v₂ hadj
        have hadj' : H.Adj (e v₁) (e v₂) := e.map_adj_iff.mpr hadj
        rcases hbip.mem_of_adj hadj' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · left
          exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e v₁, h1', e.symm_apply_apply v₁⟩),
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e v₂, h2', e.symm_apply_apply v₂⟩)⟩
        · right
          exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e v₁, h1', e.symm_apply_apply v₁⟩),
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e v₂, h2', e.symm_apply_apply v₂⟩)⟩

/-- In a preconnected graph, any two bipartition decompositions agree up to swapping the parts. -/
theorem Preconnected.eq_or_eq_swap_of_bipartition {G : SimpleGraph V}
    (hG : G.Preconnected) {V₁ V₂ W₁ W₂ : Finset V}
    (hdV : Disjoint V₁ V₂) (hcV : (V₁ : Set V) ∪ (V₂ : Set V) = Set.univ)
    (hbV : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hdW : Disjoint W₁ W₂) (hcW : (W₁ : Set V) ∪ (W₂ : Set V) = Set.univ)
    (hbW : G.IsBipartiteWith (W₁ : Set V) (W₂ : Set V)) :
    (V₁ = W₁ ∧ V₂ = W₂) ∨ (V₁ = W₂ ∧ V₂ = W₁) := by
  classical
  let c : G.Coloring Bool :=
    Coloring.mk (fun v ↦ v ∈ V₁) fun {u v} huv ↦ by
      rcases hbV.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hv1 : v ∉ V₁ := Finset.disjoint_right.mp hdV hv
        simp [Finset.mem_coe.mp hu, hv1]
      · have hu1 : u ∉ V₁ := Finset.disjoint_right.mp hdV hu
        simp [hu1, Finset.mem_coe.mp hv]
  let c' : G.Coloring Bool :=
    Coloring.mk (fun v ↦ v ∈ W₁) fun {u v} huv ↦ by
      rcases hbW.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hv1 : v ∉ W₁ := Finset.disjoint_right.mp hdW hv
        simp [Finset.mem_coe.mp hu, hv1]
      · have hu1 : u ∉ W₁ := Finset.disjoint_right.mp hdW hu
        simp [hu1, Finset.mem_coe.mp hv]
  have h2not : ∀ (X₁ X₂ : Finset V), Disjoint X₁ X₂ →
      (X₁ : Set V) ∪ (X₂ : Set V) = Set.univ → ∀ v, v ∈ X₂ ↔ v ∉ X₁ := by
    intro X₁ X₂ hd hc v
    constructor
    · intro hv hv1; exact Finset.disjoint_left.mp hd hv1 hv
    · intro hv1
      have hv : v ∈ (X₁ : Set V) ∪ (X₂ : Set V) := hc ▸ Set.mem_univ v
      rcases hv with h1 | h2
      · exact absurd (Finset.mem_coe.mp h1) hv1
      · exact Finset.mem_coe.mp h2
  rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hG c c' with heq | heq
  · left
    have hV1 : V₁ = W₁ := by
      ext v
      have hc_eq : c' v = c v := DFunLike.congr_fun heq v
      change decide (v ∈ W₁) = decide (v ∈ V₁) at hc_eq
      rw [← decide_eq_true_iff (p := v ∈ V₁), ← decide_eq_true_iff (p := v ∈ W₁), hc_eq]
    refine ⟨hV1, ?_⟩
    ext v
    rw [h2not V₁ V₂ hdV hcV v, h2not W₁ W₂ hdW hcW v, hV1]
  · right
    have hV1 : V₁ = W₂ := by
      ext v
      have hc' : c' v = !(c v) := by simpa using DFunLike.congr_fun heq v
      rw [h2not W₁ W₂ hdW hcW v]
      change decide (v ∈ W₁) = !(decide (v ∈ V₁)) at hc'
      by_cases hv : v ∈ V₁
      · simp only [hv, decide_true, Bool.not_true, decide_eq_false_iff_not] at hc'
        exact iff_of_true hv hc'
      · simp only [hv, decide_false, Bool.not_false, decide_eq_true_eq] at hc'
        exact iff_of_false hv (fun h ↦ h hc')
    refine ⟨hV1, ?_⟩
    ext v
    rw [h2not V₁ V₂ hdV hcV v, hV1, h2not W₂ W₁ hdW.symm (Set.union_comm _ _ ▸ hcW) v]

/-- In a preconnected graph, ordered bipartition sizes `(p, q)` with `p ≤ q` are unique. -/
theorem Preconnected.hasBipartitionSize_unique {G : SimpleGraph V}
    (hG : G.Preconnected) {p q p' q' : ℕ} (hpq : p ≤ q) (hpq' : p' ≤ q')
    (h1 : HasBipartitionSize G p q) (h2 : HasBipartitionSize G p' q') :
    p = p' ∧ q = q' := by
  obtain ⟨V₁, V₂, hdV, hcV, hV1, hV2, hbV⟩ := h1
  obtain ⟨W₁, W₂, hdW, hcW, hW1, hW2, hbW⟩ := h2
  rcases Preconnected.eq_or_eq_swap_of_bipartition hG hdV hcV hbV hdW hcW hbW with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hV1.symm.trans hW1, hV2.symm.trans hW2⟩
  · omega

/-- A finite graph `T` belongs to `\mathscr{A}_n^q` (a *complete `q`-ary tree* with `n` non-leaf
vertices, where `q ≥ 2`) if `T` is a tree, has `n` non-leaf vertices, and every non-leaf vertex
has degree `q`. -/
def IsCompleteQAryTree (T : SimpleGraph V) [Fintype V] (n q : ℕ) : Prop :=
  T.IsTree ∧ (nonLeafFinset T).card = n ∧
    ∀ v : V, v ∈ nonLeafFinset T → (by classical exact T.degree v) = q

lemma Iso.isCompleteQAryTree_iff [Fintype V] [Fintype W] {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (e : T₁ ≃g T₂) {n q : ℕ} :
    IsCompleteQAryTree T₁ n q ↔ IsCompleteQAryTree T₂ n q := by
  classical
  constructor
  · rintro ⟨hT, hcard, hdeg⟩
    refine ⟨e.isTree_iff.mp hT, Iso.card_nonLeafFinset_eq e ▸ hcard, fun w hw ↦ ?_⟩
    have hv : e.symm w ∈ nonLeafFinset T₁ :=
      mem_nonLeafFinset.mpr
        ((e.isNonLeaf_iff (e.symm w)).mpr (by simpa using mem_nonLeafFinset.mp hw))
    have hd := hdeg (e.symm w) hv
    rwa [← e.symm.degree_eq w]
  · rintro ⟨hT, hcard, hdeg⟩
    refine ⟨e.isTree_iff.mpr hT, (Iso.card_nonLeafFinset_eq e).symm ▸ hcard, fun v hv ↦ ?_⟩
    have hw : e v ∈ nonLeafFinset T₂ :=
      mem_nonLeafFinset.mpr ((e.isNonLeaf_iff v).mp (mem_nonLeafFinset.mp hv))
    have hd := hdeg (e v) hw
    rwa [← e.degree_eq v]

/-- Handshaking leaf count in a complete `q`-ary tree on `≥ 2` vertices:
`k = (q - 2) * n + 2` leaves and `(q - 1) * n + 2` total vertices. -/
theorem IsCompleteQAryTree.card_leafFinset_eq [Fintype V] {T : SimpleGraph V} {n q : ℕ}
    (hA : IsCompleteQAryTree T n q) (hcard : 2 ≤ Fintype.card V) (hq : 2 ≤ q) :
    T.leafFinset.card = (q - 2) * n + 2 ∧ Fintype.card V = (q - 1) * n + 2 := by
  classical
  obtain ⟨hT, hn, hdeg⟩ := hA
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hshake := hT.sum_degree_sub_two_eq_card_leafFinset
  have hbr : T.branchVertexFinset ⊆ nonLeafFinset T := fun v hv ↦
    mem_nonLeafFinset.mpr (mem_branchVertexFinset.mp hv).isNonLeaf
  have hsum : ∑ v ∈ T.branchVertexFinset, (T.degree v - 2) = (q - 2) * n := by
    by_cases hq2 : q = 2
    · subst hq2
      simp only [tsub_self, zero_mul]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [hdeg v (hbr hv)]
      simp
    · have hEq : T.branchVertexFinset = nonLeafFinset T := by
        ext v
        simp only [mem_branchVertexFinset, mem_nonLeafFinset,
          isBranchVertex_iff_three_le_degree, isNonLeaf_iff_two_le_degree]
        constructor
        · intro hv; omega
        · intro hv
          have hdv : T.degree v = q :=
            hdeg v (mem_nonLeafFinset.mpr (isNonLeaf_iff_two_le_degree.mpr hv))
          omega
      rw [hEq, Finset.sum_congr rfl (fun v hv ↦ by rw [hdeg v hv]), Finset.sum_const, hn,
        smul_eq_mul, mul_comm]
  have hleaf : T.leafFinset.card = (q - 2) * n + 2 := by rw [← hsum, hshake]
  have hpart := IsTree.card_leafFinset_add_card_nonLeafFinset hT hcard
  rw [hleaf, hn] at hpart
  have hV : Fintype.card V = (q - 1) * n + 2 := by
    have : (q - 1) * n = (q - 2) * n + n := by
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [hq1, add_mul, one_mul]
    omega
  exact ⟨hleaf, hV⟩

/-- A finite graph `T` is an *`n`-leaf binary tree* (Section 6, Corollary 6.1) if `T` is a tree
with `n` leaves in which every non-leaf (internal) vertex has degree `3`. -/
def IsNLeafBinaryTree (T : SimpleGraph V) [Fintype V] (n : ℕ) : Prop :=
  T.IsTree ∧ T.leafFinset.card = n ∧
    ∀ v : V, v ∈ nonLeafFinset T → (by classical exact T.degree v) = 3

private lemma Iso.isNLeafBinaryTree_imp [Fintype V] [Fintype W] {T₁ : SimpleGraph V}
    {T₂ : SimpleGraph W} (e : T₁ ≃g T₂) {n : ℕ} (h : IsNLeafBinaryTree T₁ n) :
    IsNLeafBinaryTree T₂ n := by
  classical
  obtain ⟨hT, hcard, hdeg⟩ := h
  refine ⟨e.isTree_iff.mp hT, Iso.card_leafFinset_eq e ▸ hcard, fun w hw ↦ ?_⟩
  have hv : e.symm w ∈ nonLeafFinset T₁ := mem_nonLeafFinset.mpr
    ((e.isNonLeaf_iff (e.symm w)).mpr (by simpa using mem_nonLeafFinset.mp hw))
  simpa [e.symm.degree_eq w] using hdeg (e.symm w) hv

lemma Iso.isNLeafBinaryTree_iff [Fintype V] [Fintype W] {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (e : T₁ ≃g T₂) {n : ℕ} : IsNLeafBinaryTree T₁ n ↔ IsNLeafBinaryTree T₂ n :=
  ⟨Iso.isNLeafBinaryTree_imp e, Iso.isNLeafBinaryTree_imp e.symm⟩

/-- For `n ≥ 2`, `T` is an `n`-leaf binary tree iff `IsCompleteQAryTree T (n - 2) 3` on `≥ 2`
vertices (excluding `K_1` at `n = 2`). -/
theorem isNLeafBinaryTree_iff_isCompleteQAryTree [Fintype V] {T : SimpleGraph V} {n : ℕ}
    (hn : 2 ≤ n) :
    IsNLeafBinaryTree T n ↔ IsCompleteQAryTree T (n - 2) 3 ∧ 2 ≤ Fintype.card V := by
  classical
  refine ⟨fun ⟨hT, hleaf, hdeg⟩ ↦ ?_, fun ⟨hA, hcard⟩ ↦ ?_⟩
  · have hcard : 2 ≤ Fintype.card V := by
      have h := Finset.card_le_card (Finset.subset_univ T.leafFinset)
      rw [Finset.card_univ, hleaf] at h; omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hshake := hT.sum_degree_sub_two_eq_card_leafFinset
    have hEq : T.branchVertexFinset = nonLeafFinset T := by
      ext v; simp only [mem_branchVertexFinset, mem_nonLeafFinset,
        isBranchVertex_iff_three_le_degree, isNonLeaf_iff_two_le_degree]
      exact ⟨fun hv ↦ by omega, fun hv ↦ by
        have := hdeg v (mem_nonLeafFinset.mpr (isNonLeaf_iff_two_le_degree.mpr hv)); omega⟩
    have hsum : ∑ v ∈ T.branchVertexFinset, (T.degree v - 2) = (nonLeafFinset T).card := by
      rw [hEq, Finset.sum_congr rfl (fun v hv ↦ by rw [hdeg v hv]), Finset.sum_const, smul_eq_mul]
      omega
    rw [hsum, hleaf] at hshake
    exact ⟨⟨hT, by omega, hdeg⟩, hcard⟩
  · have hleaf := (hA.card_leafFinset_eq hcard (by omega : 2 ≤ 3)).1
    exact ⟨hA.1, by omega, hA.2.2⟩

end TreeClasses

/-! ### 2. Balanced Spider Trees `T_n^k` -/

section SpiderTree

/-- The balanced leg lengths for `T_n^k`: `k` legs of total length `n - 1` with `j = (n - 1) % k`
legs of length `⌈(n - 1) / k⌉` and `k - j` legs of length `⌊(n - 1) / k⌋`. -/
def balancedLegLengths (n k : ℕ) : Fin k → ℕ :=
  fun r ↦ (n - 1) / k + if r.val < (n - 1) % k then 1 else 0

/-- Definitional unfolding of `balancedLegLengths`. -/
lemma balancedLegLengths_def (n k : ℕ) :
    balancedLegLengths n k = fun r ↦ (n - 1) / k + if r.val < (n - 1) % k then 1 else 0 :=
  rfl

/-- Evaluation of `balancedLegLengths n k` at leg index `r : Fin k`. -/
@[simp]
lemma balancedLegLengths_apply (n k : ℕ) (r : Fin k) :
    balancedLegLengths n k r = (n - 1) / k + if r.val < (n - 1) % k then 1 else 0 :=
  rfl

/-- The balanced spider tree `T_n^k` on `n` vertices with `k` leaves (`2 ≤ k ≤ n - 1`),
built on `PaperLib`'s canonical `SimpleGraph.spiderGraph`. -/
abbrev balancedSpider (n k : ℕ) :
    SimpleGraph (Option (Σ i : Fin k, Fin (balancedLegLengths n k i))) :=
  spiderGraph (balancedLegLengths n k)

/-- Definitional unfolding of `balancedSpider`. -/
lemma balancedSpider_def (n k : ℕ) :
    balancedSpider n k = spiderGraph (balancedLegLengths n k) :=
  rfl

/-- The number of vertices of `spiderGraph l` is `1 + ∑ i, l i`. -/
private lemma card_spiderGraph_vert {k : ℕ} (l : Fin k → ℕ) :
    Fintype.card (Option (Σ i : Fin k, Fin (l i))) = 1 + ∑ i : Fin k, l i := by
  simp [Fintype.card_option, Fintype.card_sigma, add_comm]

/-- The sum of `balancedLegLengths n k` equals `n - 1` when `0 < k`. -/
lemma sum_balancedLegLengths {n k : ℕ} (hk : 0 < k) :
    ∑ r : Fin k, balancedLegLengths n k r = n - 1 := by
  simp only [balancedLegLengths, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_ite, mul_one, mul_zero, add_zero]
  have hlt : (n - 1) % k < k := Nat.mod_lt _ hk
  have hcard : (Finset.univ.filter (fun r : Fin k ↦ r.val < (n - 1) % k)).card = (n - 1) % k := by
    let e : Fin ((n - 1) % k) ↪ Fin k := ⟨fun x ↦ ⟨x.val, lt_trans x.2 hlt⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hEq : Finset.univ.filter (fun r : Fin k ↦ r.val < (n - 1) % k) =
        Finset.univ.map e := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hr; exact ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
      · rintro ⟨x, rfl⟩; exact x.2
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcard, mul_comm, Nat.div_add_mod' (n - 1) k]

/-- The number of vertices of `balancedSpider n k` is `n` when `1 ≤ n` and `0 < k`. -/
lemma card_balancedSpider {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) :
    Fintype.card (Option (Σ i : Fin k, Fin (balancedLegLengths n k i))) = n := by
  rw [card_spiderGraph_vert, sum_balancedLegLengths hk]
  omega

/-- Each leg of `balancedLegLengths n k` is positive when `k ≤ n - 1` and `0 < k`. -/
lemma pos_balancedLegLengths {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n - 1) (r : Fin k) :
    0 < balancedLegLengths n k r := by
  have hdiv : 1 ≤ (n - 1) / k := Nat.div_pos hkn hk
  simp only [balancedLegLengths]
  omega

/-- For any positive leg lengths `l : Fin k → ℕ` with `2 ≤ k`, `spiderGraph l` has `k` leaves. -/
lemma card_leafFinset_spiderGraph {k : ℕ} (hk : 2 ≤ k) {l : Fin k → ℕ} (hl : ∀ i, 0 < l i) :
    (spiderGraph l).leafFinset.card = k := by
  classical
  have hcenter : ¬ (spiderGraph l).IsLeaf none := by
    rw [isLeaf_iff_degree_eq_one, degree_spiderGraph_none hl]
    simp only [Fintype.card_fin]
    omega
  have hleaf_eq : (spiderGraph l).leafFinset =
      Finset.univ.image (fun i : Fin k ↦ (some ⟨i, ⟨l i - 1, Nat.sub_lt (hl i) zero_lt_one⟩⟩ :
        Option (Σ j : Fin k, Fin (l j)))) := by
    ext x
    simp only [mem_leafFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rcases x with none | ⟨i, m⟩
    · exact ⟨fun h ↦ (hcenter h).elim, fun ⟨_, h⟩ ↦ absurd h (Option.some_ne_none _)⟩
    · rw [isLeaf_spiderGraph_some_iff]
      constructor
      · intro hm
        refine ⟨i, ?_⟩
        congr 1
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp; have := hl i; omega
      · rintro ⟨j, hj⟩
        have hj' := Option.some.inj hj
        have hji : j = i := congrArg Sigma.fst hj'
        subst hji
        have hm' : Fin.mk (l j - 1) (Nat.sub_lt (hl j) zero_lt_one) = m :=
          eq_of_heq (Sigma.ext_iff.mp hj').2
        have hmval := congrArg Fin.val hm'
        dsimp at hmval
        have := hl j
        omega
  rw [hleaf_eq, Finset.card_image_of_injective _ (fun i j hij ↦ by
    exact congrArg Sigma.fst (Option.some.inj hij)), Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ k ≤ n - 1`, `balancedSpider n k` has `k` leaves. -/
lemma card_leafFinset_balancedSpider {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (balancedSpider n k).leafFinset.card = k :=
  card_leafFinset_spiderGraph hk (pos_balancedLegLengths (by omega) hkn)

end SpiderTree

/-! ### 3. Dumbbell / Double-Broom Trees `P_m(a, b)` -/

section DumbbellTree

/-- Vertex type of `P_m(a, b)`: the spine has `m` vertices (`Fin m`, `m ≥ 1`), with `a` pendant
vertices (`Fin a`) attached to spine vertex `0` and `b` pendant vertices (`Fin b`) attached to spine
vertex `m - 1`. -/
abbrev DumbbellVert (m a b : ℕ) := Fin m ⊕ (Fin a ⊕ Fin b)

/-- The tree `P_m(a, b)` obtained by attaching `a` pendant vertices to one endpoint (`0`) and `b`
pendant vertices to the other endpoint (`m - 1`) of the `m`-vertex path `P_m`. When `m = 1`, both
endpoints coincide at `0`, giving the star `K_{1, a + b}`. -/
def dumbbellTree (m a b : ℕ) : SimpleGraph (DumbbellVert m a b) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inl i, Sum.inr (Sum.inl _) => i.val = 0
    | Sum.inr (Sum.inl _), Sum.inl i => i.val = 0
    | Sum.inl i, Sum.inr (Sum.inr _) => i.val + 1 = m
    | Sum.inr (Sum.inr _), Sum.inl i => i.val + 1 = m
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | (x₁ | x₂) <;> rcases y with j | (y₁ | y₂) <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | (x₁ | x₂)
    · omega
    · exact h
    · exact h⟩

/-- Definitional unfolding of adjacency in `dumbbellTree m a b`. -/
lemma dumbbellTree_adj (m a b : ℕ) (x y : DumbbellVert m a b) :
    (dumbbellTree m a b).Adj x y ↔
      match x, y with
      | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | Sum.inl i, Sum.inr (Sum.inl _) => i.val = 0
      | Sum.inr (Sum.inl _), Sum.inl i => i.val = 0
      | Sum.inl i, Sum.inr (Sum.inr _) => i.val + 1 = m
      | Sum.inr (Sum.inr _), Sum.inl i => i.val + 1 = m
      | Sum.inr _, Sum.inr _ => False :=
  Iff.rfl

private def dumbbellHeight (m a b : ℕ) : DumbbellVert m a b → ℕ
  | Sum.inl i => i.val
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => m

/-- For `1 ≤ m`, `dumbbellTree m a b` is a tree. -/
theorem isTree_dumbbellTree {m : ℕ} (hm : 1 ≤ m) (a b : ℕ) :
    (dumbbellTree m a b).IsTree := by
  let v0 : Fin m := ⟨0, by omega⟩
  let vlast : Fin m := ⟨m - 1, by omega⟩
  have hconn : (dumbbellTree m a b).Connected := by
    have : Nonempty (DumbbellVert m a b) := ⟨Sum.inl v0⟩
    refine Connected.mk (fun x y ↦ ?_)
    have reach_spine : ∀ i : Fin m, (dumbbellTree m a b).Reachable (Sum.inl v0) (Sum.inl i) := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact Reachable.refl _
      | succ k ih =>
        have hstep : (dumbbellTree m a b).Adj (Sum.inl ⟨k, by omega⟩) (Sum.inl ⟨k + 1, hk⟩) :=
          Or.inl rfl
        exact (ih (by omega)).trans hstep.reachable
    have reach : ∀ z : DumbbellVert m a b, (dumbbellTree m a b).Reachable (Sum.inl v0) z := by
      intro z
      rcases z with i | (p | q)
      · exact reach_spine i
      · exact (Adj.reachable (G := dumbbellTree m a b) (u := Sum.inl v0)
          (v := Sum.inr (Sum.inl p)) rfl)
      · have hstep : (dumbbellTree m a b).Adj (Sum.inl vlast) (Sum.inr (Sum.inr q)) := by
          change (m - 1) + 1 = m; omega
        exact (reach_spine vlast).trans hstep.reachable
    exact (reach x).symm.trans (reach y)
  refine ⟨hconn, isAcyclic_of_forall_adj_le_eq (dumbbellHeight m a b) ?_⟩
  intro v u w hvu hvw hle_u hle_w
  rcases v with i | (p | q)
  · rcases u with j₁ | (p₁ | q₁) <;> rcases w with j₂ | (p₂ | q₂) <;>
      simp only [dumbbellTree, dumbbellHeight] at hvu hvw hle_u hle_w
    · congr 1; exact Fin.ext (by omega)
    all_goals omega
  · rcases u with j₁ | (p₁ | q₁) <;> rcases w with j₂ | (p₂ | q₂) <;>
      simp only [dumbbellTree] at hvu hvw
    · congr 1; exact Fin.ext (by omega)
  · rcases u with j₁ | (p₁ | q₁) <;> rcases w with j₂ | (p₂ | q₂) <;>
      simp only [dumbbellTree] at hvu hvw
    · congr 1; exact Fin.ext (by omega)

lemma card_dumbbellVert (m a b : ℕ) : Fintype.card (DumbbellVert m a b) = m + a + b := by
  simp [DumbbellVert, add_assoc]

/-- For `1 ≤ a`, `1 ≤ b`, `2 ≤ m`, `dumbbellTree m a b` has `a + b` leaves
(the pendant vertices). -/
lemma card_leafFinset_dumbbellTree {m a b : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (dumbbellTree m a b).leafFinset.card = a + b := by
  classical
  have hleaf_inl : ∀ i : Fin m, ¬ (dumbbellTree m a b).IsLeaf (Sum.inl i) := by
    intro i ⟨w, _, huniq⟩
    by_cases h0 : i.val = 0
    · have h1 : (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inl ⟨1, by omega⟩) :=
        Or.inl (by dsimp; omega)
      have h2 : (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inr (Sum.inl ⟨0, ha⟩)) := h0
      exact absurd ((huniq _ h1).trans (huniq _ h2).symm) Sum.inl_ne_inr
    · by_cases hlast : i.val + 1 = m
      · have h1 : (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inl ⟨m - 2, by omega⟩) :=
          Or.inr (by dsimp; omega)
        have h2 : (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inr (Sum.inr ⟨0, hb⟩)) := hlast
        exact absurd ((huniq _ h1).trans (huniq _ h2).symm) Sum.inl_ne_inr
      · have h1 : (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inl ⟨i.val - 1, by omega⟩) :=
          Or.inr (by dsimp; omega)
        have h2 : (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inl ⟨i.val + 1, by omega⟩) :=
          Or.inl rfl
        have heq := congrArg Fin.val (Sum.inl_injective ((huniq _ h1).trans (huniq _ h2).symm))
        dsimp at heq; omega
  have hleaf_inr_inl : ∀ p : Fin a, (dumbbellTree m a b).IsLeaf (Sum.inr (Sum.inl p)) := by
    intro p
    refine ⟨Sum.inl ⟨0, by omega⟩, rfl, fun w hw ↦ ?_⟩
    rcases w with j | (q | q)
    · exact congrArg Sum.inl (Fin.ext hw)
    · exact hw.elim
    · exact hw.elim
  have hleaf_inr_inr : ∀ q : Fin b, (dumbbellTree m a b).IsLeaf (Sum.inr (Sum.inr q)) := by
    intro q
    refine ⟨Sum.inl ⟨m - 1, by omega⟩, by change (m - 1) + 1 = m; omega, fun w hw ↦ ?_⟩
    rcases w with j | (p | p)
    · exact congrArg Sum.inl (Fin.ext (by change j.val + 1 = m at hw; dsimp; omega))
    · exact hw.elim
    · exact hw.elim
  have hEq : (dumbbellTree m a b).leafFinset =
      Finset.univ.image (fun x : Fin a ⊕ Fin b ↦ (Sum.inr x : DumbbellVert m a b)) := by
    ext z
    simp only [mem_leafFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rcases z with i | (p | q)
    · exact ⟨fun h ↦ (hleaf_inl i h).elim, fun ⟨_, h⟩ ↦ absurd h Sum.inr_ne_inl⟩
    · exact ⟨fun _ ↦ ⟨Sum.inl p, rfl⟩, fun _ ↦ hleaf_inr_inl p⟩
    · exact ⟨fun _ ↦ ⟨Sum.inr q, rfl⟩, fun _ ↦ hleaf_inr_inr q⟩
  rw [hEq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

/-- For an odd spine `m = 2 * p - 1` (`1 ≤ p`), `dumbbellTree (2 * p - 1) a b` has a
`(p, p - 1 + a + b)`-bipartition. -/
lemma hasBipartitionSize_dumbbellTree_odd {p : ℕ} (hp : 1 ≤ p) (a b : ℕ) :
    HasBipartitionSize (dumbbellTree (2 * p - 1) a b) p (p - 1 + a + b) := by
  classical
  let V₁ : Finset (DumbbellVert (2 * p - 1) a b) :=
    Finset.univ.filter (fun z ↦ match z with
      | Sum.inl i => i.val % 2 = 0
      | Sum.inr _ => False)
  let V₂ : Finset (DumbbellVert (2 * p - 1) a b) :=
    Finset.univ.filter (fun z ↦ match z with
      | Sum.inl i => i.val % 2 = 1
      | Sum.inr _ => True)
  have hcard1 : V₁.card = p := by
    let e : Fin p ↪ DumbbellVert (2 * p - 1) a b :=
      ⟨fun k ↦ Sum.inl ⟨2 * k.val, by have := k.isLt; omega⟩, fun x y h ↦ Fin.ext (by
        have := congrArg Fin.val (Sum.inl_injective h); dsimp at this; omega)⟩
    have hEq : V₁ = Finset.univ.map e := by
      ext z
      simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      rcases z with i | x
      · constructor
        · intro hi
          have := i.isLt
          refine ⟨⟨i.val / 2, by omega⟩, congrArg Sum.inl (Fin.ext (by dsimp; omega))⟩
        · rintro ⟨k, hk⟩
          have := congrArg Fin.val (Sum.inl_injective hk)
          dsimp at this; omega
      · exact ⟨fun h ↦ h.elim, fun ⟨_, h⟩ ↦ absurd h Sum.inl_ne_inr⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    rcases z with i | x
    · dsimp at hz1 hz2; omega
    · exact hz1
  have hcov : (V₁ : Set (DumbbellVert (2 * p - 1) a b)) ∪ (V₂ : Set _) = Set.univ := by
    ext z
    simp only [Set.mem_union, Finset.mem_coe, V₁, V₂, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_univ, iff_true]
    rcases z with i | x
    · dsimp; omega
    · right; trivial
  have hcard2 : V₂.card = p - 1 + a + b := by
    have hsum : V₁.card + V₂.card = Fintype.card (DumbbellVert (2 * p - 1) a b) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : V₁ ∪ V₂ = Finset.univ := by
        ext z
        have hz : z ∈ (V₁ : Set (DumbbellVert (2 * p - 1) a b)) ∪ (V₂ : Set _) :=
          hcov ▸ Set.mem_univ z
        simpa [Finset.mem_union] using hz
      rw [hunion, Finset.card_univ]
    rw [hcard1, card_dumbbellVert] at hsum
    omega
  refine ⟨V₁, V₂, hdisj, hcov, hcard1, hcard2, ?_, ?_⟩
  · exact Finset.disjoint_coe.mpr hdisj
  · intro u v hadj
    rcases u with i | (x | x) <;> rcases v with j | (y | y) <;>
      simp only [dumbbellTree] at hadj
    · have hij : i.val % 2 = 0 ∧ j.val % 2 = 1 ∨ i.val % 2 = 1 ∧ j.val % 2 = 0 := by omega
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · left; exact ⟨by simp [V₁, hi], by simp [V₂, hj]⟩
      · right; exact ⟨by simp [V₂, hi], by simp [V₁, hj]⟩
    · left; exact ⟨by simp [V₁, hadj], by simp [V₂]⟩
    · have : i.val % 2 = 0 := by change i.val + 1 = 2 * p - 1 at hadj; omega
      left; exact ⟨by simp [V₁, this], by simp [V₂]⟩
    · right; exact ⟨by simp [V₂], by simp [V₁, hadj]⟩
    · have : j.val % 2 = 0 := by change j.val + 1 = 2 * p - 1 at hadj; omega
      right; exact ⟨by simp [V₂], by simp [V₁, this]⟩

end DumbbellTree

/-! ### 4. Path-with-Star Tree `\hat{T}_{n, k}^d` -/

section PathStarTree

/-- Vertex type of `\hat{T}_{n, k}^d`: `Fin (d + 1)` for the diameter path `P_{d+1}` and `Fin r`
(where `r = n - d - 1`) for the pendant vertices attached to vertex `k : Fin (d + 1)`. -/
abbrev PathStarVert (d r : ℕ) := Fin (d + 1) ⊕ Fin r

/-- The tree obtained from `P_{d+1}` by attaching `r` pendant edges to vertex `k : Fin (d + 1)`
(0-indexed). -/
def pathStarTree (d r : ℕ) (k : Fin (d + 1)) : SimpleGraph (PathStarVert d r) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inl i, Sum.inr _ => i = k
    | Sum.inr _, Sum.inl i => i = k
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl i => omega
    | inr _ => exact h⟩

/-- Definitional unfolding of adjacency in `pathStarTree d r k`. -/
lemma pathStarTree_adj (d r : ℕ) (k : Fin (d + 1)) (x y : PathStarVert d r) :
    (pathStarTree d r k).Adj x y ↔
      match x, y with
      | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | Sum.inl i, Sum.inr _ => i = k
      | Sum.inr _, Sum.inl i => i = k
      | Sum.inr _, Sum.inr _ => False :=
  Iff.rfl

private def pathStarHeight (d r : ℕ) (k : Fin (d + 1)) : PathStarVert d r → ℕ
  | Sum.inl i => i.val
  | Sum.inr _ => k.val + 1

/-- `pathStarTree d r k` is always a tree. -/
theorem isTree_pathStarTree (d r : ℕ) (k : Fin (d + 1)) : (pathStarTree d r k).IsTree := by
  have hconn : (pathStarTree d r k).Connected := by
    have : Nonempty (PathStarVert d r) := ⟨Sum.inl ⟨0, Nat.zero_lt_succ d⟩⟩
    refine Connected.mk (fun x y ↦ ?_)
    have reach_spine : ∀ i : Fin (d + 1),
        (pathStarTree d r k).Reachable (Sum.inl ⟨0, Nat.zero_lt_succ d⟩) (Sum.inl i) := by
      intro ⟨m, hm⟩
      induction m with
      | zero => exact Reachable.refl _
      | succ m ih =>
        have hstep : (pathStarTree d r k).Adj (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, hm⟩) :=
          Or.inl rfl
        exact (ih (by omega)).trans hstep.reachable
    have reach : ∀ z : PathStarVert d r,
        (pathStarTree d r k).Reachable (Sum.inl ⟨0, Nat.zero_lt_succ d⟩) z := by
      intro z
      cases z with
      | inl i => exact reach_spine i
      | inr _ =>
        exact (reach_spine k).trans (Adj.reachable (G := pathStarTree d r k) rfl)
    exact (reach x).symm.trans (reach y)
  refine ⟨hconn, isAcyclic_of_forall_adj_le_eq (pathStarHeight d r k) ?_⟩
  intro v u w hvu hvw hle_u hle_w
  cases v with
  | inl i =>
    cases u <;> cases w <;> simp only [pathStarTree, pathStarHeight] at hvu hvw hle_u hle_w
    · congr 1; exact Fin.ext (by omega)
    · subst hvw; omega
    · subst hvu; omega
    · subst hvu; omega
  | inr _ =>
    cases u <;> cases w <;> simp only [pathStarTree] at hvu hvw
    · congr 1; exact hvu.trans hvw.symm

lemma card_pathStarVert (d r : ℕ) : Fintype.card (PathStarVert d r) = d + 1 + r := by
  simp [PathStarVert]

private def pathStarSpineWalk (d r : ℕ) (k : Fin (d + 1)) :
    ∀ (a m : ℕ) (hm : a + m ≤ d),
      (pathStarTree d r k).Walk (Sum.inl ⟨a, by omega⟩) (Sum.inl ⟨a + m, by omega⟩)
  | a, 0, hm => .nil
  | a, m + 1, hm =>
    .cons (show (pathStarTree d r k).Adj (Sum.inl ⟨a, by omega⟩) (Sum.inl ⟨a + 1, by omega⟩) from
      Or.inl rfl)
      ((pathStarSpineWalk d r k (a + 1) m (by omega)).copy rfl
        (congrArg Sum.inl (Fin.ext (by dsimp; omega))))

private lemma length_pathStarSpineWalk (d r : ℕ) (k : Fin (d + 1)) :
    ∀ (a m : ℕ) (hm : a + m ≤ d), (pathStarSpineWalk d r k a m hm).length = m
  | _, 0, _ => rfl
  | a, m + 1, hm => by simp [pathStarSpineWalk, length_pathStarSpineWalk d r k (a + 1) m (by omega)]

private lemma mem_support_pathStarSpineWalk (d r : ℕ) (k : Fin (d + 1)) :
    ∀ (a m : ℕ) (hm : a + m ≤ d) {x : PathStarVert d r},
      x ∈ (pathStarSpineWalk d r k a m hm).support →
        ∃ (i : Fin (d + 1)), x = Sum.inl i ∧ a ≤ i.val ∧ i.val ≤ a + m
  | a, 0, hm, x, hx => by
    simp only [pathStarSpineWalk, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨⟨a, by omega⟩, hx, le_rfl, by dsimp; omega⟩
  | a, m + 1, hm, x, hx => by
    simp only [pathStarSpineWalk, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨⟨a, by omega⟩, rfl, le_rfl, by dsimp; omega⟩
    · rw [Walk.support_copy] at hx
      obtain ⟨i, rfl, h1, h2⟩ := mem_support_pathStarSpineWalk d r k (a + 1) m (by omega) hx
      exact ⟨i, rfl, by omega, by omega⟩

private lemma isPath_pathStarSpineWalk (d r : ℕ) (k : Fin (d + 1)) :
    ∀ (a m : ℕ) (hm : a + m ≤ d), (pathStarSpineWalk d r k a m hm).IsPath
  | _, 0, _ => Walk.IsPath.nil
  | a, m + 1, hm => by
    dsimp only [pathStarSpineWalk]; apply Walk.IsPath.cons
    · rw [Walk.isPath_def, Walk.support_copy]
      exact (isPath_pathStarSpineWalk d r k (a + 1) m (by omega)).support_nodup
    · intro hmem; rw [Walk.support_copy] at hmem
      obtain ⟨i, h, h1, _⟩ := mem_support_pathStarSpineWalk d r k (a + 1) m (by omega) hmem
      have : a = i.val := congrArg Fin.val (Sum.inl_injective h)
      omega

/-- Diameter of `pathStarTree d r k` is `d` when either `r = 0` or `k` is an interior vertex of
`P_{d+1}` (`0 < k.val ∧ k.val < d`). -/
theorem diam_pathStarTree (d r : ℕ) (k : Fin (d + 1))
    (hk : r = 0 ∨ (0 < k.val ∧ k.val < d)) :
    (pathStarTree d r k).diam = d := by
  have hT := isTree_pathStarTree d r k
  have hdist_inl : ∀ i j : Fin (d + 1),
      (pathStarTree d r k).dist (Sum.inl i) (Sum.inl j) ≤ d := by
    intro i j
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm]; exact this j i (le_of_not_ge hij)
    have hij' : i.val ≤ j.val := hij
    have hkd : i.val + (j.val - i.val) ≤ d := by have := j.isLt; omega
    let p := (pathStarSpineWalk d r k i.val (j.val - i.val) hkd).copy
      (congrArg Sum.inl (Fin.eta i _))
      (congrArg Sum.inl (Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)))
    have hp : p.IsPath := by
      rw [Walk.isPath_def, Walk.support_copy]
      exact (isPath_pathStarSpineWalk d r k i.val (j.val - i.val) hkd).support_nodup
    have hlen := hT.dist_eq_length_of_isPath hp
    rw [Walk.length_copy, length_pathStarSpineWalk] at hlen
    omega
  have hdist_inl_exact : ∀ i j : Fin (d + 1),
      (pathStarTree d r k).dist (Sum.inl i) (Sum.inl j) = ((i.val : ℤ) - j.val).natAbs := by
    intro i j
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm, this j i (le_of_not_ge hij)]; omega
    have hij' : i.val ≤ j.val := hij
    have hkd : i.val + (j.val - i.val) ≤ d := by have := j.isLt; omega
    let p := (pathStarSpineWalk d r k i.val (j.val - i.val) hkd).copy
      (congrArg Sum.inl (Fin.eta i _))
      (congrArg Sum.inl (Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)))
    have hp : p.IsPath := by
      rw [Walk.isPath_def, Walk.support_copy]
      exact (isPath_pathStarSpineWalk d r k i.val (j.val - i.val) hkd).support_nodup
    have hlen := hT.dist_eq_length_of_isPath hp
    rw [Walk.length_copy, length_pathStarSpineWalk] at hlen
    omega
  have hdist_all : ∀ x y : PathStarVert d r, (pathStarTree d r k).dist x y ≤ d := by
    intro x y
    rcases hk with rfl | ⟨hk0, hkd⟩
    · rcases x with i | t; swap; · exact t.elim0
      rcases y with j | s; swap; · exact s.elim0
      exact hdist_inl i j
    · have hadj_inr : ∀ t : Fin r, (pathStarTree d r k).dist (Sum.inr t) (Sum.inl k) = 1 :=
        fun t ↦ dist_eq_one_iff_adj.mpr (rfl : (pathStarTree d r k).Adj (Sum.inr t) (Sum.inl k))
      rcases x with i | t <;> rcases y with j | s
      · exact hdist_inl i j
      · have htri := hT.connected.dist_triangle (u := Sum.inl i) (v := Sum.inl k) (w := Sum.inr s)
        rw [dist_comm (G := pathStarTree d r k) (u := Sum.inl k) (v := Sum.inr s), hadj_inr s,
          hdist_inl_exact i k] at htri
        omega
      · have htri := hT.connected.dist_triangle (u := Sum.inr t) (v := Sum.inl k) (w := Sum.inl j)
        rw [hadj_inr t, hdist_inl_exact k j] at htri
        omega
      · have htri := hT.connected.dist_triangle (u := Sum.inr t) (v := Sum.inl k) (w := Sum.inr s)
        rw [hadj_inr t, dist_comm (G := pathStarTree d r k) (u := Sum.inl k) (v := Sum.inr s),
          hadj_inr s] at htri
        omega
  have h0d : (pathStarTree d r k).dist (Sum.inl ⟨0, Nat.zero_lt_succ d⟩)
      (Sum.inl ⟨d, Nat.lt_succ_self d⟩) = d := by
    rw [hdist_inl_exact]; dsimp; omega
  have hediam : (pathStarTree d r k).ediam = d := by
    refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) ?_
    · rw [← (hT.connected x y).coe_dist_eq_edist]
      exact mod_cast hdist_all x y
    · have hle := edist_le_ediam (G := pathStarTree d r k)
        (u := Sum.inl ⟨0, Nat.zero_lt_succ d⟩) (v := Sum.inl ⟨d, Nat.lt_succ_self d⟩)
      rw [← (hT.connected _ _).coe_dist_eq_edist, h0d] at hle
      exact hle
  simp [diam, hediam]

end PathStarTree

/-! ### 5. Double Stars `D(p, q)`, Three-Internal Trees `T(x, y, z)`, and `B(p, q)` -/

section BipartiteExtremalTrees

/-- The double star `D(p, q)` for `p, q ≥ 1`: a central edge `0 ~ 1` (`Fin 2`) with `p - 1` pendant
vertices attached to `0` and `q - 1` pendant vertices attached to `1`. -/
abbrev doubleStarTree (p q : ℕ) : SimpleGraph (DumbbellVert 2 (p - 1) (q - 1)) :=
  dumbbellTree 2 (p - 1) (q - 1)

lemma isTree_doubleStarTree (p q : ℕ) : (doubleStarTree p q).IsTree :=
  isTree_dumbbellTree (by omega) (p - 1) (q - 1)

lemma card_doubleStarTree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Fintype.card (DumbbellVert 2 (p - 1) (q - 1)) = p + q := by
  rw [card_dumbbellVert]; omega

/-- Canonical isomorphism between `doubleStarTree p q` and `SimpleGraph.doubleStar (p - 1) (q - 1)`
from `PaperLib.Combinatorics.Caterpillar.Basic`. -/
def doubleStarTreeIsoDoubleStar (p q : ℕ) :
    doubleStarTree p q ≃g doubleStar (p - 1) (q - 1) where
  toFun
    | .inl 0 => .inl none
    | .inl 1 => .inr none
    | .inr (.inl a) => .inl (some a)
    | .inr (.inr b) => .inr (some b)
  invFun
    | .inl none => .inl 0
    | .inr none => .inl 1
    | .inl (some a) => .inr (.inl a)
    | .inr (some b) => .inr (.inr b)
  left_inv
    | .inl 0 | .inl 1 | .inr (.inl _) | .inr (.inr _) => rfl
  right_inv
    | .inl none | .inr none | .inl (some _) | .inr (some _) => rfl
  map_rel_iff' {u v} := by
    rcases u with i | (a | b) <;> rcases v with j | (a' | b')
    · fin_cases i <;> fin_cases j <;> simp [doubleStarTree, dumbbellTree]
    · fin_cases i <;> simp [doubleStarTree, dumbbellTree]
    · fin_cases i <;> simp [doubleStarTree, dumbbellTree]
    · fin_cases j <;> simp [doubleStarTree, dumbbellTree]
    · simp [doubleStarTree, dumbbellTree]
    · simp [doubleStarTree, dumbbellTree]
    · fin_cases j <;> simp [doubleStarTree, dumbbellTree]
    · simp [doubleStarTree, dumbbellTree]
    · simp [doubleStarTree, dumbbellTree]

/-- `D(p, q)` has a `(p, q)`-bipartition when `1 ≤ p` and `1 ≤ q`. -/
lemma hasBipartitionSize_doubleStarTree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasBipartitionSize (doubleStarTree p q) p q := by
  let V₁ : Finset (DumbbellVert 2 (p - 1) (q - 1)) :=
    insert (Sum.inl 1) (Finset.univ.image fun a : Fin (p - 1) ↦ Sum.inr (Sum.inl a))
  let V₂ : Finset (DumbbellVert 2 (p - 1) (q - 1)) :=
    insert (Sum.inl 0) (Finset.univ.image fun b : Fin (q - 1) ↦ Sum.inr (Sum.inr b))
  refine ⟨V₁, V₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [V₁, V₂, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with rfl | ⟨_, rfl⟩ <;> rcases hx2 with h | ⟨_, h⟩ <;> simp at h
  · ext x
    simp only [Set.mem_union, Finset.mem_coe, V₁, V₂, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    rcases x with i | (a | b)
    · fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨a, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
      (fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective h)), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
      (fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)), Finset.card_univ, Fintype.card_fin]
    omega
  · refine ⟨?_, ?_⟩
    · rw [Set.disjoint_iff]
      intro x ⟨hx1, hx2⟩
      simp only [Finset.mem_coe, V₁, V₂, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hx1 hx2
      rcases hx1 with rfl | ⟨_, rfl⟩ <;> rcases hx2 with h | ⟨_, h⟩ <;> simp at h
    · intro u v hadj
      rcases u with i | (a | b) <;> rcases v with j | (a' | b')
      · fin_cases i <;> fin_cases j <;> simp [doubleStarTree, dumbbellTree] at hadj
        · right; exact ⟨by simp [V₂], by simp [V₁]⟩
        · left; exact ⟨by simp [V₁], by simp [V₂]⟩
      · fin_cases i <;> simp [doubleStarTree, dumbbellTree] at hadj
        right; exact ⟨by simp [V₂], by simp [V₁]⟩
      · fin_cases i <;> simp [doubleStarTree, dumbbellTree] at hadj
        left; exact ⟨by simp [V₁], by simp [V₂]⟩
      · fin_cases j <;> simp [doubleStarTree, dumbbellTree] at hadj
        left; exact ⟨by simp [V₁], by simp [V₂]⟩
      · exact hadj.elim
      · exact hadj.elim
      · fin_cases j <;> simp [doubleStarTree, dumbbellTree] at hadj
        right; exact ⟨by simp [V₂], by simp [V₁]⟩
      · exact hadj.elim
      · exact hadj.elim

/-- For `2 ≤ p` and `2 ≤ q`, `doubleStarTree p q` has `2` non-leaf vertices (`0` and `1`). -/
lemma card_nonLeafFinset_doubleStarTree {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (nonLeafFinset (doubleStarTree p q)).card = 2 := by
  have he := Iso.card_nonLeafFinset_eq (doubleStarTreeIsoDoubleStar p q)
  rw [he]
  have h1 : 1 ≤ p - 1 := by omega
  have h2 : 1 ≤ q - 1 := by omega
  have hset : nonLeafFinset (doubleStar (p - 1) (q - 1)) = {.inl none, .inr none} := by
    ext x
    simp only [mem_nonLeafFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases x with (_ | i) | (_ | j)
    · constructor
      · intro _; left; rfl
      · intro _; rw [isNonLeaf_iff_two_le_degree, degree_doubleStar_inl_none]; omega
    · constructor
      · intro h; exact absurd (isLeaf_doubleStar_inl_some _ _ i) h.not_isLeaf
      · rintro (h | h) <;> simp at h
    · constructor
      · intro _; right; rfl
      · intro _; rw [isNonLeaf_iff_two_le_degree, degree_doubleStar_inr_none]; omega
    · constructor
      · intro h; exact absurd (isLeaf_doubleStar_inr_some _ _ j) h.not_isLeaf
      · rintro (h | h) <;> simp at h
  rw [hset, Finset.card_pair (by simp)]

/-- Vertex type of `T(x, y, z)`: a 3-vertex spine `0 - 1 - 2` (`Fin 3`) with `x` pendant leaves on
`0`, `y` pendant leaves on `1`, and `z` pendant leaves on `2`. -/
abbrev ThreeInternalVert (x y z : ℕ) := Fin 3 ⊕ (Fin x ⊕ (Fin y ⊕ Fin z))

/-- The tree `T(x, y, z)` from Fig. 6 (Section 5): 3-vertex path `0 - 1 - 2` with `x`, `y`, `z`
pendant vertices attached to `0`, `1`, `2` respectively. -/
def threeInternalTree (x y z : ℕ) : SimpleGraph (ThreeInternalVert x y z) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inl i, Sum.inr (Sum.inl _) => i = 0
    | Sum.inr (Sum.inl _), Sum.inl i => i = 0
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl _)) => i = 1
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl i => i = 1
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr _)) => i = 2
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl i => i = 2
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | (a | (b | c)) <;> rcases v with j | (a' | (b' | c')) <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | (a | (b | c))
    · omega
    · exact h
    · exact h
    · exact h⟩

private def threeInternalHeight (x y z : ℕ) : ThreeInternalVert x y z → ℕ
  | Sum.inl i => i.val
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

/-- `threeInternalTree x y z` is always a tree. -/
theorem isTree_threeInternalTree (x y z : ℕ) : (threeInternalTree x y z).IsTree := by
  have hconn : (threeInternalTree x y z).Connected := by
    have : Nonempty (ThreeInternalVert x y z) := ⟨Sum.inl 0⟩
    refine Connected.mk (fun u v ↦ ?_)
    have h01 : (threeInternalTree x y z).Adj (Sum.inl 0) (Sum.inl 1) := Or.inl rfl
    have h12 : (threeInternalTree x y z).Adj (Sum.inl 1) (Sum.inl 2) := Or.inl rfl
    have reach : ∀ w : ThreeInternalVert x y z,
        (threeInternalTree x y z).Reachable (Sum.inl 0) w := by
      intro w
      rcases w with i | (a | (b | c))
      · fin_cases i
        · exact Reachable.refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
      · exact Adj.reachable (G := threeInternalTree x y z) rfl
      · exact h01.reachable.trans (Adj.reachable (G := threeInternalTree x y z) rfl)
      · exact (h01.reachable.trans h12.reachable).trans
          (Adj.reachable (G := threeInternalTree x y z) rfl)
    exact (reach u).symm.trans (reach v)
  refine ⟨hconn, isAcyclic_of_forall_adj_le_eq (threeInternalHeight x y z) ?_⟩
  intro v u w hvu hvw hle_u hle_w
  rcases v with i | (a | (b | c))
  · fin_cases i <;> rcases u with j₁ | (a₁ | (b₁ | c₁)) <;> rcases w with j₂ | (a₂ | (b₂ | c₂)) <;>
      simp only [threeInternalTree, threeInternalHeight] at hvu hvw hle_u hle_w
    all_goals try (congr 1; exact Fin.ext (by omega))
    all_goals try (have := congrArg Fin.val hvu; dsimp at this; omega)
    all_goals (have := congrArg Fin.val hvw; dsimp at this; omega)
  · rcases u with j₁ | (a₁ | (b₁ | c₁)) <;> rcases w with j₂ | (a₂ | (b₂ | c₂)) <;>
      simp only [threeInternalTree] at hvu hvw
    · congr 1; exact hvu.trans hvw.symm
  · rcases u with j₁ | (a₁ | (b₁ | c₁)) <;> rcases w with j₂ | (a₂ | (b₂ | c₂)) <;>
      simp only [threeInternalTree] at hvu hvw
    · congr 1; exact hvu.trans hvw.symm
  · rcases u with j₁ | (a₁ | (b₁ | c₁)) <;> rcases w with j₂ | (a₂ | (b₂ | c₂)) <;>
      simp only [threeInternalTree] at hvu hvw
    · congr 1; exact hvu.trans hvw.symm

lemma card_threeInternalVert (x y z : ℕ) :
    Fintype.card (ThreeInternalVert x y z) = 3 + x + y + z := by
  simp [ThreeInternalVert, add_assoc]

/-- `threeInternalTree x y z` has a `(2 + y, 1 + x + z)`-bipartition. -/
lemma hasBipartitionSize_threeInternalTree (x y z : ℕ) :
    HasBipartitionSize (threeInternalTree x y z) (2 + y) (1 + x + z) := by
  classical
  let V₁ : Finset (ThreeInternalVert x y z) :=
    {Sum.inl 0, Sum.inl 2} ∪
      Finset.univ.image (fun b : Fin y ↦ Sum.inr (Sum.inr (Sum.inl b)))
  let V₂ : Finset (ThreeInternalVert x y z) :=
    {Sum.inl 1} ∪
      (Finset.univ.image (fun a : Fin x ↦ Sum.inr (Sum.inl a)) ∪
        Finset.univ.image (fun c : Fin z ↦ Sum.inr (Sum.inr (Sum.inr c))))
  have hdisj : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hw1 hw2
    rcases hw1 with (rfl | rfl) | ⟨_, rfl⟩ <;> rcases hw2 with h | (⟨_, h⟩ | ⟨_, h⟩) <;>
      simp at h
  have hcov : (V₁ : Set (ThreeInternalVert x y z)) ∪ (V₂ : Set _) = Set.univ := by
    ext w
    simp only [Set.mem_union, Finset.mem_coe, V₁, V₂, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    rcases w with i | (a | (b | c))
    · fin_cases i
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · exact Or.inl (Or.inr ⟨b, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨c, rfl⟩))
  have hc1 : V₁.card = 2 + y := by
    rw [Finset.card_union_of_disjoint, Finset.card_pair (by simp),
      Finset.card_image_of_injective _
        (fun _ _ h ↦ by injection (Sum.inr_injective (Sum.inr_injective h))),
      Finset.card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hw1 hw2
    rcases hw1 with rfl | rfl <;> obtain ⟨_, h⟩ := hw2 <;> simp at h
  have hc2 : V₂.card = 1 + x + z := by
    have hsum : V₁.card + V₂.card = Fintype.card (ThreeInternalVert x y z) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : V₁ ∪ V₂ = Finset.univ := by
        ext w
        have hw : w ∈ (V₁ : Set (ThreeInternalVert x y z)) ∪ (V₂ : Set _) :=
          hcov ▸ Set.mem_univ w
        simpa [Finset.mem_union] using hw
      rw [hunion, Finset.card_univ]
    rw [hc1, card_threeInternalVert] at hsum
    omega
  refine ⟨V₁, V₂, hdisj, hcov, hc1, hc2, Finset.disjoint_coe.mpr hdisj, ?_⟩
  intro u v hadj
  rcases u with i | (a | (b | c)) <;> rcases v with j | (a' | (b' | c')) <;>
    simp only [threeInternalTree] at hadj
  · fin_cases i <;> fin_cases j <;> simp at hadj
    · left; exact ⟨by simp [V₁], by simp [V₂]⟩
    · right; exact ⟨by simp [V₂], by simp [V₁]⟩
    · right; exact ⟨by simp [V₂], by simp [V₁]⟩
    · left; exact ⟨by simp [V₁], by simp [V₂]⟩
  · subst hadj; left; exact ⟨by simp [V₁], by simp [V₂]⟩
  · subst hadj; right; exact ⟨by simp [V₂], by simp [V₁]⟩
  · subst hadj; left; exact ⟨by simp [V₁], by simp [V₂]⟩
  · subst hadj; right; exact ⟨by simp [V₂], by simp [V₁]⟩
  · subst hadj; left; exact ⟨by simp [V₁], by simp [V₂]⟩
  · subst hadj; right; exact ⟨by simp [V₂], by simp [V₁]⟩

/-- For `1 ≤ x` and `1 ≤ z`, `threeInternalTree x y z` has exactly `3` non-leaf vertices. -/
lemma card_nonLeafFinset_threeInternalTree {x y z : ℕ} (hx : 1 ≤ x) (hz : 1 ≤ z) :
    (nonLeafFinset (threeInternalTree x y z)).card = 3 := by
  classical
  have hnon : nonLeafFinset (threeInternalTree x y z) = {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
    ext w
    simp only [mem_nonLeafFinset, isNonLeaf_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases w with i | (a | (b | c))
    · constructor
      · intro _; fin_cases i <;> simp
      · intro _
        fin_cases i
        · exact ⟨Sum.inl 1, Or.inl rfl, Sum.inr (Sum.inl ⟨0, hx⟩), rfl, Sum.inl_ne_inr⟩
        · exact ⟨Sum.inl 0, Or.inr rfl, Sum.inl 2, Or.inl rfl, by simp⟩
        · exact ⟨Sum.inl 1, Or.inr rfl, Sum.inr (Sum.inr (Sum.inr ⟨0, hz⟩)), rfl, Sum.inl_ne_inr⟩
    · constructor
      · intro ⟨u, hu, v, hv, huv⟩
        simp only [mem_neighborSet, threeInternalTree] at hu hv
        rcases u with iu | (_ | (_ | _)) <;> rcases v with iv | (_ | (_ | _)) <;>
          simp_all
      · rintro (h | h | h) <;> simp at h
    · constructor
      · intro ⟨u, hu, v, hv, huv⟩
        simp only [mem_neighborSet, threeInternalTree] at hu hv
        rcases u with iu | (_ | (_ | _)) <;> rcases v with iv | (_ | (_ | _)) <;>
          simp_all
      · rintro (h | h | h) <;> simp at h
    · constructor
      · intro ⟨u, hu, v, hv, huv⟩
        simp only [mem_neighborSet, threeInternalTree] at hu hv
        rcases u with iu | (_ | (_ | _)) <;> rcases v with iv | (_ | (_ | _)) <;>
          simp_all
      · rintro (h | h | h) <;> simp at h
  rw [hnon, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- Vertex type for `B(p, q)`: when `p = 2`, `ThreeInternalVert (q - 2) 0 1`;
when `p ≠ 2`, `ThreeInternalVert (p - 2) (q - 2) 1`. -/
abbrev SecondDoubleStarVert (p q : ℕ) :=
  ThreeInternalVert (if p = 2 then q - 2 else p - 2) (if p = 2 then 0 else q - 2) 1

/-- The tree `B(p, q)` for `q ≥ p ≥ 2` from Section 1 and Section 5:
- When `p > 2`, `B(p, q) = T(p - 2, q - 2, 1)`.
- When `p = 2`, `B(2, q) = T(q - 2, 0, 1)`. -/
abbrev secondDoubleStarTree (p q : ℕ) : SimpleGraph (SecondDoubleStarVert p q) :=
  threeInternalTree (if p = 2 then q - 2 else p - 2) (if p = 2 then 0 else q - 2) 1

lemma isTree_secondDoubleStarTree (p q : ℕ) : (secondDoubleStarTree p q).IsTree :=
  isTree_threeInternalTree _ _ _

lemma card_secondDoubleStarVert {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Fintype.card (SecondDoubleStarVert p q) = p + q := by
  rw [card_threeInternalVert]
  split_ifs <;> omega

/-- When `2 ≤ p` and `2 ≤ q`, `B(p, q)` has a `(p, q)`-bipartition. -/
lemma hasBipartitionSize_secondDoubleStarTree {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    HasBipartitionSize (secondDoubleStarTree p q) p q := by
  by_cases hp2 : p = 2
  · subst hp2
    have h := hasBipartitionSize_threeInternalTree (q - 2) 0 1
    have heq : 1 + (q - 2) + 1 = q := by omega
    rw [heq] at h
    exact h
  · have h := hasBipartitionSize_comm.mp
      (hasBipartitionSize_threeInternalTree (p - 2) (q - 2) 1)
    have heq1 : 2 + (q - 2) = q := by omega
    have heq2 : 1 + (p - 2) + 1 = p := by omega
    rw [heq1, heq2] at h
    let eVert : ThreeInternalVert (p - 2) (q - 2) 1 ≃ SecondDoubleStarVert p q :=
      Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (finCongr (by simp [hp2]))
          (Equiv.sumCongr (finCongr (by simp [hp2])) (Equiv.refl _)))
    let e : threeInternalTree (p - 2) (q - 2) 1 ≃g secondDoubleStarTree p q :=
      { toEquiv := eVert
        map_rel_iff' := by
          intro u v
          rcases u with i | (a | (b | c)) <;> rcases v with j | (a' | (b' | c')) <;>
            simp [eVert, threeInternalTree, secondDoubleStarTree] }
    exact (Iso.hasBipartitionSize_iff e).mp h

/-- When `2 ≤ p` and `3 ≤ q`, `B(p, q)` has `3` non-leaf vertices (so `B(p, q) ≇ D(p, q)`). -/
lemma card_nonLeafFinset_secondDoubleStarTree {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    (nonLeafFinset (secondDoubleStarTree p q)).card = 3 := by
  apply card_nonLeafFinset_threeInternalTree
  · split_ifs <;> omega
  · exact le_rfl

/-- When `2 ≤ p` and `3 ≤ q`, `B(p, q)` is not isomorphic to `D(p, q)`, confirming
`B(p, q) ∈ \mathscr{P}_{p+q}^{p,q} \setminus \{D(p, q)\}`. -/
lemma not_nonempty_iso_secondDoubleStarTree_doubleStarTree {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    ¬ Nonempty (secondDoubleStarTree p q ≃g doubleStarTree p q) := by
  rintro ⟨e⟩
  have hcard := Iso.card_nonLeafFinset_eq e
  rw [card_nonLeafFinset_secondDoubleStarTree hp hq,
    card_nonLeafFinset_doubleStarTree hp (by omega)] at hcard
  omega

end BipartiteExtremalTrees

/-! ### 6. Complete `q`-ary Caterpillar `\hat{T}_n^q` -/

section QAryCaterpillar

/-- Vertex type of `\hat{T}_n^q` (`n ≥ 1`, `q ≥ 2`): `Fin (n + 2)` for the spine path `P_{n+2}`
and `Fin n × Fin (q - 2)` for the `q - 2` pendant leaves attached to each internal spine vertex
`i + 1`. -/
abbrev QAryCatVert (n q : ℕ) := Fin (n + 2) ⊕ (Fin n × Fin (q - 2))

/-- The `q`-ary caterpillar tree `\hat{T}_n^q` from Fig. 3 (Section 1): path `P_{n+2}` with
`q - 2` pendant edges attached to each of its `n` non-leaf vertices. -/
def qAryCaterpillar (n q : ℕ) : SimpleGraph (QAryCatVert n q) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inl i, Sum.inr (k, _) => i.val = k.val + 1
    | Sum.inr (k, _), Sum.inl i => i.val = k.val + 1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => omega
    | inr _ => exact h⟩

/-- Definitional unfolding of adjacency in `qAryCaterpillar n q`. -/
lemma qAryCaterpillar_adj (n q : ℕ) (u v : QAryCatVert n q) :
    (qAryCaterpillar n q).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | Sum.inl i, Sum.inr (k, _) => i.val = k.val + 1
      | Sum.inr (k, _), Sum.inl i => i.val = k.val + 1
      | Sum.inr _, Sum.inr _ => False :=
  Iff.rfl

private def qAryCatHeight (n q : ℕ) : QAryCatVert n q → ℕ
  | Sum.inl i => i.val
  | Sum.inr (k, _) => k.val + 2

/-- `\hat{T}_n^q` is always a tree. -/
theorem isTree_qAryCaterpillar (n q : ℕ) : (qAryCaterpillar n q).IsTree := by
  have hconn : (qAryCaterpillar n q).Connected := by
    have : Nonempty (QAryCatVert n q) := ⟨Sum.inl ⟨0, Nat.zero_lt_succ _⟩⟩
    refine Connected.mk (fun u v ↦ ?_)
    have reach_spine : ∀ i : Fin (n + 2),
        (qAryCaterpillar n q).Reachable (Sum.inl ⟨0, Nat.zero_lt_succ _⟩) (Sum.inl i) := by
      intro ⟨m, hm⟩
      induction m with
      | zero => exact Reachable.refl _
      | succ m ih =>
        have hstep : (qAryCaterpillar n q).Adj (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, hm⟩) :=
          Or.inl rfl
        exact (ih (by omega)).trans hstep.reachable
    have reach : ∀ z : QAryCatVert n q,
        (qAryCaterpillar n q).Reachable (Sum.inl ⟨0, Nat.zero_lt_succ _⟩) z := by
      intro z
      cases z with
      | inl i => exact reach_spine i
      | inr p =>
        have hstep : (qAryCaterpillar n q).Adj (Sum.inl ⟨p.1.val + 1, by omega⟩) (Sum.inr p) :=
          rfl
        exact (reach_spine ⟨p.1.val + 1, by omega⟩).trans hstep.reachable
    exact (reach u).symm.trans (reach v)
  refine ⟨hconn, isAcyclic_of_forall_adj_le_eq (qAryCatHeight n q) ?_⟩
  intro v u w hvu hvw hle_u hle_w
  cases v with
  | inl i =>
    cases u <;> cases w <;> simp only [qAryCaterpillar, qAryCatHeight] at hvu hvw hle_u hle_w
    · congr 1; exact Fin.ext (by omega)
    all_goals omega
  | inr p =>
    cases u <;> cases w <;> simp only [qAryCaterpillar] at hvu hvw
    · congr 1; exact Fin.ext (by omega)

lemma card_qAryCatVert (n q : ℕ) :
    Fintype.card (QAryCatVert n q) = n + 2 + n * (q - 2) := by
  simp [QAryCatVert]

/-- For `q ≥ 2`, `\hat{T}_n^q` belongs to `\mathscr{A}_n^q`. -/
theorem isCompleteQAryTree_qAryCaterpillar (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    IsCompleteQAryTree (qAryCaterpillar n q) n q := by
  classical
  have hdeg_inl_zero : (qAryCaterpillar n q).degree (Sum.inl ⟨0, by omega⟩) = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (qAryCaterpillar n q).neighborFinset (Sum.inl ⟨0, by omega⟩) =
        {Sum.inl ⟨1, by omega⟩} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_singleton]
      cases z with
      | inl j =>
        simp only [qAryCaterpillar, Sum.inl.injEq, Fin.ext_iff]
        omega
      | inr p =>
        simp [qAryCaterpillar]
    rw [hnb, Finset.card_singleton]
  have hdeg_inl_last : (qAryCaterpillar n q).degree (Sum.inl ⟨n + 1, by omega⟩) = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (qAryCaterpillar n q).neighborFinset (Sum.inl ⟨n + 1, by omega⟩) =
        {Sum.inl ⟨n, by omega⟩} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_singleton]
      cases z with
      | inl j =>
        simp only [qAryCaterpillar, Sum.inl.injEq, Fin.ext_iff]
        omega
      | inr p =>
        simp only [qAryCaterpillar, reduceCtorEq, iff_false]
        have := p.1.2
        omega
    rw [hnb, Finset.card_singleton]
  have hdeg_inr : ∀ p : Fin n × Fin (q - 2), (qAryCaterpillar n q).degree (Sum.inr p) = 1 := by
    intro p
    rw [← card_neighborFinset_eq_degree]
    have hnb : (qAryCaterpillar n q).neighborFinset (Sum.inr p) =
        {Sum.inl ⟨p.1.val + 1, by omega⟩} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_singleton]
      cases z with
      | inl j =>
        simp only [qAryCaterpillar, Sum.inl.injEq, Fin.ext_iff]
      | inr _ => simp [qAryCaterpillar]
    rw [hnb, Finset.card_singleton]
  have hdeg_mid : ∀ k : Fin n,
      (qAryCaterpillar n q).degree (Sum.inl ⟨k.val + 1, by omega⟩) = q := by
    intro k
    rw [← card_neighborFinset_eq_degree]
    let s1 : Finset (QAryCatVert n q) :=
      {Sum.inl ⟨k.val, by omega⟩, Sum.inl ⟨k.val + 2, by omega⟩}
    let s2 : Finset (QAryCatVert n q) :=
      Finset.univ.image (fun t : Fin (q - 2) ↦ Sum.inr (k, t))
    have hnb : (qAryCaterpillar n q).neighborFinset (Sum.inl ⟨k.val + 1, by omega⟩) = s1 ∪ s2 := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_union, s1, s2, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      cases z with
      | inl j =>
        simp only [qAryCaterpillar, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, exists_false,
          or_false]
        omega
      | inr p =>
        simp only [qAryCaterpillar, reduceCtorEq, or_self, false_or, Sum.inr.injEq, Prod.ext_iff]
        constructor
        · intro h; exact ⟨p.2, Fin.ext (by omega), rfl⟩
        · rintro ⟨_, hk, _⟩; exact congrArg Fin.val hk.symm ▸ rfl
    rw [hnb, Finset.card_union_of_disjoint]
    · have hne : (Sum.inl ⟨k.val, by omega⟩ : QAryCatVert n q) ≠
          Sum.inl ⟨k.val + 2, by omega⟩ := by
        intro h
        have hval : k.val = k.val + 2 := congrArg Fin.val (Sum.inl_injective h)
        omega
      rw [Finset.card_pair hne, Finset.card_image_of_injective _
        (fun a b h ↦ by injection (Sum.inr_injective h)), Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [s1, s2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and] at hz1 hz2
      rcases hz1 with rfl | rfl <;> obtain ⟨_, h⟩ := hz2 <;> simp at h
  have hnonleaf : nonLeafFinset (qAryCaterpillar n q) =
      Finset.univ.image (fun k : Fin n ↦ Sum.inl ⟨k.val + 1, by omega⟩) := by
    ext z
    simp only [mem_nonLeafFinset, isNonLeaf_iff_two_le_degree, Finset.mem_image, Finset.mem_univ,
      true_and]
    cases z with
    | inl i =>
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi, hdeg_inl_zero]
        simp only [Nat.not_ofNat_le_one, false_iff, not_exists]
        intro k hk
        have hval : k.val + 1 = 0 := congrArg Fin.val (Sum.inl_injective hk)
        omega
      · by_cases hlast : i.val = n + 1
        · have hi : i = ⟨n + 1, by omega⟩ := Fin.ext hlast
          rw [hi, hdeg_inl_last]
          simp only [Nat.not_ofNat_le_one, false_iff, not_exists]
          intro k hk
          have hval : k.val + 1 = n + 1 := congrArg Fin.val (Sum.inl_injective hk)
          have := k.2
          omega
        · let k : Fin n := ⟨i.val - 1, by omega⟩
          have hi : i = ⟨k.val + 1, by omega⟩ := Fin.ext (by change i.val = (i.val - 1) + 1; omega)
          rw [hi, hdeg_mid k]
          exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ hq⟩
    | inr p =>
      simp [hdeg_inr p]
  refine ⟨isTree_qAryCaterpillar n q, ?_, ?_⟩
  · rw [hnonleaf, Finset.card_image_of_injective _ (fun a b h ↦ by
      have hval : a.val + 1 = b.val + 1 := congrArg Fin.val (Sum.inl_injective h)
      exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  · intro v hv
    rw [hnonleaf, Finset.mem_image] at hv
    obtain ⟨k, -, rfl⟩ := hv
    exact hdeg_mid k

/-- For any `n ≥ 2`, the binary caterpillar `\hat{T}_{n-2}^3` is an `n`-leaf binary tree. -/
theorem isNLeafBinaryTree_binaryCaterpillar {n : ℕ} (hn : 2 ≤ n) :
    IsNLeafBinaryTree (qAryCaterpillar (n - 2) 3) n := by
  rw [isNLeafBinaryTree_iff_isCompleteQAryTree hn]
  refine ⟨isCompleteQAryTree_qAryCaterpillar (n - 2) (by omega), ?_⟩
  rw [card_qAryCatVert]
  omega

end QAryCaterpillar

end Papers.arxiv_1204_6152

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

/-!
# `(2r, 2r - 1)`-Biregular Counterexamples and Picouleau's `(5, 4)`-Biregular Graph

This module constructs the `(2r, 2r - 1)`-biregular simple bipartite graph `B_{2r, 2r-1}` for
`r ≥ 2` and Picouleau's `18`-vertex `(5, 4)`-biregular simple bipartite graph, and proves that
in both families every maximum matching leaves at least two unsaturated vertices and every pair of
distinct unsaturated vertices shares a common neighbor.

## Main declarations

In `namespace Papers.arxiv_1202_0681`:
* `BipartitePair`, `BipartiteVert`, `bipartiteSimpleGraph`, `bipartiteGraph`: the vertex type and
  explicit simple bipartite graph construction of `B_{2r, 2r-1}`.
* `bipartiteLeftFinset`, `bipartiteRightFinset`: the bipartition parts `U` and `V` with exact
  cardinalities `(2 * r).choose 2 = r * (2 * r - 1)` and `2 * r ^ 2`.
* `isBiregularWith_bipartiteGraph`, `isBiregularBipartite_bipartiteGraph`,
  `maxDegree_bipartiteGraph`, `minDegree_bipartiteGraph`, `not_isPerfectMatching_bipartiteGraph`:
  `(2r, 2r - 1)`-biregularity, extremal degrees, and absence of perfect matchings for `1 ≤ r`.
* `ncard_unsaturatedVerts_bipartiteGraph`, `hasCommonNeighbor_inr_bipartiteGraph`,
  `allUnsaturatedShareCommonNeighbor_bipartiteGraph`,
  `not_almostRegularMatchingProperty_bipartiteGraph`,
  `exists_biregular_allUnsaturatedShareCommonNeighbor`: Hall saturation of `U` by every maximum
  matching, common-neighbor property for all pairs of unsaturated vertices, and failure of
  `AlmostRegularMatchingProperty` for `r ≥ 2`.
* `PicouleauVert`, `picouleauAdjRight`, `picouleauSimpleGraph`, `picouleauGraph`,
  `picouleauLeftFinset`, `picouleauRightFinset`: explicit `18`-vertex `(5, 4)`-biregular simple
  bipartite graph on `Fin 8 ⊕ Fin 10`.
* `isBiregularWith_picouleauGraph`, `isBiregularBipartite_picouleauGraph`,
  `maxDegree_picouleauGraph`, `minDegree_picouleauGraph`, `ncard_unsaturatedVerts_picouleauGraph`,
  `hasCommonNeighbor_inr_picouleauGraph`, `allUnsaturatedShareCommonNeighbor_picouleauGraph`,
  `not_almostRegularMatchingProperty_picouleauGraph`,
  `exists_biregular_five_four_allUnsaturatedShareCommonNeighbor`: `(5, 4)`-biregularity, extremal
  degrees, and common-neighbor property for Picouleau's graph.

## Source correspondence

Source file: `Newnote.tex` (`arXiv:1202.0681v1`):

* `\label{mytheorem2}` (`Newnote.tex`, lines 181–224): `Papers.arxiv_1202_0681.BipartitePair`,
  `Papers.arxiv_1202_0681.BipartiteVert`, `Papers.arxiv_1202_0681.bipartiteSimpleGraph`,
  `Papers.arxiv_1202_0681.bipartiteGraph`,
  `Papers.arxiv_1202_0681.isBiregularWith_bipartiteGraph`,
  `Papers.arxiv_1202_0681.ncard_unsaturatedVerts_bipartiteGraph`,
  `Papers.arxiv_1202_0681.hasCommonNeighbor_inr_bipartiteGraph`,
  `Papers.arxiv_1202_0681.allUnsaturatedShareCommonNeighbor_bipartiteGraph`,
  `Papers.arxiv_1202_0681.exists_biregular_allUnsaturatedShareCommonNeighbor`.
* Abstract & Sections 1–2 (`Newnote.tex`, lines 105–108, 152–162, 289–291):
  `Papers.arxiv_1202_0681.PicouleauVert`, `Papers.arxiv_1202_0681.picouleauGraph`,
  `Papers.arxiv_1202_0681.isBiregularWith_picouleauGraph`,
  `Papers.arxiv_1202_0681.maxDegree_picouleauGraph`,
  `Papers.arxiv_1202_0681.minDegree_picouleauGraph`,
  `Papers.arxiv_1202_0681.allUnsaturatedShareCommonNeighbor_picouleauGraph`,
  `Papers.arxiv_1202_0681.not_almostRegularMatchingProperty_picouleauGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1202_0681

open Set Finset
open scoped Graph

/-! ### Shared Simple-Graph & Common-Neighbor Helpers -/

private lemma ofSimpleGraph_simple {α : Type*} (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).Simple where
  toLoopless := inferInstance
  eq_of_isLink _ _ _ _ he hf := by
    rw [Graph.ofSimpleGraph_isLink] at he hf
    exact he.1.trans hf.1.symm

private lemma ofSimpleGraph_finite_edgeSet {α : Type*} [Finite α] (H : SimpleGraph α) :
    E(Graph.ofSimpleGraph H).Finite :=
  Set.toFinite _

private lemma ofSimpleGraph_isBipartition_sum {α₁ α₂ : Type*}
    (H : SimpleGraph (α₁ ⊕ α₂))
    (L R : Finset V(Graph.ofSimpleGraph H))
    (hL : ∀ x, x ∈ L ↔ ∃ a, x.1 = .inl a)
    (hR : ∀ y, y ∈ R ↔ ∃ b, y.1 = .inr b)
    (hcross : ∀ u v : α₁ ⊕ α₂, H.Adj u v →
      (∃ a b, u = .inl a ∧ v = .inr b) ∨ (∃ b a, u = .inr b ∧ v = .inl a)) :
    (Graph.ofSimpleGraph H).IsBipartition L R := by
  refine ⟨Finset.disjoint_left.mpr ?_, fun x ↦ ?_, fun {e x y} he ↦ ?_⟩
  · intro x hxL hxR
    obtain ⟨a, ha⟩ := (hL x).mp hxL
    obtain ⟨b, hb⟩ := (hR x).mp hxR
    exact Sum.inl_ne_inr (ha.symm.trans hb)
  · cases hx : x.1 with
    | inl a => exact Or.inl ((hL x).mpr ⟨a, hx⟩)
    | inr b => exact Or.inr ((hR x).mpr ⟨b, hx⟩)
  · have hadj : H.Adj x.1 y.1 := (Graph.ofSimpleGraph_adj_iff x.1 y.1).mp ⟨e, he⟩
    rcases hcross x.1 y.1 hadj with ⟨a, b, ha, hb⟩ | ⟨b, a, hb, ha⟩
    · exact Or.inl ⟨(hL x).mpr ⟨a, ha⟩, (hR y).mpr ⟨b, hb⟩⟩
    · exact Or.inr ⟨(hR x).mpr ⟨b, hb⟩, (hL y).mpr ⟨a, ha⟩⟩

private lemma allUnsaturatedShareCommonNeighbor_of_subset_right {α β : Type*} {G : Graph α β}
    {M : Set E(G)} {R : Finset V(G)}
    (hcard : 2 ≤ (unsaturatedVerts G M).ncard)
    (hsub : unsaturatedVerts G M ⊆ Subtype.val '' (R : Set V(G)))
    (hcommon : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → HasCommonNeighbor G u.1 v.1) :
    AllUnsaturatedShareCommonNeighbor G M := by
  rw [allUnsaturatedShareCommonNeighbor_def]
  have hfin : (unsaturatedVerts G M).Finite :=
    ((Set.toFinite (Subtype.val '' (R : Set V(G))))).subset hsub
  let F := hfin.toFinset
  have hFcard : 1 < F.card := by
    have hcardEq : F.card = (unsaturatedVerts G M).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    omega
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp hFcard
  refine ⟨⟨u₀, hfin.mem_toFinset.mp hu₀, v₀, hfin.mem_toFinset.mp hv₀, huv₀⟩, ?_⟩
  intro u hu v hv huv
  obtain ⟨u', hu'R, rfl⟩ := hsub hu
  obtain ⟨v', hv'R, rfl⟩ := hsub hv
  exact hcommon u' hu'R v' hv'R (fun h ↦ huv (congrArg Subtype.val h))

/-! ### Explicit Construction of `B_{2r, 2r-1}` -/

section BipartiteFamily

/-- Ordered index pairs `(i, j)` with `i < j` in `Fin (2 * r)`, indexing the left part `U` of
`B_{2r, 2r-1}`. -/
abbrev BipartitePair (r : ℕ) : Type :=
  { p : Fin (2 * r) × Fin (2 * r) // p.1 < p.2 }

/-- Vertex type of `B_{2r, 2r-1}`: `Sum.inl p` represents `u_{(i, j)}` in `U`, and
`Sum.inr (m, k)` represents `v_k^{(m)}` in `V`. -/
abbrev BipartiteVert (r : ℕ) : Type :=
  BipartitePair r ⊕ (Fin (2 * r) × Fin r)

/-- The simple graph underlying `B_{2r, 2r-1}`: each vertex `u_{(i, j)}` is adjacent precisely
to `v_k^{(i)}` and `v_k^{(j)}` for all `k : Fin r`. -/
def bipartiteSimpleGraph (r : ℕ) : SimpleGraph (BipartiteVert r) where
  Adj u v := match u, v with
    | .inl p, .inr (m, _) => m = p.1.1 ∨ m = p.1.2
    | .inr (m, _), .inl p => m = p.1.1 ∨ m = p.1.2
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Adjacency between `.inl p` and `.inr (m, k)` in `bipartiteSimpleGraph r`. -/
@[simp, grind =]
theorem bipartiteSimpleGraph_adj_inl_inr (r : ℕ) (p : BipartitePair r)
    (m : Fin (2 * r)) (k : Fin r) :
    (bipartiteSimpleGraph r).Adj (.inl p) (.inr (m, k)) ↔ m = p.1.1 ∨ m = p.1.2 :=
  Iff.rfl

/-- Adjacency between `.inr (m, k)` and `.inl p` in `bipartiteSimpleGraph r`. -/
@[simp, grind =]
theorem bipartiteSimpleGraph_adj_inr_inl (r : ℕ) (m : Fin (2 * r)) (k : Fin r)
    (p : BipartitePair r) :
    (bipartiteSimpleGraph r).Adj (.inr (m, k)) (.inl p) ↔ m = p.1.1 ∨ m = p.1.2 :=
  Iff.rfl

/-- No two left vertices `.inl p` and `.inl q` are adjacent in `bipartiteSimpleGraph r`. -/
@[simp]
theorem bipartiteSimpleGraph_adj_inl_inl (r : ℕ) (p q : BipartitePair r) :
    ¬ (bipartiteSimpleGraph r).Adj (.inl p) (.inl q) :=
  id

/-- No two right vertices `.inr u` and `.inr v` are adjacent in `bipartiteSimpleGraph r`. -/
@[simp]
theorem bipartiteSimpleGraph_adj_inr_inr (r : ℕ) (u v : Fin (2 * r) × Fin r) :
    ¬ (bipartiteSimpleGraph r).Adj (.inr u) (.inr v) :=
  id

/-- Unfolding characterization of adjacency in `bipartiteSimpleGraph r`. -/
theorem bipartiteSimpleGraph_adj_def (r : ℕ) (u v : BipartiteVert r) :
    (bipartiteSimpleGraph r).Adj u v ↔
      ∃ (p : BipartitePair r) (m : Fin (2 * r)) (k : Fin r),
        (m = p.1.1 ∨ m = p.1.2) ∧
          ((u = .inl p ∧ v = .inr (m, k)) ∨ (u = .inr (m, k) ∧ v = .inl p)) := by
  cases u with
  | inl p =>
    cases v with
    | inl q =>
      simp only [bipartiteSimpleGraph_adj_inl_inl, false_iff, not_exists, not_and]
      rintro _ _ _ _ (⟨_, h⟩ | ⟨h, _⟩) <;> simp at h
    | inr mk =>
      rcases mk with ⟨m, k⟩
      simp only [bipartiteSimpleGraph_adj_inl_inr]
      refine ⟨fun h ↦ ⟨p, m, k, h, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨p', m', k', h, ⟨hp, hmk⟩ | ⟨h1, _⟩⟩
      · cases hp; cases hmk; exact h
      · exact absurd h1 Sum.inl_ne_inr
  | inr mk =>
    rcases mk with ⟨m, k⟩
    cases v with
    | inl p =>
      simp only [bipartiteSimpleGraph_adj_inr_inl]
      refine ⟨fun h ↦ ⟨p, m, k, h, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨p', m', k', h, ⟨h1, _⟩ | ⟨hmk, hp⟩⟩
      · exact absurd h1 Sum.inr_ne_inl
      · cases hp; cases hmk; exact h
    | inr nl =>
      simp only [bipartiteSimpleGraph_adj_inr_inr, false_iff, not_exists, not_and]
      rintro _ _ _ _ (⟨h, _⟩ | ⟨_, h⟩) <;> simp at h

/-- The canonical multigraph `B_{2r, 2r-1}` associated to `bipartiteSimpleGraph r`. -/
def bipartiteGraph (r : ℕ) : Graph (BipartiteVert r) (Sym2 (BipartiteVert r)) :=
  Graph.ofSimpleGraph (bipartiteSimpleGraph r)

/-- Unfolding characterization of `bipartiteGraph`. -/
theorem bipartiteGraph_def (r : ℕ) :
    bipartiteGraph r = Graph.ofSimpleGraph (bipartiteSimpleGraph r) :=
  (rfl)

/-- The vertex set of `bipartiteGraph r` is `Set.univ`. -/
@[simp, grind =]
theorem bipartiteGraph_vertexSet (r : ℕ) : V(bipartiteGraph r) = Set.univ :=
  Graph.vertexSet_ofSimpleGraph (bipartiteSimpleGraph r)

/-- Adjacency in `bipartiteGraph r` coincides with adjacency in `bipartiteSimpleGraph r`. -/
@[simp, grind =]
theorem bipartiteGraph_adj_iff (r : ℕ) (u v : BipartiteVert r) :
    (bipartiteGraph r).Adj u v ↔ (bipartiteSimpleGraph r).Adj u v :=
  Graph.ofSimpleGraph_adj_iff u v

/-- Link characterization for `bipartiteGraph r`. -/
@[simp, grind =]
theorem bipartiteGraph_isLink_iff (r : ℕ) (e : Sym2 (BipartiteVert r))
    (u v : BipartiteVert r) :
    (bipartiteGraph r).IsLink e u v ↔ e = s(u, v) ∧ (bipartiteSimpleGraph r).Adj u v := by
  rw [bipartiteGraph_def, Graph.ofSimpleGraph_isLink]
  refine and_congr_right fun he ↦ ?_
  subst he
  exact SimpleGraph.mem_edgeSet _

/-- `bipartiteGraph r` is a simple multigraph (loopless with no parallel edges). -/
theorem bipartiteGraph_simple (r : ℕ) : (bipartiteGraph r).Simple :=
  ofSimpleGraph_simple (bipartiteSimpleGraph r)

/-- `Simple` instance for `bipartiteGraph r`. -/
instance instSimpleBipartiteGraph (r : ℕ) : (bipartiteGraph r).Simple :=
  bipartiteGraph_simple r

/-- `bipartiteGraph r` has finitely many actual vertices. -/
theorem bipartiteGraph_finite_vertexSet (r : ℕ) : V(bipartiteGraph r).Finite :=
  Set.toFinite _

/-- `bipartiteGraph r` has finitely many actual edges. -/
theorem bipartiteGraph_finite_edgeSet (r : ℕ) : E(bipartiteGraph r).Finite :=
  ofSimpleGraph_finite_edgeSet (bipartiteSimpleGraph r)

/-- `Finite` instance for `E(bipartiteGraph r)`. -/
instance instFiniteEdgeSetBipartiteGraph (r : ℕ) : Finite E(bipartiteGraph r) :=
  (bipartiteGraph_finite_edgeSet r).to_subtype

/-- Left bipartition part `U` of `bipartiteGraph r`, consisting of all `u_{(i, j)}` with
`i < j`. -/
def bipartiteLeftFinset (r : ℕ) : Finset V(bipartiteGraph r) :=
  Finset.univ.map
    ⟨fun p : BipartitePair r ↦ (⟨.inl p, by simp⟩ : V(bipartiteGraph r)),
      fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩

/-- Right bipartition part `V` of `bipartiteGraph r`, consisting of all `v_k^{(i)}` (`1 ≤ i ≤ 2r`,
`1 ≤ k ≤ r`). -/
def bipartiteRightFinset (r : ℕ) : Finset V(bipartiteGraph r) :=
  Finset.univ.map
    ⟨fun x : Fin (2 * r) × Fin r ↦ (⟨.inr x, by simp⟩ : V(bipartiteGraph r)),
      fun _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)⟩

/-- Membership characterization for `bipartiteLeftFinset`. -/
@[simp]
theorem mem_bipartiteLeftFinset_iff (r : ℕ) (x : V(bipartiteGraph r)) :
    x ∈ bipartiteLeftFinset r ↔ ∃ p : BipartitePair r, x.1 = .inl p := by
  simp only [bipartiteLeftFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ Subtype.ext_iff.trans eq_comm

/-- Membership characterization for `bipartiteRightFinset`. -/
@[simp]
theorem mem_bipartiteRightFinset_iff (r : ℕ) (x : V(bipartiteGraph r)) :
    x ∈ bipartiteRightFinset r ↔ ∃ v : Fin (2 * r) × Fin r, x.1 = .inr v := by
  simp only [bipartiteRightFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ Subtype.ext_iff.trans eq_comm

private def orderedPairSuccEquiv (n : ℕ) :
    { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 } ≃
      { p : Fin n × Fin n // p.1 < p.2 } ⊕ Fin n where
  toFun p :=
    if h : (p.1.2 : ℕ) < n then
      .inl ⟨(⟨p.1.1.1, lt_trans p.2 h⟩, ⟨p.1.2.1, h⟩), p.2⟩
    else
      .inr ⟨p.1.1.1, by
        have hlt := p.1.2.isLt
        have hp : p.1.1.1 < p.1.2.1 := p.2
        omega⟩
  invFun
    | .inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), by simp [q.2]⟩
    | .inr i => ⟨(i.castSucc, Fin.last n), by simp⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    by_cases h : (j : ℕ) < n
    · simp [h]
    · simp only [h, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
      have hj : (j : ℕ) = n := by
        have hlt := j.isLt
        omega
      exact ⟨rfl, Fin.ext (by simpa using hj.symm)⟩
  right_inv x := by
    rcases x with q | i
    · simp [q.1.2.isLt]
    · simp

private lemma card_orderedPair_fin (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n.choose 2 := by
  induction n with
  | zero =>
    have hempty : IsEmpty { p : Fin 0 × Fin 0 // p.1 < p.2 } :=
      ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ n ih =>
    rw [Fintype.card_congr (orderedPairSuccEquiv n), Fintype.card_sum, ih, Fintype.card_fin,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- The left bipartition part `U` has cardinality `(2 * r).choose 2`. -/
theorem card_bipartiteLeftFinset (r : ℕ) :
    (bipartiteLeftFinset r).card = (2 * r).choose 2 := by
  rw [bipartiteLeftFinset, Finset.card_map, Finset.card_univ]
  exact card_orderedPair_fin (2 * r)

/-- The left bipartition part `U` has cardinality `r * (2 * r - 1)`. -/
theorem card_bipartiteLeftFinset_eq_mul (r : ℕ) :
    (bipartiteLeftFinset r).card = r * (2 * r - 1) := by
  rw [card_bipartiteLeftFinset, Nat.choose_two_right, Nat.mul_assoc 2 r (2 * r - 1),
    Nat.mul_div_right _ (by omega)]

/-- The right bipartition part `V` has cardinality `2 * r ^ 2`. -/
theorem card_bipartiteRightFinset (r : ℕ) :
    (bipartiteRightFinset r).card = 2 * r ^ 2 := by
  rw [bipartiteRightFinset, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc, sq]

/-- `(bipartiteLeftFinset r, bipartiteRightFinset r)` is a bipartition of `bipartiteGraph r`. -/
theorem isBipartition_bipartiteGraph (r : ℕ) :
    (bipartiteGraph r).IsBipartition (bipartiteLeftFinset r) (bipartiteRightFinset r) :=
  ofSimpleGraph_isBipartition_sum (bipartiteSimpleGraph r)
    (bipartiteLeftFinset r) (bipartiteRightFinset r)
    (mem_bipartiteLeftFinset_iff r) (mem_bipartiteRightFinset_iff r)
    fun u v h ↦ by
      cases u with
      | inl p =>
        cases v with
        | inl q => exact absurd h (bipartiteSimpleGraph_adj_inl_inl r p q)
        | inr mk => exact Or.inl ⟨p, mk, rfl, rfl⟩
      | inr mk =>
        cases v with
        | inl p => exact Or.inr ⟨mk, p, rfl, rfl⟩
        | inr nl => exact absurd h (bipartiteSimpleGraph_adj_inr_inr r mk nl)

/-- Every left vertex `.inl p` in `bipartiteGraph r` has degree `2 * r`. -/
theorem degree_bipartiteGraph_inl (r : ℕ) (p : BipartitePair r) :
    (bipartiteGraph r).degree (.inl p) = 2 * r := by
  classical
  rw [bipartiteGraph_def, Graph.degree_ofSimpleGraph, ← SimpleGraph.card_neighborSet_eq_degree]
  let e : Fin r ⊕ Fin r ≃ (bipartiteSimpleGraph r).neighborSet (.inl p) :=
    { toFun := Sum.elim (fun k ↦ ⟨.inr (p.1.1, k), by simp⟩)
        (fun k ↦ ⟨.inr (p.1.2, k), by simp⟩)
      invFun := fun
        | ⟨.inl _, hx⟩ => absurd hx (by simp)
        | ⟨.inr v, _⟩ => if v.1 = p.1.1 then .inl v.2 else .inr v.2
      left_inv := fun
        | .inl k => by simp
        | .inr k => by simp [Fin.ne_of_gt p.2]
      right_inv := fun
        | ⟨.inl _, hx⟩ => absurd hx (by simp)
        | ⟨.inr (m, k), hx⟩ => by
          have hmk : m = p.1.1 ∨ m = p.1.2 := by simpa using hx
          by_cases hm : m = p.1.1
          · simp [hm]
          · have hm2 : m = p.1.2 := hmk.resolve_left hm
            have hne : p.1.2 ≠ p.1.1 := Fin.ne_of_gt p.2
            simp [hm2, hne] }
  rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- Every right vertex `.inr (m, k)` in `bipartiteGraph r` has degree `2 * r - 1`. -/
theorem degree_bipartiteGraph_inr (r : ℕ) (m : Fin (2 * r)) (k : Fin r) :
    (bipartiteGraph r).degree (.inr (m, k)) = 2 * r - 1 := by
  classical
  rw [bipartiteGraph_def, Graph.degree_ofSimpleGraph, ← SimpleGraph.card_neighborSet_eq_degree]
  let S : Finset (Fin (2 * r)) := Finset.univ.erase m
  let e : S ≃ (bipartiteSimpleGraph r).neighborSet (.inr (m, k)) :=
    { toFun := fun l ↦
        if h : m < l.1 then
          ⟨.inl ⟨(m, l.1), h⟩, by simp⟩
        else
          ⟨.inl ⟨(l.1, m), lt_of_le_of_ne (not_lt.mp h) (Finset.mem_erase.mp l.2).1⟩, by simp⟩
      invFun := fun
        | ⟨.inr _, hx⟩ => absurd hx (by simp)
        | ⟨.inl p, hx⟩ =>
          if h : m = p.1.1 then
            ⟨p.1.2, Finset.mem_erase.mpr ⟨ne_of_gt (h ▸ p.2), Finset.mem_univ _⟩⟩
          else
            ⟨p.1.1, Finset.mem_erase.mpr ⟨fun h' ↦ by
              have hm : m = p.1.1 ∨ m = p.1.2 := by simpa using hx
              rcases hm with hm1 | hm2
              · exact h hm1
              · exact ne_of_lt p.2 (h'.trans hm2), Finset.mem_univ _⟩⟩
      left_inv := fun l ↦ by
        rcases l with ⟨l, hl⟩
        have hne : l ≠ m := (Finset.mem_erase.mp hl).1
        by_cases h : m < l
        · simp [h]
        · have hne' : m ≠ l := hne.symm
          simp [h, hne']
      right_inv := fun
        | ⟨.inr _, hx⟩ => absurd hx (by simp)
        | ⟨.inl ⟨⟨i, j⟩, hij⟩, hx⟩ => by
          have hm : m = i ∨ m = j := by simpa using hx
          by_cases hi : m = i
          · subst hi
            simp [hij]
          · have hj : m = j := hm.resolve_left hi
            subst hj
            simp [hi, not_lt.mpr (le_of_lt hij)] }
  rw [← Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ m),
    Finset.card_univ, Fintype.card_fin]

private lemma degree_bipartiteGraph_inr_add_one (r : ℕ) (m : Fin (2 * r)) (k : Fin r) :
    (bipartiteGraph r).degree (.inr (m, k)) + 1 = 2 * r := by
  have hm := m.isLt
  have hdeg := degree_bipartiteGraph_inr r m k
  omega

/-- For `1 ≤ r`, `bipartiteGraph r` is `(2 * r, 2 * r - 1)`-biregular with bipartition
`(bipartiteLeftFinset r, bipartiteRightFinset r)`. -/
theorem isBiregularWith_bipartiteGraph {r : ℕ} (hr : 1 ≤ r) :
    IsBiregularWith (bipartiteGraph r) (bipartiteLeftFinset r) (bipartiteRightFinset r)
      (2 * r) (2 * r - 1) := by
  rw [isBiregularWith_def]
  refine ⟨isBipartition_bipartiteGraph r, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨p, hp⟩ := (mem_bipartiteLeftFinset_iff r x).mp hx
    rw [hp]
    exact degree_bipartiteGraph_inl r p
  · obtain ⟨⟨m, k⟩, hmk⟩ := (mem_bipartiteRightFinset_iff r y).mp hy
    rw [hmk]
    have hdeg := degree_bipartiteGraph_inr_add_one r m k
    have h2r : (2 * r - 1) + 1 = 2 * r := Nat.sub_add_cancel (by omega)
    exact Nat.add_right_cancel (hdeg.trans h2r.symm)

/-- For `1 ≤ r`, `bipartiteGraph r` is a `(2 * r, 2 * r - 1)`-biregular bipartite multigraph. -/
theorem isBiregularBipartite_bipartiteGraph {r : ℕ} (hr : 1 ≤ r) :
    IsBiregularBipartite (bipartiteGraph r) (2 * r) (2 * r - 1) :=
  (isBiregularWith_bipartiteGraph hr).isBiregularBipartite

private lemma nonempty_bipartiteParts {r : ℕ} (hr : 1 ≤ r) :
    (bipartiteLeftFinset r).Nonempty ∧ (bipartiteRightFinset r).Nonempty := by
  refine ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩
  · rw [card_bipartiteLeftFinset_eq_mul]
    exact Nat.mul_pos hr (by omega)
  · rw [card_bipartiteRightFinset]
    exact Nat.mul_pos (by omega) (Nat.pow_pos hr)

/-- For `1 ≤ r`, the maximum degree of `bipartiteGraph r` is `2 * r`. -/
theorem maxDegree_bipartiteGraph {r : ℕ} (hr : 1 ≤ r) :
    maxDegree (bipartiteGraph r) = 2 * r := by
  obtain ⟨hL, hR⟩ := nonempty_bipartiteParts hr
  rw [(isBiregularWith_bipartiteGraph hr).maxDegree_eq hL hR]
  omega

/-- For `1 ≤ r`, the minimum degree of `bipartiteGraph r` is `2 * r - 1`. -/
theorem minDegree_bipartiteGraph {r : ℕ} (hr : 1 ≤ r) :
    minDegree (bipartiteGraph r) = 2 * r - 1 := by
  obtain ⟨hL, hR⟩ := nonempty_bipartiteParts hr
  rw [(isBiregularWith_bipartiteGraph hr).minDegree_eq hL hR]
  omega

/-- For `1 ≤ r`, `bipartiteGraph r` has no perfect matching. -/
theorem not_isPerfectMatching_bipartiteGraph {r : ℕ} (hr : 1 ≤ r)
    (M : Set E(bipartiteGraph r)) :
    ¬ (bipartiteGraph r).IsPerfectMatching M := by
  intro hPM
  have hM : (bipartiteGraph r).IsMatching M := (Graph.isPerfectMatching_def.mp hPM).1
  have hB := isBiregularWith_bipartiteGraph hr
  have : Finite V(bipartiteGraph r) := hB.isBipartition.finite
  have hle := ncard_isMatching_le_card_left hB.isBipartition hM
  have hemp : (unsaturatedVerts (bipartiteGraph r) M).ncard = 0 := by
    rw [(unsaturatedVerts_eq_empty_iff_isPerfectMatching hM).mpr hPM, Set.ncard_empty]
  have hadd := ncard_unsaturatedVerts_add_two_mul hM
  rw [hemp, zero_add, hB.ncard_vertexSet, card_bipartiteLeftFinset_eq_mul,
    card_bipartiteRightFinset] at hadd
  rw [card_bipartiteLeftFinset_eq_mul] at hle
  have hlt : r * (2 * r - 1) < 2 * r ^ 2 := by
    calc
      r * (2 * r - 1) < r * (2 * r) := Nat.mul_lt_mul_of_pos_left (by omega) hr
      _ = 2 * r ^ 2 := by rw [Nat.mul_left_comm, sq]
  omega

/-- For `1 ≤ r`, every maximum matching of `bipartiteGraph r` leaves exactly `r` unsaturated
vertices. -/
theorem ncard_unsaturatedVerts_bipartiteGraph {r : ℕ} (hr : 1 ≤ r)
    {M : Set E(bipartiteGraph r)} (hM : IsMaximumMatching (bipartiteGraph r) M) :
    (unsaturatedVerts (bipartiteGraph r) M).ncard = r := by
  have hB := isBiregularWith_bipartiteGraph hr
  rw [hB.ncard_unsaturatedVerts_of_isMaximumMatching (by omega) (by omega) hM,
    card_bipartiteRightFinset, card_bipartiteLeftFinset_eq_mul]
  have hsum : 2 * r ^ 2 = r * (2 * r - 1) + r := by
    calc
      2 * r ^ 2 = r * (2 * r) := by rw [Nat.mul_left_comm, sq]
      _ = r * ((2 * r - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = r * (2 * r - 1) + r := by rw [Nat.mul_add, Nat.mul_one]
  rw [hsum, Nat.add_sub_cancel_left]

/-- For `1 ≤ r`, any two vertices `.inr (i, k₀)` and `.inr (j, k₁)` in the right part `V` of
`bipartiteGraph r` share a common neighbor in `U`. -/
theorem hasCommonNeighbor_inr_bipartiteGraph {r : ℕ} (hr : 1 ≤ r)
    (i j : Fin (2 * r)) (k₀ k₁ : Fin r) :
    HasCommonNeighbor (bipartiteGraph r) (.inr (i, k₀)) (.inr (j, k₁)) := by
  rw [hasCommonNeighbor_def]
  by_cases hij : i = j
  · subst hij
    have hi_lt : (i : ℕ) < 2 * r := i.isLt
    by_cases hi0 : (i : ℕ) = 0
    · let l : Fin (2 * r) := ⟨1, by omega⟩
      have hlt : i < l := by simp [Fin.lt_def, hi0, l]
      exact ⟨.inl ⟨(i, l), hlt⟩, by simp, by simp⟩
    · let l : Fin (2 * r) := ⟨0, by omega⟩
      have hgt : l < i := by simp [Fin.lt_def, l]; omega
      exact ⟨.inl ⟨(l, i), hgt⟩, by simp, by simp⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨.inl ⟨(i, j), hlt⟩, by simp, by simp⟩
    · exact ⟨.inl ⟨(j, i), hgt⟩, by simp, by simp⟩

/-- For `r ≥ 2`, every maximum matching of `bipartiteGraph r` leaves at least two unsaturated
vertices and every pair of distinct unsaturated vertices shares a common neighbor. -/
theorem allUnsaturatedShareCommonNeighbor_bipartiteGraph {r : ℕ} (hr : 2 ≤ r)
    {M : Set E(bipartiteGraph r)} (hM : IsMaximumMatching (bipartiteGraph r) M) :
    AllUnsaturatedShareCommonNeighbor (bipartiteGraph r) M := by
  have hr1 : 1 ≤ r := by omega
  have hB := isBiregularWith_bipartiteGraph hr1
  refine allUnsaturatedShareCommonNeighbor_of_subset_right
    (by rw [ncard_unsaturatedVerts_bipartiteGraph hr1 hM]; omega)
    (hB.unsaturatedVerts_subset_right_of_isMaximumMatching (by omega) (by omega) hM)
    fun u hu v hv _ ↦ ?_
  obtain ⟨⟨i, k₀⟩, hu_eq⟩ := (mem_bipartiteRightFinset_iff r u).mp hu
  obtain ⟨⟨j, k₁⟩, hv_eq⟩ := (mem_bipartiteRightFinset_iff r v).mp hv
  rw [hu_eq, hv_eq]
  exact hasCommonNeighbor_inr_bipartiteGraph hr1 i j k₀ k₁

/-- For `r ≥ 2`, `bipartiteGraph r` fails `AlmostRegularMatchingProperty`. -/
theorem not_almostRegularMatchingProperty_bipartiteGraph {r : ℕ} (hr : 2 ≤ r) :
    ¬ AlmostRegularMatchingProperty (bipartiteGraph r) :=
  not_almostRegularMatchingProperty_of_forall_allUnsaturatedShareCommonNeighbor
    fun _ hM ↦ allUnsaturatedShareCommonNeighbor_bipartiteGraph hr hM

/-- For every `r ≥ 2`, there exists a `(2 * r, 2 * r - 1)`-biregular simple finite nonempty
bipartite graph such that for every maximum matching, at least two vertices are unsaturated and
every pair of distinct unsaturated vertices shares a common neighbor. -/
theorem exists_biregular_allUnsaturatedShareCommonNeighbor {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G : Graph (BipartiteVert r) (Sym2 (BipartiteVert r))),
      G.Simple ∧ Finite E(G) ∧ V(G).Nonempty ∧
        IsBiregularBipartite G (2 * r) (2 * r - 1) ∧
        (∀ M : Set E(G), IsMaximumMatching G M → AllUnsaturatedShareCommonNeighbor G M) :=
  ⟨bipartiteGraph r, bipartiteGraph_simple r, inferInstance,
    ⟨.inr (⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩,
    isBiregularBipartite_bipartiteGraph (by omega),
    fun _ hM ↦ allUnsaturatedShareCommonNeighbor_bipartiteGraph hr hM⟩

end BipartiteFamily

/-! ### Picouleau's `(5, 4)`-Biregular Bipartite Counterexample -/

section Picouleau

/-- Vertex type `Fin 8 ⊕ Fin 10` of Picouleau's `18`-vertex `(5, 4)`-biregular simple bipartite
graph. -/
abbrev PicouleauVert : Type := Fin 8 ⊕ Fin 10

/-- The `4`-element neighborhood in `Fin 8` of each right-side vertex `j : Fin 10` in Picouleau's
`(5, 4)`-biregular bipartite graph. -/
def picouleauAdjRight (j : Fin 10) : Finset (Fin 8) :=
  match j.1 with
  | 0 => {2, 3, 4, 7}
  | 1 => {0, 2, 3, 6}
  | 2 => {0, 1, 5, 7}
  | 3 => {0, 1, 3, 4}
  | 4 => {1, 2, 5, 7}
  | 5 => {1, 5, 6, 7}
  | 6 => {2, 3, 4, 5}
  | 7 => {0, 2, 4, 6}
  | 8 => {1, 3, 6, 7}
  | 9 => {0, 4, 5, 6}
  | _ => ∅

private theorem picouleauAdjRight_card : ∀ j : Fin 10, (picouleauAdjRight j).card = 4 := by
  decide

private theorem picouleauAdjRight_left_degree :
    ∀ i : Fin 8, (Finset.univ.filter fun j : Fin 10 ↦ i ∈ picouleauAdjRight j).card = 5 := by
  decide

private theorem picouleauAdjRight_inter_nonempty :
    ∀ j₁ j₂ : Fin 10, (picouleauAdjRight j₁ ∩ picouleauAdjRight j₂).Nonempty := by
  decide

/-- The simple graph underlying Picouleau's `18`-vertex `(5, 4)`-biregular bipartite graph. -/
def picouleauSimpleGraph : SimpleGraph PicouleauVert where
  Adj u v := match u, v with
    | .inl i, .inr j => i ∈ picouleauAdjRight j
    | .inr j, .inl i => i ∈ picouleauAdjRight j
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Adjacency between `.inl i` and `.inr j` in `picouleauSimpleGraph`. -/
@[simp, grind =]
theorem picouleauSimpleGraph_adj_inl_inr (i : Fin 8) (j : Fin 10) :
    picouleauSimpleGraph.Adj (.inl i) (.inr j) ↔ i ∈ picouleauAdjRight j :=
  Iff.rfl

/-- Adjacency between `.inr j` and `.inl i` in `picouleauSimpleGraph`. -/
@[simp, grind =]
theorem picouleauSimpleGraph_adj_inr_inl (j : Fin 10) (i : Fin 8) :
    picouleauSimpleGraph.Adj (.inr j) (.inl i) ↔ i ∈ picouleauAdjRight j :=
  Iff.rfl

/-- No two left vertices are adjacent in `picouleauSimpleGraph`. -/
@[simp]
theorem picouleauSimpleGraph_adj_inl_inl (i₁ i₂ : Fin 8) :
    ¬ picouleauSimpleGraph.Adj (.inl i₁) (.inl i₂) :=
  id

/-- No two right vertices are adjacent in `picouleauSimpleGraph`. -/
@[simp]
theorem picouleauSimpleGraph_adj_inr_inr (j₁ j₂ : Fin 10) :
    ¬ picouleauSimpleGraph.Adj (.inr j₁) (.inr j₂) :=
  id

/-- Unfolding characterization of adjacency in `picouleauSimpleGraph`. -/
theorem picouleauSimpleGraph_adj_def (u v : PicouleauVert) :
    picouleauSimpleGraph.Adj u v ↔
      ∃ (i : Fin 8) (j : Fin 10),
        i ∈ picouleauAdjRight j ∧
          ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)) := by
  cases u with
  | inl i =>
    cases v with
    | inl i' =>
      simp only [picouleauSimpleGraph_adj_inl_inl, false_iff, not_exists, not_and]
      rintro _ _ _ (⟨_, h⟩ | ⟨h, _⟩) <;> simp at h
    | inr j =>
      simp only [picouleauSimpleGraph_adj_inl_inr]
      refine ⟨fun h ↦ ⟨i, j, h, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨i', j', h, ⟨hi, hj⟩ | ⟨h1, _⟩⟩
      · cases hi; cases hj; exact h
      · exact absurd h1 Sum.inl_ne_inr
  | inr j =>
    cases v with
    | inl i =>
      simp only [picouleauSimpleGraph_adj_inr_inl]
      refine ⟨fun h ↦ ⟨i, j, h, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨i', j', h, ⟨h1, _⟩ | ⟨hj, hi⟩⟩
      · exact absurd h1 Sum.inr_ne_inl
      · cases hi; cases hj; exact h
    | inr j' =>
      simp only [picouleauSimpleGraph_adj_inr_inr, false_iff, not_exists, not_and]
      rintro _ _ _ (⟨h, _⟩ | ⟨_, h⟩) <;> simp at h

/-- The canonical multigraph for Picouleau's `18`-vertex `(5, 4)`-biregular bipartite graph. -/
def picouleauGraph : Graph PicouleauVert (Sym2 PicouleauVert) :=
  Graph.ofSimpleGraph picouleauSimpleGraph

/-- Unfolding characterization of `picouleauGraph`. -/
theorem picouleauGraph_def :
    picouleauGraph = Graph.ofSimpleGraph picouleauSimpleGraph :=
  (rfl)

/-- The vertex set of `picouleauGraph` is `Set.univ`. -/
@[simp, grind =]
theorem picouleauGraph_vertexSet : V(picouleauGraph) = Set.univ :=
  Graph.vertexSet_ofSimpleGraph picouleauSimpleGraph

/-- Adjacency in `picouleauGraph` coincides with adjacency in `picouleauSimpleGraph`. -/
@[simp, grind =]
theorem picouleauGraph_adj_iff (u v : PicouleauVert) :
    picouleauGraph.Adj u v ↔ picouleauSimpleGraph.Adj u v :=
  Graph.ofSimpleGraph_adj_iff u v

/-- Link characterization for `picouleauGraph`. -/
@[simp, grind =]
theorem picouleauGraph_isLink_iff (e : Sym2 PicouleauVert) (u v : PicouleauVert) :
    picouleauGraph.IsLink e u v ↔ e = s(u, v) ∧ picouleauSimpleGraph.Adj u v := by
  rw [picouleauGraph_def, Graph.ofSimpleGraph_isLink]
  refine and_congr_right fun he ↦ ?_
  subst he
  exact SimpleGraph.mem_edgeSet _

/-- `picouleauGraph` is a simple multigraph. -/
theorem picouleauGraph_simple : picouleauGraph.Simple :=
  ofSimpleGraph_simple picouleauSimpleGraph

/-- `Simple` instance for `picouleauGraph`. -/
instance instSimplePicouleauGraph : picouleauGraph.Simple :=
  picouleauGraph_simple

/-- `picouleauGraph` has finitely many actual vertices. -/
theorem picouleauGraph_finite_vertexSet : V(picouleauGraph).Finite :=
  Set.toFinite _

/-- `picouleauGraph` has finitely many actual edges. -/
theorem picouleauGraph_finite_edgeSet : E(picouleauGraph).Finite :=
  ofSimpleGraph_finite_edgeSet picouleauSimpleGraph

/-- `Finite` instance for `E(picouleauGraph)`. -/
instance instFiniteEdgeSetPicouleauGraph : Finite E(picouleauGraph) :=
  picouleauGraph_finite_edgeSet.to_subtype

/-- Left bipartition part of `picouleauGraph`, consisting of the `8` vertices `.inl i`. -/
def picouleauLeftFinset : Finset V(picouleauGraph) :=
  Finset.univ.map
    ⟨fun i : Fin 8 ↦ (⟨.inl i, by simp⟩ : V(picouleauGraph)),
      fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩

/-- Right bipartition part of `picouleauGraph`, consisting of the `10` vertices `.inr j`. -/
def picouleauRightFinset : Finset V(picouleauGraph) :=
  Finset.univ.map
    ⟨fun j : Fin 10 ↦ (⟨.inr j, by simp⟩ : V(picouleauGraph)),
      fun _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)⟩

/-- Membership characterization for `picouleauLeftFinset`. -/
@[simp]
theorem mem_picouleauLeftFinset_iff (x : V(picouleauGraph)) :
    x ∈ picouleauLeftFinset ↔ ∃ i : Fin 8, x.1 = .inl i := by
  simp only [picouleauLeftFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ Subtype.ext_iff.trans eq_comm

/-- Membership characterization for `picouleauRightFinset`. -/
@[simp]
theorem mem_picouleauRightFinset_iff (x : V(picouleauGraph)) :
    x ∈ picouleauRightFinset ↔ ∃ j : Fin 10, x.1 = .inr j := by
  simp only [picouleauRightFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ Subtype.ext_iff.trans eq_comm

/-- `picouleauLeftFinset` has cardinality `8`. -/
theorem card_picouleauLeftFinset : picouleauLeftFinset.card = 8 := by
  rw [picouleauLeftFinset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `picouleauRightFinset` has cardinality `10`. -/
theorem card_picouleauRightFinset : picouleauRightFinset.card = 10 := by
  rw [picouleauRightFinset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `(picouleauLeftFinset, picouleauRightFinset)` is a bipartition of `picouleauGraph`. -/
theorem isBipartition_picouleauGraph :
    picouleauGraph.IsBipartition picouleauLeftFinset picouleauRightFinset :=
  ofSimpleGraph_isBipartition_sum picouleauSimpleGraph
    picouleauLeftFinset picouleauRightFinset
    mem_picouleauLeftFinset_iff mem_picouleauRightFinset_iff
    fun u v h ↦ by
      cases u with
      | inl i =>
        cases v with
        | inl i' => exact absurd h (picouleauSimpleGraph_adj_inl_inl i i')
        | inr j => exact Or.inl ⟨i, j, rfl, rfl⟩
      | inr j =>
        cases v with
        | inl i => exact Or.inr ⟨j, i, rfl, rfl⟩
        | inr j' => exact absurd h (picouleauSimpleGraph_adj_inr_inr j j')

/-- Every left vertex `.inl i` in `picouleauGraph` has degree `5`. -/
theorem degree_picouleauGraph_inl (i : Fin 8) :
    picouleauGraph.degree (.inl i) = 5 := by
  classical
  rw [picouleauGraph_def, Graph.degree_ofSimpleGraph, ← SimpleGraph.card_neighborSet_eq_degree]
  let S : Finset (Fin 10) := Finset.univ.filter fun j : Fin 10 ↦ i ∈ picouleauAdjRight j
  let e : S ≃ picouleauSimpleGraph.neighborSet (.inl i) :=
    { toFun := fun j ↦ ⟨.inr j.1, by simp [(Finset.mem_filter.mp j.2).2]⟩
      invFun := fun
        | ⟨.inl i', hx⟩ => absurd hx (by simp)
        | ⟨.inr j, hx⟩ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨.inl i', hx⟩ => absurd hx (by simp)
        | ⟨.inr _, _⟩ => rfl }
  rw [← Fintype.card_congr e, Fintype.card_coe]
  exact picouleauAdjRight_left_degree i

/-- Every right vertex `.inr j` in `picouleauGraph` has degree `4`. -/
theorem degree_picouleauGraph_inr (j : Fin 10) :
    picouleauGraph.degree (.inr j) = 4 := by
  classical
  rw [picouleauGraph_def, Graph.degree_ofSimpleGraph, ← SimpleGraph.card_neighborSet_eq_degree]
  let e : picouleauAdjRight j ≃ picouleauSimpleGraph.neighborSet (.inr j) :=
    { toFun := fun i ↦ ⟨.inl i.1, by simp [i.2]⟩
      invFun := fun
        | ⟨.inl i, hx⟩ => ⟨i, by simpa using hx⟩
        | ⟨.inr j', hx⟩ => absurd hx (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr j', hx⟩ => absurd hx (by simp) }
  rw [← Fintype.card_congr e, Fintype.card_coe]
  exact picouleauAdjRight_card j

/-- `picouleauGraph` is `(5, 4)`-biregular with bipartition
`(picouleauLeftFinset, picouleauRightFinset)`. -/
theorem isBiregularWith_picouleauGraph :
    IsBiregularWith picouleauGraph picouleauLeftFinset picouleauRightFinset 5 4 := by
  rw [isBiregularWith_def]
  refine ⟨isBipartition_picouleauGraph, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (mem_picouleauLeftFinset_iff x).mp hx
    rw [hi]
    exact degree_picouleauGraph_inl i
  · obtain ⟨j, hj⟩ := (mem_picouleauRightFinset_iff y).mp hy
    rw [hj]
    exact degree_picouleauGraph_inr j

/-- `picouleauGraph` is a `(5, 4)`-biregular bipartite multigraph. -/
theorem isBiregularBipartite_picouleauGraph :
    IsBiregularBipartite picouleauGraph 5 4 :=
  isBiregularWith_picouleauGraph.isBiregularBipartite

private lemma nonempty_picouleauParts :
    picouleauLeftFinset.Nonempty ∧ picouleauRightFinset.Nonempty := by
  refine ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩
  · rw [card_picouleauLeftFinset]; omega
  · rw [card_picouleauRightFinset]; omega

/-- The maximum degree of `picouleauGraph` is `5`. -/
theorem maxDegree_picouleauGraph : maxDegree picouleauGraph = 5 := by
  obtain ⟨hL, hR⟩ := nonempty_picouleauParts
  rw [isBiregularWith_picouleauGraph.maxDegree_eq hL hR]
  decide

/-- The minimum degree of `picouleauGraph` is `4`. -/
theorem minDegree_picouleauGraph : minDegree picouleauGraph = 4 := by
  obtain ⟨hL, hR⟩ := nonempty_picouleauParts
  rw [isBiregularWith_picouleauGraph.minDegree_eq hL hR]
  decide

/-- Every maximum matching of `picouleauGraph` leaves exactly `2` unsaturated vertices. -/
theorem ncard_unsaturatedVerts_picouleauGraph {M : Set E(picouleauGraph)}
    (hM : IsMaximumMatching picouleauGraph M) :
    (unsaturatedVerts picouleauGraph M).ncard = 2 := by
  rw [isBiregularWith_picouleauGraph.ncard_unsaturatedVerts_of_isMaximumMatching
    (by decide) (by decide) hM, card_picouleauRightFinset, card_picouleauLeftFinset]

/-- Any two right vertices `.inr j₁` and `.inr j₂` in `picouleauGraph` share a common neighbor. -/
theorem hasCommonNeighbor_inr_picouleauGraph (j₁ j₂ : Fin 10) :
    HasCommonNeighbor picouleauGraph (.inr j₁) (.inr j₂) := by
  rw [hasCommonNeighbor_def]
  obtain ⟨i, hi⟩ := picouleauAdjRight_inter_nonempty j₁ j₂
  rw [Finset.mem_inter] at hi
  exact ⟨.inl i, by simp [hi.1], by simp [hi.2]⟩

/-- Every maximum matching of `picouleauGraph` satisfies `AllUnsaturatedShareCommonNeighbor`. -/
theorem allUnsaturatedShareCommonNeighbor_picouleauGraph {M : Set E(picouleauGraph)}
    (hM : IsMaximumMatching picouleauGraph M) :
    AllUnsaturatedShareCommonNeighbor picouleauGraph M := by
  refine allUnsaturatedShareCommonNeighbor_of_subset_right
    (by rw [ncard_unsaturatedVerts_picouleauGraph hM])
    (isBiregularWith_picouleauGraph.unsaturatedVerts_subset_right_of_isMaximumMatching
      (by decide) (by decide) hM)
    fun u hu v hv _ ↦ ?_
  obtain ⟨j₁, hu_eq⟩ := (mem_picouleauRightFinset_iff u).mp hu
  obtain ⟨j₂, hv_eq⟩ := (mem_picouleauRightFinset_iff v).mp hv
  rw [hu_eq, hv_eq]
  exact hasCommonNeighbor_inr_picouleauGraph j₁ j₂

/-- `picouleauGraph` fails `AlmostRegularMatchingProperty`. -/
theorem not_almostRegularMatchingProperty_picouleauGraph :
    ¬ AlmostRegularMatchingProperty picouleauGraph :=
  not_almostRegularMatchingProperty_of_forall_allUnsaturatedShareCommonNeighbor
    fun _ hM ↦ allUnsaturatedShareCommonNeighbor_picouleauGraph hM

/-- There exists a `(5, 4)`-biregular simple finite nonempty bipartite graph with maximum degree
`5` and minimum degree `4` such that for every maximum matching, at least two vertices are
unsaturated and every pair of distinct unsaturated vertices shares a common neighbor. -/
theorem exists_biregular_five_four_allUnsaturatedShareCommonNeighbor :
    ∃ (G : Graph PicouleauVert (Sym2 PicouleauVert)),
      G.Simple ∧ Finite E(G) ∧ V(G).Nonempty ∧
        IsBiregularBipartite G 5 4 ∧
        maxDegree G = 5 ∧ minDegree G = 4 ∧
        (∀ M : Set E(G), IsMaximumMatching G M → AllUnsaturatedShareCommonNeighbor G M) :=
  ⟨picouleauGraph, picouleauGraph_simple, inferInstance, ⟨.inl 0, by simp⟩,
    isBiregularBipartite_picouleauGraph, maxDegree_picouleauGraph, minDegree_picouleauGraph,
    fun _ hM ↦ allUnsaturatedShareCommonNeighbor_picouleauGraph hM⟩

end Picouleau

end Papers.arxiv_1202_0681

end

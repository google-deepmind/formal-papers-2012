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
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import Papers.arxiv_1202_0681.BipartiteCounterexample
import Papers.arxiv_1202_0681.EvenRegularCounterexample
import Papers.arxiv_1202_0681.OddAndAlmostRegular

/-!
# Subcubic Witness, Isomorphism Transport, and Unified Conjecture Refutations

This module constructs:
1. A `10`-vertex `3`-regular loopless multigraph `cubicNonPerfectGraph` (`Q`) having no perfect
   matching (`2` unsaturated vertices in every maximum matching) and satisfying
   `AlmostRegularMatchingProperty`.
2. Its `25`-vertex incidence subdivision `subcubicCounterexampleGraph` (`S(Q)`), a finite, simple,
   connected `(3, 2)`-biregular bipartite graph (`minDegree = 2`, `maxDegree = 3`) failing
   `AlmostRegularMatchingProperty`.
3. `Graph.Iso` transport for extremal degrees, regularity, maximum matchings, and common-neighbor
   predicates, together with canonical `Graph (Fin n) (Fin m)` models for finite multigraphs.
4. `MkrtchyanPetrosyanVardanyanConjecture`, its disproof, and unified counterexamples for all
   `Δ ≥ 4` (and `Δ ≥ 3`) with `Δ - δ = 1` and all `d ≥ 7` (`d`-regular).

## Main declarations

In `namespace Papers.arxiv_1202_0681`:
* `iso_loopless_iff`, `iso_vertexSet_nonempty_iff`, `iso_isRegularOfDegree_iff`,
  `iso_maxDegree_eq`, `iso_minDegree_eq`, `iso_isMatching_iff`, `iso_isMaximumMatching_iff`,
  `iso_mem_unsaturatedVerts_iff`, `iso_hasCommonNeighbor_iff`,
  `iso_unsaturatedCommonNeighborFree_iff`, `iso_allUnsaturatedShareCommonNeighbor_iff`,
  `iso_almostRegularMatchingProperty_iff`, `exists_iso_fin_graph`.
* `CubicWitnessVert`, `CubicWitnessEdge`, `cubicNonPerfectGraph`,
  `isRegularOfDegree_cubicNonPerfectGraph`, `not_isPerfectMatching_cubicNonPerfectGraph`,
  `almostRegularMatchingProperty_cubicNonPerfectGraph`.
* `SubcubicVert`, `subcubicSimpleGraph`, `subcubicCounterexampleGraph`,
  `subcubicCounterexampleGraph_simple`, `subcubicCounterexampleGraph_connected`,
  `isBiregularBipartite_subcubicCounterexampleGraph`,
  `not_almostRegularMatchingProperty_subcubicCounterexampleGraph`,
  `exists_subcubic_bipartite_not_almostRegularMatchingProperty`.
* `MkrtchyanPetrosyanVardanyanConjecture`, `not_mkrtchyanPetrosyanVardanyanConjecture`,
  `exists_almost_regular_counterexample_of_ge_four`,
  `exists_almost_regular_forall_isMaximumMatching_of_ge_four`,
  `exists_almost_regular_counterexample_of_ge_three`,
  `exists_odd_regular_counterexample_of_ge_three`, `exists_regular_counterexample_of_ge_seven`,
  `exists_regular_forall_isMaximumMatching_of_ge_seven`.

## Source correspondence

Source file: `Newnote.tex` (`arXiv:1202.0681v1`):

* `\label{mytheorem1}` and `\label{mycorollary1}` (`Newnote.tex`, lines 98–102, 133–142):
  `Papers.arxiv_1202_0681.cubicNonPerfectGraph`,
  `Papers.arxiv_1202_0681.subcubicCounterexampleGraph`,
  `Papers.arxiv_1202_0681.not_almostRegularMatchingProperty_subcubicCounterexampleGraph`.
* `\label{vahanconjecture}` (`Newnote.tex`, lines 146–149):
  `Papers.arxiv_1202_0681.MkrtchyanPetrosyanVardanyanConjecture`,
  `Papers.arxiv_1202_0681.not_mkrtchyanPetrosyanVardanyanConjecture`.
* Abstract & Section 2 (`Newnote.tex`, lines 108–109, 289–293, 362–364):
  `Papers.arxiv_1202_0681.exists_almost_regular_counterexample_of_ge_four`,
  `Papers.arxiv_1202_0681.exists_almost_regular_counterexample_of_ge_three`,
  `Papers.arxiv_1202_0681.exists_regular_counterexample_of_ge_seven`.

## Formalization Notes

* `\label{mytheorem1}` (`Newnote.tex`, lines 98–102, 133–137; `arXiv:1202.0681v1`): the literal
  condition `2 ≤ δ(G) ≤ Δ(G) ≤ 3` fails for `δ(G) = 2`, `Δ(G) = 3` even on finite, simple,
  connected `(3, 2)`-biregular bipartite graphs (`subcubicCounterexampleGraph`). See
  `README.md#formalization-notes` and `Papers/arxiv_1202_0681/CubicPositive.lean`.
-/

public section

universe u v u' v'

namespace Papers.arxiv_1202_0681

open Set Finset
open scoped Graph Sym2

/-! ### Multigraph Isomorphism Transport -/

section IsoTransport

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {G' : Graph α' β'}

/-- Multigraph isomorphisms preserve and reflect looplessness. -/
theorem iso_loopless_iff (f : G.Iso G') : G.Loopless ↔ G'.Loopless := by
  refine ⟨fun hG ↦ ⟨fun e' x' hloop ↦ hG.not_isLoopAt _ _
    ((f.symm.map_isLoopAt_iff_degree ⟨e', hloop.edge_mem⟩ ⟨x', hloop.left_mem⟩).mpr hloop)⟩,
    fun hG' ↦ ⟨fun e x hloop ↦ hG'.not_isLoopAt _ _
      ((f.map_isLoopAt_iff_degree ⟨e, hloop.edge_mem⟩ ⟨x, hloop.left_mem⟩).mpr hloop)⟩⟩

/-- Multigraph isomorphisms preserve and reflect nonemptiness of the actual vertex set. -/
theorem iso_vertexSet_nonempty_iff (f : G.Iso G') : V(G).Nonempty ↔ V(G').Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨(f.vertexEquiv ⟨x, hx⟩).1, (f.vertexEquiv ⟨x, hx⟩).2⟩,
    fun ⟨y, hy⟩ ↦ ⟨(f.symm.vertexEquiv ⟨y, hy⟩).1, (f.symm.vertexEquiv ⟨y, hy⟩).2⟩⟩

/-- Multigraph isomorphisms preserve and reflect `d`-regularity. -/
theorem iso_isRegularOfDegree_iff (f : G.Iso G') {d : ℕ} :
    G.IsRegularOfDegree d ↔ G'.IsRegularOfDegree d := by
  rw [Graph.isRegularOfDegree_def, Graph.isRegularOfDegree_def]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ (f.encard_incidenceSet_eq ⟨x, hx⟩).symm.trans
    (h (f.vertexEquiv ⟨x, hx⟩).1 (f.vertexEquiv ⟨x, hx⟩).2)⟩
  let x : V(G) := f.vertexEquiv.symm ⟨y, hy⟩
  have hdeg := f.encard_incidenceSet_eq x
  rw [f.vertexEquiv.apply_symm_apply ⟨y, hy⟩] at hdeg
  exact hdeg.trans (h x.1 x.2)

private theorem degree_image_eq_of_iso (f : G.Iso G') :
    G.degree '' V(G) = G'.degree '' V(G') := by
  ext d; simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, hd⟩ ↦ ⟨(f.vertexEquiv ⟨x, hx⟩).1, (f.vertexEquiv ⟨x, hx⟩).2,
      (f.degree_eq ⟨x, hx⟩).trans hd⟩,
    fun ⟨y, hy, hd⟩ ↦ ⟨(f.symm.vertexEquiv ⟨y, hy⟩).1, (f.symm.vertexEquiv ⟨y, hy⟩).2,
      (f.symm.degree_eq ⟨y, hy⟩).trans hd⟩⟩

/-- Isomorphic multigraphs have equal maximum degree. -/
theorem iso_maxDegree_eq (f : G.Iso G') : maxDegree G = maxDegree G' := by
  rw [maxDegree_def, maxDegree_def, degree_image_eq_of_iso f]

/-- Isomorphic multigraphs have equal minimum degree. -/
theorem iso_minDegree_eq (f : G.Iso G') : minDegree G = minDegree G' := by
  rw [minDegree_def, minDegree_def, degree_image_eq_of_iso f]

private theorem iso_adj_iff (f : G.Iso G') (x y : V(G)) :
    G'.Adj (f.vertexEquiv x) (f.vertexEquiv y) ↔ G.Adj x y := by
  refine ⟨fun ⟨e', he'⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨(f.edgeEquiv ⟨e, he.edge_mem⟩).1, f.map_isLink he⟩⟩
  let e : E(G) := f.edgeEquiv.symm ⟨e', he'.edge_mem⟩
  have hlink : G'.IsLink (f.edgeEquiv e) (f.vertexEquiv x) (f.vertexEquiv y) := by
    rwa [f.edgeEquiv.apply_symm_apply]
  exact ⟨e.1, (f.map_isLink_iff e x y).mp hlink⟩
private theorem symm_image_image_edgeEquiv (f : G.Iso G') (M : Set E(G)) :
    f.symm.edgeEquiv '' (f.edgeEquiv '' M) = M := by
  ext e; simp only [Set.mem_image]
  refine ⟨?_, fun he ↦ ⟨f.edgeEquiv e, ⟨e, he, rfl⟩, by simp⟩⟩
  rintro ⟨_, ⟨d, hd, rfl⟩, h⟩; have hd_eq : d = e := by simpa using h
  exact hd_eq ▸ hd

private theorem isMatching_image_of_isMatching {H₁ : Graph α β} {H₂ : Graph α' β'}
    (f : H₁.Iso H₂) {M : Set E(H₁)} (hM : H₁.IsMatching M) : H₂.IsMatching (f.edgeEquiv '' M) := by
  obtain ⟨hnoloop, hdisj⟩ := Graph.isMatching_def.mp hM
  rw [Graph.isMatching_def]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩ y hloop
    let x : V(H₁) := f.vertexEquiv.symm ⟨y, hloop.left_mem⟩
    have hloop' : H₂.IsLoopAt (f.edgeEquiv e) (f.vertexEquiv x) := by
      rwa [f.vertexEquiv.apply_symm_apply]
    exact hnoloop e he x.1 ((f.map_isLoopAt_iff_degree e x).mp hloop')
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne y ⟨h₁, h₂⟩
    let x : V(H₁) := f.vertexEquiv.symm ⟨y, h₁.vertex_mem⟩
    have hx : f.vertexEquiv x = ⟨y, h₁.vertex_mem⟩ := f.vertexEquiv.apply_symm_apply _
    exact hdisj e₁ he₁ e₂ he₂ (fun h ↦ hne (congrArg f.edgeEquiv h)) x.1
      ⟨(f.map_inc_iff e₁ x).mp (hx.symm ▸ h₁), (f.map_inc_iff e₂ x).mp (hx.symm ▸ h₂)⟩

/-- Image of an edge set along `f.edgeEquiv` is a matching iff the original set is a matching. -/
theorem iso_isMatching_iff (f : G.Iso G') {M : Set E(G)} :
    G'.IsMatching (f.edgeEquiv '' M) ↔ G.IsMatching M :=
  ⟨fun h ↦ symm_image_image_edgeEquiv f M ▸ isMatching_image_of_isMatching f.symm h,
    isMatching_image_of_isMatching f⟩

/-- Image of an edge set along `f.edgeEquiv` is a maximum matching iff the original set is. -/
theorem iso_isMaximumMatching_iff (f : G.Iso G') {M : Set E(G)} :
    IsMaximumMatching G' (f.edgeEquiv '' M) ↔ IsMaximumMatching G M := by
  rw [isMaximumMatching_def, isMaximumMatching_def, iso_isMatching_iff f,
    Set.ncard_image_of_injective M f.edgeEquiv.injective]
  refine and_congr_right fun _ ↦ ⟨fun h M' hM' ↦ ?_, fun h N' hN' ↦ ?_⟩
  · have hle := h (f.edgeEquiv '' M') ((iso_isMatching_iff f).mpr hM')
    rwa [Set.ncard_image_of_injective M' f.edgeEquiv.injective] at hle
  · have hle := h (f.symm.edgeEquiv '' N') ((iso_isMatching_iff f.symm).mpr hN')
    rwa [Set.ncard_image_of_injective N' f.symm.edgeEquiv.injective] at hle

/-- A vertex `x : V(G)` is unsaturated by `M` iff `f.vertexEquiv x` is unsaturated by
`f.edgeEquiv '' M`. -/
theorem iso_mem_unsaturatedVerts_iff (f : G.Iso G') {M : Set E(G)} (x : V(G)) :
    (f.vertexEquiv x : α') ∈ unsaturatedVerts G' (f.edgeEquiv '' M) ↔
      (x : α) ∈ unsaturatedVerts G M := by
  rw [mem_unsaturatedVerts_iff, mem_unsaturatedVerts_iff]
  refine and_congr (iff_of_true (f.vertexEquiv x).2 x.2) (not_congr ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨e, he, rfl⟩, hinc⟩; exact ⟨e, he, (f.map_inc_iff e x).mp hinc⟩
  · rintro ⟨e, he, hinc⟩; exact ⟨f.edgeEquiv e, ⟨e, he, rfl⟩, (f.map_inc_iff e x).mpr hinc⟩

/-- Common-neighbor relation is preserved and reflected under `f.vertexEquiv`. -/
theorem iso_hasCommonNeighbor_iff (f : G.Iso G') (x y : V(G)) :
    HasCommonNeighbor G' (f.vertexEquiv x) (f.vertexEquiv y) ↔ HasCommonNeighbor G x y := by
  rw [hasCommonNeighbor_def, hasCommonNeighbor_def]
  refine ⟨fun ⟨w', hxw', hyw'⟩ ↦ ?_, fun ⟨w, hxw, hyw⟩ ↦
    ⟨(f.vertexEquiv ⟨w, hxw.right_mem⟩).1, (iso_adj_iff f x ⟨w, hxw.right_mem⟩).mpr hxw,
      (iso_adj_iff f y ⟨w, hxw.right_mem⟩).mpr hyw⟩⟩
  let z : V(G) := f.vertexEquiv.symm ⟨w', hxw'.right_mem⟩
  have hz : f.vertexEquiv z = ⟨w', hxw'.right_mem⟩ := f.vertexEquiv.apply_symm_apply _
  exact ⟨z.1, (iso_adj_iff f x z).mp (hz.symm ▸ hxw'), (iso_adj_iff f y z).mp (hz.symm ▸ hyw')⟩

private theorem unsaturatedCommonNeighborFree_of_iso_image {H₁ : Graph α β} {H₂ : Graph α' β'}
    (f : H₁.Iso H₂) {M : Set E(H₁)} (h : UnsaturatedCommonNeighborFree H₂ (f.edgeEquiv '' M)) :
    UnsaturatedCommonNeighborFree H₁ M := by
  rw [unsaturatedCommonNeighborFree_def] at h ⊢
  intro u hu v hv huv
  let x : V(H₁) := ⟨u, unsaturatedVerts_subset_vertexSet H₁ M hu⟩
  let y : V(H₁) := ⟨v, unsaturatedVerts_subset_vertexSet H₁ M hv⟩
  exact mt (iso_hasCommonNeighbor_iff f x y).mpr (h _ ((iso_mem_unsaturatedVerts_iff f x).mpr hu)
    _ ((iso_mem_unsaturatedVerts_iff f y).mpr hv)
    (fun heq ↦ huv (congrArg Subtype.val (f.vertexEquiv.injective (Subtype.ext heq)))))

/-- `UnsaturatedCommonNeighborFree` is preserved and reflected along `f.edgeEquiv '' M`. -/
theorem iso_unsaturatedCommonNeighborFree_iff (f : G.Iso G') {M : Set E(G)} :
    UnsaturatedCommonNeighborFree G' (f.edgeEquiv '' M) ↔ UnsaturatedCommonNeighborFree G M := by
  refine ⟨unsaturatedCommonNeighborFree_of_iso_image f, fun h ↦ ?_⟩
  rw [← symm_image_image_edgeEquiv f M] at h
  exact unsaturatedCommonNeighborFree_of_iso_image f.symm h

private theorem allUnsaturatedShareCommonNeighbor_of_iso_image {H₁ : Graph α β} {H₂ : Graph α' β'}
    (f : H₁.Iso H₂) {M : Set E(H₁)} (h : AllUnsaturatedShareCommonNeighbor H₂ (f.edgeEquiv '' M)) :
    AllUnsaturatedShareCommonNeighbor H₁ M := by
  rw [allUnsaturatedShareCommonNeighbor_def] at h ⊢
  obtain ⟨⟨u', hu', v', hv', huv'⟩, hall⟩ := h
  refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
  · have hu'V := unsaturatedVerts_subset_vertexSet H₂ _ hu'
    have hv'V := unsaturatedVerts_subset_vertexSet H₂ _ hv'
    let x : V(H₁) := f.vertexEquiv.symm ⟨u', hu'V⟩
    let y : V(H₁) := f.vertexEquiv.symm ⟨v', hv'V⟩
    have hx_eq : (f.vertexEquiv x : α') = u' :=
      congrArg Subtype.val (f.vertexEquiv.apply_symm_apply _)
    have hy_eq : (f.vertexEquiv y : α') = v' :=
      congrArg Subtype.val (f.vertexEquiv.apply_symm_apply _)
    exact ⟨x.1, (iso_mem_unsaturatedVerts_iff f x).mp (hx_eq.symm ▸ hu'),
      y.1, (iso_mem_unsaturatedVerts_iff f y).mp (hy_eq.symm ▸ hv'),
      fun heq ↦ huv' (hx_eq.symm.trans ((congrArg (fun z : V(H₁) ↦ (f.vertexEquiv z : α'))
        (Subtype.ext heq)).trans hy_eq))⟩
  · let x : V(H₁) := ⟨u, unsaturatedVerts_subset_vertexSet H₁ M hu⟩
    let y : V(H₁) := ⟨v, unsaturatedVerts_subset_vertexSet H₁ M hv⟩
    exact (iso_hasCommonNeighbor_iff f x y).mp
      (hall _ ((iso_mem_unsaturatedVerts_iff f x).mpr hu)
        _ ((iso_mem_unsaturatedVerts_iff f y).mpr hv)
        (fun heq ↦ huv (congrArg Subtype.val (f.vertexEquiv.injective (Subtype.ext heq)))))

/-- `AllUnsaturatedShareCommonNeighbor` is preserved and reflected along `f.edgeEquiv '' M`. -/
theorem iso_allUnsaturatedShareCommonNeighbor_iff (f : G.Iso G') {M : Set E(G)} :
    AllUnsaturatedShareCommonNeighbor G' (f.edgeEquiv '' M) ↔
      AllUnsaturatedShareCommonNeighbor G M := by
  refine ⟨allUnsaturatedShareCommonNeighbor_of_iso_image f, fun h ↦ ?_⟩
  rw [← symm_image_image_edgeEquiv f M] at h
  exact allUnsaturatedShareCommonNeighbor_of_iso_image f.symm h

/-- `AlmostRegularMatchingProperty` is invariant under multigraph isomorphism. -/
theorem iso_almostRegularMatchingProperty_iff (f : G.Iso G') :
    AlmostRegularMatchingProperty G ↔ AlmostRegularMatchingProperty G' := by
  rw [almostRegularMatchingProperty_def, almostRegularMatchingProperty_def]
  exact ⟨fun ⟨M, hM, hfree⟩ ↦ ⟨f.edgeEquiv '' M, (iso_isMaximumMatching_iff f).mpr hM,
      (iso_unsaturatedCommonNeighborFree_iff f).mpr hfree⟩,
    fun ⟨N, hN, hfree⟩ ↦ ⟨f.symm.edgeEquiv '' N, (iso_isMaximumMatching_iff f.symm).mpr hN,
      (iso_unsaturatedCommonNeighborFree_iff f.symm).mpr hfree⟩⟩

/-- Every finite multigraph `G` is isomorphic to a multigraph on `Fin n` vertices and `Fin m`
edges with `vertexSet = Set.univ` and `edgeSet = Set.univ`. -/
theorem exists_iso_fin_graph (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    ∃ (n m : ℕ) (G' : Graph (Fin n) (Fin m)),
      V(G') = Set.univ ∧ E(G') = Set.univ ∧ Nonempty (G.Iso G') := by
  let ev : V(G) ≃ Fin (Nat.card V(G)) := Finite.equivFin V(G)
  let ee : E(G) ≃ Fin (Nat.card E(G)) := Finite.equivFin E(G)
  let G' : Graph (Fin (Nat.card V(G))) (Fin (Nat.card E(G))) :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun e' x' y' ↦ G.IsLink (ee.symm e').1 (ev.symm x').1 (ev.symm y').1
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦
        (G.eq_or_eq_of_isLink_of_isLink h₁ h₂).imp
          (fun h ↦ ev.symm.injective (Subtype.ext h))
          (fun h ↦ ev.symm.injective (Subtype.ext h))
      edge_mem_iff_exists_isLink := fun e' ↦ by
        simp only [Set.mem_univ, true_iff]
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (ee.symm e').2
        exact ⟨ev ⟨x, hxy.left_mem⟩, ev ⟨y, hxy.right_mem⟩,
          by simpa only [Equiv.symm_apply_apply] using hxy⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  refine ⟨Nat.card V(G), Nat.card E(G), G', rfl, rfl, ⟨?_⟩⟩
  exact
    { vertexEquiv := ⟨fun x ↦ ⟨ev x, Set.mem_univ _⟩, fun x' ↦ ev.symm x'.1,
        fun x ↦ ev.symm_apply_apply x, fun x' ↦ Subtype.ext (ev.apply_symm_apply x'.1)⟩
      edgeEquiv := ⟨fun e ↦ ⟨ee e, Set.mem_univ _⟩, fun e' ↦ ee.symm e'.1,
        fun e ↦ ee.symm_apply_apply e, fun e' ↦ Subtype.ext (ee.apply_symm_apply e'.1)⟩
      map_isLink_iff := fun e x y ↦ by
        change G.IsLink (ee.symm (ee e)).1 (ev.symm (ev x)).1 (ev.symm (ev y)).1 ↔ _
        simp only [Equiv.symm_apply_apply] }

end IsoTransport

/-! ### `3`-Regular Witness (`Q`) and `(3, 2)`-Biregular Counterexample (`S(Q)`) -/

section SubcubicGraphs

/-- Vertex type `Fin 1 ⊕ (Fin 3 × Fin 3)` of the `10`-vertex `3`-regular loopless multigraph
`cubicNonPerfectGraph`. -/
abbrev CubicWitnessVert : Type := Fin 1 ⊕ (Fin 3 × Fin 3)

/-- Edge label type of `cubicNonPerfectGraph`: `3` spoke bridges incident to `.inl 0` together
with `4` edges (`1 + 1 + 2` parallel) in each of the `3` triangles. -/
inductive CubicWitnessEdge : Type
  /-- Bridge edge joining `.inl 0` and `.inr (i, 0)`. -/
  | spoke (i : Fin 3) : CubicWitnessEdge
  /-- Single edge joining `.inr (i, 0)` and `.inr (i, 1)`. -/
  | tri01 (i : Fin 3) : CubicWitnessEdge
  /-- Single edge joining `.inr (i, 0)` and `.inr (i, 2)`. -/
  | tri02 (i : Fin 3) : CubicWitnessEdge
  /-- One of the two parallel edges joining `.inr (i, 1)` and `.inr (i, 2)`. -/
  | tri12 (i : Fin 3) (m : Fin 2) : CubicWitnessEdge
  deriving DecidableEq

/-- Equivalence between `CubicWitnessEdge` and a finite sum of `Fin` types (`15` edges total). -/
def cubicWitnessEdgeEquiv : CubicWitnessEdge ≃ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ (Fin 3 × Fin 2) where
  toFun
    | .spoke i => .inl i
    | .tri01 i => .inr (.inl i)
    | .tri02 i => .inr (.inr (.inl i))
    | .tri12 i m => .inr (.inr (.inr (i, m)))
  invFun
    | .inl i => .spoke i
    | .inr (.inl i) => .tri01 i
    | .inr (.inr (.inl i)) => .tri02 i
    | .inr (.inr (.inr (i, m))) => .tri12 i m
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with _ | _ | _ | ⟨_, _⟩ <;> rfl

/-- `Fintype` instance on `CubicWitnessEdge`. -/
instance instFintypeCubicWitnessEdge : Fintype CubicWitnessEdge :=
  Fintype.ofEquiv _ cubicWitnessEdgeEquiv.symm

/-- Unordered endpoint pair in `CubicWitnessVert` of each edge of `cubicNonPerfectGraph`. -/
def cubicWitnessEnds : CubicWitnessEdge → Sym2 CubicWitnessVert
  | .spoke i => s(.inl 0, .inr (i, 0))
  | .tri01 i => s(.inr (i, 0), .inr (i, 1))
  | .tri02 i => s(.inr (i, 0), .inr (i, 2))
  | .tri12 i _ => s(.inr (i, 1), .inr (i, 2))

private theorem cubicWitnessEnds_not_isDiag :
    ∀ e : CubicWitnessEdge, ¬ (cubicWitnessEnds e).IsDiag := by decide
private theorem card_filter_cubicWitnessEnds_vert : ∀ x : CubicWitnessVert,
    (Finset.univ.filter fun e : CubicWitnessEdge ↦ x ∈ cubicWitnessEnds e).card = 3 := by decide
private theorem card_filter_cubicWitnessEnds_edge : ∀ e : CubicWitnessEdge,
    (Finset.univ.filter fun x : CubicWitnessVert ↦ x ∈ cubicWitnessEnds e).card = 2 := by decide

/-- The `10`-vertex `3`-regular loopless multigraph `Q` having three bridges incident to `.inl 0`
and no perfect matching. -/
def cubicNonPerfectGraph : Graph CubicWitnessVert CubicWitnessEdge where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := cubicWitnessEnds e = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.symm.trans h₂)).imp And.left And.left
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨(cubicWitnessEnds e).out.1, (cubicWitnessEnds e).out.2,
      (Sym2.mk_fst_out_snd_out _).symm⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `cubicNonPerfectGraph` is `Set.univ`. -/
@[simp, grind =]
theorem cubicNonPerfectGraph_vertexSet : V(cubicNonPerfectGraph) = Set.univ := (rfl)

/-- The edge set of `cubicNonPerfectGraph` is `Set.univ`. -/
@[simp, grind =]
theorem cubicNonPerfectGraph_edgeSet : E(cubicNonPerfectGraph) = Set.univ := (rfl)

/-- Link characterization for `cubicNonPerfectGraph`. -/
@[simp, grind =]
theorem cubicNonPerfectGraph_isLink (e : CubicWitnessEdge) (u v : CubicWitnessVert) :
    cubicNonPerfectGraph.IsLink e u v ↔ cubicWitnessEnds e = s(u, v) := Iff.rfl

/-- Incidence characterization for `cubicNonPerfectGraph`. -/
@[simp, grind =]
theorem cubicNonPerfectGraph_inc_iff (e : CubicWitnessEdge) (x : CubicWitnessVert) :
    cubicNonPerfectGraph.Inc e x ↔ x ∈ cubicWitnessEnds e := by
  rw [Graph.Inc]
  refine ⟨fun ⟨y, h⟩ ↦ h ▸ Sym2.mem_mk_left x y, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx; exact ⟨y, hy⟩

/-- `cubicNonPerfectGraph` is loopless. -/
theorem cubicNonPerfectGraph_loopless : cubicNonPerfectGraph.Loopless where
  not_isLoopAt e _ h := cubicWitnessEnds_not_isDiag e (h ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- `Loopless` instance for `cubicNonPerfectGraph`. -/
instance instLooplessCubicNonPerfectGraph : cubicNonPerfectGraph.Loopless :=
  cubicNonPerfectGraph_loopless

/-- `cubicNonPerfectGraph` is `3`-regular. -/
theorem isRegularOfDegree_cubicNonPerfectGraph : cubicNonPerfectGraph.IsRegularOfDegree 3 := by
  rw [isRegularOfDegree_iff_degree_eq]; intro x _
  rw [cubicNonPerfectGraph.degree_eq_incidenceCount, Graph.incidenceCount_def]
  have heq : cubicNonPerfectGraph.incidenceSet x =
      ((Finset.univ.filter fun e : CubicWitnessEdge ↦ x ∈ cubicWitnessEnds e) :
        Set CubicWitnessEdge) := by ext e; simp
  rw [heq, Set.ncard_coe_finset]; exact card_filter_cubicWitnessEnds_vert x

/-- `cubicNonPerfectGraph` is a hub-and-triangles graph with `1` hub and `3` triangles. -/
theorem isHubTriangleGraph_cubicNonPerfectGraph : IsHubTriangleGraph cubicNonPerfectGraph := by
  refine IsHubTriangleGraph.mk cubicNonPerfectGraph_vertexSet cubicNonPerfectGraph_loopless
    ?_ ?_ ?_ ?_
  · intro e _ _ h; rw [cubicNonPerfectGraph_isLink] at h; cases e <;> simp [cubicWitnessEnds] at h
  · intro e _ _ _ _ _ h
    rw [cubicNonPerfectGraph_isLink] at h; cases e <;> simp [cubicWitnessEnds] at h <;> omega
  · intro i a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | exact ⟨.tri01 i, rfl⟩ | exact ⟨.tri02 i, rfl⟩ | exact ⟨.tri01 i, Sym2.eq_swap⟩
      | exact ⟨.tri12 i 0, rfl⟩ | exact ⟨.tri02 i, Sym2.eq_swap⟩ | exact ⟨.tri12 i 0, Sym2.eq_swap⟩
  · refine ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦ 0, fun x ↦ ?_⟩
    fin_cases x; exact ⟨.spoke 0, rfl⟩

/-- Every maximum matching of `cubicNonPerfectGraph` leaves `2` unsaturated vertices. -/
theorem ncard_unsaturatedVerts_cubicNonPerfectGraph {M : Set E(cubicNonPerfectGraph)}
    (hM : IsMaximumMatching cubicNonPerfectGraph M) :
    (unsaturatedVerts cubicNonPerfectGraph M).ncard = 2 := by
  simpa using isHubTriangleGraph_cubicNonPerfectGraph.ncard_unsaturatedVerts_eq hM

/-- `cubicNonPerfectGraph` has no perfect matching. -/
theorem not_isPerfectMatching_cubicNonPerfectGraph (M : Set E(cubicNonPerfectGraph)) :
    ¬ cubicNonPerfectGraph.IsPerfectMatching M := by
  intro hPM
  have hM : cubicNonPerfectGraph.IsMatching M := (Graph.isPerfectMatching_def.mp hPM).1
  have hadd := ncard_unsaturatedVerts_add_two_mul hM
  have hemp := (unsaturatedVerts_eq_empty_iff_isPerfectMatching hM).mpr hPM
  have hle := isHubTriangleGraph_cubicNonPerfectGraph.ncard_isMatching_le hM
  have hV : V(cubicNonPerfectGraph).ncard = 10 := by
    rw [cubicNonPerfectGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  rw [hemp, Set.ncard_empty, zero_add, hV] at hadd; omega

private def cubicWitnessMatchRaw : Finset CubicWitnessEdge :=
  {.spoke 0, .tri12 0 0, .tri01 1, .tri01 2}
private theorem cubicWitnessMatchRaw_disj :
    ∀ e₁ ∈ cubicWitnessMatchRaw, ∀ e₂ ∈ cubicWitnessMatchRaw, e₁ ≠ e₂ →
      ∀ x : CubicWitnessVert, ¬ (x ∈ cubicWitnessEnds e₁ ∧ x ∈ cubicWitnessEnds e₂) := by decide

private theorem cubicWitnessMatchRaw_unsat :
    ∀ x : CubicWitnessVert,
      (∀ e ∈ cubicWitnessMatchRaw, x ∉ cubicWitnessEnds e) ↔
        x = .inr (1, 2) ∨ x = .inr (2, 2) := by decide

private theorem cubicWitnessMatchRaw_no_common_12_22
    {e f : CubicWitnessEdge} {w : CubicWitnessVert}
    (he : cubicNonPerfectGraph.IsLink e (.inr (1, 2)) w)
    (hf : cubicNonPerfectGraph.IsLink f (.inr (2, 2)) w) : False := by
  rcases w with x | ⟨j, k⟩
  · rw [cubicNonPerfectGraph_isLink] at he
    cases e <;> simp [cubicWitnessEnds] at he
  · have hno := ((isHubTriangleGraph_def cubicNonPerfectGraph).mp
      isHubTriangleGraph_cubicNonPerfectGraph).2.2.2.1
    by_cases h1 : (1 : Fin 3) = j
    · subst h1
      exact hno (by decide : (2 : Fin 3) ≠ 1) hf
    · exact hno h1 he

/-- Constructive proof that `cubicNonPerfectGraph` satisfies `AlmostRegularMatchingProperty` via
the explicit `4`-edge matching `{.spoke 0, .tri12 0 0, .tri01 1, .tri01 2}` leaving `.inr (1, 2)`
and `.inr (2, 2)` unsaturated with no common neighbor. -/
theorem almostRegularMatchingProperty_cubicNonPerfectGraph :
    AlmostRegularMatchingProperty cubicNonPerfectGraph := by
  let M_fin : Finset E(cubicNonPerfectGraph) :=
    cubicWitnessMatchRaw.map ⟨fun e ↦ ⟨e, Set.mem_univ e⟩, fun _ _ h ↦ Subtype.ext_iff.mp h⟩
  have hM_match : cubicNonPerfectGraph.IsMatching (M_fin : Set E(cubicNonPerfectGraph)) := by
    rw [Graph.isMatching_def]
    refine ⟨fun e _ x hloop ↦ cubicNonPerfectGraph.not_isLoopAt e.1 x hloop, ?_⟩
    intro e₁ he₁ e₂ he₂ hne x ⟨h₁, h₂⟩
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp he₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp he₂
    exact cubicWitnessMatchRaw_disj a₁ ha₁ a₂ ha₂ (fun h ↦ hne (Subtype.ext h)) x
      ⟨(cubicNonPerfectGraph_inc_iff a₁ x).mp h₁, (cubicNonPerfectGraph_inc_iff a₂ x).mp h₂⟩
  have hM_card : (M_fin : Set E(cubicNonPerfectGraph)).ncard = 4 := by
    rw [Set.ncard_coe_finset, Finset.card_map]; decide
  have hM_max : IsMaximumMatching cubicNonPerfectGraph (M_fin : Set E(cubicNonPerfectGraph)) := by
    rw [isMaximumMatching_def]
    refine ⟨hM_match, fun M' hM' ↦ ?_⟩
    have hle := isHubTriangleGraph_cubicNonPerfectGraph.ncard_isMatching_le hM'
    omega
  rw [almostRegularMatchingProperty_def]
  refine ⟨(M_fin : Set E(cubicNonPerfectGraph)), hM_max, ?_⟩
  rw [unsaturatedCommonNeighborFree_def]
  intro u hu v hv huv hcomm
  have hunsat_iff : ∀ z : CubicWitnessVert,
      z ∈ unsaturatedVerts cubicNonPerfectGraph (M_fin : Set E(cubicNonPerfectGraph)) ↔
        z = .inr (1, 2) ∨ z = .inr (2, 2) := fun z ↦ by
    rw [mem_unsaturatedVerts_iff, ← cubicWitnessMatchRaw_unsat z]
    refine ⟨fun ⟨_, hz⟩ e he hinc ↦ hz ⟨⟨e, Set.mem_univ e⟩,
        Finset.mem_map.mpr ⟨e, he, rfl⟩, (cubicNonPerfectGraph_inc_iff e z).mpr hinc⟩,
      fun hz ↦ ⟨Set.mem_univ z, fun ⟨e, heM, hinc⟩ ↦ ?_⟩⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp heM
    exact hz a ha ((cubicNonPerfectGraph_inc_iff a z).mp hinc)
  rw [hasCommonNeighbor_def] at hcomm
  obtain ⟨w, ⟨e, he⟩, ⟨f, hf⟩⟩ := hcomm
  rcases (hunsat_iff u).mp hu with rfl | rfl <;> rcases (hunsat_iff v).mp hv with rfl | rfl
  · exact huv rfl
  · exact cubicWitnessMatchRaw_no_common_12_22 he hf
  · exact cubicWitnessMatchRaw_no_common_12_22 hf he
  · exact huv rfl

/-- Vertex type `CubicWitnessVert ⊕ CubicWitnessEdge` (`25` vertices) of the subdivision simple
bipartite graph `subcubicCounterexampleGraph`. -/
abbrev SubcubicVert : Type := CubicWitnessVert ⊕ CubicWitnessEdge

/-- Simple incidence bipartite graph of `cubicNonPerfectGraph` on `25` vertices. -/
def subcubicSimpleGraph : SimpleGraph SubcubicVert where
  Adj u v :=
    (∃ (x : CubicWitnessVert) (e : CubicWitnessEdge),
      u = .inl x ∧ v = .inr e ∧ x ∈ cubicWitnessEnds e) ∨
    (∃ (e : CubicWitnessEdge) (x : CubicWitnessVert),
      u = .inr e ∧ v = .inl x ∧ x ∈ cubicWitnessEnds e)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨x, e, hu, hv, hxe⟩ ↦ .inr ⟨e, x, hv, hu, hxe⟩)
    (fun ⟨e, x, hu, hv, hxe⟩ ↦ .inl ⟨x, e, hv, hu, hxe⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hu, hv, -⟩ | ⟨_, _, hu, hv, -⟩
    exacts [Sum.inl_ne_inr (hu.symm.trans hv), Sum.inr_ne_inl (hu.symm.trans hv)]⟩

/-- Adjacency between `.inl x` and `.inr e` in `subcubicSimpleGraph`. -/
@[simp, grind =]
theorem subcubicSimpleGraph_adj_inl_inr (x : CubicWitnessVert) (e : CubicWitnessEdge) :
    subcubicSimpleGraph.Adj (.inl x) (.inr e) ↔ x ∈ cubicWitnessEnds e := by
  refine ⟨?_, fun h ↦ .inl ⟨x, e, rfl, rfl, h⟩⟩
  rintro (⟨x', e', hx, he, h⟩ | ⟨_, _, hx, _, -⟩)
  · cases hx; cases he; exact h
  · exact absurd hx Sum.inl_ne_inr

/-- Adjacency between `.inr e` and `.inl x` in `subcubicSimpleGraph`. -/
@[simp, grind =]
theorem subcubicSimpleGraph_adj_inr_inl (e : CubicWitnessEdge) (x : CubicWitnessVert) :
    subcubicSimpleGraph.Adj (.inr e) (.inl x) ↔ x ∈ cubicWitnessEnds e := by
  rw [subcubicSimpleGraph.adj_comm, subcubicSimpleGraph_adj_inl_inr]

/-- Left vertices are pairwise non-adjacent in `subcubicSimpleGraph`. -/
@[simp]
theorem subcubicSimpleGraph_not_adj_inl_inl (x y : CubicWitnessVert) :
    ¬ subcubicSimpleGraph.Adj (.inl x) (.inl y) := by
  rintro (⟨_, _, _, hy, -⟩ | ⟨_, _, hx, _, -⟩)
  exacts [Sum.inl_ne_inr hy, Sum.inl_ne_inr hx]

/-- Right vertices are pairwise non-adjacent in `subcubicSimpleGraph`. -/
@[simp]
theorem subcubicSimpleGraph_not_adj_inr_inr (e f : CubicWitnessEdge) :
    ¬ subcubicSimpleGraph.Adj (.inr e) (.inr f) := by
  rintro (⟨_, _, he, _, -⟩ | ⟨_, _, _, hf, -⟩)
  exacts [Sum.inr_ne_inl he, Sum.inr_ne_inl hf]

/-- The `25`-vertex `(3, 2)`-biregular simple connected bipartite multigraph `S(Q)`. -/
def subcubicCounterexampleGraph : Graph SubcubicVert (Sym2 SubcubicVert) :=
  Graph.ofSimpleGraph subcubicSimpleGraph

/-- Unfolding characterization of `subcubicCounterexampleGraph`. -/
theorem subcubicCounterexampleGraph_def :
    subcubicCounterexampleGraph = Graph.ofSimpleGraph subcubicSimpleGraph := (rfl)

/-- The vertex set of `subcubicCounterexampleGraph` is `Set.univ`. -/
@[simp, grind =]
theorem subcubicCounterexampleGraph_vertexSet : V(subcubicCounterexampleGraph) = Set.univ := (rfl)

/-- Adjacency characterization for `subcubicCounterexampleGraph`. -/
@[simp, grind =]
theorem subcubicCounterexampleGraph_adj_iff (u v : SubcubicVert) :
    subcubicCounterexampleGraph.Adj u v ↔ subcubicSimpleGraph.Adj u v :=
  Graph.ofSimpleGraph_adj_iff u v

/-- `subcubicCounterexampleGraph` is a simple multigraph. -/
theorem subcubicCounterexampleGraph_simple : subcubicCounterexampleGraph.Simple := by
  rw [subcubicCounterexampleGraph_def]
  exact { toLoopless := inferInstance, eq_of_isLink := fun _ _ _ _ he hf ↦ he.1.trans hf.1.symm }

/-- `Simple` instance for `subcubicCounterexampleGraph`. -/
instance instSimpleSubcubicCounterexampleGraph : subcubicCounterexampleGraph.Simple :=
  subcubicCounterexampleGraph_simple

/-- `Finite` instance for `E(subcubicCounterexampleGraph)`. -/
instance instFiniteEdgeSetSubcubicCounterexampleGraph : Finite E(subcubicCounterexampleGraph) :=
  (Set.toFinite E(subcubicCounterexampleGraph)).to_subtype

private lemma subcubicSimpleGraph_reachable_hub :
    ∀ u : SubcubicVert, subcubicSimpleGraph.Reachable (.inl (.inl 0)) u := by
  have hspoke : ∀ i : Fin 3, subcubicSimpleGraph.Reachable (.inl (.inl 0)) (.inr (.spoke i)) :=
    fun _ ↦ SimpleGraph.Adj.reachable (by simp [cubicWitnessEnds])
  have hv0 : ∀ i : Fin 3, subcubicSimpleGraph.Reachable (.inl (.inl 0)) (.inl (.inr (i, 0))) :=
    fun i ↦ (hspoke i).trans (SimpleGraph.Adj.reachable (by simp [cubicWitnessEnds]))
  have htri01 : ∀ i : Fin 3, subcubicSimpleGraph.Reachable (.inl (.inl 0)) (.inr (.tri01 i)) :=
    fun i ↦ (hv0 i).trans (SimpleGraph.Adj.reachable (by simp [cubicWitnessEnds]))
  have htri02 : ∀ i : Fin 3, subcubicSimpleGraph.Reachable (.inl (.inl 0)) (.inr (.tri02 i)) :=
    fun i ↦ (hv0 i).trans (SimpleGraph.Adj.reachable (by simp [cubicWitnessEnds]))
  have hv1 : ∀ i : Fin 3, subcubicSimpleGraph.Reachable (.inl (.inl 0)) (.inl (.inr (i, 1))) :=
    fun i ↦ (htri01 i).trans (SimpleGraph.Adj.reachable (by simp [cubicWitnessEnds]))
  have hv2 : ∀ i : Fin 3, subcubicSimpleGraph.Reachable (.inl (.inl 0)) (.inl (.inr (i, 2))) :=
    fun i ↦ (htri02 i).trans (SimpleGraph.Adj.reachable (by simp [cubicWitnessEnds]))
  rintro ((x | ⟨i, k⟩) | e)
  · fin_cases x; exact SimpleGraph.Reachable.refl _
  · fin_cases k; exacts [hv0 i, hv1 i, hv2 i]
  · rcases e with i | i | i | i
    exacts [hspoke i, htri01 i, htri02 i,
      (hv1 i).trans (SimpleGraph.Adj.reachable (by simp [cubicWitnessEnds]))]

/-- `subcubicCounterexampleGraph` is connected. -/
theorem subcubicCounterexampleGraph_connected : subcubicCounterexampleGraph.Connected := by
  have hreach : ∀ u v : SubcubicVert,
      subcubicSimpleGraph.Reachable u v → subcubicCounterexampleGraph.Reachable u v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => exact Graph.Reachable.refl (Set.mem_univ _)
    | @cons a b _ hab _ ih =>
      obtain ⟨e, he⟩ := (subcubicCounterexampleGraph_adj_iff a b).mpr hab
      exact he.reachable.trans ih
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨.inl (.inl 0), Set.mem_univ _⟩, fun u v _ _ ↦
    hreach u v ((subcubicSimpleGraph_reachable_hub u).symm.trans
      (subcubicSimpleGraph_reachable_hub v))⟩

/-- Left bipartition part of `subcubicCounterexampleGraph` (`10` vertices `.inl x`). -/
def subcubicLeftFinset : Finset V(subcubicCounterexampleGraph) :=
  Finset.univ.map ⟨fun x : CubicWitnessVert ↦ ⟨.inl x, Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩

/-- Right bipartition part of `subcubicCounterexampleGraph` (`15` vertices `.inr e`). -/
def subcubicRightFinset : Finset V(subcubicCounterexampleGraph) :=
  Finset.univ.map ⟨fun e : CubicWitnessEdge ↦ ⟨.inr e, Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)⟩

/-- Membership characterization for `subcubicLeftFinset`. -/
@[simp]
theorem mem_subcubicLeftFinset_iff (v : V(subcubicCounterexampleGraph)) :
    v ∈ subcubicLeftFinset ↔ ∃ x : CubicWitnessVert, v.1 = .inl x := by
  simp only [subcubicLeftFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ Subtype.ext_iff.trans eq_comm

/-- Membership characterization for `subcubicRightFinset`. -/
@[simp]
theorem mem_subcubicRightFinset_iff (v : V(subcubicCounterexampleGraph)) :
    v ∈ subcubicRightFinset ↔ ∃ e : CubicWitnessEdge, v.1 = .inr e := by
  simp only [subcubicRightFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ Subtype.ext_iff.trans eq_comm

/-- `subcubicCounterexampleGraph` is `(3, 2)`-biregular with bipartition
`(subcubicLeftFinset, subcubicRightFinset)`. -/
theorem isBiregularWith_subcubicCounterexampleGraph :
    IsBiregularWith subcubicCounterexampleGraph subcubicLeftFinset subcubicRightFinset 3 2 := by
  rw [isBiregularWith_def]
  refine ⟨⟨Finset.disjoint_left.mpr fun v hL hR ↦ ?_, fun v ↦ ?_, fun {_ x y} hxy ↦ ?_⟩,
    fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (mem_subcubicLeftFinset_iff v).mp hL
    obtain ⟨e, he⟩ := (mem_subcubicRightFinset_iff v).mp hR
    exact Sum.inl_ne_inr (hx.symm.trans he)
  · rcases v with ⟨vx | ex, _⟩
    exacts [.inl ((mem_subcubicLeftFinset_iff _).mpr ⟨vx, rfl⟩),
      .inr ((mem_subcubicRightFinset_iff _).mpr ⟨ex, rfl⟩)]
  · have hadj := (subcubicCounterexampleGraph_adj_iff x.1 y.1).mp hxy.adj
    rcases x with ⟨vx | ex, _⟩ <;> rcases y with ⟨vy | ey, _⟩
    · exact absurd hadj (subcubicSimpleGraph_not_adj_inl_inl vx vy)
    · exact .inl ⟨(mem_subcubicLeftFinset_iff _).mpr ⟨vx, rfl⟩,
        (mem_subcubicRightFinset_iff _).mpr ⟨ey, rfl⟩⟩
    · exact .inr ⟨(mem_subcubicRightFinset_iff _).mpr ⟨ex, rfl⟩,
        (mem_subcubicLeftFinset_iff _).mpr ⟨vy, rfl⟩⟩
    · exact absurd hadj (subcubicSimpleGraph_not_adj_inr_inr ex ey)
  · classical
    obtain ⟨x, hx⟩ := (mem_subcubicLeftFinset_iff v).mp hv
    rw [hx, subcubicCounterexampleGraph_def, Graph.degree_ofSimpleGraph,
      ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hns : subcubicSimpleGraph.neighborSet (.inl x) =
        Sum.inr '' ↑(Finset.univ.filter fun e : CubicWitnessEdge ↦ x ∈ cubicWitnessEnds e) := by
      ext u; cases u <;> simp
    rw [hns, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]
    exact card_filter_cubicWitnessEnds_vert x
  · classical
    obtain ⟨e, he⟩ := (mem_subcubicRightFinset_iff v).mp hv
    rw [he, subcubicCounterexampleGraph_def, Graph.degree_ofSimpleGraph,
      ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hns : subcubicSimpleGraph.neighborSet (.inr e) =
        Sum.inl '' ↑(Finset.univ.filter fun x : CubicWitnessVert ↦ x ∈ cubicWitnessEnds e) := by
      ext u; cases u <;> simp
    rw [hns, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
    exact card_filter_cubicWitnessEnds_edge e

/-- `subcubicCounterexampleGraph` is a `(3, 2)`-biregular bipartite graph. -/
theorem isBiregularBipartite_subcubicCounterexampleGraph :
    IsBiregularBipartite subcubicCounterexampleGraph 3 2 :=
  isBiregularWith_subcubicCounterexampleGraph.isBiregularBipartite

/-- The maximum degree of `subcubicCounterexampleGraph` is `3`. -/
theorem maxDegree_subcubicCounterexampleGraph : maxDegree subcubicCounterexampleGraph = 3 := by
  rw [isBiregularBipartite_subcubicCounterexampleGraph.maxDegree_eq
    ⟨.inl (.inl 0), Set.mem_univ _⟩ (by decide) (by decide)]; decide

/-- The minimum degree of `subcubicCounterexampleGraph` is `2`. -/
theorem minDegree_subcubicCounterexampleGraph : minDegree subcubicCounterexampleGraph = 2 := by
  rw [isBiregularBipartite_subcubicCounterexampleGraph.minDegree_eq
    ⟨.inl (.inl 0), Set.mem_univ _⟩ (by decide) (by decide)]; decide

private def branchTriFinset (i : Fin 3) : Finset CubicWitnessEdge :=
  {.tri01 i, .tri02 i, .tri12 i 0, .tri12 i 1}
private theorem card_branchTriFinset (i : Fin 3) : (branchTriFinset i).card = 4 := by
  fin_cases i <;> decide
private theorem mem_cubicWitnessEnds_of_branchTriFinset {i : Fin 3} {e : CubicWitnessEdge}
    (he : e ∈ branchTriFinset i) {x : CubicWitnessVert} (hx : x ∈ cubicWitnessEnds e) :
    x = .inr (i, 0) ∨ x = .inr (i, 1) ∨ x = .inr (i, 2) := by
  simp only [branchTriFinset, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [cubicWitnessEnds, Sym2.mem_iff] at hx <;> tauto

private theorem common_vert_of_branchTriFinset :
    ∀ (i : Fin 3) {e₁ e₂ : CubicWitnessEdge},
      e₁ ∈ branchTriFinset i → e₂ ∈ branchTriFinset i →
        ∃ k : Fin 3, .inr (i, k) ∈ cubicWitnessEnds e₁ ∧ .inr (i, k) ∈ cubicWitnessEnds e₂ := by
  intro i e₁ e₂ he₁ he₂
  fin_cases i <;>
    simp only [branchTriFinset, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂ <;>
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
    decide

/-- `subcubicCounterexampleGraph` fails `AlmostRegularMatchingProperty`: every maximum matching
leaves two distinct unsaturated vertices sharing a common neighbor. -/
theorem not_almostRegularMatchingProperty_subcubicCounterexampleGraph :
    ¬ AlmostRegularMatchingProperty subcubicCounterexampleGraph := by
  rw [not_almostRegularMatchingProperty_iff]
  intro M hM
  have hB := isBiregularWith_subcubicCounterexampleGraph
  have hhub_mem : (⟨.inl (.inl 0), Set.mem_univ _⟩ : V(subcubicCounterexampleGraph)) ∈
      subcubicLeftFinset := (mem_subcubicLeftFinset_iff _).mpr ⟨.inl 0, rfl⟩
  obtain ⟨ehub, hehubM, vhub, hehub_link⟩ :=
    Graph.mem_matchingSupport.mp
      (hB.mem_matchingSupport_left_of_isMaximumMatching (by decide) (by decide) hM hhub_mem)
  have hvhub_adj : subcubicSimpleGraph.Adj (.inl (.inl 0)) vhub :=
    (subcubicCounterexampleGraph_adj_iff _ _).mp hehub_link.adj
  obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin 3, vhub = .inr (.spoke i₀) := by
    cases vhub with
    | inl _ => exact absurd hvhub_adj (subcubicSimpleGraph_not_adj_inl_inl _ _)
    | inr e =>
      have hm : (.inl 0 : CubicWitnessVert) ∈ cubicWitnessEnds e := by simpa using hvhub_adj
      cases e with
      | spoke i₀ => exact ⟨i₀, rfl⟩
      | tri01 _ => simp [cubicWitnessEnds] at hm
      | tri02 _ => simp [cubicWitnessEnds] at hm
      | tri12 _ _ => simp [cubicWitnessEnds] at hm
  obtain ⟨i₁, i₂, hi₁₀, hi₂₀, hi₁₂⟩ :
      ∃ i₁ i₂ : Fin 3, i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ i₁ ≠ i₂ := by
    fin_cases i₀
    exacts [⟨1, 2, by decide, by decide, by decide⟩,
      ⟨0, 2, by decide, by decide, by decide⟩,
      ⟨0, 1, by decide, by decide, by decide⟩]
  have hbranch : ∀ i : Fin 3, i ≠ i₀ →
      (.inr (.spoke i) : SubcubicVert) ∉ unsaturatedVerts subcubicCounterexampleGraph M →
        ∃ u ∈ unsaturatedVerts subcubicCounterexampleGraph M,
          ∃ v ∈ unsaturatedVerts subcubicCounterexampleGraph M,
            u ≠ v ∧ HasCommonNeighbor subcubicCounterexampleGraph u v := by
    intro i hi₀ hspoke_sat
    have hex_spoke : ∃ es ∈ M, subcubicCounterexampleGraph.Inc es.1 (.inr (.spoke i)) := by
      by_contra hnot; exact hspoke_sat (mem_unsaturatedVerts_iff.mpr ⟨Set.mem_univ _, hnot⟩)
    obtain ⟨es, hesM, w_s, hes_link⟩ := hex_spoke
    have hws_adj : subcubicSimpleGraph.Adj (.inr (.spoke i)) w_s :=
      (subcubicCounterexampleGraph_adj_iff _ _).mp hes_link.adj
    have hws_eq : w_s = .inl (.inr (i, 0)) := by
      cases w_s with
      | inr _ => exact absurd hws_adj (subcubicSimpleGraph_not_adj_inr_inr _ _)
      | inl x =>
        have hx_mem : x ∈ cubicWitnessEnds (.spoke i) := by simpa using hws_adj
        rcases Sym2.mem_iff.mp hx_mem with rfl | rfl
        · have hes_hub : es = ehub :=
            hM.isMatching.eq_of_inc hesM hehubM hes_link.inc_right hehub_link.inc_left
          rw [hes_hub] at hes_link
          rcases subcubicCounterexampleGraph.eq_or_eq_of_isLink_of_isLink hes_link hehub_link with
            h | h
          · exact absurd h Sum.inr_ne_inl
          · cases h; exact absurd rfl hi₀
        · rfl
    rw [hws_eq] at hes_link
    classical
    let satTri := (branchTriFinset i).filter fun e : CubicWitnessEdge ↦
      (.inr e : SubcubicVert) ∉ unsaturatedVerts subcubicCounterexampleGraph M
    have hsat_le : satTri.card ≤ 2 := by
      have hex_partner : ∀ e : satTri,
          ∃ (b : Bool) (ef : E(subcubicCounterexampleGraph)), ef ∈ M ∧
            subcubicCounterexampleGraph.IsLink ef.1 (.inr e.1)
              (.inl (.inr (i, if b then 1 else 2))) := fun e ↦ by
        have hnot_u := (Finset.mem_filter.mp e.2).2
        have hex_ef : ∃ ef ∈ M, subcubicCounterexampleGraph.Inc ef.1 (.inr e.1) := by
          by_contra hnot; exact hnot_u (mem_unsaturatedVerts_iff.mpr ⟨Set.mem_univ _, hnot⟩)
        obtain ⟨ef, hefM, w_f, hef_link⟩ := hex_ef
        have hwf_adj : subcubicSimpleGraph.Adj (.inr e.1) w_f :=
          (subcubicCounterexampleGraph_adj_iff _ _).mp hef_link.adj
        cases w_f with
        | inr _ => exact absurd hwf_adj (subcubicSimpleGraph_not_adj_inr_inr _ _)
        | inl x =>
          have hx_ends : x ∈ cubicWitnessEnds e.1 := by simpa using hwf_adj
          rcases mem_cubicWitnessEnds_of_branchTriFinset (Finset.mem_filter.mp e.2).1 hx_ends with
            rfl | rfl | rfl
          · have hef_es : ef = es :=
              hM.isMatching.eq_of_inc hefM hesM hef_link.inc_right hes_link.inc_right
            rw [hef_es] at hef_link
            have he_mem : e.1 ∈ branchTriFinset i := (Finset.mem_filter.mp e.2).1
            rcases subcubicCounterexampleGraph.eq_or_eq_of_isLink_of_isLink hef_link hes_link with
              h | h
            · have he_eq : e.1 = .spoke i := Sum.inr_injective h
              rw [he_eq] at he_mem; simp [branchTriFinset] at he_mem
            · exact absurd h Sum.inr_ne_inl
          · exact ⟨true, ef, hefM, hef_link⟩
          · exact ⟨false, ef, hefM, hef_link⟩
      choose bFun efFun hefM hef_link using hex_partner
      have hb_inj : Function.Injective bFun := fun e₁ e₂ hb_eq ↦ by
        have hef_eq := hM.isMatching.eq_of_inc (hefM e₁) (hefM e₂)
          (hef_link e₁).inc_right (hb_eq ▸ (hef_link e₂).inc_right)
        rcases subcubicCounterexampleGraph.eq_or_eq_of_isLink_of_isLink
          (hef_eq ▸ hef_link e₁) (hef_link e₂) with h | h
        exacts [Subtype.ext (Sum.inr_injective h), absurd h Sum.inr_ne_inl]
      simpa using Fintype.card_le_of_injective bFun hb_inj
    let unsatTri := (branchTriFinset i).filter fun e : CubicWitnessEdge ↦
      (.inr e : SubcubicVert) ∈ unsaturatedVerts subcubicCounterexampleGraph M
    have hsum : unsatTri.card + satTri.card = (branchTriFinset i).card :=
      (branchTriFinset i).card_filter_add_card_filter_not _
    have hc := card_branchTriFinset i
    obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < unsatTri.card)
    obtain ⟨k, hk₁, hk₂⟩ := common_vert_of_branchTriFinset i
      (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
    exact ⟨.inr e₁, (Finset.mem_filter.mp he₁).2, .inr e₂, (Finset.mem_filter.mp he₂).2,
      fun h ↦ he₁₂ (Sum.inr_injective h), (hasCommonNeighbor_def _ _ _).mpr
        ⟨.inl (.inr (i, k)), by simp [hk₁], by simp [hk₂]⟩⟩
  by_cases hs₁ : (.inr (.spoke i₁) : SubcubicVert) ∈
      unsaturatedVerts subcubicCounterexampleGraph M
  · by_cases hs₂ : (.inr (.spoke i₂) : SubcubicVert) ∈
        unsaturatedVerts subcubicCounterexampleGraph M
    · exact ⟨.inr (.spoke i₁), hs₁, .inr (.spoke i₂), hs₂,
        fun h ↦ hi₁₂ (by cases h; rfl), (hasCommonNeighbor_def _ _ _).mpr
          ⟨.inl (.inl 0), by simp [cubicWitnessEnds], by simp [cubicWitnessEnds]⟩⟩
    · exact hbranch i₂ hi₂₀ hs₂
  · exact hbranch i₁ hi₁₀ hs₁

/-- There exists a finite, simple, connected, nonempty `(3, 2)`-biregular bipartite graph `G` with
`minDegree G = 2` and `maxDegree G = 3` failing `AlmostRegularMatchingProperty`. -/
theorem exists_subcubic_bipartite_not_almostRegularMatchingProperty :
    ∃ (G : Graph SubcubicVert (Sym2 SubcubicVert)),
      G.Simple ∧ G.Connected ∧ Finite V(G) ∧ Finite E(G) ∧ V(G).Nonempty ∧
        IsBiregularBipartite G 3 2 ∧ minDegree G = 2 ∧ maxDegree G = 3 ∧
        ¬ AlmostRegularMatchingProperty G :=
  ⟨subcubicCounterexampleGraph, subcubicCounterexampleGraph_simple,
    subcubicCounterexampleGraph_connected, inferInstance, inferInstance,
    ⟨.inl (.inl 0), Set.mem_univ _⟩, isBiregularBipartite_subcubicCounterexampleGraph,
    minDegree_subcubicCounterexampleGraph, maxDegree_subcubicCounterexampleGraph,
    not_almostRegularMatchingProperty_subcubicCounterexampleGraph⟩

end SubcubicGraphs

/-! ### Conjecture Statement and Unified Refutations -/

/-- The Mkrtchyan–Petrosyan–Vardanyan conjecture on maximum matchings in almost-regular graphs:
every finite nonempty loopless multigraph `G` satisfying `maxDegree G - minDegree G ≤ 1` contains a
maximum matching whose unsaturated vertices do not share a common neighbor. -/
def MkrtchyanPetrosyanVardanyanConjecture : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    G.Loopless → V(G).Nonempty → maxDegree G - minDegree G ≤ 1 →
      AlmostRegularMatchingProperty G

/-- Unfolding characterization of `MkrtchyanPetrosyanVardanyanConjecture`. -/
theorem mkrtchyanPetrosyanVardanyanConjecture_def :
    MkrtchyanPetrosyanVardanyanConjecture ↔
      ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
        G.Loopless → V(G).Nonempty → maxDegree G - minDegree G ≤ 1 →
          AlmostRegularMatchingProperty G :=
  Iff.rfl

private theorem transport_almost_regular_counterexample
    {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hne : V(G).Nonempty) {Δ : ℕ} (hmax : maxDegree G = Δ) (hmin : minDegree G = Δ - 1)
    (hnot : ¬ AlmostRegularMatchingProperty G) :
    ∃ (n m : ℕ) (G' : Graph (Fin n) (Fin m)),
      G'.Loopless ∧ V(G').Nonempty ∧ maxDegree G' = Δ ∧ minDegree G' = Δ - 1 ∧
        ¬ AlmostRegularMatchingProperty G' := by
  obtain ⟨n, m, G', -, -, ⟨f⟩⟩ := exists_iso_fin_graph G
  exact ⟨n, m, G', (iso_loopless_iff f).mp inferInstance, (iso_vertexSet_nonempty_iff f).mp hne,
    (iso_maxDegree_eq f).symm.trans hmax, (iso_minDegree_eq f).symm.trans hmin,
    mt (iso_almostRegularMatchingProperty_iff f).mpr hnot⟩

private theorem transport_regular_counterexample
    {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hne : V(G).Nonempty) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hnot : ¬ AlmostRegularMatchingProperty G) :
    ∃ (n m : ℕ) (G' : Graph (Fin n) (Fin m)),
      G'.Loopless ∧ V(G').Nonempty ∧ G'.IsRegularOfDegree d ∧
        ¬ AlmostRegularMatchingProperty G' := by
  obtain ⟨n, m, G', -, -, ⟨f⟩⟩ := exists_iso_fin_graph G
  exact ⟨n, m, G', (iso_loopless_iff f).mp inferInstance, (iso_vertexSet_nonempty_iff f).mp hne,
    (iso_isRegularOfDegree_iff f).mp hreg, mt (iso_almostRegularMatchingProperty_iff f).mpr hnot⟩

/-- For every `Δ ≥ 4`, there exists a finite nonempty loopless multigraph `G` with
`maxDegree G = Δ` and `minDegree G = Δ - 1` (`maxDegree G - minDegree G = 1`) that fails
`AlmostRegularMatchingProperty`. -/
theorem exists_almost_regular_counterexample_of_ge_four {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    ∃ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless ∧ V(G).Nonempty ∧ maxDegree G = Δ ∧ minDegree G = Δ - 1 ∧
        ¬ AlmostRegularMatchingProperty G := by
  rcases Nat.even_or_odd' Δ with ⟨r, rfl | rfl⟩
  · have hr2 : 2 ≤ r := by omega
    have hr1 : 1 ≤ r := by omega
    have hB := isBiregularWith_bipartiteGraph hr1
    have : (bipartiteGraph r).Loopless := hB.loopless
    have : Finite V(bipartiteGraph r) := hB.isBipartition.finite
    exact transport_almost_regular_counterexample (bipartiteGraph r)
      ⟨.inr (⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
      (maxDegree_bipartiteGraph hr1) (minDegree_bipartiteGraph hr1)
      (not_almostRegularMatchingProperty_bipartiteGraph hr2)
  · rcases eq_or_ne r 2 with rfl | hr2
    · exact transport_almost_regular_counterexample picouleauGraph ⟨.inl 0, by simp⟩
        maxDegree_picouleauGraph minDegree_picouleauGraph
        not_almostRegularMatchingProperty_picouleauGraph
    · have : (oddAlmostRegularGraph r).Loopless := oddAlmostRegularGraph_loopless r
      have : Finite V(oddAlmostRegularGraph r) := oddAlmostRegularGraph_finite_vertexSet r
      have : Finite E(oddAlmostRegularGraph r) := oddAlmostRegularGraph_finite_edgeSet r
      exact transport_almost_regular_counterexample (oddAlmostRegularGraph r) ⟨.inl 0, by simp⟩
        (maxDegree_oddAlmostRegularGraph (by omega)) (minDegree_oddAlmostRegularGraph (by omega))
        (not_almostRegularMatchingProperty_oddAlmostRegularGraph (by omega))

/-- Unpacked form of `exists_almost_regular_counterexample_of_ge_four`. -/
theorem exists_almost_regular_forall_isMaximumMatching_of_ge_four {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    ∃ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless ∧ V(G).Nonempty ∧ maxDegree G = Δ ∧ minDegree G = Δ - 1 ∧
        ∀ M : Set E(G), IsMaximumMatching G M →
          ∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M,
            u ≠ v ∧ HasCommonNeighbor G u v := by
  obtain ⟨n, m, G, hloop, hne, hmax, hmin, hnot⟩ :=
    exists_almost_regular_counterexample_of_ge_four hΔ
  exact ⟨n, m, G, hloop, hne, hmax, hmin, not_almostRegularMatchingProperty_iff.mp hnot⟩

/-- Sharp extension to `Δ ≥ 3` (including `Δ = 3`, `δ = 2` via `subcubicCounterexampleGraph`):
for every `Δ ≥ 3`, there exists a finite nonempty loopless multigraph `G` with `maxDegree G = Δ`
and `minDegree G = Δ - 1` failing `AlmostRegularMatchingProperty`. -/
theorem exists_almost_regular_counterexample_of_ge_three {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless ∧ V(G).Nonempty ∧ maxDegree G = Δ ∧ minDegree G = Δ - 1 ∧
        ¬ AlmostRegularMatchingProperty G := by
  rcases eq_or_ne Δ 3 with rfl | h3
  · exact transport_almost_regular_counterexample subcubicCounterexampleGraph
      ⟨.inl (.inl 0), Set.mem_univ _⟩ maxDegree_subcubicCounterexampleGraph
      minDegree_subcubicCounterexampleGraph
      not_almostRegularMatchingProperty_subcubicCounterexampleGraph
  · exact exists_almost_regular_counterexample_of_ge_four (by omega)

/-- Disproof of the Mkrtchyan–Petrosyan–Vardanyan conjecture. -/
theorem not_mkrtchyanPetrosyanVardanyanConjecture : ¬ MkrtchyanPetrosyanVardanyanConjecture := by
  rw [mkrtchyanPetrosyanVardanyanConjecture_def]; intro hconj
  obtain ⟨n, m, G, hloop, hne, hmax, hmin, hnot⟩ :=
    exists_almost_regular_counterexample_of_ge_four (Δ := 4) (by omega)
  exact hnot (hconj n m G hloop hne (by omega))

/-- For every `r ≥ 3`, there exists a finite nonempty loopless `(2 * r + 1)`-regular multigraph
failing `AlmostRegularMatchingProperty`. -/
theorem exists_odd_regular_counterexample_of_ge_three {r : ℕ} (hr : 3 ≤ r) :
    ∃ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless ∧ V(G).Nonempty ∧ G.IsRegularOfDegree (2 * r + 1) ∧
        ¬ AlmostRegularMatchingProperty G := by
  have : (oddRegularGraph r).Loopless := oddRegularGraph_loopless r
  have : Finite V(oddRegularGraph r) := oddRegularGraph_finite_vertexSet r
  have : Finite E(oddRegularGraph r) := oddRegularGraph_finite_edgeSet r
  exact transport_regular_counterexample (oddRegularGraph r) ⟨.inl 0, by simp⟩
    (isRegularOfDegree_oddRegularGraph r) (not_almostRegularMatchingProperty_oddRegularGraph hr)

/-- For every `d ≥ 7`, there exists a finite nonempty loopless `d`-regular multigraph `G` failing
`AlmostRegularMatchingProperty`. -/
theorem exists_regular_counterexample_of_ge_seven {d : ℕ} (hd : 7 ≤ d) :
    ∃ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless ∧ V(G).Nonempty ∧ G.IsRegularOfDegree d ∧
        ¬ AlmostRegularMatchingProperty G := by
  rcases Nat.even_or_odd' d with ⟨r, rfl | rfl⟩
  · rcases eq_or_ne r 4 with rfl | hr4
    · have : eightRegularGraph.Loopless := eightRegularGraph_loopless
      exact transport_regular_counterexample eightRegularGraph ⟨.inl 0, by simp⟩
        isRegularOfDegree_eightRegularGraph not_almostRegularMatchingProperty_eightRegularGraph
    · have : (evenRegularGraph r).Loopless := evenRegularGraph_loopless r
      exact transport_regular_counterexample (evenRegularGraph r) ⟨.inl 0, by simp⟩
        (isRegularOfDegree_evenRegularGraph (by omega))
        (not_almostRegularMatchingProperty_evenRegularGraph (by omega))
  · exact exists_odd_regular_counterexample_of_ge_three (by omega)

/-- Unpacked form of `exists_regular_counterexample_of_ge_seven`. -/
theorem exists_regular_forall_isMaximumMatching_of_ge_seven {d : ℕ} (hd : 7 ≤ d) :
    ∃ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless ∧ V(G).Nonempty ∧ G.IsRegularOfDegree d ∧
        ∀ M : Set E(G), IsMaximumMatching G M →
          ∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M,
            u ≠ v ∧ HasCommonNeighbor G u v := by
  obtain ⟨n, m, G, hloop, hne, hreg, hnot⟩ := exists_regular_counterexample_of_ge_seven hd
  exact ⟨n, m, G, hloop, hne, hreg, not_almostRegularMatchingProperty_iff.mp hnot⟩

end Papers.arxiv_1202_0681

end

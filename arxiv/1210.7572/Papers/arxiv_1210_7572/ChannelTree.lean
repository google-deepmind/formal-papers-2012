module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lily Briggs and Mukkai Krishnamoorthy,
   "Exploration of Network Scaling: Variations on Optimal Channel Networks", arXiv:1210.7572,
   https://arxiv.org/abs/1210.7572 (DOI: 10.1073/pnas.1313866110). Original preprint copyright
   (c) 2012 Lily Briggs and Mukkai Krishnamoorthy (retained under CC BY 3.0), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties.
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Channel Networks, Basin Invariants, Upstream Lengths, Energy, and Local Optimization

This module formalizes the foundational definitions, structural properties, recursive identities,
and local-search optimization theory for Optimal Channel Networks (OCNs) from Briggs and
Krishnamoorthy, *Exploration of Network Scaling: Variations on Optimal Channel Networks*
(`arXiv:1210.7572`), building on `PaperLib.Combinatorics.Digraph.RootedForest` and
`PaperLib.Combinatorics.Digraph.OutForest`:

1. **Channel network structure (`IsChannelNetwork`, `parent`)**:
   orientation of a spanning tree of an undirected host graph `G` directed toward a single sink
   `r` (`D.reverse.IsRootedTree ∧ D.IsSink r ∧ D.toSimpleGraphInclusive ≤ G`), together with
   reachability to `r`, unique outgoing links `parent D r x`, degree and arc-count formulas,
   existence on connected graphs, and graph isomorphism transport (`Iso.isChannelNetwork_iff`).
2. **Upstream partial order (`channelLE`, `channelLT`) and area (`area`)**:
   the basin order `x ≤ y` (`Relation.ReflTransGen D.Adj y x`), node area `area D x` counting
   nodes draining through `x`, strict monotonicity along arcs, source characterization, recursive
   child summation (`area_eq_sum_children_add_one`), cut-sum lower bound
   (`card_le_sum_area_of_forall_reflTransGen`), and isomorphism invariance (`Iso.area_eq`).
3. **Volume (`volume`), tree distance (`treeDist`), and mean upstream distance
   (`meanUpstreamDist`)**:
   subbasin volume `volume D x = ∑_{x < y} A_y`, recursive child identity
   (`volume_eq_sum_children`), path-distance identity (`volume_eq_sum_treeDist`), and the
   volume-scaling identity `V_x = A_x ⟨L_x⟩` (`volume_eq_area_mul_meanUpstreamDist`).
4. **Upstream length (`maxUpstreamLength`, `IsGreedyUpstreamStep`, `IsGreedyUpstreamPath`)**:
   maximum source-to-node distance via `D.reverse.vertexHeight`, greedy maximum-area upstream
   steps, existence of a greedy path from a source, and its bound by `maxUpstreamLength`.
5. **Energy (`energy`, `unitEnergy`), global optimality, and single-link rewiring**:
   weighted and unit-length channel energy `H_γ`, unit-exponent volume identity `H_1(s) = C_r`,
   zero-exponent link-length reduction, existence of global optimal channel networks on any finite
   connected graph (`exists_isOptimalChannelNetwork`), single-node rewiring (`rewireNode`) with
   exact acyclicity/tree-preservation criterion (`isChannelNetwork_rewireNode_iff`), and finite
   well-founded descent termination (`exists_localOptimalChannelNetwork_le`).
6. **Concrete `Fin 3` witnesses**:
   explicit verification on `SimpleGraph.pathGraph 3` and `⊤ : SimpleGraph (Fin 3)` of channel
   network validity, `area`, `volume`, `unitEnergy`, single-link rewiring, and optimality.

## Main declarations

- `Papers.arxiv_1210_7572.IsChannelNetwork`,
  `Papers.arxiv_1210_7572.Iso.isChannelNetwork_iff`,
  `Papers.arxiv_1210_7572.exists_isChannelNetwork_of_connected`,
  `Papers.arxiv_1210_7572.parent`, `Papers.arxiv_1210_7572.channelLE`,
  `Papers.arxiv_1210_7572.channelLT`,
  `Papers.arxiv_1210_7572.isPartialOrder_channelLE`
- `Papers.arxiv_1210_7572.children`, `Papers.arxiv_1210_7572.area`,
  `Papers.arxiv_1210_7572.area_eq_sum_children_add_one`,
  `Papers.arxiv_1210_7572.card_le_sum_area_of_forall_reflTransGen`,
  `Papers.arxiv_1210_7572.Iso.area_eq`
- `Papers.arxiv_1210_7572.volume`, `Papers.arxiv_1210_7572.volume_eq_sum_children`,
  `Papers.arxiv_1210_7572.treeDist`, `Papers.arxiv_1210_7572.volume_eq_sum_treeDist`,
  `Papers.arxiv_1210_7572.meanUpstreamDist`,
  `Papers.arxiv_1210_7572.volume_eq_area_mul_meanUpstreamDist`
- `Papers.arxiv_1210_7572.maxUpstreamLength`,
  `Papers.arxiv_1210_7572.IsGreedyUpstreamStep`,
  `Papers.arxiv_1210_7572.IsGreedyUpstreamPath`,
  `Papers.arxiv_1210_7572.exists_isSource_greedyUpstreamPath`,
  `Papers.arxiv_1210_7572.greedyPath_length_le_maxUpstreamLength`
- `Papers.arxiv_1210_7572.energy`, `Papers.arxiv_1210_7572.unitEnergy`,
  `Papers.arxiv_1210_7572.unitEnergy_one_eq_volume_root`,
  `Papers.arxiv_1210_7572.energy_zero_eq_sum_lengths`,
  `Papers.arxiv_1210_7572.unitEnergy_zero_eq_card_sub_one`,
  `Papers.arxiv_1210_7572.IsOptimalChannelNetwork`,
  `Papers.arxiv_1210_7572.exists_isOptimalChannelNetwork`,
  `Papers.arxiv_1210_7572.rewireNode`,
  `Papers.arxiv_1210_7572.isChannelNetwork_rewireNode_iff`,
  `Papers.arxiv_1210_7572.IsLocalOptimalChannelNetwork`,
  `Papers.arxiv_1210_7572.exists_localOptimalChannelNetwork_descent`,
  `Papers.arxiv_1210_7572.exists_localOptimalChannelNetwork_le`
- `Papers.arxiv_1210_7572.pathChannelThree`,
  `Papers.arxiv_1210_7572.pathGraphThree_channel_witness`,
  `Papers.arxiv_1210_7572.topFinThree_rewire_witness`

## Source correspondence

- `DefsandMeths.tex`:
  - Spanning tree directed toward outlet, partial order, and unique outgoing links:
    `IsChannelNetwork`, `parent`, `channelLE`, `channelLT`.
  - Equations `\label{eq:area}`, `\label{eq:volume}`, `\label{eq:recvol}`: `area`,
    `area_eq_sum_children_add_one`, `card_le_sum_area_of_forall_reflTransGen`, `volume`,
    `volume_eq_sum_children`, `treeDist`, `volume_eq_sum_treeDist`.
  - Greedy upstream length & farthest source: `maxUpstreamLength`, `IsGreedyUpstreamStep`,
    `IsGreedyUpstreamPath`, `exists_isSource_greedyUpstreamPath`,
    `greedyPath_length_le_maxUpstreamLength`.
  - Equation `\label{eq:energy}`, `γ = 1`/`γ = 0`, and Algorithm `\label{alg:mine}`: `energy`,
    `unitEnergy`, `unitEnergy_one_eq_volume_root`, `energy_zero_eq_sum_lengths`,
    `unitEnergy_zero_eq_card_sub_one`, `IsOptimalChannelNetwork`,
    `exists_isOptimalChannelNetwork`, `rewireNode`, `isChannelNetwork_rewireNode_iff`,
    `IsLocalOptimalChannelNetwork`, `exists_localOptimalChannelNetwork_le`.
- `Analytical_Results.tex` (Section 3.2):
  - Volume scaling `V_x = A_x \langle L_x \rangle`: `meanUpstreamDist`,
    `volume_eq_area_mul_meanUpstreamDist`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1210_7572

section Helpers

private lemma iso_reflTransGen_iff {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {u v : V} : ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · intro h
    have hmap : ∀ {x y : W}, ReflTransGen E.Adj x y →
        ReflTransGen D.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy; induction hxy with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
    simpa only [RelIso.symm_apply_apply] using hmap h
  · intro h; induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

private def reverseArrowWalk {V : Type*} {D : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → TauCeti.ArrowWalk D.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨(Digraph.reverse_adj D _ _).mpr e.down⟩).comp
      (reverseArrowWalk p)

private lemma length_reverseArrowWalk {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : (reverseArrowWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let s : TauCeti.ArrowWalk D.reverse.AdjHom y x :=
      (TauCeti.ArrowWalk.nil (Q := D.reverse.AdjHom) y).cons
        ⟨(Digraph.reverse_adj D y x).mpr e.down⟩
    have hcomp : (s.comp (reverseArrowWalk q)).length = s.length + (reverseArrowWalk q).length :=
      @Quiver.Path.length_comp V ⟨D.reverse.AdjHom⟩ y x s u (reverseArrowWalk q)
    change (s.comp (reverseArrowWalk q)).length = TauCeti.ArrowWalk.length q + 1
    rw [hcomp, ih]
    change 1 + TauCeti.ArrowWalk.length q = TauCeti.ArrowWalk.length q + 1
    omega

private lemma vertices_reverseArrowWalk {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (reverseArrowWalk p).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let e' : D.reverse.AdjHom y x := ⟨(Digraph.reverse_adj D y x).mpr e.down⟩
    change (((TauCeti.ArrowWalk.nil y).cons e').comp (reverseArrowWalk q)).vertices =
      (TauCeti.ArrowWalk.cons q e).vertices.reverse
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private lemma arrowWalk_reverse_subsingleton {V : Type*} {D : Digraph V}
    (h : D.reverse.IsOutForest) (u v : V) : Subsingleton (TauCeti.ArrowWalk D.AdjHom u v) := by
  refine ⟨fun p q ↦ ?_⟩
  have hr : reverseArrowWalk p = reverseArrowWalk q := h.eq_of_arrowWalk _ _
  have hpv : (reverseArrowWalk p).vertices = (reverseArrowWalk q).vertices :=
    congrArg (fun t ↦ TauCeti.ArrowWalk.vertices (Q := D.reverse.AdjHom) t) hr
  rw [vertices_reverseArrowWalk p, vertices_reverseArrowWalk q] at hpv
  exact TauCeti.ArrowWalk.vertices_injective (List.reverse_injective hpv)

private lemma reflTransGen_of_isTrail_of_adj {V : Type*} {F : Digraph V} (h : F.IsOutForest)
    {prev x y : V} (hpx : F.Adj prev x) (p : F.toSimpleGraphInclusive.Walk x y)
    (htrail : p.IsTrail) (hnot : s(prev, x) ∉ p.edges) : ReflTransGen F.Adj x y := by
  induction p generalizing prev with
  | nil => exact .refl
  | @cons u v w huv p' ih =>
    have hnodup := htrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hne : prev ≠ v := fun heq ↦ hnot.1 (by rw [heq, Sym2.eq_swap])
    have hfwd : F.Adj u v := huv.2.elim id fun hrev ↦ (hne (h.eq_of_adj_right hpx hrev)).elim
    exact ReflTransGen.head hfwd (ih hfwd ⟨hnodup.2⟩ hnodup.1)

end Helpers

section ChannelNetwork
variable {V : Type*}

/-- A digraph `D` is a channel network on an undirected graph `G` with outlet `r` if its arc
reversal `D.reverse` is a rooted tree, `r` is a sink of `D`, and every arc of `D` projects to an
edge of `G`. -/
def IsChannelNetwork (G : SimpleGraph V) (r : V) (D : Digraph V) : Prop :=
  D.reverse.IsRootedTree ∧ D.IsSink r ∧ D.toSimpleGraphInclusive ≤ G

/-- Definitional unfolding of `IsChannelNetwork`. -/
lemma isChannelNetwork_def (G : SimpleGraph V) (r : V) (D : Digraph V) :
    IsChannelNetwork G r D =
      (D.reverse.IsRootedTree ∧ D.IsSink r ∧ D.toSimpleGraphInclusive ≤ G) := rfl

/-- Characterization of `IsChannelNetwork`. -/
@[simp, grind =] theorem isChannelNetwork_iff {G : SimpleGraph V} {r : V} {D : Digraph V} :
    IsChannelNetwork G r D ↔
      D.reverse.IsRootedTree ∧ D.IsSink r ∧ D.toSimpleGraphInclusive ≤ G := .rfl

namespace IsChannelNetwork

/-- In a channel network `D`, `D.reverse` is a rooted tree. -/
theorem isRootedTree_reverse {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.reverse.IsRootedTree := h.1

/-- In a channel network `D` with outlet `r`, `r` is a sink. -/
theorem isSink_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.IsSink r := h.2.1

/-- The inclusive underlying simple graph of a channel network on `G` is a subgraph of `G`. -/
theorem toSimpleGraphInclusive_le {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.toSimpleGraphInclusive ≤ G := h.2.2

/-- In a channel network `D`, `D.reverse` is an out-forest. -/
theorem isOutForest_reverse {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.reverse.IsOutForest :=
  Digraph.isOutForest_iff.mpr
    ⟨h.1.isAcyclic, fun _ _ v h₁ h₂ ↦ (Digraph.isRootedTree_iff.mp h.1).2 v h₁ h₂⟩

/-- Every channel network is directed-acyclic. -/
theorem isAcyclic {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.IsAcyclic :=
  Digraph.isAcyclic_reverse_iff.mp h.isOutForest_reverse.isAcyclic

/-- Every channel network is asymmetric (`Digraph.IsOriented`). -/
theorem isOriented {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.IsOriented := h.isAcyclic.isOriented

/-- Every channel network is loopless (`Digraph.IsLoopless`). -/
theorem isLoopless {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.IsLoopless := h.isAcyclic.isLoopless

/-- Every directed arc of a channel network on `G` lies over an edge of `G`. -/
theorem adj_graph_of_adj {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) {u v : V} (huv : D.Adj u v) : G.Adj u v :=
  h.toSimpleGraphInclusive_le ⟨h.isLoopless.ne_of_adj huv, .inl huv⟩

/-- In a channel network, every vertex has at most one out-neighbor. -/
theorem outNeighborSet_subsingleton {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (x : V) : (D.outNeighborSet x).Subsingleton :=
  fun _ h₁ _ h₂ ↦ h.isOutForest_reverse.eq_of_adj_right h₁ h₂

/-- In a channel network, every vertex reaches the outlet `r` along directed arcs. -/
theorem reflTransGen_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (v : V) : ReflTransGen D.Adj v r := by
  obtain ⟨p, hp⟩ := h.1.isOrientedTree.connected_toSimpleGraphInclusive.exists_isPath r v
  cases p with
  | nil => exact .refl
  | @cons _ w _ hrw p' =>
    have hwr : D.reverse.Adj r w := hrw.2.elim id fun h' ↦ (h.isSink_root w h').elim
    have hnot : s(r, w) ∉ p'.edges := by
      have hnodup := hp.isTrail.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hrev := reflTransGen_of_isTrail_of_adj h.isOutForest_reverse hwr p' hp.isTrail.of_cons hnot
    exact Digraph.reflTransGen_reverse_iff.mp (.head hwr hrev)

/-- In a channel network, every non-outlet vertex has a unique out-neighbor. -/
theorem existsUnique_outNeighbor {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) {x : V} (hx : x ≠ r) : ∃! y : V, D.Adj x y := by
  cases h.reflTransGen_root x using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hx rfl).elim
  | head hxy _ => exact ⟨_, hxy, fun z hxz ↦ h.outNeighborSet_subsingleton x hxz hxy⟩

/-- Any sink of a channel network equals the outlet `r`. -/
theorem eq_root_of_isSink {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) {x : V} (hx : D.IsSink x) : x = r :=
  (hx.eq_of_reflTransGen (h.reflTransGen_root x)).symm

section Finite
variable [Fintype V]

/-- Every non-outlet vertex of a finite channel network has outdegree `1`. -/
theorem outDegree_eq_one_of_ne {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) {x : V} (hx : x ≠ r) : D.outDegree x = 1 := by
  obtain ⟨y, hy, hyu⟩ := h.existsUnique_outNeighbor hx
  rw [D.outDegree_def]
  have hset : D.outNeighborSet x = {y} := by
    ext z; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hxz ↦ hyu z hxz, fun hz ↦ hz ▸ hy⟩
  rw [hset, Set.ncard_singleton]

/-- The outlet `r` of a finite channel network has outdegree `0`. -/
theorem outDegree_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.outDegree r = 0 :=
  Digraph.isSink_iff_outDegree_eq_zero.mp h.isSink_root

/-- A finite channel network on `V` has `D.arcCount + 1 = Fintype.card V`. -/
theorem arcCount_add_one_eq_card {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : D.arcCount + 1 = Fintype.card V := by
  rw [← D.arcCount_reverse]; exact h.1.arcCount_add_one_eq_card

end Finite

end IsChannelNetwork

/-- Simple graph isomorphisms preserve and reflect channel networks via vertex transport. -/
theorem Iso.isChannelNetwork_iff {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {r : V} {D : Digraph V} :
    IsChannelNetwork G' (φ r) (D.mapEquiv φ.toEquiv) ↔ IsChannelNetwork G r D := by
  let e := φ.toEquiv
  let E := D.mapEquiv e
  have hrev : E.reverse = D.reverse.mapEquiv e := by
    ext x y; simp only [Digraph.reverse_adj, Digraph.mapEquiv_adj, E]
  have htree : E.reverse.IsRootedTree ↔ D.reverse.IsRootedTree := by
    rw [Digraph.isRootedTree_iff, Digraph.isRootedTree_iff,
      Digraph.isOrientedTree_iff, Digraph.isOrientedTree_iff, hrev]
    have hor : (D.reverse.mapEquiv e).IsOriented ↔ D.reverse.IsOriented :=
      (D.reverse.isoMapEquiv e).isOriented_iff.symm
    let hsg : (D.reverse.mapEquiv e).toSimpleGraphInclusive ≃g
        D.reverse.toSimpleGraphInclusive :=
      { toEquiv := e.symm
        map_rel_iff' := fun {a b} ↦ by
          simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.mapEquiv_adj,
            e.symm.injective.ne_iff] }
    have hsub : (∀ w, ((D.reverse.mapEquiv e).inNeighborSet w).Subsingleton) ↔
        (∀ v, (D.reverse.inNeighborSet v).Subsingleton) := by
      constructor
      · intro hw v u₁ hu₁ u₂ hu₂
        have h1 : e u₁ ∈ (D.reverse.mapEquiv e).inNeighborSet (e v) := by
          rw [Digraph.mem_inNeighborSet_iff, Digraph.mapEquiv_adj,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hu₁
        have h2 : e u₂ ∈ (D.reverse.mapEquiv e).inNeighborSet (e v) := by
          rw [Digraph.mem_inNeighborSet_iff, Digraph.mapEquiv_adj,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hu₂
        exact e.injective (hw (e v) h1 h2)
      · intro hv w x₁ hx₁ x₂ hx₂
        rw [Digraph.mem_inNeighborSet_iff, Digraph.mapEquiv_adj] at hx₁ hx₂
        exact e.symm.injective (hv (e.symm w) hx₁ hx₂)
    rw [hor, hsg.isTree_iff, hsub]
  have hsink : E.IsSink (φ r) ↔ D.IsSink r := (D.isoMapEquiv e).isSink_iff
  have hle : E.toSimpleGraphInclusive ≤ G' ↔ D.toSimpleGraphInclusive ≤ G := by
    constructor
    · intro h u v ⟨hne, hor⟩
      have h' : E.toSimpleGraphInclusive.Adj (φ u) (φ v) :=
        ⟨φ.injective.ne hne, hor.imp
          (fun huv ↦ (D.isoMapEquiv e).map_rel_iff.mpr huv)
          (fun hvu ↦ (D.isoMapEquiv e).map_rel_iff.mpr hvu)⟩
      exact φ.map_rel_iff.mp (h h')
    · intro h x y ⟨hne, hor⟩
      have h' : D.toSimpleGraphInclusive.Adj (φ.symm x) (φ.symm y) :=
        ⟨φ.symm.injective.ne hne, hor.imp
          (fun hxy ↦ (Digraph.mapEquiv_adj D e _ _).mp hxy)
          (fun hyx ↦ (Digraph.mapEquiv_adj D e _ _).mp hyx)⟩
      exact φ.symm.map_rel_iff.mp (h h')
  exact and_congr htree (and_congr hsink hle)

/-- Every connected graph `G` with root `r` admits at least one channel network (constructed by
directing every edge of a spanning tree toward `r` by decreasing distance to `r`). -/
theorem exists_isChannelNetwork_of_connected (G : SimpleGraph V) (hG : G.Connected) (r : V) :
    ∃ D : Digraph V, IsChannelNetwork G r D := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  let D : Digraph V := ⟨fun u v ↦ T.Adj u v ∧ T.dist r u = T.dist r v + 1⟩
  have hD_orient : D.IsOriented := fun u v ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by omega
  have hD_sg : D.toSimpleGraphInclusive = T := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1.symm), fun huv ↦ ⟨huv.ne, ?_⟩⟩
    rcases hT.dist_eq_dist_add_one_of_adj r huv with h1 | h2
    · exact .inl ⟨huv, h1⟩
    · exact .inr ⟨huv.symm, h2⟩
  have hD_rev_tree : D.reverse.IsRootedTree := by
    rw [Digraph.isRootedTree_iff, Digraph.isOrientedTree_iff,
      Digraph.isOriented_reverse_iff, Digraph.toSimpleGraphInclusive_reverse, hD_sg]
    refine ⟨⟨hD_orient, hT⟩, fun u v₁ hv₁ v₂ hv₂ ↦ ?_⟩
    rw [Digraph.mem_inNeighborSet_iff, Digraph.reverse_adj] at hv₁ hv₂
    obtain ⟨q, hq, hqlen⟩ := (hT.connected r u).exists_path_of_dist
    have hmem : ∀ {v : V} (hadj : T.Adj u v), T.dist r u = T.dist r v + 1 → v ∈ q.support := by
      intro v hadj hdist; by_contra hnot
      obtain ⟨p, hp, hplen⟩ := (hT.connected r v).exists_path_of_dist
      have hlen_eq : (q.concat hadj).length = p.length :=
        congrArg SimpleGraph.Walk.length
          ((hT.existsUnique_path r v).unique (hq.concat hnot hadj) hp)
      rw [SimpleGraph.Walk.length_concat, hqlen, hplen] at hlen_eq; omega
    exact (hT.isAcyclic.eq_penultimate_of_adj_end hq hv₁.1 (hmem hv₁.1 hv₁.2)).trans
      (hT.isAcyclic.eq_penultimate_of_adj_end hq hv₂.1 (hmem hv₂.1 hv₂.2)).symm
  have hD_sink : D.IsSink r := fun w ⟨_, hw⟩ ↦ by rw [SimpleGraph.dist_self] at hw; omega
  exact ⟨D, hD_rev_tree, hD_sink, hD_sg.le.trans hTG⟩

end ChannelNetwork

section Parent
variable {V : Type*} [Fintype V]

/-- The unique downstream parent of `x` in `D` when `x` has an outgoing arc, defaulting to the
outlet `r` when `x` has no outgoing arc. -/
noncomputable def parent (D : Digraph V) (r x : V) : V :=
  @dite V ((@Finset.filter V (fun y ↦ D.Adj x y) (Classical.decPred _) Finset.univ).Nonempty)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ r)

/-- Definitional unfolding of `parent`. -/
lemma parent_def (D : Digraph V) (r x : V) :
    parent D r x =
      @dite V ((@Finset.filter V (fun y ↦ D.Adj x y) (Classical.decPred _) Finset.univ).Nonempty)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ r) := rfl

/-- If `x` has at most one out-neighbor and `D.Adj x y`, then `parent D r x = y`. -/
theorem parent_eq_of_adj {D : Digraph V} {x : V} (hsub : (D.outNeighborSet x).Subsingleton)
    {r y : V} (hxy : D.Adj x y) : parent D r x = y := by
  classical
  rw [parent_def]
  have hne : (@Finset.filter V (fun z ↦ D.Adj x z) (Classical.decPred _) Finset.univ).Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩
  split_ifs
  exact hsub (Finset.mem_filter.mp hne.choose_spec).2 hxy

/-- If `x` is a sink in `D`, then `parent D r x = r`. -/
theorem parent_of_isSink {D : Digraph V} {r x : V} (hx : D.IsSink x) : parent D r x = r := by
  classical
  rw [parent_def]
  split_ifs with h
  · exact (hx h.choose (Finset.mem_filter.mp h.choose_spec).2).elim
  · rfl

/-- In a channel network, the outlet `r` has `parent D r r = r`. -/
theorem parent_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : parent D r r = r :=
  parent_of_isSink h.isSink_root

/-- Every non-outlet vertex `x` in a channel network has a directed arc to `parent D r x`. -/
theorem adj_parent {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) {x : V} (hx : x ≠ r) : D.Adj x (parent D r x) := by
  obtain ⟨y, hy, _⟩ := h.existsUnique_outNeighbor hx
  rwa [parent_eq_of_adj (h.outNeighborSet_subsingleton x) hy]

/-- In a channel network, `D.Adj x y` holds iff `x ≠ r` and `parent D r x = y`. -/
theorem adj_iff_ne_and_parent_eq {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) {x y : V} : D.Adj x y ↔ x ≠ r ∧ parent D r x = y :=
  ⟨fun hxy ↦ ⟨fun hx ↦ h.isSink_root y (hx ▸ hxy),
      parent_eq_of_adj (h.outNeighborSet_subsingleton x) hxy⟩,
    fun ⟨hx, hy⟩ ↦ hy ▸ adj_parent h hx⟩

/-- Every non-outlet vertex `x` in a channel network on `G` is adjacent to `parent D r x` in `G`.
-/
theorem graph_adj_parent {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) {x : V} (hx : x ≠ r) : G.Adj x (parent D r x) :=
  h.adj_graph_of_adj (adj_parent h hx)

end Parent

section ChannelOrder
variable {V : Type*}

/-- The basin partial order on nodes: `channelLE D x y` holds iff `x` lies on the directed path
from `y` to the outlet (i.e., `Relation.ReflTransGen D.Adj y x`). -/
def channelLE (D : Digraph V) (x y : V) : Prop := Relation.ReflTransGen D.Adj y x
/-- Definitional unfolding of `channelLE`. -/
lemma channelLE_def (D : Digraph V) (x y : V) :
    channelLE D x y = Relation.ReflTransGen D.Adj y x := rfl
@[simp, grind =] theorem channelLE_iff {D : Digraph V} {x y : V} :
    channelLE D x y ↔ Relation.ReflTransGen D.Adj y x := .rfl

/-- Strict upstream relation: `channelLT D x y` holds iff `y` is strictly upstream of `x`
(i.e., `Relation.TransGen D.Adj y x`). -/
def channelLT (D : Digraph V) (x y : V) : Prop := Relation.TransGen D.Adj y x
/-- Definitional unfolding of `channelLT`. -/
lemma channelLT_def (D : Digraph V) (x y : V) :
    channelLT D x y = Relation.TransGen D.Adj y x := rfl
@[simp, grind =] theorem channelLT_iff {D : Digraph V} {x y : V} :
    channelLT D x y ↔ Relation.TransGen D.Adj y x := .rfl

/-- `channelLE D` is reflexive. -/
theorem channelLE_refl (D : Digraph V) (x : V) : channelLE D x x := .refl
/-- `channelLE D` is transitive. -/
theorem channelLE_trans {D : Digraph V} {x y z : V}
    (hxy : channelLE D x y) (hyz : channelLE D y z) : channelLE D x z := hyz.trans hxy
/-- On an acyclic digraph `D`, `channelLE D` is antisymmetric. -/
theorem channelLE_antisymm {D : Digraph V} (h : D.IsAcyclic) {x y : V}
    (hxy : channelLE D x y) (hyx : channelLE D y x) : x = y :=
  h.eq_of_reflTransGen hyx hxy

/-- On an acyclic digraph `D`, `channelLE D` is a partial order. -/
theorem isPartialOrder_channelLE {D : Digraph V} (h : D.IsAcyclic) :
    IsPartialOrder V (channelLE D) where
  refl := channelLE_refl D
  trans _ _ _ := channelLE_trans
  antisymm _ _ := channelLE_antisymm h

/-- On an acyclic digraph `D`, `channelLT D x y` holds iff `x ≠ y` and `channelLE D x y`. -/
theorem channelLT_iff_ne_and_channelLE {D : Digraph V} (h : D.IsAcyclic) {x y : V} :
    channelLT D x y ↔ x ≠ y ∧ channelLE D x y := by
  refine ⟨fun hlt ↦ ⟨(h.ne_of_transGen hlt).symm, hlt.to_reflTransGen⟩, fun ⟨hne, hle⟩ ↦ ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hle with rfl | hlt
  · exact (hne rfl).elim
  · exact hlt

/-- In a channel network, the outlet `r` is the minimum element under `channelLE D`. -/
theorem channelLE_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (y : V) : channelLE D r y := h.reflTransGen_root y

end ChannelOrder

section Area
variable {V : Type*}

section BasicArea
variable [Fintype V]

/-- The finite set of direct upstream children `y` of `x` with `D.Adj y x`. -/
noncomputable def children (D : Digraph V) (x : V) : Finset V :=
  @Finset.filter V (fun y ↦ D.Adj y x) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `children`. -/
lemma children_def (D : Digraph V) (x : V) :
    children D x = @Finset.filter V (fun y ↦ D.Adj y x) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_children_iff {D : Digraph V} {x y : V} :
    y ∈ children D x ↔ D.Adj y x := by
  classical simp [children_def]

/-- The drainage area `A_x` of node `x` in `D`: the number of nodes `y` whose directed paths reach
`x`. -/
noncomputable def area (D : Digraph V) (x : V) : ℕ :=
  (@Finset.filter V (fun y ↦ Relation.ReflTransGen D.Adj y x) (Classical.decPred _)
    Finset.univ).card
/-- Definitional unfolding of `area`. -/
lemma area_def (D : Digraph V) (x : V) :
    area D x =
      (@Finset.filter V (fun y ↦ Relation.ReflTransGen D.Adj y x) (Classical.decPred _)
        Finset.univ).card := rfl

private noncomputable def upstreamCone (D : Digraph V) (z : V) : Finset V :=
  @Finset.filter V (fun y ↦ ReflTransGen D.Adj y z) (Classical.decPred _) Finset.univ
private lemma mem_upstreamCone_iff {D : Digraph V} {y z : V} :
    y ∈ upstreamCone D z ↔ ReflTransGen D.Adj y z := by
  classical simp [upstreamCone]

private lemma card_upstreamCone_eq_area (D : Digraph V) (z : V) :
    (upstreamCone D z).card = area D z := rfl

/-- Every node has area at least `1` (from itself). -/
theorem one_le_area (D : Digraph V) (x : V) : 1 ≤ area D x := by
  rw [← card_upstreamCone_eq_area]
  exact Finset.card_pos.mpr ⟨x, mem_upstreamCone_iff.mpr .refl⟩

/-- Every node has positive area. -/
theorem area_pos (D : Digraph V) (x : V) : 0 < area D x := one_le_area D x

/-- The area of any node is at most `Fintype.card V`. -/
theorem area_le_card (D : Digraph V) (x : V) : area D x ≤ Fintype.card V := by
  rw [← card_upstreamCone_eq_area]; exact Finset.card_le_univ _

/-- In a channel network, the outlet `r` has area equal to `Fintype.card V`. -/
theorem area_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : area D r = Fintype.card V := by
  rw [← card_upstreamCone_eq_area]
  have heq : upstreamCone D r = Finset.univ := by
    ext y; simp [mem_upstreamCone_iff, h.reflTransGen_root y]
  rw [heq, Finset.card_univ]

/-- Along any arc `D.Adj x y` in an acyclic digraph, `area D x < area D y`. -/
theorem area_lt_of_adj {D : Digraph V} (hacyc : D.IsAcyclic) {x y : V} (hxy : D.Adj x y) :
    area D x < area D y := by
  rw [← card_upstreamCone_eq_area, ← card_upstreamCone_eq_area]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset fun z hz ↦
    mem_upstreamCone_iff.mpr ((mem_upstreamCone_iff.mp hz).tail hxy)]
  exact ⟨y, mem_upstreamCone_iff.mpr .refl,
    fun hy ↦ hacyc y (TransGen.tail' (mem_upstreamCone_iff.mp hy) hxy)⟩

/-- In a loopless digraph, a node has area `1` iff it is a source (leaf upstream). -/
theorem area_eq_one_iff_isSource {D : Digraph V} (hloop : D.IsLoopless) (x : V) :
    area D x = 1 ↔ D.IsSource x := by
  rw [← card_upstreamCone_eq_area]
  have hxS : x ∈ upstreamCone D x := mem_upstreamCone_iff.mpr .refl
  constructor
  · intro h1 u hux
    have hu_eq : u = x :=
      Finset.card_le_one.mp h1.le u (mem_upstreamCone_iff.mpr (.single hux)) x hxS
    exact hloop x (hu_eq ▸ hux)
  · intro hsrc
    have hsub : upstreamCone D x = {x} := by
      ext y; simp only [mem_upstreamCone_iff, Finset.mem_singleton]
      exact ⟨fun hyx ↦ hsrc.eq_of_reflTransGen hyx, fun hy ↦ hy ▸ .refl⟩
    rw [hsub, Finset.card_singleton]

private lemma upstreamCone_disjoint {D : Digraph V} (h : D.reverse.IsOutForest) {c₁ c₂ x : V}
    (hc₁ : D.Adj c₁ x) (hc₂ : D.Adj c₂ x) (hne : c₁ ≠ c₂) :
    Disjoint (upstreamCone D c₁) (upstreamCone D c₂) := by
  refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have hy₁' := Digraph.reflTransGen_reverse_iff.mpr (mem_upstreamCone_iff.mp hy₁)
  have hy₂' := Digraph.reflTransGen_reverse_iff.mpr (mem_upstreamCone_iff.mp hy₂)
  rcases h.comparable_of_reflTransGen_right hy₁' hy₂' with h12 | h21
  · cases Digraph.reflTransGen_reverse_iff.mp h12 using
        Relation.ReflTransGen.head_induction_on with
    | refl => exact hne rfl
    | head h₂z hzc₁ _ =>
      rw [h.eq_of_adj_right h₂z hc₂] at hzc₁
      exact h.isAcyclic x (Digraph.transGen_reverse_iff.mpr (TransGen.tail' hzc₁ hc₁))
  · cases Digraph.reflTransGen_reverse_iff.mp h21 using
        Relation.ReflTransGen.head_induction_on with
    | refl => exact hne rfl
    | head h₁z hzc₂ _ =>
      rw [h.eq_of_adj_right h₁z hc₁] at hzc₂
      exact h.isAcyclic x (Digraph.transGen_reverse_iff.mpr (TransGen.tail' hzc₂ hc₂))

private lemma upstreamCone_partition [DecidableEq V] {D : Digraph V} (h : D.reverse.IsOutForest)
    (x : V) :
    ((children D x : Set V)).PairwiseDisjoint (upstreamCone D) ∧
      x ∉ (children D x).biUnion (upstreamCone D) ∧
      upstreamCone D x = insert x ((children D x).biUnion (upstreamCone D)) := by
  refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ upstreamCone_disjoint h
    (mem_children_iff.mp hc₁) (mem_children_iff.mp hc₂) hne, ?_, ?_⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    exact h.isAcyclic x (Digraph.transGen_reverse_iff.mpr
      (TransGen.tail' (mem_upstreamCone_iff.mp hxc) (mem_children_iff.mp hc)))
  · ext y
    simp only [mem_upstreamCone_iff, Finset.mem_insert, Finset.mem_biUnion, mem_children_iff]
    constructor
    · intro hyx
      rcases Relation.ReflTransGen.cases_tail hyx with rfl | ⟨c, hyc, hcx⟩
      · exact .inl rfl
      · exact .inr ⟨c, hcx, hyc⟩
    · rintro (rfl | ⟨c, hcx, hyc⟩)
      exacts [.refl, hyc.tail hcx]

/-- Recursive area identity: when `D.reverse` is an out-forest, `area D x` equals the sum of
`area D y` over the direct children `y ∈ children D x` plus `1`. -/
theorem area_eq_sum_children_add_one {D : Digraph V} (h : D.reverse.IsOutForest) (x : V) :
    area D x = (∑ y ∈ children D x, area D y) + 1 := by
  classical
  obtain ⟨hdisj, hx_not, hunion⟩ := upstreamCone_partition h x
  simp_rw [← card_upstreamCone_eq_area D]
  rw [hunion, Finset.card_insert_of_notMem hx_not, Finset.card_biUnion hdisj]

/-- Channel-network specialization of `area_eq_sum_children_add_one`. -/
theorem IsChannelNetwork.area_eq_sum_children_add_one {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (x : V) :
    area D x = (∑ y ∈ children D x, area D y) + 1 :=
  _root_.Papers.arxiv_1210_7572.area_eq_sum_children_add_one h.isOutForest_reverse x

/-- Cut-sum lower bound: if every vertex in `U` reaches at least one vertex in `S`, then
`U.card ≤ ∑ s ∈ S, area D s`. -/
theorem card_le_sum_area_of_forall_reflTransGen (D : Digraph V) (S U : Finset V)
    (hcov : ∀ u ∈ U, ∃ s ∈ S, Relation.ReflTransGen D.Adj u s) :
    U.card ≤ ∑ s ∈ S, area D s := by
  classical
  have hsub : U ⊆ S.biUnion (upstreamCone D) := fun u hu ↦
    let ⟨s, hs, hus⟩ := hcov u hu
    Finset.mem_biUnion.mpr ⟨s, hs, mem_upstreamCone_iff.mpr hus⟩
  calc U.card ≤ (S.biUnion (upstreamCone D)).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ S, (upstreamCone D s).card := Finset.card_biUnion_le
    _ = ∑ s ∈ S, area D s := rfl

end BasicArea

/-- Digraph isomorphisms preserve node areas. -/
theorem Iso.area_eq {W : Type*} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (x : V) : area E (φ x) = area D x := by
  classical
  rw [area_def, area_def]
  refine Finset.card_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ φ.symm.injective h) (fun z hz ↦ ?_)
  · have hzx : ReflTransGen D.Adj (φ.symm y) x := by
      rw [← iso_reflTransGen_iff φ, RelIso.apply_symm_apply]
      exact (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩
  · exact ⟨φ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (iso_reflTransGen_iff φ).mpr (Finset.mem_filter.mp hz).2⟩, φ.symm_apply_apply z⟩

end Area

section Volume
variable {V : Type*}

/-- The directed tree distance from `y` to `x` in `D` (length of a shortest directed walk from `y`
to `x`, defaulting to `0` when `x` is not reachable from `y`). -/
noncomputable def treeDist (D : Digraph V) (y x : V) : ℕ :=
  sInf {n : ℕ | ∃ p : TauCeti.ArrowWalk D.AdjHom y x, p.length = n}

/-- Definitional unfolding of `treeDist`. -/
lemma treeDist_def (D : Digraph V) (y x : V) :
    treeDist D y x = sInf {n : ℕ | ∃ p : TauCeti.ArrowWalk D.AdjHom y x, p.length = n} := rfl

/-- The tree distance from any vertex to itself is `0`. -/
@[simp] theorem treeDist_self (D : Digraph V) (x : V) : treeDist D x x = 0 := by
  rw [treeDist_def]
  exact Nat.sInf_eq_zero.mpr (.inl ⟨TauCeti.ArrowWalk.nil x, rfl⟩)

/-- When `D.reverse` is an out-forest, `treeDist D y x` equals the length of any directed walk
from `y` to `x`. -/
theorem treeDist_eq_length {D : Digraph V} (h : D.reverse.IsOutForest) {y x : V}
    (p : TauCeti.ArrowWalk D.AdjHom y x) : treeDist D y x = p.length := by
  have : Subsingleton (TauCeti.ArrowWalk D.AdjHom y x) := arrowWalk_reverse_subsingleton h y x
  have hset : {n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom y x, q.length = n} = {p.length} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨q, hq⟩ ↦ (Subsingleton.elim q p ▸ hq).symm, fun hn ↦ ⟨p, hn.symm⟩⟩
  rw [treeDist_def, hset, csInf_singleton]

/-- Appending an arc `(c, x)` to a directed path from `y` to `c` in a reverse out-forest increases
`treeDist` by `1`. -/
theorem treeDist_cons_eq_add_one {D : Digraph V} (h : D.reverse.IsOutForest) {y c x : V}
    (hyc : ReflTransGen D.Adj y c) (hcx : D.Adj c x) :
    treeDist D y x = treeDist D y c + 1 := by
  obtain ⟨p⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr hyc
  rw [treeDist_eq_length h p, treeDist_eq_length h (p.cons ⟨hcx⟩)]
  rfl

/-- Digraph isomorphisms preserve `treeDist`. -/
theorem Iso.treeDist_eq {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (y x : V) :
    treeDist E (φ y) (φ x) = treeDist D y x := by
  rw [treeDist_def, treeDist_def]
  congr 1; ext n; constructor
  · rintro ⟨p, rfl⟩
    let q : TauCeti.ArrowWalk D.AdjHom (φ.symm (φ y)) (φ.symm (φ x)) :=
      Digraph.Hom.mapArrowWalk φ.symm.toRelEmbedding.toRelHom p
    have hcast : ∀ {a₁ a₂ b₁ b₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (r : TauCeti.ArrowWalk D.AdjHom a₁ b₁), (ha ▸ hb ▸ r).length = r.length := by
      rintro a _ b _ rfl rfl _; rfl
    refine ⟨φ.symm_apply_apply y ▸ φ.symm_apply_apply x ▸ q, ?_⟩
    rw [hcast (φ.symm_apply_apply y) (φ.symm_apply_apply x) q]
    exact Digraph.Hom.length_mapArrowWalk φ.symm.toRelEmbedding.toRelHom p
  · rintro ⟨p, rfl⟩
    exact ⟨Digraph.Hom.mapArrowWalk φ.toRelEmbedding.toRelHom p,
      Digraph.Hom.length_mapArrowWalk φ.toRelEmbedding.toRelHom p⟩

section FiniteVolume
variable [Fintype V]

/-- The volume `C_x` of node `x` in `D`: the sum of `area D y` over all nodes `y` strictly
upstream of `x`. -/
noncomputable def volume (D : Digraph V) (x : V) : ℕ :=
  ∑ y ∈ @Finset.filter V (fun y ↦ Relation.TransGen D.Adj y x) (Classical.decPred _) Finset.univ,
    area D y

/-- Definitional unfolding of `volume`. -/
lemma volume_def (D : Digraph V) (x : V) :
    volume D x =
      ∑ y ∈ @Finset.filter V (fun y ↦ Relation.TransGen D.Adj y x) (Classical.decPred _)
        Finset.univ, area D y := rfl

/-- Recursive volume identity: when `D.reverse` is an out-forest,
`volume D x = ∑ y ∈ children D x, (volume D y + area D y)`. -/
theorem volume_eq_sum_children {D : Digraph V} (h : D.reverse.IsOutForest) (x : V) :
    volume D x = ∑ y ∈ children D x, (volume D y + area D y) := by
  classical
  let strictCone (z : V) : Finset V :=
    @Finset.filter V (fun y ↦ TransGen D.Adj y z) (Classical.decPred _) Finset.univ
  have hdisj := (upstreamCone_partition h x).1
  have hunion : strictCone x = (children D x).biUnion (upstreamCone D) := by
    ext y
    simp only [strictCone, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_upstreamCone_iff, mem_children_iff]
    exact ⟨fun hyx ↦ let ⟨c, hyc, hcx⟩ := TransGen.tail'_iff.mp hyx; ⟨c, hcx, hyc⟩,
      fun ⟨c, hcx, hyc⟩ ↦ TransGen.tail' hyc hcx⟩
  have hacyc : D.IsAcyclic := Digraph.isAcyclic_reverse_iff.mp h.isAcyclic
  have hcone_insert : ∀ c : V, upstreamCone D c = insert c (strictCone c) := by
    intro c; ext y
    simp only [mem_upstreamCone_iff, strictCone, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    rw [Relation.reflTransGen_iff_eq_or_transGen]
    exact or_congr_left eq_comm
  rw [volume_def]
  change ∑ y ∈ strictCone x, area D y = ∑ c ∈ children D x, (volume D c + area D c)
  rw [hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc_not_mem : c ∉ strictCone c := fun hc ↦ hacyc c (Finset.mem_filter.mp hc).2
  rw [hcone_insert c, Finset.sum_insert hc_not_mem, add_comm]
  rfl

/-- Channel-network specialization of `volume_eq_sum_children`. -/
theorem IsChannelNetwork.volume_eq_sum_children {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (x : V) :
    volume D x = ∑ y ∈ children D x, (volume D y + area D y) :=
  _root_.Papers.arxiv_1210_7572.volume_eq_sum_children h.isOutForest_reverse x

/-- Path-distance identity for volume: when `D.reverse` is an out-forest, `volume D x` equals the
sum of `treeDist D y x` over all nodes `y` with `ReflTransGen D.Adj y x`. -/
theorem volume_eq_sum_treeDist {D : Digraph V} (h : D.reverse.IsOutForest) (x : V) :
    volume D x =
      ∑ y ∈ @Finset.filter V (fun y ↦ Relation.ReflTransGen D.Adj y x) (Classical.decPred _)
        Finset.univ, treeDist D y x := by
  classical
  have haux : ∀ n : ℕ, ∀ z : V, area D z = n →
      volume D z = ∑ y ∈ upstreamCone D z, treeDist D y z := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz; subst hz
      have hacyc : D.IsAcyclic := Digraph.isAcyclic_reverse_iff.mp h.isAcyclic
      obtain ⟨hdisj, hz_not_mem, hunion⟩ := upstreamCone_partition h z
      rw [volume_eq_sum_children h z, hunion, Finset.sum_insert hz_not_mem, treeDist_self,
        zero_add, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hlt : area D c < area D z := area_lt_of_adj hacyc (mem_children_iff.mp hc)
      rw [ih (area D c) hlt c rfl, ← card_upstreamCone_eq_area D c, Finset.card_eq_sum_ones,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      exact (treeDist_cons_eq_add_one h (mem_upstreamCone_iff.mp hy)
        (mem_children_iff.mp hc)).symm
  exact haux (area D x) x rfl

/-- Channel-network specialization of `volume_eq_sum_treeDist`. -/
theorem IsChannelNetwork.volume_eq_sum_treeDist {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (x : V) :
    volume D x =
      ∑ y ∈ @Finset.filter V (fun y ↦ Relation.ReflTransGen D.Adj y x) (Classical.decPred _)
        Finset.univ, treeDist D y x :=
  _root_.Papers.arxiv_1210_7572.volume_eq_sum_treeDist h.isOutForest_reverse x

/-- Mean upstream distance `⟨L_x⟩` of nodes draining through `x`:
`(volume D x : ℝ) / (area D x : ℝ)`. Since `1 ≤ area D x`, the denominator is always positive. -/
noncomputable def meanUpstreamDist (D : Digraph V) (x : V) : ℝ :=
  (volume D x : ℝ) / (area D x : ℝ)

/-- Definitional unfolding of `meanUpstreamDist`. -/
lemma meanUpstreamDist_def (D : Digraph V) (x : V) :
    meanUpstreamDist D x = (volume D x : ℝ) / (area D x : ℝ) := rfl

/-- `meanUpstreamDist D x` is always nonnegative. -/
theorem meanUpstreamDist_nonneg (D : Digraph V) (x : V) : 0 ≤ meanUpstreamDist D x := by
  rw [meanUpstreamDist_def]; positivity

/-- Volume-area scaling identity `V_x = A_x ⟨L_x⟩`. -/
theorem volume_eq_area_mul_meanUpstreamDist (D : Digraph V) (x : V) :
    (volume D x : ℝ) = (area D x : ℝ) * meanUpstreamDist D x := by
  rw [meanUpstreamDist_def]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (area_pos D x).ne')).symm

/-- When `D.reverse` is an out-forest, `meanUpstreamDist D x` equals the average of
`treeDist D y x` over all nodes `y` draining through `x`. -/
theorem meanUpstreamDist_eq_sum_treeDist_div {D : Digraph V} (h : D.reverse.IsOutForest) (x : V) :
    meanUpstreamDist D x =
      (∑ y ∈ @Finset.filter V (fun y ↦ Relation.ReflTransGen D.Adj y x) (Classical.decPred _)
        Finset.univ, (treeDist D y x : ℝ)) / (area D x : ℝ) := by
  rw [meanUpstreamDist_def, volume_eq_sum_treeDist h x]; push_cast; rfl

end FiniteVolume
end Volume

section UpstreamLength
variable {V : Type*}

/-- Maximum upstream length at node `x`: the distance (in links) from `x` to the farthest
upstream source, defined via `D.reverse.vertexHeight x`. -/
noncomputable def maxUpstreamLength (D : Digraph V) (x : V) : ℕ := D.reverse.vertexHeight x

/-- Definitional unfolding of `maxUpstreamLength`. -/
lemma maxUpstreamLength_def (D : Digraph V) (x : V) :
    maxUpstreamLength D x = D.reverse.vertexHeight x := rfl

/-- In a finite acyclic digraph, `maxUpstreamLength D x = 0` iff `x` is a source. -/
theorem maxUpstreamLength_eq_zero_iff_isSource [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic)
    {x : V} : maxUpstreamLength D x = 0 ↔ D.IsSource x := by
  rw [maxUpstreamLength_def, Digraph.vertexHeight_eq_zero_iff_isSink hacyc.reverse,
    Digraph.isSink_reverse_iff]

/-- In a finite acyclic digraph, any directed walk from an upstream source `s` to `x` has length
at most `maxUpstreamLength D x`. -/
theorem length_le_maxUpstreamLength_of_isSource [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic)
    {s x : V} (hs : D.IsSource s) (p : TauCeti.ArrowWalk D.AdjHom s x) :
    p.length ≤ maxUpstreamLength D x := by
  rw [maxUpstreamLength_def, ← length_reverseArrowWalk p]
  exact Digraph.length_le_vertexHeight_of_isSink hacyc.reverse (Digraph.isSink_reverse_iff.mpr hs)
    (reverseArrowWalk p)

/-- In a finite acyclic digraph, `maxUpstreamLength D x` is attained by a directed walk from some
source `s` to `x`. -/
theorem exists_isSource_arrowWalk_length_eq_maxUpstreamLength [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (x : V) :
    ∃ (s : V) (p : TauCeti.ArrowWalk D.AdjHom s x),
      D.IsSource s ∧ p.length = maxUpstreamLength D x := by
  obtain ⟨s, q, hs, hq⟩ :=
    Digraph.exists_isSink_arrowWalk_length_eq_vertexHeight hacyc.reverse x
  let p : TauCeti.ArrowWalk D.AdjHom s x := reverseArrowWalk q
  exact ⟨s, p, Digraph.isSink_reverse_iff.mp hs, (length_reverseArrowWalk q).trans hq⟩

/-- Digraph isomorphisms preserve `maxUpstreamLength`. -/
theorem Iso.maxUpstreamLength_eq {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (x : V) : maxUpstreamLength E (φ x) = maxUpstreamLength D x := by
  let φ_rev : D.reverse.Iso E.reverse :=
    ⟨φ.toEquiv, fun {u v} ↦ by simp only [Digraph.reverse_adj]; exact φ.map_rel_iff⟩
  exact φ_rev.vertexHeight_eq x

section GreedyUpstream
variable [Fintype V]

/-- Stepping upstream from `x` to `y` is greedy if `D.Adj y x` and `y` maximizes `area` among all
direct upstream neighbors of `x`. -/
def IsGreedyUpstreamStep (D : Digraph V) (x y : V) : Prop :=
  D.Adj y x ∧ ∀ z : V, D.Adj z x → area D z ≤ area D y

/-- Definitional unfolding of `IsGreedyUpstreamStep`. -/
lemma isGreedyUpstreamStep_def (D : Digraph V) (x y : V) :
    IsGreedyUpstreamStep D x y = (D.Adj y x ∧ ∀ z : V, D.Adj z x → area D z ≤ area D y) := rfl

/-- Characterization of `IsGreedyUpstreamStep`. -/
@[grind =] theorem isGreedyUpstreamStep_iff {D : Digraph V} {x y : V} :
    IsGreedyUpstreamStep D x y ↔ D.Adj y x ∧ ∀ z : V, D.Adj z x → area D z ≤ area D y := .rfl

/-- A directed walk `p` from `s` to `x` is a greedy upstream path if `s` is a source and every
traversed arc `(u, v)` is a greedy upstream step from `v` to `u`. -/
def IsGreedyUpstreamPath (D : Digraph V) {s x : V} (p : TauCeti.ArrowWalk D.AdjHom s x) : Prop :=
  D.IsSource s ∧ ∀ a ∈ p.arrows, IsGreedyUpstreamStep D a.2.1 a.1

/-- Definitional unfolding of `IsGreedyUpstreamPath`. -/
lemma isGreedyUpstreamPath_def (D : Digraph V) {s x : V}
    (p : TauCeti.ArrowWalk D.AdjHom s x) :
    IsGreedyUpstreamPath D p =
      (D.IsSource s ∧ ∀ a ∈ p.arrows, IsGreedyUpstreamStep D a.2.1 a.1) := rfl

/-- Characterization of `IsGreedyUpstreamPath`. -/
@[grind =] theorem isGreedyUpstreamPath_iff {D : Digraph V} {s x : V}
    {p : TauCeti.ArrowWalk D.AdjHom s x} :
    IsGreedyUpstreamPath D p ↔
      D.IsSource s ∧ ∀ a ∈ p.arrows, IsGreedyUpstreamStep D a.2.1 a.1 := .rfl

/-- The source of a greedy upstream path is a source vertex of `D`. -/
theorem IsGreedyUpstreamPath.isSource {D : Digraph V} {s x : V}
    {p : TauCeti.ArrowWalk D.AdjHom s x} (hp : IsGreedyUpstreamPath D p) : D.IsSource s := hp.1

/-- Extending a greedy upstream path by a greedy upstream step yields a greedy upstream path. -/
theorem IsGreedyUpstreamPath.cons {D : Digraph V} {s y x : V}
    {p : TauCeti.ArrowWalk D.AdjHom s y} (hp : IsGreedyUpstreamPath D p)
    (hstep : IsGreedyUpstreamStep D x y) :
    IsGreedyUpstreamPath D (p.cons ⟨hstep.1⟩) := by
  refine ⟨hp.1, fun a ha ↦ ?_⟩
  rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
  exact ha.elim (hp.2 a) fun h ↦ h ▸ hstep

/-- In any finite acyclic digraph, every node `x` admits a greedy upstream path from some source
`s` to `x`. -/
theorem exists_isSource_greedyUpstreamPath {D : Digraph V} (hacyc : D.IsAcyclic) (x : V) :
    ∃ (s : V) (p : TauCeti.ArrowWalk D.AdjHom s x),
      D.IsSource s ∧ IsGreedyUpstreamPath D p := by
  classical
  have haux : ∀ n : ℕ, ∀ z : V, area D z = n →
      ∃ (s : V) (p : TauCeti.ArrowWalk D.AdjHom s z),
        D.IsSource s ∧ IsGreedyUpstreamPath D p := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz; subst hz
      by_cases hsrc : D.IsSource z
      · exact ⟨z, .nil z, hsrc, hsrc, fun _ ha ↦ by simp at ha⟩
      · have hne : (children D z).Nonempty := by
          rw [Digraph.isSource_iff] at hsrc; push Not at hsrc
          obtain ⟨y, hy⟩ := hsrc; exact ⟨y, mem_children_iff.mpr hy⟩
        obtain ⟨y, hy_mem, hy_max⟩ := (children D z).exists_max_image (area D) hne
        have hyz : D.Adj y z := mem_children_iff.mp hy_mem
        have hstep : IsGreedyUpstreamStep D z y :=
          ⟨hyz, fun u hu ↦ hy_max u (mem_children_iff.mpr hu)⟩
        obtain ⟨s, p, hs, hp⟩ := ih (area D y) (area_lt_of_adj hacyc hyz) y rfl
        exact ⟨s, p.cons ⟨hyz⟩, hs, hp.cons hstep⟩
  exact haux (area D x) x rfl

/-- The length of any greedy upstream path to `x` in a finite acyclic digraph is at most
`maxUpstreamLength D x`. -/
theorem greedyPath_length_le_maxUpstreamLength {D : Digraph V} (hacyc : D.IsAcyclic)
    {s x : V} {p : TauCeti.ArrowWalk D.AdjHom s x} (hp : IsGreedyUpstreamPath D p) :
    p.length ≤ maxUpstreamLength D x :=
  length_le_maxUpstreamLength_of_isSource hacyc hp.isSource p

end GreedyUpstream
end UpstreamLength

section EnergyAndOptimization
variable {V : Type*}

section Energy
variable [Fintype V]

/-- The channel network energy `H_γ(D)` with link-length weights `l`, exponent `γ`, and outlet
`r`: `∑ x ∈ univ.erase r, (area D x : ℝ) ^ γ * l x (parent D r x)`. -/
noncomputable def energy (l : V → V → ℝ) (γ : ℝ) (D : Digraph V) (r : V) : ℝ :=
  ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r,
    ((area D x : ℝ) ^ γ) * l x (parent D r x)

/-- Definitional unfolding of `energy`. -/
lemma energy_def (l : V → V → ℝ) (γ : ℝ) (D : Digraph V) (r : V) :
    energy l γ D r =
      ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r,
        ((area D x : ℝ) ^ γ) * l x (parent D r x) := rfl

/-- The unit-link-length channel network energy `∑ x ∈ univ.erase r, (area D x : ℝ) ^ γ`. -/
noncomputable def unitEnergy (γ : ℝ) (D : Digraph V) (r : V) : ℝ :=
  ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r, (area D x : ℝ) ^ γ

/-- Definitional unfolding of `unitEnergy`. -/
lemma unitEnergy_def (γ : ℝ) (D : Digraph V) (r : V) :
    unitEnergy γ D r =
      ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r, (area D x : ℝ) ^ γ := rfl

/-- Energy with unit link weights `l _ _ = 1` equals `unitEnergy`. -/
@[simp] theorem energy_unit_eq_unitEnergy (γ : ℝ) (D : Digraph V) (r : V) :
    energy (fun _ _ ↦ 1) γ D r = unitEnergy γ D r := by
  simp [energy_def, unitEnergy_def]

/-- When `γ = 1` and all links have unit length, the channel network energy equals the outlet
volume `C_r`. -/
theorem unitEnergy_one_eq_volume_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) : unitEnergy 1 D r = (volume D r : ℝ) := by
  classical
  rw [unitEnergy_def, volume_def]
  have hfilter :
      @Finset.filter V (fun y ↦ TransGen D.Adj y r) (Classical.decPred _) Finset.univ =
        @Finset.erase V (Classical.decEq V) Finset.univ r := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    refine ⟨fun hyr ↦ ⟨fun heq ↦ h.isAcyclic r (heq ▸ hyr), trivial⟩, fun ⟨hne, _⟩ ↦ ?_⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp (h.reflTransGen_root y) with rfl | htr
    · exact (hne rfl).elim
    · exact htr
  rw [hfilter]; push_cast
  exact Finset.sum_congr rfl fun x _ ↦ Real.rpow_one _

/-- When `γ = 0`, the channel network energy equals the sum of all link lengths. -/
theorem energy_zero_eq_sum_lengths (l : V → V → ℝ) (D : Digraph V) (r : V) :
    energy l 0 D r =
      ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r, l x (parent D r x) := by
  simp [energy_def]

/-- When `γ = 0` and all links have unit length, the channel network energy equals `|V| - 1`. -/
theorem unitEnergy_zero_eq_card_sub_one (D : Digraph V) (r : V) :
    unitEnergy 0 D r = (Fintype.card V : ℝ) - 1 := by
  classical
  rw [unitEnergy_def]
  simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (@Finset.erase V (Classical.decEq V) Finset.univ r).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [hcard, Nat.cast_sub hpos, Nat.cast_one]

/-- A channel network `D` on `(G, r)` is globally optimal for `(l, γ)` if it minimizes
`energy l γ D r` over all channel networks on `(G, r)`. -/
def IsOptimalChannelNetwork (G : SimpleGraph V) (r : V) (l : V → V → ℝ) (γ : ℝ)
    (D : Digraph V) : Prop :=
  IsChannelNetwork G r D ∧
    ∀ D' : Digraph V, IsChannelNetwork G r D' → energy l γ D r ≤ energy l γ D' r
/-- Definitional unfolding of `IsOptimalChannelNetwork`. -/
lemma isOptimalChannelNetwork_def (G : SimpleGraph V) (r : V) (l : V → V → ℝ) (γ : ℝ)
    (D : Digraph V) :
    IsOptimalChannelNetwork G r l γ D =
      (IsChannelNetwork G r D ∧
        ∀ D' : Digraph V, IsChannelNetwork G r D' → energy l γ D r ≤ energy l γ D' r) := rfl
@[grind =] theorem isOptimalChannelNetwork_iff {G : SimpleGraph V} {r : V} {l : V → V → ℝ}
    {γ : ℝ} {D : Digraph V} :
    IsOptimalChannelNetwork G r l γ D ↔
      IsChannelNetwork G r D ∧
        ∀ D' : Digraph V, IsChannelNetwork G r D' → energy l γ D r ≤ energy l γ D' r := .rfl

/-- Every finite connected graph `G` with outlet `r`, link lengths `l`, and exponent `γ` admits a
globally optimal channel network. -/
theorem exists_isOptimalChannelNetwork (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (l : V → V → ℝ) (γ : ℝ) : ∃ D : Digraph V, IsOptimalChannelNetwork G r l γ D := by
  classical
  have : Finite (Digraph V) :=
    Finite.of_injective (fun D : Digraph V ↦ D.Adj) fun _ _ h ↦ Digraph.ext h
  let _ : Fintype (Digraph V) := Fintype.ofFinite (Digraph V)
  let S : Finset (Digraph V) := Finset.univ.filter (IsChannelNetwork G r)
  have hS : S.Nonempty :=
    let ⟨D₀, hD₀⟩ := exists_isChannelNetwork_of_connected G hG r
    ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_univ D₀, hD₀⟩⟩
  obtain ⟨D, hD, hmin⟩ := S.exists_min_image (fun D ↦ energy l γ D r) hS
  exact ⟨D, (Finset.mem_filter.mp hD).2,
    fun D' hD' ↦ hmin D' (Finset.mem_filter.mpr ⟨Finset.mem_univ D', hD'⟩)⟩

end Energy

section RewireAndAlgorithm1

/-- Redirect node `i`'s outgoing arc to target `v`, leaving all other vertices' outgoing arcs
unchanged. -/
def rewireNode (D : Digraph V) (i v : V) : Digraph V where
  Adj a b := @ite Prop (a = i) (Classical.propDecidable _) (b = v) (D.Adj a b)
/-- Definitional unfolding of `rewireNode`. -/
lemma rewireNode_def (D : Digraph V) (i v : V) :
    rewireNode D i v =
      ⟨fun a b ↦ @ite Prop (a = i) (Classical.propDecidable _) (b = v) (D.Adj a b)⟩ := rfl
@[simp, grind =] theorem rewireNode_adj (D : Digraph V) (i v a b : V) :
    (rewireNode D i v).Adj a b ↔ (a = i ∧ b = v) ∨ (a ≠ i ∧ D.Adj a b) := by
  by_cases ha : a = i <;> simp [rewireNode, ha]
/-- Adjacency from the rewired node `i` holds iff the target equals `v`. -/
theorem rewireNode_adj_self (D : Digraph V) (i v b : V) :
    (rewireNode D i v).Adj i b ↔ b = v := by simp
/-- Rewiring node `i` preserves all outgoing arcs from vertices `a ≠ i`. -/
theorem rewireNode_adj_of_ne (D : Digraph V) {i a : V} (v b : V) (ha : a ≠ i) :
    (rewireNode D i v).Adj a b ↔ D.Adj a b := by simp [ha]

private lemma transGen_rewire_to_target {D : Digraph V} (hacyc : D.IsAcyclic) {i v x : V}
    (hx : TransGen D.Adj x i) : TransGen (rewireNode D i v).Adj x i := by
  induction hx using Relation.TransGen.head_induction_on with
  | single hai =>
    exact .single ((rewireNode_adj_of_ne D v i (hacyc.isLoopless.ne_of_adj hai)).mpr hai)
  | @head a b hab hbi ih =>
    exact .head ((rewireNode_adj_of_ne D v b (hacyc.ne_of_transGen (.head hab hbi))).mpr hab) ih

private lemma reflTransGen_of_rewire_avoid {D : Digraph V} {i v x y : V}
    (hxy : ReflTransGen D.Adj x y) (hnot : ¬ ReflTransGen D.Adj x i) :
    ReflTransGen (rewireNode D i v).Adj x y := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hby ih =>
    have hne : a ≠ i := fun heq ↦ hnot (heq ▸ .refl)
    exact .head ((rewireNode_adj_of_ne D v b hne).mpr hab)
      (ih fun hbi ↦ hnot (.head hab hbi))

private lemma reflTransGen_rewire_of_transGen {D : Digraph V} {i v x : V}
    (h : TransGen (rewireNode D i v).Adj x i) : ReflTransGen D.Adj x i := by
  induction h using Relation.TransGen.head_induction_on with
  | @single a hai =>
    by_cases ha : a = i
    · exact ha ▸ .refl
    · exact .single ((rewireNode_adj_of_ne D v i ha).mp hai)
  | @head a b hab hbi ih =>
    by_cases ha : a = i
    · exact ha ▸ .refl
    · exact .head ((rewireNode_adj_of_ne D v b ha).mp hab) ih

/-- Single-link rewiring criterion: if `D` is a channel network on `(G, r)` and `i ≠ r`, then
`rewireNode D i v` is a channel network on `(G, r)` iff `G.Adj i v` and `i` does not lie on the
path from `v` to `r` in `D` (`¬ Relation.ReflTransGen D.Adj v i`). -/
theorem isChannelNetwork_rewireNode_iff {G : SimpleGraph V} {r i v : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (hi : i ≠ r) :
    IsChannelNetwork G r (rewireNode D i v) ↔ G.Adj i v ∧ ¬ Relation.ReflTransGen D.Adj v i := by
  let D' := rewireNode D i v
  constructor
  · intro h'
    have hiv : D'.Adj i v := (rewireNode_adj_self D i v v).mpr rfl
    refine ⟨h'.adj_graph_of_adj hiv, fun hvi ↦ ?_⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvi with rfl | htr
    · exact h'.isLoopless i hiv
    · exact h'.isAcyclic i (.head hiv (transGen_rewire_to_target h.isAcyclic htr))
  · rintro ⟨hGiv, hnvi⟩
    have hsink : D'.IsSink r := fun w hrw ↦
      h.isSink_root w ((rewireNode_adj_of_ne D v w hi.symm).mp hrw)
    have hle : D'.toSimpleGraphInclusive ≤ G := by
      rintro a b ⟨_, hab | hba⟩
      · rcases (rewireNode_adj D i v a b).mp hab with ⟨rfl, rfl⟩ | ⟨_, hDab⟩
        exacts [hGiv, h.adj_graph_of_adj hDab]
      · rcases (rewireNode_adj D i v b a).mp hba with ⟨rfl, rfl⟩ | ⟨_, hDba⟩
        exacts [hGiv.symm, (h.adj_graph_of_adj hDba).symm]
    have hacyc : D'.IsAcyclic := by
      intro x hxx
      have hsub : ∀ {a b : V}, TransGen D'.Adj a b →
          TransGen D.Adj a b ∨ (ReflTransGen D'.Adj a i ∧ TransGen D'.Adj i b) := by
        intro a b hab; induction hab with
        | single hadj =>
          by_cases ha : a = i
          · exact .inr ⟨ha ▸ .refl, ha ▸ .single hadj⟩
          · exact .inl (.single ((rewireNode_adj_of_ne D v _ ha).mp hadj))
        | @tail c d hcd hdb ih =>
          rcases ih with hcdD | ⟨hci, hid⟩
          · by_cases hc : c = i
            · subst hc
              exact .inr ⟨(transGen_rewire_to_target h.isAcyclic hcdD).to_reflTransGen,
                .single hdb⟩
            · exact .inl (hcdD.tail ((rewireNode_adj_of_ne D v d hc).mp hdb))
          · exact .inr ⟨hci, hid.tail hdb⟩
      rcases hsub hxx with hxxD | ⟨hxi, hix⟩
      · exact h.isAcyclic x hxxD
      · have hii : TransGen D'.Adj i i := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxi with rfl | hxi_tr
          · exact hix
          · exact hix.trans hxi_tr
        obtain ⟨w, hiw, hwi⟩ := Relation.TransGen.head'_iff.mp hii
        have hwv : w = v := (rewireNode_adj_self D i v w).mp hiw
        subst hwv
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwi with rfl | hvi_tr
        · exact hnvi .refl
        · exact hnvi (reflTransGen_rewire_of_transGen hvi_tr)
    have hsub_out : ∀ a : V, (D'.outNeighborSet a).Subsingleton := by
      intro a b₁ hb₁ b₂ hb₂
      rw [Digraph.mem_outNeighborSet_iff] at hb₁ hb₂
      by_cases ha : a = i
      · subst ha
        exact ((rewireNode_adj_self D a v b₁).mp hb₁).trans
          ((rewireNode_adj_self D a v b₂).mp hb₂).symm
      · exact h.outNeighborSet_subsingleton a
          ((rewireNode_adj_of_ne D v b₁ ha).mp hb₁) ((rewireNode_adj_of_ne D v b₂ ha).mp hb₂)
    have hout : D'.reverse.IsOutForest := Digraph.isOutForest_iff.mpr
      ⟨Digraph.isAcyclic_reverse_iff.mpr hacyc, fun _ _ a h₁ h₂ ↦ hsub_out a h₁ h₂⟩
    have hreach : ∀ w : V, ReflTransGen D'.Adj w r := by
      have hir : ReflTransGen D'.Adj i r :=
        .head ((rewireNode_adj_self D i v v).mpr rfl)
          (reflTransGen_of_rewire_avoid (h.reflTransGen_root v) hnvi)
      intro w; by_cases hwi : ReflTransGen D.Adj w i
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwi with rfl | hwi_tr
        · exact hir
        · exact (transGen_rewire_to_target h.isAcyclic hwi_tr).to_reflTransGen.trans hir
      · exact reflTransGen_of_rewire_avoid (h.reflTransGen_root w) hwi
    have hconn : D'.reverse.toSimpleGraphInclusive.Connected := by
      rw [Digraph.toSimpleGraphInclusive_reverse]
      have : Nonempty V := ⟨r⟩
      exact ⟨fun u v ↦ (Digraph.reflTransGen_imp_reachable (hreach u)).trans
        (Digraph.reflTransGen_imp_reachable (hreach v)).symm⟩
    have htree : D'.reverse.IsRootedTree := by
      rw [Digraph.isRootedTree_iff, Digraph.isOrientedTree_iff, SimpleGraph.isTree_iff]
      exact ⟨⟨hout.isOriented, hconn, hout.isAcyclic_toSimpleGraphInclusive⟩, hsub_out⟩
    exact ⟨htree, hsink, hle⟩

section LocalOptimum
variable [Fintype V]

/-- A channel network `D` on `(G, r)` is locally optimal for `(l, γ)` if no valid single-node
rewiring `rewireNode D i v` strictly decreases `energy l γ D r`. -/
def IsLocalOptimalChannelNetwork (G : SimpleGraph V) (r : V) (l : V → V → ℝ) (γ : ℝ)
    (D : Digraph V) : Prop :=
  IsChannelNetwork G r D ∧
    ∀ i v : V, IsChannelNetwork G r (rewireNode D i v) →
      energy l γ D r ≤ energy l γ (rewireNode D i v) r
/-- Definitional unfolding of `IsLocalOptimalChannelNetwork`. -/
lemma isLocalOptimalChannelNetwork_def (G : SimpleGraph V) (r : V) (l : V → V → ℝ) (γ : ℝ)
    (D : Digraph V) :
    IsLocalOptimalChannelNetwork G r l γ D =
      (IsChannelNetwork G r D ∧
        ∀ i v : V, IsChannelNetwork G r (rewireNode D i v) →
          energy l γ D r ≤ energy l γ (rewireNode D i v) r) := rfl
@[grind =] theorem isLocalOptimalChannelNetwork_iff {G : SimpleGraph V} {r : V}
    {l : V → V → ℝ} {γ : ℝ} {D : Digraph V} :
    IsLocalOptimalChannelNetwork G r l γ D ↔
      IsChannelNetwork G r D ∧
        ∀ i v : V, IsChannelNetwork G r (rewireNode D i v) →
          energy l γ D r ≤ energy l γ (rewireNode D i v) r := .rfl

/-- Every globally optimal channel network is locally optimal. -/
theorem IsOptimalChannelNetwork.isLocalOptimalChannelNetwork {G : SimpleGraph V} {r : V}
    {l : V → V → ℝ} {γ : ℝ} {D : Digraph V} (h : IsOptimalChannelNetwork G r l γ D) :
    IsLocalOptimalChannelNetwork G r l γ D := ⟨h.1, fun i v hiv ↦ h.2 (rewireNode D i v) hiv⟩

/-- Equivalence between `IsLocalOptimalChannelNetwork` and non-decreasing energy under all
acyclic rewiring moves `G.Adj i v ∧ ¬ ReflTransGen D.Adj v i` for `i ≠ r`. -/
theorem isLocalOptimalChannelNetwork_iff_rewire {G : SimpleGraph V} {r : V} {l : V → V → ℝ}
    {γ : ℝ} {D : Digraph V} (h : IsChannelNetwork G r D) :
    IsLocalOptimalChannelNetwork G r l γ D ↔
      ∀ i v : V, i ≠ r → G.Adj i v → ¬ Relation.ReflTransGen D.Adj v i →
        energy l γ D r ≤ energy l γ (rewireNode D i v) r := by
  rw [isLocalOptimalChannelNetwork_iff, and_iff_right h]
  refine ⟨fun hloc i v hi hGiv hnvi ↦ hloc i v ((isChannelNetwork_rewireNode_iff h hi).mpr
    ⟨hGiv, hnvi⟩), fun hloc i v hiv ↦ ?_⟩
  have hi : i ≠ r := fun heq ↦ hiv.isSink_root v (heq ▸ (rewireNode_adj_self D i v v).mpr rfl)
  obtain ⟨hGiv, hnvi⟩ := (isChannelNetwork_rewireNode_iff h hi).mp hiv
  exact hloc i v hi hGiv hnvi

/-- Single valid energy-decreasing rewiring step (`D' = rewireNode D i v` with
`IsChannelNetwork G r D'` and `energy l γ D' r < energy l γ D r`). -/
def IsRewireImproveStep (G : SimpleGraph V) (r : V) (l : V → V → ℝ) (γ : ℝ)
    (D D' : Digraph V) : Prop :=
  IsChannelNetwork G r D' ∧ (∃ i v : V, D' = rewireNode D i v) ∧ energy l γ D' r < energy l γ D r
/-- Definitional unfolding of `IsRewireImproveStep`. -/
lemma isRewireImproveStep_def (G : SimpleGraph V) (r : V) (l : V → V → ℝ) (γ : ℝ)
    (D D' : Digraph V) :
    IsRewireImproveStep G r l γ D D' =
      (IsChannelNetwork G r D' ∧ (∃ i v : V, D' = rewireNode D i v) ∧
        energy l γ D' r < energy l γ D r) := rfl

/-- Finite-descent termination for the single-link rewiring algorithm: starting from any channel
network `D₀`, repeated valid energy-decreasing single-node rewirings reach a locally optimal
channel network `D` with `energy l γ D r ≤ energy l γ D₀ r`. -/
theorem exists_localOptimalChannelNetwork_descent {G : SimpleGraph V} {r : V} {l : V → V → ℝ}
    {γ : ℝ} {D₀ : Digraph V} (h₀ : IsChannelNetwork G r D₀) :
    ∃ D : Digraph V, Relation.ReflTransGen (IsRewireImproveStep G r l γ) D₀ D ∧
      IsLocalOptimalChannelNetwork G r l γ D ∧ energy l γ D r ≤ energy l γ D₀ r := by
  classical
  have : Finite (Digraph V) :=
    Finite.of_injective (fun D : Digraph V ↦ D.Adj) fun _ _ h ↦ Digraph.ext h
  let R : Digraph V → Digraph V → Prop := fun B A ↦ IsRewireImproveStep G r l γ A B
  have hlt_trans : ∀ {A B : Digraph V}, TransGen R B A → energy l γ B r < energy l γ A r := by
    intro A B hBA; induction hBA with
    | single h => exact h.2.2
    | tail _ hxy ih => exact ih.trans hxy.2.2
  have : IsTrans (Digraph V) (TransGen R) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen R) := ⟨fun A hAA ↦ lt_irrefl _ (hlt_trans hAA)⟩
  have hwf : WellFounded (TransGen R) := Finite.wellFounded_of_trans_of_irrefl (TransGen R)
  have hind : ∀ A : Digraph V, IsChannelNetwork G r A →
      ∃ D : Digraph V, Relation.ReflTransGen (IsRewireImproveStep G r l γ) A D ∧
        IsLocalOptimalChannelNetwork G r l γ D ∧ energy l γ D r ≤ energy l γ A r := by
    intro A; induction A using hwf.induction with
    | h A ih =>
      intro hA
      by_cases hstep : ∃ i v : V,
          IsChannelNetwork G r (rewireNode A i v) ∧ energy l γ (rewireNode A i v) r < energy l γ A r
      · obtain ⟨i, v, hrew, hlt⟩ := hstep
        have hstep_rel : IsRewireImproveStep G r l γ A (rewireNode A i v) :=
          ⟨hrew, ⟨i, v, rfl⟩, hlt⟩
        obtain ⟨D, hreach, hloc, hle⟩ := ih (rewireNode A i v) (.single hstep_rel) hrew
        exact ⟨D, .head hstep_rel hreach, hloc, hle.trans hlt.le⟩
      · push Not at hstep
        exact ⟨A, .refl, ⟨hA, fun i v hiv ↦ hstep i v hiv⟩, le_rfl⟩
  exact hind D₀ h₀

/-- Finite-descent termination (energy-bound form): starting from any channel network `D₀`, there
exists a locally optimal channel network `D` with `energy l γ D r ≤ energy l γ D₀ r`. -/
theorem exists_localOptimalChannelNetwork_le {G : SimpleGraph V} {r : V} {l : V → V → ℝ}
    {γ : ℝ} {D₀ : Digraph V} (h₀ : IsChannelNetwork G r D₀) :
    ∃ D : Digraph V, IsLocalOptimalChannelNetwork G r l γ D ∧ energy l γ D r ≤ energy l γ D₀ r := by
  obtain ⟨D, -, hloc, hle⟩ := exists_localOptimalChannelNetwork_descent (l := l) (γ := γ) h₀
  exact ⟨D, hloc, hle⟩

end LocalOptimum
end RewireAndAlgorithm1
end EnergyAndOptimization

section Witnesses

/-- The canonical 3-node channel network `2 → 1 → 0` on `Fin 3` with outlet `0`. -/
def pathChannelThree : Digraph (Fin 3) := (Digraph.orientedPath 3).reverse

/-- Definitional unfolding of `pathChannelThree`. -/
lemma pathChannelThree_def : pathChannelThree = (Digraph.orientedPath 3).reverse := rfl

@[simp] theorem pathChannelThree_adj (u v : Fin 3) :
    pathChannelThree.Adj u v ↔ v.val + 1 = u.val := by
  simp [pathChannelThree_def, Digraph.reverse_adj, Digraph.orientedPath_adj]

/-- `pathChannelThree` is a valid channel network on `SimpleGraph.pathGraph 3` with outlet `0`. -/
theorem isChannelNetwork_pathChannelThree :
    IsChannelNetwork (SimpleGraph.pathGraph 3) 0 pathChannelThree := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pathChannelThree_def, Digraph.reverse_reverse]
    exact Digraph.isRootedTree_orientedPath (by omega)
  · rw [pathChannelThree_def, Digraph.isSink_reverse_iff]
    exact (Digraph.isSource_orientedPath_succ_iff 2 0).mpr rfl
  · rw [pathChannelThree_def, Digraph.toSimpleGraphInclusive_reverse,
      Digraph.toSimpleGraphInclusive_orientedPath]

private lemma reflTransGen_pathChannelThree_iff (y x : Fin 3) :
    ReflTransGen pathChannelThree.Adj y x ↔ x.val ≤ y.val := by
  constructor
  · intro h; induction h with
    | refl => exact le_rfl
    | @tail a b _ hab ih => rw [pathChannelThree_adj] at hab; omega
  · intro h
    have h21 : pathChannelThree.Adj 2 1 := by simp
    have h10 : pathChannelThree.Adj 1 0 := by simp
    fin_cases y <;> fin_cases x
    · exact .refl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact .single h10
    · exact .refl
    · exact absurd h (by decide)
    · exact (ReflTransGen.single h21).tail h10
    · exact .single h21
    · exact .refl

/-- Exact node areas of `pathChannelThree`: `area 0 = 3`, `area 1 = 2`, `area 2 = 1`. -/
theorem area_pathChannelThree :
    area pathChannelThree 0 = 3 ∧ area pathChannelThree 1 = 2 ∧ area pathChannelThree 2 = 1 := by
  classical
  have hcone : ∀ x : Fin 3,
      (@Finset.filter (Fin 3) (fun y ↦ ReflTransGen pathChannelThree.Adj y x)
        (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun y : Fin 3 ↦ x.val ≤ y.val) := by
    intro x; ext y; simp [reflTransGen_pathChannelThree_iff]
  refine ⟨?_, ?_, ?_⟩ <;> rw [area_def, hcone] <;> decide

/-- Exact node volumes of `pathChannelThree`: `volume 0 = 3`, `volume 1 = 1`, `volume 2 = 0`. -/
theorem volume_pathChannelThree :
    volume pathChannelThree 0 = 3 ∧ volume pathChannelThree 1 = 1 ∧
      volume pathChannelThree 2 = 0 := by
  have hch := isChannelNetwork_pathChannelThree
  have hc0 : children pathChannelThree 0 = {1} := by ext y; fin_cases y <;> simp
  have hc1 : children pathChannelThree 1 = {2} := by ext y; fin_cases y <;> simp
  have hc2 : children pathChannelThree 2 = ∅ := by ext y; fin_cases y <;> simp
  have hv2 : volume pathChannelThree 2 = 0 := by
    rw [hch.volume_eq_sum_children 2, hc2, Finset.sum_empty]
  have hv1 : volume pathChannelThree 1 = 1 := by
    rw [hch.volume_eq_sum_children 1, hc1, Finset.sum_singleton, hv2, area_pathChannelThree.2.2]
  have hv0 : volume pathChannelThree 0 = 3 := by
    rw [hch.volume_eq_sum_children 0, hc0, Finset.sum_singleton, hv1, area_pathChannelThree.2.1]
  exact ⟨hv0, hv1, hv2⟩

/-- Unit-link energy of `pathChannelThree` for arbitrary exponent `γ`: `(2 : ℝ) ^ γ + 1`. -/
theorem unitEnergy_pathChannelThree (γ : ℝ) :
    unitEnergy γ pathChannelThree 0 = (2 : ℝ) ^ γ + 1 := by
  classical
  rw [unitEnergy_def]
  have herase : @Finset.erase (Fin 3) (Classical.decEq (Fin 3)) Finset.univ 0 = {1, 2} := by
    ext y; fin_cases y <;> simp
  rw [herase, Finset.sum_pair (by decide), area_pathChannelThree.2.1, area_pathChannelThree.2.2]
  norm_num

private lemma eq_pathChannelThree_of_isChannelNetwork {D : Digraph (Fin 3)}
    (h : IsChannelNetwork (SimpleGraph.pathGraph 3) 0 D) : D = pathChannelThree := by
  have h2_adj : D.Adj 2 1 := by
    obtain ⟨y, hy, -⟩ := h.existsUnique_outNeighbor (by decide : (2 : Fin 3) ≠ 0)
    have hG := h.adj_graph_of_adj hy; rw [SimpleGraph.pathGraph_adj] at hG
    fin_cases y
    · simp at hG
    · exact hy
    · simp at hG
  have h1_adj : D.Adj 1 0 := by
    obtain ⟨y, hy, -⟩ := h.existsUnique_outNeighbor (by decide : (1 : Fin 3) ≠ 0)
    have hG := h.adj_graph_of_adj hy; rw [SimpleGraph.pathGraph_adj] at hG
    fin_cases y
    · exact hy
    · simp at hG
    · exact (h.isOriented hy h2_adj).elim
  ext u v; rw [pathChannelThree_adj]
  fin_cases u
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]; exact h.isSink_root v
  · exact ⟨fun huv ↦ by have heq := h.outNeighborSet_subsingleton 1 huv h1_adj; subst heq; decide,
      fun hv ↦ (Fin.ext (by simp at hv; omega) : v = 0) ▸ h1_adj⟩
  · exact ⟨fun huv ↦ by have heq := h.outNeighborSet_subsingleton 2 huv h2_adj; subst heq; decide,
      fun hv ↦ (Fin.ext (by simp at hv; omega) : v = 1) ▸ h2_adj⟩

/-- `pathChannelThree` is the unique, hence globally optimal, channel network on
`(SimpleGraph.pathGraph 3, 0)` for every link-length function `l` and exponent `γ`. -/
theorem isOptimalChannelNetwork_pathChannelThree (l : Fin 3 → Fin 3 → ℝ) (γ : ℝ) :
    IsOptimalChannelNetwork (SimpleGraph.pathGraph 3) 0 l γ pathChannelThree :=
  ⟨isChannelNetwork_pathChannelThree,
    fun _ hD' ↦ eq_pathChannelThree_of_isChannelNetwork hD' ▸ le_rfl⟩

/-- Bundled non-degenerate `SimpleGraph.pathGraph 3` channel network witness verifying
`IsChannelNetwork`, `area`, `volume`, `unitEnergy`, and `IsOptimalChannelNetwork`. -/
theorem pathGraphThree_channel_witness (γ : ℝ) :
    IsChannelNetwork (SimpleGraph.pathGraph 3) 0 pathChannelThree ∧
      area pathChannelThree 0 = 3 ∧ area pathChannelThree 1 = 2 ∧ area pathChannelThree 2 = 1 ∧
      volume pathChannelThree 0 = 3 ∧ volume pathChannelThree 1 = 1 ∧
      volume pathChannelThree 2 = 0 ∧
      unitEnergy γ pathChannelThree 0 = (2 : ℝ) ^ γ + 1 ∧
      unitEnergy 1 pathChannelThree 0 = 3 ∧
      IsOptimalChannelNetwork (SimpleGraph.pathGraph 3) 0 (fun _ _ ↦ 1) γ pathChannelThree := by
  refine ⟨isChannelNetwork_pathChannelThree, area_pathChannelThree.1,
    area_pathChannelThree.2.1, area_pathChannelThree.2.2, volume_pathChannelThree.1,
    volume_pathChannelThree.2.1, volume_pathChannelThree.2.2,
    unitEnergy_pathChannelThree γ, ?_, isOptimalChannelNetwork_pathChannelThree _ γ⟩
  rw [unitEnergy_pathChannelThree 1]; norm_num

/-- Non-trivial single-link rewiring witness on `⊤ : SimpleGraph (Fin 3)`: rewiring node `2` of
`pathChannelThree` to `0` yields `Digraph.inStar 2`, strictly reducing `unitEnergy 1` from `3` to
`2`, so `pathChannelThree` is not locally optimal on `⊤` while `Digraph.inStar 2` is globally
optimal on `⊤`. -/
theorem topFinThree_rewire_witness :
    rewireNode pathChannelThree 2 0 = Digraph.inStar 2 ∧
      IsChannelNetwork (⊤ : SimpleGraph (Fin 3)) 0 (Digraph.inStar 2) ∧
      unitEnergy 1 (Digraph.inStar 2) 0 = 2 ∧
      unitEnergy 1 (Digraph.inStar 2) 0 < unitEnergy 1 pathChannelThree 0 ∧
      ¬ IsLocalOptimalChannelNetwork (⊤ : SimpleGraph (Fin 3)) 0 (fun _ _ ↦ 1) 1
        pathChannelThree ∧
      IsOptimalChannelNetwork (⊤ : SimpleGraph (Fin 3)) 0 (fun _ _ ↦ 1) 1 (Digraph.inStar 2) := by
  classical
  have hrew : rewireNode pathChannelThree 2 0 = Digraph.inStar 2 := by
    ext u v; rw [rewireNode_adj, pathChannelThree_adj, Digraph.inStar_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hin : IsChannelNetwork (⊤ : SimpleGraph (Fin 3)) 0 (Digraph.inStar 2) := by
    refine ⟨?_, fun w hw ↦ by rw [Digraph.inStar_adj] at hw; exact hw.1 rfl, fun _ _ h ↦ h.1⟩
    rw [← Digraph.reverse_outStar 2, Digraph.reverse_reverse]; exact Digraph.isRootedTree_outStar 2
  have harea1 : area (Digraph.inStar 2) 1 = 1 :=
    (area_eq_one_iff_isSource hin.isLoopless 1).mpr fun u hu ↦ by
      rw [Digraph.inStar_adj] at hu; exact absurd hu.2 (by decide)
  have harea2 : area (Digraph.inStar 2) 2 = 1 :=
    (area_eq_one_iff_isSource hin.isLoopless 2).mpr fun u hu ↦ by
      rw [Digraph.inStar_adj] at hu; exact absurd hu.2 (by decide)
  have herase : @Finset.erase (Fin 3) (Classical.decEq (Fin 3)) Finset.univ 0 = {1, 2} := by
    ext y; fin_cases y <;> simp
  have henergy_in : unitEnergy 1 (Digraph.inStar 2) 0 = 2 := by
    rw [unitEnergy_def, herase, Finset.sum_pair (by decide), harea1, harea2]; norm_num
  have henergy_path : unitEnergy 1 pathChannelThree 0 = 3 := by
    rw [unitEnergy_pathChannelThree 1]; norm_num
  have hlt : unitEnergy 1 (Digraph.inStar 2) 0 < unitEnergy 1 pathChannelThree 0 := by
    rw [henergy_in, henergy_path]; norm_num
  have hnot_loc :
      ¬ IsLocalOptimalChannelNetwork (⊤ : SimpleGraph (Fin 3)) 0 (fun _ _ ↦ 1) 1
        pathChannelThree := by
    intro hloc; have hle := hloc.2 2 0 (hrew ▸ hin)
    rw [energy_unit_eq_unitEnergy, energy_unit_eq_unitEnergy, hrew] at hle; linarith
  have hopt :
      IsOptimalChannelNetwork (⊤ : SimpleGraph (Fin 3)) 0 (fun _ _ ↦ 1) 1 (Digraph.inStar 2) := by
    refine ⟨hin, fun D' _ ↦ ?_⟩
    rw [energy_unit_eq_unitEnergy, energy_unit_eq_unitEnergy, henergy_in, unitEnergy_def, herase,
      Finset.sum_pair (by decide), Real.rpow_one, Real.rpow_one]
    have ha1 : (1 : ℝ) ≤ (area D' 1 : ℝ) := by exact_mod_cast one_le_area D' 1
    have ha2 : (1 : ℝ) ≤ (area D' 2 : ℝ) := by exact_mod_cast one_le_area D' 2
    linarith
  exact ⟨hrew, hin, henergy_in, hlt, hnot_loc, hopt⟩

end Witnesses

end Papers.arxiv_1210_7572

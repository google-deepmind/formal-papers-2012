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

public import PaperLib.Combinatorics.Grid.BoundaryConnectivity
public import PaperLib.Combinatorics.Grid.TriangulatedGrid
public import Papers.arxiv_1210_7572.ChannelTree

/-!
# Grid Channel Networks: 2D Eight-Neighbor Grids, Symmetries, 3D Grids, and Concrete Witnesses

This module formalizes the grid graph families, coordinate symmetries, isomorphism transport laws,
3D lattice grids, and concrete optimal channel network witnesses from Briggs and Krishnamoorthy,
*Exploration of Network Scaling: Variations on Optimal Channel Networks* (`arXiv:1210.7572`),
building on `Papers.arxiv_1210_7572.ChannelTree`, `PaperLib.Combinatorics.Grid.RectGrid`,
`PaperLib.Combinatorics.Grid.TriangulatedGrid`, and
`PaperLib.Combinatorics.Grid.BoundaryConnectivity`:

1. **2D 8-neighbor grid (`kingGridGraph`) and Chebyshev distance (`kingDist`)**:
   Chebyshev ($\ell_\infty$) distance on `Fin m × Fin n` with bridge `kingDist_eq_intLInfDist` to
   `Combinatorics.Grid.intLInfDist`, the 8-neighbor king's grid graph `kingGridGraph m n`,
   spanning subgraph inclusions from `rectGridGraph` and `triangulatedGridGraph`, embedding
   `kingGridToIntStarEmbedding` into `Combinatorics.Grid.intStarGraph 2`, connectedness for
   positive dimensions, degree bound `≤ 8`, walk lower bound `kingDist u v ≤ w.length`, and exact
   graph distance `(kingGridGraph m n).dist u v = kingDist u v`.
2. **Grid symmetries, corners (`IsCorner`), and channel-network transport**:
   axis-reflection and transpose graph isomorphisms (`kingGridFlipFstIso`, `kingGridFlipSndIso`,
   `kingGridSwapIso`), corner predicate `IsCorner`, symmetry normalization
   `exists_iso_corner_to_zero` sending any corner of an `n × n` grid to `(0, 0)`, and graph
   isomorphism invariance of `area`, `volume`, `unitEnergy` (`Iso.unitEnergy_eq`), and global
   unit-weight optimality.
3. **3D grid networks and `2 × 2 × 2` witness**:
   3D $\ell_1$ (`cubeGridGraph`) and 26-neighbor $\ell_\infty$ (`cubeStarGraph`) grid graphs on
   `Fin n × Fin n × Fin n`, spanning inclusion `cubeGridGraph_le_cubeStarGraph`, embeddings into
   `SimpleGraph.intLatticeGraph 3` and `Combinatorics.Grid.intStarGraph 3`, degree bounds `≤ 6` and
   `≤ 26`, connectedness for `0 < n`, and an explicit `2 × 2 × 2` channel network `cubeTwoTree`.
4. **Parent-pointer channel networks and Figure 1 (`4 × 4` orthogonal channel tree witness)**:
   the potential-certified constructor `digraphOfParent` (`isChannelNetwork_digraphOfParent`) and
   the concrete `4 × 4` orthogonal tree `fig1OrthTree` on `rectGridGraph 4 4` with outlet
   `(0, 0)`, verifying `IsChannelNetwork`, exact node areas, root volume `48`, exact energy
   `11 + 4 * Real.sqrt 2 + 3 * Real.sqrt 3 + Real.sqrt 6`, and the rigorous numerical enclosure
   `(24.3024964149 : ℝ) < unitEnergy (1 / 2) fig1OrthTree (0, 0) < 24.3024964150` (global
   optimality over all `4 × 4` spanning trees is outside formal proof scope).

## Main declarations

- `Papers.arxiv_1210_7572.kingDist`,
  `Papers.arxiv_1210_7572.kingDist_eq_intLInfDist`,
  `Papers.arxiv_1210_7572.kingGridGraph`,
  `Papers.arxiv_1210_7572.kingGridGraph_adj_iff`,
  `Papers.arxiv_1210_7572.kingGridToIntStarEmbedding`,
  `Papers.arxiv_1210_7572.rectGridGraph_le_kingGridGraph`,
  `Papers.arxiv_1210_7572.triangulatedGridGraph_le_kingGridGraph`,
  `Papers.arxiv_1210_7572.connected_kingGridGraph`,
  `Papers.arxiv_1210_7572.degree_kingGridGraph_le_eight`,
  `Papers.arxiv_1210_7572.kingDist_le_walk_length`,
  `Papers.arxiv_1210_7572.kingDist_le_dist`,
  `Papers.arxiv_1210_7572.kingGridGraph_dist`
- `Papers.arxiv_1210_7572.kingGridFlipFstIso`,
  `Papers.arxiv_1210_7572.kingGridFlipSndIso`,
  `Papers.arxiv_1210_7572.kingGridSwapIso`,
  `Papers.arxiv_1210_7572.IsCorner`,
  `Papers.arxiv_1210_7572.isCorner_zero`,
  `Papers.arxiv_1210_7572.exists_iso_corner_to_zero`,
  `Papers.arxiv_1210_7572.Iso.area_mapEquiv`,
  `Papers.arxiv_1210_7572.Iso.volume_eq`,
  `Papers.arxiv_1210_7572.Iso.volume_mapEquiv`,
  `Papers.arxiv_1210_7572.Iso.unitEnergy_eq`,
  `Papers.arxiv_1210_7572.Iso.isOptimalChannelNetwork_unit_iff`
- `Papers.arxiv_1210_7572.cubeGridDist`,
  `Papers.arxiv_1210_7572.cubeStarDist`,
  `Papers.arxiv_1210_7572.cubeGridGraph`,
  `Papers.arxiv_1210_7572.cubeStarGraph`,
  `Papers.arxiv_1210_7572.cubeGridToIntLatticeEmbedding`,
  `Papers.arxiv_1210_7572.cubeStarToIntStarEmbedding`,
  `Papers.arxiv_1210_7572.cubeGridGraph_le_cubeStarGraph`,
  `Papers.arxiv_1210_7572.connected_cubeGridGraph`,
  `Papers.arxiv_1210_7572.connected_cubeStarGraph`,
  `Papers.arxiv_1210_7572.cubeTwoTree`,
  `Papers.arxiv_1210_7572.isChannelNetwork_cubeTwoTree`,
  `Papers.arxiv_1210_7572.isChannelNetwork_cubeTwoTree_star`,
  `Papers.arxiv_1210_7572.area_cubeTwoTree`,
  `Papers.arxiv_1210_7572.volume_cubeTwoTree_root`
- `Papers.arxiv_1210_7572.digraphOfParent`,
  `Papers.arxiv_1210_7572.isChannelNetwork_digraphOfParent`,
  `Papers.arxiv_1210_7572.fig1OrthParent`,
  `Papers.arxiv_1210_7572.fig1OrthTree`,
  `Papers.arxiv_1210_7572.isChannelNetwork_fig1OrthTree`,
  `Papers.arxiv_1210_7572.area_fig1OrthTree`,
  `Papers.arxiv_1210_7572.unitEnergy_fig1OrthTree`,
  `Papers.arxiv_1210_7572.volume_fig1OrthTree_root`,
  `Papers.arxiv_1210_7572.unitEnergy_half_fig1OrthTree`,
  `Papers.arxiv_1210_7572.unitEnergy_half_fig1OrthTree_bounds`

## Source correspondence

- `DefsandMeths.tex`:
  - Figure `\label{fig:ocnex}` ($4 \times 4$ orthogonal channel tree $s_1$ with
    $H_{1/2}(s_1) = 24.3024964149$): `fig1OrthParent`, `fig1OrthTree`,
    `isChannelNetwork_fig1OrthTree`, `area_fig1OrthTree`, `unitEnergy_fig1OrthTree`,
    `volume_fig1OrthTree_root`, `unitEnergy_half_fig1OrthTree`,
    `unitEnergy_half_fig1OrthTree_bounds`.
  - Figure `\label{fig:2dgrid}` (2D 8-neighbor grid): `kingDist`, `kingDist_eq_intLInfDist`,
    `kingGridGraph`, `kingGridGraph_adj_iff`, `kingGridToIntStarEmbedding`,
    `rectGridGraph_le_kingGridGraph`, `triangulatedGridGraph_le_kingGridGraph`,
    `connected_kingGridGraph`, `degree_kingGridGraph_le_eight`, `kingDist_le_walk_length`,
    `kingDist_le_dist`, `kingGridGraph_dist`.
  - Figure `\label{fig:3dgrid}` (3D $n \times n \times n$ grid and $2 \times 2 \times 2$
    network): `cubeGridDist`, `cubeStarDist`, `cubeGridGraph`, `cubeStarGraph`,
    `cubeGridToIntLatticeEmbedding`, `cubeStarToIntStarEmbedding`,
    `cubeGridGraph_le_cubeStarGraph`, `connected_cubeGridGraph`, `connected_cubeStarGraph`,
    `cubeTwoTree`, `isChannelNetwork_cubeTwoTree`, `isChannelNetwork_cubeTwoTree_star`,
    `area_cubeTwoTree`, `volume_cubeTwoTree_root`.
- `Analytical_Results.tex` (Section 3.1):
  - Corner outlet symmetry and unit-energy invariance: `kingGridFlipFstIso`,
    `kingGridFlipSndIso`, `kingGridSwapIso`, `IsCorner`, `isCorner_zero`,
    `exists_iso_corner_to_zero`, `Iso.area_mapEquiv`, `Iso.volume_eq`, `Iso.volume_mapEquiv`,
    `Iso.unitEnergy_eq`, `Iso.isOptimalChannelNetwork_unit_iff`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1210_7572

section KingGrid

/-- The Chebyshev ($\ell_\infty$) distance $\max(|u_1 - v_1|, |u_2 - v_2|)$ between two cells
$u = (u_1, u_2)$ and $v = (v_1, v_2)$ of the $m \times n$ grid $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$. -/
def kingDist {m n : ℕ} (u v : Fin m × Fin n) : ℕ :=
  max ((u.1 : ℤ) - v.1).natAbs ((u.2 : ℤ) - v.2).natAbs

/-- Definitional unfolding of `kingDist`. -/
lemma kingDist_def {m n : ℕ} (u v : Fin m × Fin n) :
    kingDist u v = max ((u.1 : ℤ) - v.1).natAbs ((u.2 : ℤ) - v.2).natAbs := rfl

/-- Reflexivity of `kingDist`. -/
@[simp, grind =] lemma kingDist_self {m n : ℕ} (u : Fin m × Fin n) : kingDist u u = 0 := by
  simp [kingDist_def]

/-- `kingDist` vanishes if and only if the two grid cells are equal. -/
@[simp, grind =] lemma kingDist_eq_zero {m n : ℕ} {u v : Fin m × Fin n} :
    kingDist u v = 0 ↔ u = v := by
  rw [kingDist_def, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- Symmetry of `kingDist`. -/
lemma kingDist_comm {m n : ℕ} (u v : Fin m × Fin n) : kingDist u v = kingDist v u := by
  rw [kingDist_def, kingDist_def]
  omega

/-- Triangle inequality for `kingDist`. -/
lemma kingDist_triangle {m n : ℕ} (u v w : Fin m × Fin n) :
    kingDist u w ≤ kingDist u v + kingDist v w := by
  rw [kingDist_def, kingDist_def, kingDist_def]
  omega

/-- Coordinate swap preserves `kingDist`. -/
@[simp, grind =] lemma kingDist_swap {m n : ℕ} (u v : Fin m × Fin n) :
    kingDist u.swap v.swap = kingDist u v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  rw [kingDist_def, kingDist_def, Prod.swap_prod_mk, Prod.swap_prod_mk]
  dsimp only
  omega

/-- Chebyshev distance is bounded above by Manhattan distance `Combinatorics.Grid.rectGridDist`. -/
lemma kingDist_le_rectGridDist {m n : ℕ} (u v : Fin m × Fin n) :
    kingDist u v ≤ Combinatorics.Grid.rectGridDist u v := by
  rw [kingDist_def, Combinatorics.Grid.rectGridDist_def]
  omega

/-- `kingDist` agrees with `Combinatorics.Grid.intLInfDist` on the canonical integer-lattice
embedding $u \mapsto [(u_1 : \mathbb{Z}), (u_2 : \mathbb{Z})]$. -/
theorem kingDist_eq_intLInfDist {m n : ℕ} (u v : Fin m × Fin n) :
    kingDist u v =
      Combinatorics.Grid.intLInfDist ![(u.1 : ℤ), (u.2 : ℤ)] ![(v.1 : ℤ), (v.2 : ℤ)] := by
  apply le_antisymm
  · rw [kingDist_def]
    refine max_le ?_ ?_
    · have h0 := Combinatorics.Grid.natAbs_le_intLInfNorm
        (![(u.1 : ℤ), (u.2 : ℤ)] - ![(v.1 : ℤ), (v.2 : ℤ)]) 0
      rw [← Combinatorics.Grid.intLInfDist_def] at h0
      simp only [Pi.sub_apply, Matrix.cons_val_zero] at h0
      exact h0
    · have h1 := Combinatorics.Grid.natAbs_le_intLInfNorm
        (![(u.1 : ℤ), (u.2 : ℤ)] - ![(v.1 : ℤ), (v.2 : ℤ)]) 1
      rw [← Combinatorics.Grid.intLInfDist_def] at h1
      simp only [Pi.sub_apply, Matrix.cons_val_one] at h1
      exact h1
  · rw [Combinatorics.Grid.intLInfDist_le_iff, kingDist_def]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- The finite $m \times n$ eight-neighbor (king's) grid graph on $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$, in which two cells are adjacent if and only if their Chebyshev distance
`kingDist` equals $1$. -/
def kingGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v := kingDist u v = 1
  symm := ⟨fun _ _ h ↦ (kingDist_comm _ _).trans h⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `kingGridGraph`. -/
lemma kingGridGraph_def (m n : ℕ) :
    kingGridGraph m n =
      { Adj := fun u v ↦ kingDist u v = 1
        symm := ⟨fun _ _ h ↦ (kingDist_comm _ _).trans h⟩
        loopless := ⟨fun u h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `kingGridGraph` is unit Chebyshev distance. -/
@[simp, grind =] lemma kingGridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (kingGridGraph m n).Adj u v ↔ kingDist u v = 1 := Iff.rfl

/-- Decidable adjacency instance on `kingGridGraph`. -/
instance instDecidableRelKingGridGraphAdj (m n : ℕ) :
    DecidableRel (kingGridGraph m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (kingDist u v = 1))

/-- Coordinate characterization of adjacency in `kingGridGraph`: two cells are adjacent if and
only if they are distinct and differ by at most $1$ in each coordinate. -/
theorem kingGridGraph_adj_iff {m n : ℕ} {u v : Fin m × Fin n} :
    (kingGridGraph m n).Adj u v ↔
      u ≠ v ∧ ((u.1 : ℤ) - v.1).natAbs ≤ 1 ∧ ((u.2 : ℤ) - v.2).natAbs ≤ 1 := by
  rw [kingGridGraph_adj, kingDist_def, ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- Canonical graph embedding $(u_1, u_2) \mapsto [(u_1 : \mathbb{Z}), (u_2 : \mathbb{Z})]$ of
`kingGridGraph m n` into `Combinatorics.Grid.intStarGraph 2`. -/
def kingGridToIntStarEmbedding (m n : ℕ) :
    kingGridGraph m n ↪g Combinatorics.Grid.intStarGraph 2 where
  toEmbedding :=
    { toFun := fun u ↦ ![(u.1 : ℤ), (u.2 : ℤ)]
      inj' := by
        intro u v h
        have h0 : (u.1 : ℤ) = v.1 := by simpa using congr_fun h 0
        have h1 : (u.2 : ℤ) = v.2 := by simpa using congr_fun h 1
        exact Prod.ext (Fin.ext (Int.ofNat.inj h0)) (Fin.ext (Int.ofNat.inj h1)) }
  map_rel_iff' {u v} := by
    rw [Function.Embedding.coeFn_mk, Combinatorics.Grid.intStarGraph_adj_iff,
      ← kingDist_eq_intLInfDist, kingGridGraph_adj]

/-- Definitional unfolding of the underlying map of `kingGridToIntStarEmbedding`. -/
lemma kingGridToIntStarEmbedding_def (m n : ℕ) :
    (kingGridToIntStarEmbedding m n : Fin m × Fin n → Fin 2 → ℤ) =
      fun u ↦ ![(u.1 : ℤ), (u.2 : ℤ)] := rfl

/-- Coordinate evaluation of `kingGridToIntStarEmbedding`. -/
@[simp, grind =] lemma kingGridToIntStarEmbedding_apply {m n : ℕ} (u : Fin m × Fin n) :
    kingGridToIntStarEmbedding m n u = ![(u.1 : ℤ), (u.2 : ℤ)] := rfl

/-- The rectangular 4-neighbor grid `Combinatorics.Grid.rectGridGraph m n` is a spanning subgraph
of `kingGridGraph m n`. -/
theorem rectGridGraph_le_kingGridGraph (m n : ℕ) :
    Combinatorics.Grid.rectGridGraph m n ≤ kingGridGraph m n := by
  intro u v huv
  rw [Combinatorics.Grid.rectGridGraph_adj_iff] at huv
  rw [kingGridGraph_adj, kingDist_def]
  rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have h1' : (u.1 : ℕ) = v.1 := congrArg Fin.val h1; omega
  · have h1' : (u.1 : ℕ) = v.1 := congrArg Fin.val h1; omega
  · have h2' : (u.2 : ℕ) = v.2 := congrArg Fin.val h2; omega
  · have h2' : (u.2 : ℕ) = v.2 := congrArg Fin.val h2; omega

/-- The triangulated 6-neighbor grid `Combinatorics.Grid.triangulatedGridGraph m n` is a spanning
subgraph of `kingGridGraph m n`. -/
theorem triangulatedGridGraph_le_kingGridGraph (m n : ℕ) :
    Combinatorics.Grid.triangulatedGridGraph m n ≤ kingGridGraph m n := by
  intro u v huv
  rw [Combinatorics.Grid.triangulatedGridGraph_adj_iff] at huv
  rcases huv with hrect | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact rectGridGraph_le_kingGridGraph m n hrect
  · rw [kingGridGraph_adj, kingDist_def]; omega
  · rw [kingGridGraph_adj, kingDist_def]; omega

/-- `kingGridGraph m n` is preconnected for all $m, n \in \mathbb{N}$. -/
theorem preconnected_kingGridGraph (m n : ℕ) : (kingGridGraph m n).Preconnected := by
  intro u v
  obtain ⟨w⟩ := Combinatorics.Grid.reachable_rectGridGraph u v
  exact ⟨w.map (SimpleGraph.Hom.ofLE (rectGridGraph_le_kingGridGraph m n))⟩

/-- For positive dimensions $0 < m$ and $0 < n$, `kingGridGraph m n` is connected. -/
theorem connected_kingGridGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (kingGridGraph m n).Connected :=
  @SimpleGraph.Connected.mk _ _ (preconnected_kingGridGraph m n) ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩

/-- Every vertex in `kingGridGraph m n` has degree at most $8$. -/
theorem degree_kingGridGraph_le_eight (m n : ℕ) (v : Fin m × Fin n) :
    (kingGridGraph m n).degree v ≤ 8 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  calc
    Fintype.card ((kingGridGraph m n).neighborSet v)
        ≤ Fintype.card ((Combinatorics.Grid.intStarGraph 2).neighborSet
            (kingGridToIntStarEmbedding m n v)) :=
      Fintype.card_le_of_embedding ((kingGridToIntStarEmbedding m n).mapNeighborSet v)
    _ = (Combinatorics.Grid.intStarGraph 2).degree (kingGridToIntStarEmbedding m n v) :=
      SimpleGraph.card_neighborSet_eq_degree _ _
    _ = ((Combinatorics.Grid.intStarGraph 2).neighborFinset
          (kingGridToIntStarEmbedding m n v)).card :=
      (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ = (Combinatorics.Grid.intStarNeighbors (kingGridToIntStarEmbedding m n v)).card := by
      rw [Combinatorics.Grid.intStarGraph_neighborFinset]
    _ = 8 := by rw [Combinatorics.Grid.card_intStarNeighbors]; norm_num

/-- Every walk from `u` to `v` in `kingGridGraph m n` has length at least `kingDist u v`. -/
theorem kingDist_le_walk_length {m n : ℕ} {u v : Fin m × Fin n}
    (w : (kingGridGraph m n).Walk u v) : kingDist u v ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have hab : kingDist a b = 1 := kingGridGraph_adj.mp hadj
    exact (kingDist_triangle a b c).trans (by omega)

/-- Graph distance in `kingGridGraph m n` is bounded below by `kingDist u v`. -/
theorem kingDist_le_dist {m n : ℕ} (u v : Fin m × Fin n) :
    kingDist u v ≤ (kingGridGraph m n).dist u v := by
  obtain ⟨w, hw⟩ := (preconnected_kingGridGraph m n u v).exists_walk_length_eq_dist
  exact (kingDist_le_walk_length w).trans_eq hw

private def stepCoord {k : ℕ} (a b : Fin k) : Fin k :=
  if h1 : a.val < b.val then ⟨a.val + 1, by omega⟩
  else if h2 : b.val < a.val then ⟨a.val - 1, by omega⟩
  else a

private lemma natAbs_sub_stepCoord_le_one {k : ℕ} (a b : Fin k) :
    ((a : ℤ) - stepCoord a b).natAbs ≤ 1 := by
  dsimp only [stepCoord]
  split_ifs with h1 h2
  · dsimp only; omega
  · dsimp only; omega
  · simp

private lemma stepCoord_ne_of_ne {k : ℕ} {a b : Fin k} (h : a ≠ b) :
    stepCoord a b ≠ a := by
  simp only [ne_eq, Fin.ext_iff] at h ⊢
  dsimp only [stepCoord]
  split_ifs with h1 h2
  · dsimp only; omega
  · dsimp only; omega
  · omega

private lemma stepCoord_sub_natAbs {k : ℕ} (a b : Fin k) :
    ((stepCoord a b : ℤ) - b).natAbs =
      if a = b then 0 else ((a : ℤ) - b).natAbs - 1 := by
  by_cases hab : a = b
  · subst hab
    simp [stepCoord]
  · have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
    simp only [hab, ↓reduceIte]
    dsimp only [stepCoord]
    split_ifs with h1 h2
    · dsimp only; omega
    · dsimp only; omega
    · omega

private lemma exists_kingGridGraph_walk_length {m n : ℕ} :
    ∀ d : ℕ, ∀ u v : Fin m × Fin n, kingDist u v = d →
      ∃ w : (kingGridGraph m n).Walk u v, w.length = d
  | 0, u, v, hd => by
    have huv : u = v := kingDist_eq_zero.mp hd
    subst huv
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, hd => by
    let u' : Fin m × Fin n := (stepCoord u.1 v.1, stepCoord u.2 v.2)
    have hne : u ≠ v := fun h ↦ by subst h; simp at hd
    have hu_ne : u ≠ u' := by
      intro heq
      apply hne
      by_cases h1 : u.1 = v.1
      · have h2 : u.2 ≠ v.2 := fun h2 ↦ hne (Prod.ext h1 h2)
        exact absurd (congrArg Prod.snd heq).symm (stepCoord_ne_of_ne h2)
      · exact absurd (congrArg Prod.fst heq).symm (stepCoord_ne_of_ne h1)
    have hadj : (kingGridGraph m n).Adj u u' :=
      kingGridGraph_adj_iff.mpr ⟨hu_ne, natAbs_sub_stepCoord_le_one u.1 v.1,
        natAbs_sub_stepCoord_le_one u.2 v.2⟩
    have hd' : kingDist u' v = d := by
      rw [kingDist_def, stepCoord_sub_natAbs, stepCoord_sub_natAbs]
      rw [kingDist_def] at hd
      split_ifs <;> omega
    obtain ⟨w, hw⟩ := exists_kingGridGraph_walk_length d u' v hd'
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- **Exact Shortest-Path Metric**: shortest-path distance in `kingGridGraph m n` equals the
Chebyshev distance `kingDist u v`. -/
@[simp, grind =] theorem kingGridGraph_dist {m n : ℕ} (u v : Fin m × Fin n) :
    (kingGridGraph m n).dist u v = kingDist u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_kingGridGraph_walk_length _ u v rfl
    exact (SimpleGraph.dist_le w).trans_eq hw
  · exact kingDist_le_dist u v

end KingGrid

section GridSymmetriesAndCorners

/-- Reflection of the first coordinate (`Fin.rev` on row index) as a graph automorphism of
`kingGridGraph m n`. -/
def kingGridFlipFstIso (m n : ℕ) : kingGridGraph m n ≃g kingGridGraph m n where
  toFun u := (u.1.rev, u.2)
  invFun u := (u.1.rev, u.2)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, kingGridGraph_adj, kingDist_def, Fin.val_rev]
    have hu : u.1.val < m := u.1.isLt
    have hv : v.1.val < m := v.1.isLt
    omega

/-- Definitional unfolding of the underlying map of `kingGridFlipFstIso`. -/
lemma kingGridFlipFstIso_def (m n : ℕ) :
    (kingGridFlipFstIso m n : Fin m × Fin n → Fin m × Fin n) = fun u ↦ (u.1.rev, u.2) := rfl

/-- Forward evaluation of `kingGridFlipFstIso`. -/
@[simp, grind =] lemma kingGridFlipFstIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    kingGridFlipFstIso m n u = (u.1.rev, u.2) := rfl

/-- Inverse evaluation of `kingGridFlipFstIso`. -/
@[simp, grind =] lemma kingGridFlipFstIso_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (kingGridFlipFstIso m n).symm u = (u.1.rev, u.2) := rfl

/-- `kingGridFlipFstIso` is self-inverse. -/
@[simp, grind =] lemma kingGridFlipFstIso_symm (m n : ℕ) :
    (kingGridFlipFstIso m n).symm = kingGridFlipFstIso m n := rfl

/-- Reflection of the second coordinate (`Fin.rev` on column index) as a graph automorphism of
`kingGridGraph m n`. -/
def kingGridFlipSndIso (m n : ℕ) : kingGridGraph m n ≃g kingGridGraph m n where
  toFun u := (u.1, u.2.rev)
  invFun u := (u.1, u.2.rev)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, kingGridGraph_adj, kingDist_def, Fin.val_rev]
    have hu : u.2.val < n := u.2.isLt
    have hv : v.2.val < n := v.2.isLt
    omega

/-- Definitional unfolding of the underlying map of `kingGridFlipSndIso`. -/
lemma kingGridFlipSndIso_def (m n : ℕ) :
    (kingGridFlipSndIso m n : Fin m × Fin n → Fin m × Fin n) = fun u ↦ (u.1, u.2.rev) := rfl

/-- Forward evaluation of `kingGridFlipSndIso`. -/
@[simp, grind =] lemma kingGridFlipSndIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    kingGridFlipSndIso m n u = (u.1, u.2.rev) := rfl

/-- Inverse evaluation of `kingGridFlipSndIso`. -/
@[simp, grind =] lemma kingGridFlipSndIso_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (kingGridFlipSndIso m n).symm u = (u.1, u.2.rev) := rfl

/-- `kingGridFlipSndIso` is self-inverse. -/
@[simp, grind =] lemma kingGridFlipSndIso_symm (m n : ℕ) :
    (kingGridFlipSndIso m n).symm = kingGridFlipSndIso m n := rfl

/-- Coordinate swap `(u₁, u₂) ↦ (u₂, u₁)` as a graph isomorphism between `kingGridGraph m n` and
`kingGridGraph n m`. -/
def kingGridSwapIso (m n : ℕ) : kingGridGraph m n ≃g kingGridGraph n m where
  toEquiv := Equiv.prodComm (Fin m) (Fin n)
  map_rel_iff' {u v} := by simp [Equiv.prodComm_apply]

/-- Definitional unfolding of `kingGridSwapIso`. -/
lemma kingGridSwapIso_def (m n : ℕ) :
    (kingGridSwapIso m n).toEquiv = Equiv.prodComm (Fin m) (Fin n) := rfl

/-- Forward evaluation of `kingGridSwapIso`. -/
@[simp, grind =] lemma kingGridSwapIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    kingGridSwapIso m n u = u.swap := rfl

/-- Inverse evaluation of `kingGridSwapIso`. -/
@[simp, grind =] lemma kingGridSwapIso_symm_apply {m n : ℕ} (v : Fin n × Fin m) :
    (kingGridSwapIso m n).symm v = v.swap := rfl

/-- The inverse of `kingGridSwapIso m n` is `kingGridSwapIso n m`. -/
@[simp, grind =] lemma kingGridSwapIso_symm (m n : ℕ) :
    (kingGridSwapIso m n).symm = kingGridSwapIso n m := rfl

/-- A cell `r = (r₁, r₂)` in `Fin n × Fin n` is a corner of the $n \times n$ grid if both
coordinates lie on an extreme boundary (`0` or `n - 1`). -/
def IsCorner (n : ℕ) (r : Fin n × Fin n) : Prop :=
  (r.1.val = 0 ∨ r.1.val + 1 = n) ∧ (r.2.val = 0 ∨ r.2.val + 1 = n)

/-- Definitional unfolding of `IsCorner`. -/
lemma isCorner_def (n : ℕ) (r : Fin n × Fin n) :
    IsCorner n r = ((r.1.val = 0 ∨ r.1.val + 1 = n) ∧ (r.2.val = 0 ∨ r.2.val + 1 = n)) := rfl

/-- Characterization of `IsCorner`. -/
@[simp, grind =] theorem isCorner_iff {n : ℕ} {r : Fin n × Fin n} :
    IsCorner n r ↔ (r.1.val = 0 ∨ r.1.val + 1 = n) ∧ (r.2.val = 0 ∨ r.2.val + 1 = n) := .rfl

/-- Decidability of `IsCorner`. -/
instance instDecidableIsCorner (n : ℕ) (r : Fin n × Fin n) : Decidable (IsCorner n r) :=
  inferInstanceAs (Decidable ((r.1.val = 0 ∨ r.1.val + 1 = n) ∧ (r.2.val = 0 ∨ r.2.val + 1 = n)))

/-- The origin `(0, 0)` of a positive-size $n \times n$ grid is a corner. -/
theorem isCorner_zero {n : ℕ} (hn : 0 < n) : IsCorner n (⟨0, hn⟩, ⟨0, hn⟩) :=
  ⟨.inl rfl, .inl rfl⟩

/-- Every corner `r` of an $n \times n$ grid (`0 < n`) can be mapped to `(0, 0)` by a graph
automorphism of `kingGridGraph n n`. -/
theorem exists_iso_corner_to_zero {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n} (hr : IsCorner n r) :
    ∃ φ : kingGridGraph n n ≃g kingGridGraph n n, φ r = (⟨0, hn⟩, ⟨0, hn⟩) := by
  rcases hr with ⟨hr1 | hr1, hr2 | hr2⟩
  · refine ⟨RelIso.refl _, ?_⟩
    exact Prod.ext (Fin.ext hr1) (Fin.ext hr2)
  · refine ⟨kingGridFlipSndIso n n, ?_⟩
    exact Prod.ext (Fin.ext hr1) (Fin.ext (by simp [Fin.val_rev]; omega))
  · refine ⟨kingGridFlipFstIso n n, ?_⟩
    exact Prod.ext (Fin.ext (by simp [Fin.val_rev]; omega)) (Fin.ext hr2)
  · refine ⟨(kingGridFlipFstIso n n).trans (kingGridFlipSndIso n n), ?_⟩
    exact Prod.ext (Fin.ext (by simp [Fin.val_rev]; omega)) (Fin.ext (by simp [Fin.val_rev]; omega))

/-- Simple graph isomorphisms preserve node drainage areas under `Digraph.mapEquiv`. -/
theorem Iso.area_mapEquiv {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G ≃g G') (D : Digraph V) (x : V) :
    area (D.mapEquiv φ.toEquiv) (φ x) = area D x :=
  Iso.area_eq (D.isoMapEquiv φ.toEquiv) x

/-- Digraph isomorphisms preserve node volumes. -/
theorem Iso.volume_eq {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (x : V) : volume E (φ x) = volume D x := by
  classical
  have htr : ∀ {y : W}, TransGen E.Adj y (φ x) ↔ TransGen D.Adj (φ.symm y) x := by
    intro y
    constructor
    · intro h
      have hmap : ∀ {a b : W}, TransGen E.Adj a b → TransGen D.Adj (φ.symm a) (φ.symm b) := by
        intro a b hab
        induction hab with
        | single h1 => exact .single (φ.symm.map_rel_iff.mpr h1)
        | tail _ h1 ih => exact ih.tail (φ.symm.map_rel_iff.mpr h1)
      simpa only [RelIso.symm_apply_apply] using hmap h
    · intro h
      have hmap : ∀ {a b : V}, TransGen D.Adj a b → TransGen E.Adj (φ a) (φ b) := by
        intro a b hab
        induction hab with
        | single h1 => exact .single (φ.map_rel_iff.mpr h1)
        | tail _ h1 ih => exact ih.tail (φ.map_rel_iff.mpr h1)
      simpa only [RelIso.apply_symm_apply] using hmap h
  rw [volume_def, volume_def]
  refine Finset.sum_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ φ.symm.injective h) (fun z hz ↦ ?_) (fun y _ ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr.mp (Finset.mem_filter.mp hy).2⟩
  · refine ⟨φ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.symm_apply_apply z⟩
    rw [htr, φ.symm_apply_apply]
    exact (Finset.mem_filter.mp hz).2
  · have hy_eq : y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
    conv_lhs => rw [hy_eq]
    exact Iso.area_eq φ (φ.symm y)

/-- Simple graph isomorphisms preserve node volumes under `Digraph.mapEquiv`. -/
theorem Iso.volume_mapEquiv {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G ≃g G') (D : Digraph V) (x : V) :
    volume (D.mapEquiv φ.toEquiv) (φ x) = volume D x :=
  Iso.volume_eq (D.isoMapEquiv φ.toEquiv) x

/-- Simple graph isomorphisms preserve unit-link channel network energy under
`Digraph.mapEquiv`. -/
theorem Iso.unitEnergy_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G ≃g G') (γ : ℝ) (D : Digraph V) (r : V) :
    unitEnergy γ (D.mapEquiv φ.toEquiv) (φ r) = unitEnergy γ D r := by
  classical
  rw [unitEnergy_def, unitEnergy_def]
  refine Finset.sum_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ φ.symm.injective h) (fun z hz ↦ ?_) (fun y _ ↦ ?_)
  · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hy ⊢
    exact fun h ↦ hy (φ.symm.injective (h.trans (φ.symm_apply_apply r).symm))
  · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hz
    refine ⟨φ z, ?_, φ.symm_apply_apply z⟩
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    exact fun h ↦ hz (φ.injective h)
  · have hy_eq : y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
    conv_lhs => rw [hy_eq, Iso.area_mapEquiv φ D (φ.symm y)]

/-- Simple graph isomorphisms preserve and reflect global optimality for unit link weights. -/
theorem Iso.isOptimalChannelNetwork_unit_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') {γ : ℝ} {r : V} {D : Digraph V} :
    IsOptimalChannelNetwork G' (φ r) (fun _ _ ↦ 1) γ (D.mapEquiv φ.toEquiv) ↔
      IsOptimalChannelNetwork G r (fun _ _ ↦ 1) γ D := by
  rw [isOptimalChannelNetwork_iff, isOptimalChannelNetwork_iff, Iso.isChannelNetwork_iff]
  refine and_congr_right fun _ ↦ ⟨fun hopt D' hD' ↦ ?_, fun hopt E hE ↦ ?_⟩
  · have hle := hopt (D'.mapEquiv φ.toEquiv) ((Iso.isChannelNetwork_iff φ).mpr hD')
    simpa only [energy_unit_eq_unitEnergy, Iso.unitEnergy_eq] using hle
  · let D' : Digraph V := E.mapEquiv φ.symm.toEquiv
    have hD'_eq : D'.mapEquiv φ.toEquiv = E := by
      ext u v
      rw [Digraph.mapEquiv_adj, Digraph.mapEquiv_adj]
      exact iff_of_eq (congrArg₂ E.Adj (φ.apply_symm_apply u) (φ.apply_symm_apply v))
    have hD' : IsChannelNetwork G r D' := by
      have hsymm : IsChannelNetwork G (φ.symm (φ r)) D' := (Iso.isChannelNetwork_iff φ.symm).mpr hE
      simpa only [RelIso.symm_apply_apply] using hsymm
    have hle := hopt D' hD'
    rw [energy_unit_eq_unitEnergy, energy_unit_eq_unitEnergy, Iso.unitEnergy_eq φ, ← hD'_eq,
      Iso.unitEnergy_eq φ]
    simpa only [energy_unit_eq_unitEnergy] using hle

end GridSymmetriesAndCorners

section ParentTreeConstructor

/-- The functional digraph on `V` with sink `r` in which every non-sink vertex `u ≠ r` has a
single outgoing arc to `p u`. -/
def digraphOfParent {V : Type*} (r : V) (p : V → V) : Digraph V where
  Adj u v := u ≠ r ∧ p u = v

/-- Definitional unfolding of `digraphOfParent`. -/
lemma digraphOfParent_def {V : Type*} (r : V) (p : V → V) :
    digraphOfParent r p = ⟨fun u v ↦ u ≠ r ∧ p u = v⟩ := rfl

/-- Adjacency characterization for `digraphOfParent`. -/
@[simp, grind =] theorem digraphOfParent_adj {V : Type*} {r : V} {p : V → V} {u v : V} :
    (digraphOfParent r p).Adj u v ↔ u ≠ r ∧ p u = v := .rfl

/-- If every vertex `x ≠ r` satisfies `G.Adj x (p x)` and strictly decreases a `ℕ`-valued rank
`rank (p x) < rank x`, then `digraphOfParent r p` is a valid channel network on `(G, r)`. -/
theorem isChannelNetwork_digraphOfParent {V : Type*} {G : SimpleGraph V} (r : V) (p : V → V)
    (rank : V → ℕ) (hadj : ∀ x, x ≠ r → G.Adj x (p x))
    (hrank : ∀ x, x ≠ r → rank (p x) < rank x) :
    IsChannelNetwork G r (digraphOfParent r p) := by
  let D := digraphOfParent r p
  have hsink : D.IsSink r := fun w ⟨hr, _⟩ ↦ hr rfl
  have hle : D.toSimpleGraphInclusive ≤ G := by
    rintro u v ⟨_, huv | hvu⟩
    · rcases huv with ⟨hu, rfl⟩
      exact hadj u hu
    · rcases hvu with ⟨hv, rfl⟩
      exact (hadj v hv).symm
  have hrank_trans : ∀ {a b : V}, TransGen D.Adj a b → rank b < rank a := by
    intro a b hab
    induction hab with
    | single h => exact h.2 ▸ hrank _ h.1
    | tail _ h ih => exact lt_trans (h.2 ▸ hrank _ h.1) ih
  have hacyc : D.IsAcyclic := fun x hxx ↦ lt_irrefl _ (hrank_trans hxx)
  have hsub_out : ∀ x : V, (D.reverse.inNeighborSet x).Subsingleton := by
    intro x y₁ hy₁ y₂ hy₂
    rw [Digraph.mem_inNeighborSet_iff, Digraph.reverse_adj, digraphOfParent_adj] at hy₁ hy₂
    exact hy₁.2.symm.trans hy₂.2
  have hout : D.reverse.IsOutForest :=
    Digraph.isOutForest_iff.mpr
      ⟨Digraph.isAcyclic_reverse_iff.mpr hacyc, fun _ _ v h₁ h₂ ↦ hsub_out v h₁ h₂⟩
  have hreach_aux : ∀ k : ℕ, ∀ x : V, rank x = k → ReflTransGen D.Adj x r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      subst hx
      by_cases hxr : x = r
      · exact hxr ▸ .refl
      · exact .head ⟨hxr, rfl⟩ (ih (rank (p x)) (hrank x hxr) (p x) rfl)
  have hconn : D.reverse.toSimpleGraphInclusive.Connected := by
    rw [Digraph.toSimpleGraphInclusive_reverse]
    exact @SimpleGraph.Connected.mk _ _
      (fun u v ↦ (Digraph.reflTransGen_imp_reachable (hreach_aux (rank u) u rfl)).trans
        (Digraph.reflTransGen_imp_reachable (hreach_aux (rank v) v rfl)).symm) ⟨r⟩
  have htree : D.reverse.IsRootedTree := by
    rw [Digraph.isRootedTree_iff, Digraph.isOrientedTree_iff, SimpleGraph.isTree_iff]
    exact ⟨⟨hout.isOriented, hconn, hout.isAcyclic_toSimpleGraphInclusive⟩, hsub_out⟩
  exact ⟨htree, hsink, hle⟩

end ParentTreeConstructor

section CubeGrid

/-- The 3D Manhattan ($\ell_1$) distance $|u_1 - v_1| + |u_2 - v_2| + |u_3 - v_3|$ between two
cells of the $n \times n \times n$ cubic grid $\mathrm{Fin}\,n \times \mathrm{Fin}\,n \times
\mathrm{Fin}\,n$. -/
def cubeGridDist {n : ℕ} (u v : Fin n × Fin n × Fin n) : ℕ :=
  ((u.1 : ℤ) - v.1).natAbs + ((u.2.1 : ℤ) - v.2.1).natAbs + ((u.2.2 : ℤ) - v.2.2).natAbs

/-- Definitional unfolding of `cubeGridDist`. -/
lemma cubeGridDist_def {n : ℕ} (u v : Fin n × Fin n × Fin n) :
    cubeGridDist u v =
      ((u.1 : ℤ) - v.1).natAbs + ((u.2.1 : ℤ) - v.2.1).natAbs +
        ((u.2.2 : ℤ) - v.2.2).natAbs := rfl

/-- Reflexivity of `cubeGridDist`. -/
@[simp, grind =] lemma cubeGridDist_self {n : ℕ} (u : Fin n × Fin n × Fin n) :
    cubeGridDist u u = 0 := by
  simp [cubeGridDist_def]

/-- `cubeGridDist` vanishes if and only if the two cells are equal. -/
@[simp, grind =] lemma cubeGridDist_eq_zero {n : ℕ} {u v : Fin n × Fin n × Fin n} :
    cubeGridDist u v = 0 ↔ u = v := by
  rw [cubeGridDist_def, Prod.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- Symmetry of `cubeGridDist`. -/
lemma cubeGridDist_comm {n : ℕ} (u v : Fin n × Fin n × Fin n) :
    cubeGridDist u v = cubeGridDist v u := by
  rw [cubeGridDist_def, cubeGridDist_def]
  omega

/-- Triangle inequality for `cubeGridDist`. -/
lemma cubeGridDist_triangle {n : ℕ} (u v w : Fin n × Fin n × Fin n) :
    cubeGridDist u w ≤ cubeGridDist u v + cubeGridDist v w := by
  rw [cubeGridDist_def, cubeGridDist_def, cubeGridDist_def]
  omega

/-- `cubeGridDist` agrees with `Combinatorics.Grid.intL1Dist` on `Fin 3 → ℤ`. -/
theorem cubeGridDist_eq_intL1Dist {n : ℕ} (u v : Fin n × Fin n × Fin n) :
    cubeGridDist u v =
      Combinatorics.Grid.intL1Dist ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)]
        ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)] := by
  rw [cubeGridDist_def, Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
    Fin.sum_univ_three]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The 3D Chebyshev ($\ell_\infty$) distance $\max(|u_1 - v_1|, |u_2 - v_2|, |u_3 - v_3|)$
between two cells of the $n \times n \times n$ cubic grid. -/
def cubeStarDist {n : ℕ} (u v : Fin n × Fin n × Fin n) : ℕ :=
  max ((u.1 : ℤ) - v.1).natAbs (max ((u.2.1 : ℤ) - v.2.1).natAbs ((u.2.2 : ℤ) - v.2.2).natAbs)

/-- Definitional unfolding of `cubeStarDist`. -/
lemma cubeStarDist_def {n : ℕ} (u v : Fin n × Fin n × Fin n) :
    cubeStarDist u v =
      max ((u.1 : ℤ) - v.1).natAbs
        (max ((u.2.1 : ℤ) - v.2.1).natAbs ((u.2.2 : ℤ) - v.2.2).natAbs) := rfl

/-- Reflexivity of `cubeStarDist`. -/
@[simp, grind =] lemma cubeStarDist_self {n : ℕ} (u : Fin n × Fin n × Fin n) :
    cubeStarDist u u = 0 := by
  simp [cubeStarDist_def]

/-- `cubeStarDist` vanishes if and only if the two cells are equal. -/
@[simp, grind =] lemma cubeStarDist_eq_zero {n : ℕ} {u v : Fin n × Fin n × Fin n} :
    cubeStarDist u v = 0 ↔ u = v := by
  rw [cubeStarDist_def, Prod.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- Symmetry of `cubeStarDist`. -/
lemma cubeStarDist_comm {n : ℕ} (u v : Fin n × Fin n × Fin n) :
    cubeStarDist u v = cubeStarDist v u := by
  rw [cubeStarDist_def, cubeStarDist_def]
  omega

/-- Triangle inequality for `cubeStarDist`. -/
lemma cubeStarDist_triangle {n : ℕ} (u v w : Fin n × Fin n × Fin n) :
    cubeStarDist u w ≤ cubeStarDist u v + cubeStarDist v w := by
  rw [cubeStarDist_def, cubeStarDist_def, cubeStarDist_def]
  have h1 : ((u.1 : ℤ) - w.1).natAbs ≤ ((u.1 : ℤ) - v.1).natAbs + ((v.1 : ℤ) - w.1).natAbs := by
    omega
  have h2 :
      ((u.2.1 : ℤ) - w.2.1).natAbs ≤
        ((u.2.1 : ℤ) - v.2.1).natAbs + ((v.2.1 : ℤ) - w.2.1).natAbs := by
    omega
  have h3 :
      ((u.2.2 : ℤ) - w.2.2).natAbs ≤
        ((u.2.2 : ℤ) - v.2.2).natAbs + ((v.2.2 : ℤ) - w.2.2).natAbs := by
    omega
  refine max_le (h1.trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    (max_le
      (h2.trans (Nat.add_le_add ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
      (h3.trans (Nat.add_le_add ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))))

/-- `cubeStarDist` is bounded above by `cubeGridDist`. -/
lemma cubeStarDist_le_cubeGridDist {n : ℕ} (u v : Fin n × Fin n × Fin n) :
    cubeStarDist u v ≤ cubeGridDist u v := by
  rw [cubeStarDist_def, cubeGridDist_def]
  omega

/-- `cubeStarDist` agrees with `Combinatorics.Grid.intLInfDist` on `Fin 3 → ℤ`. -/
theorem cubeStarDist_eq_intLInfDist {n : ℕ} (u v : Fin n × Fin n × Fin n) :
    cubeStarDist u v =
      Combinatorics.Grid.intLInfDist ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)]
        ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)] := by
  apply le_antisymm
  · rw [cubeStarDist_def]
    refine max_le ?_ (max_le ?_ ?_)
    · have h0 := Combinatorics.Grid.natAbs_le_intLInfNorm
        (![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)] - ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]) 0
      rw [← Combinatorics.Grid.intLInfDist_def] at h0
      simp only [Pi.sub_apply, Matrix.cons_val_zero] at h0
      exact h0
    · have h1 := Combinatorics.Grid.natAbs_le_intLInfNorm
        (![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)] - ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]) 1
      rw [← Combinatorics.Grid.intLInfDist_def] at h1
      simp only [Pi.sub_apply, Matrix.cons_val_one] at h1
      exact h1
    · have h2 := Combinatorics.Grid.natAbs_le_intLInfNorm
        (![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)] - ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]) 2
      rw [← Combinatorics.Grid.intLInfDist_def] at h2
      simp only [Pi.sub_apply, Matrix.cons_val] at h2
      exact h2
  · rw [Combinatorics.Grid.intLInfDist_le_iff, cubeStarDist_def]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The 3D 6-neighbor cubic lattice graph on `Fin n × Fin n × Fin n`, with adjacency given by
unit $\ell_1$ distance `cubeGridDist u v = 1`. -/
def cubeGridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n × Fin n) where
  Adj u v := cubeGridDist u v = 1
  symm := ⟨fun _ _ h ↦ (cubeGridDist_comm _ _).trans h⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `cubeGridGraph`. -/
lemma cubeGridGraph_def (n : ℕ) :
    cubeGridGraph n =
      { Adj := fun u v ↦ cubeGridDist u v = 1
        symm := ⟨fun _ _ h ↦ (cubeGridDist_comm _ _).trans h⟩
        loopless := ⟨fun u h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `cubeGridGraph` is unit 3D Manhattan distance. -/
@[simp, grind =] lemma cubeGridGraph_adj {n : ℕ} {u v : Fin n × Fin n × Fin n} :
    (cubeGridGraph n).Adj u v ↔ cubeGridDist u v = 1 := Iff.rfl

/-- Decidable adjacency instance on `cubeGridGraph`. -/
instance instDecidableRelCubeGridGraphAdj (n : ℕ) :
    DecidableRel (cubeGridGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cubeGridDist u v = 1))

/-- Identification of `cubeGridGraph n` as the Cartesian box product of `SimpleGraph.pathGraph n`
and `Combinatorics.Grid.rectGridGraph n n`. -/
theorem cubeGridGraph_eq_boxProd (n : ℕ) :
    cubeGridGraph n =
      SimpleGraph.boxProd (SimpleGraph.pathGraph n) (Combinatorics.Grid.rectGridGraph n n) := by
  ext u v
  rw [cubeGridGraph_adj, cubeGridDist_def, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    Combinatorics.Grid.rectGridGraph_adj_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- Canonical graph embedding of `cubeGridGraph n` into `SimpleGraph.intLatticeGraph 3`. -/
def cubeGridToIntLatticeEmbedding (n : ℕ) :
    cubeGridGraph n ↪g SimpleGraph.intLatticeGraph 3 where
  toEmbedding :=
    { toFun := fun u ↦ ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)]
      inj' := by
        intro u v h
        have h0 : (u.1 : ℤ) = v.1 := by simpa using congr_fun h 0
        have h1 : (u.2.1 : ℤ) = v.2.1 := by simpa using congr_fun h 1
        have h2 : (u.2.2 : ℤ) = v.2.2 := by simpa using congr_fun h 2
        exact Prod.ext (Fin.ext (Int.ofNat.inj h0))
          (Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))) }
  map_rel_iff' {u v} := by
    rw [Function.Embedding.coeFn_mk, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      ← cubeGridDist_eq_intL1Dist, cubeGridGraph_adj]

/-- Definitional unfolding of the underlying map of `cubeGridToIntLatticeEmbedding`. -/
lemma cubeGridToIntLatticeEmbedding_def (n : ℕ) :
    (cubeGridToIntLatticeEmbedding n : Fin n × Fin n × Fin n → Fin 3 → ℤ) =
      fun u ↦ ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)] := rfl

/-- Coordinate evaluation of `cubeGridToIntLatticeEmbedding`. -/
@[simp, grind =] lemma cubeGridToIntLatticeEmbedding_apply {n : ℕ} (u : Fin n × Fin n × Fin n) :
    cubeGridToIntLatticeEmbedding n u = ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)] := rfl

/-- Every vertex in `cubeGridGraph n` has degree at most $6$. -/
theorem degree_cubeGridGraph_le_six (n : ℕ) (v : Fin n × Fin n × Fin n) :
    (cubeGridGraph n).degree v ≤ 6 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  calc
    Fintype.card ((cubeGridGraph n).neighborSet v)
        ≤ Fintype.card ((SimpleGraph.intLatticeGraph 3).neighborSet
            (cubeGridToIntLatticeEmbedding n v)) :=
      Fintype.card_le_of_embedding ((cubeGridToIntLatticeEmbedding n).mapNeighborSet v)
    _ = (SimpleGraph.intLatticeGraph 3).degree (cubeGridToIntLatticeEmbedding n v) :=
      SimpleGraph.card_neighborSet_eq_degree _ _
    _ = 6 := by rw [SimpleGraph.intLatticeGraph_degree]

/-- The 3D 26-neighbor cubic star graph on `Fin n × Fin n × Fin n`, with adjacency given by
unit $\ell_\infty$ distance `cubeStarDist u v = 1`. -/
def cubeStarGraph (n : ℕ) : SimpleGraph (Fin n × Fin n × Fin n) where
  Adj u v := cubeStarDist u v = 1
  symm := ⟨fun _ _ h ↦ (cubeStarDist_comm _ _).trans h⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `cubeStarGraph`. -/
lemma cubeStarGraph_def (n : ℕ) :
    cubeStarGraph n =
      { Adj := fun u v ↦ cubeStarDist u v = 1
        symm := ⟨fun _ _ h ↦ (cubeStarDist_comm _ _).trans h⟩
        loopless := ⟨fun u h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `cubeStarGraph` is unit 3D Chebyshev distance. -/
@[simp, grind =] lemma cubeStarGraph_adj {n : ℕ} {u v : Fin n × Fin n × Fin n} :
    (cubeStarGraph n).Adj u v ↔ cubeStarDist u v = 1 := Iff.rfl

/-- Decidable adjacency instance on `cubeStarGraph`. -/
instance instDecidableRelCubeStarGraphAdj (n : ℕ) :
    DecidableRel (cubeStarGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cubeStarDist u v = 1))

/-- Coordinate characterization of adjacency in `cubeStarGraph`: two cells are adjacent if and
only if they are distinct and differ by at most $1$ in each of the three coordinates. -/
theorem cubeStarGraph_adj_iff {n : ℕ} {u v : Fin n × Fin n × Fin n} :
    (cubeStarGraph n).Adj u v ↔
      u ≠ v ∧ ((u.1 : ℤ) - v.1).natAbs ≤ 1 ∧ ((u.2.1 : ℤ) - v.2.1).natAbs ≤ 1 ∧
        ((u.2.2 : ℤ) - v.2.2).natAbs ≤ 1 := by
  rw [cubeStarGraph_adj, cubeStarDist_def, ne_eq, Prod.ext_iff, Prod.ext_iff,
    Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- Canonical graph embedding of `cubeStarGraph n` into `Combinatorics.Grid.intStarGraph 3`. -/
def cubeStarToIntStarEmbedding (n : ℕ) :
    cubeStarGraph n ↪g Combinatorics.Grid.intStarGraph 3 where
  toEmbedding :=
    { toFun := fun u ↦ ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)]
      inj' := by
        intro u v h
        have h0 : (u.1 : ℤ) = v.1 := by simpa using congr_fun h 0
        have h1 : (u.2.1 : ℤ) = v.2.1 := by simpa using congr_fun h 1
        have h2 : (u.2.2 : ℤ) = v.2.2 := by simpa using congr_fun h 2
        exact Prod.ext (Fin.ext (Int.ofNat.inj h0))
          (Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))) }
  map_rel_iff' {u v} := by
    rw [Function.Embedding.coeFn_mk, Combinatorics.Grid.intStarGraph_adj_iff,
      ← cubeStarDist_eq_intLInfDist, cubeStarGraph_adj]

/-- Definitional unfolding of the underlying map of `cubeStarToIntStarEmbedding`. -/
lemma cubeStarToIntStarEmbedding_def (n : ℕ) :
    (cubeStarToIntStarEmbedding n : Fin n × Fin n × Fin n → Fin 3 → ℤ) =
      fun u ↦ ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)] := rfl

/-- Coordinate evaluation of `cubeStarToIntStarEmbedding`. -/
@[simp, grind =] lemma cubeStarToIntStarEmbedding_apply {n : ℕ} (u : Fin n × Fin n × Fin n) :
    cubeStarToIntStarEmbedding n u = ![(u.1 : ℤ), (u.2.1 : ℤ), (u.2.2 : ℤ)] := rfl

/-- Every vertex in `cubeStarGraph n` has degree at most $26$. -/
theorem degree_cubeStarGraph_le_twentySix (n : ℕ) (v : Fin n × Fin n × Fin n) :
    (cubeStarGraph n).degree v ≤ 26 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  calc
    Fintype.card ((cubeStarGraph n).neighborSet v)
        ≤ Fintype.card ((Combinatorics.Grid.intStarGraph 3).neighborSet
            (cubeStarToIntStarEmbedding n v)) :=
      Fintype.card_le_of_embedding ((cubeStarToIntStarEmbedding n).mapNeighborSet v)
    _ = (Combinatorics.Grid.intStarGraph 3).degree (cubeStarToIntStarEmbedding n v) :=
      SimpleGraph.card_neighborSet_eq_degree _ _
    _ = ((Combinatorics.Grid.intStarGraph 3).neighborFinset
          (cubeStarToIntStarEmbedding n v)).card :=
      (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ = (Combinatorics.Grid.intStarNeighbors (cubeStarToIntStarEmbedding n v)).card := by
      rw [Combinatorics.Grid.intStarGraph_neighborFinset]
    _ = 26 := by rw [Combinatorics.Grid.card_intStarNeighbors]; norm_num

/-- `cubeGridGraph n` is a spanning subgraph of `cubeStarGraph n`. -/
theorem cubeGridGraph_le_cubeStarGraph (n : ℕ) : cubeGridGraph n ≤ cubeStarGraph n := by
  intro u v huv
  rw [cubeGridGraph_adj, cubeGridDist_def] at huv
  rw [cubeStarGraph_adj, cubeStarDist_def]
  omega

/-- `cubeGridGraph n` is preconnected for all $n \in \mathbb{N}$. -/
theorem preconnected_cubeGridGraph (n : ℕ) : (cubeGridGraph n).Preconnected := by
  rw [cubeGridGraph_eq_boxProd]
  exact (SimpleGraph.preconnected_pathGraph n).boxProd
    (Combinatorics.Grid.preconnected_rectGridGraph n n)

/-- For $0 < n$, `cubeGridGraph n` is connected. -/
theorem connected_cubeGridGraph {n : ℕ} (hn : 0 < n) : (cubeGridGraph n).Connected :=
  @SimpleGraph.Connected.mk _ _ (preconnected_cubeGridGraph n) ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩)⟩

/-- `cubeStarGraph n` is preconnected for all $n \in \mathbb{N}$. -/
theorem preconnected_cubeStarGraph (n : ℕ) : (cubeStarGraph n).Preconnected := by
  intro u v
  obtain ⟨w⟩ := preconnected_cubeGridGraph n u v
  exact ⟨w.map (SimpleGraph.Hom.ofLE (cubeGridGraph_le_cubeStarGraph n))⟩

/-- For $0 < n$, `cubeStarGraph n` is connected. -/
theorem connected_cubeStarGraph {n : ℕ} (hn : 0 < n) : (cubeStarGraph n).Connected :=
  @SimpleGraph.Connected.mk _ _ (preconnected_cubeStarGraph n) ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩)⟩

/-- Parent map on the $2 \times 2 \times 2$ cubic grid routing toward `(0, 0, 0)` by zeroing the
last nonzero coordinate. -/
def cubeTwoParent (u : Fin 2 × Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
  if u.2.2 = 1 then (u.1, u.2.1, 0)
  else if u.2.1 = 1 then (u.1, 0, 0)
  else (0, 0, 0)

/-- Definitional unfolding of `cubeTwoParent`. -/
lemma cubeTwoParent_def (u : Fin 2 × Fin 2 × Fin 2) :
    cubeTwoParent u =
      (if u.2.2 = 1 then (u.1, u.2.1, 0)
       else if u.2.1 = 1 then (u.1, 0, 0)
       else (0, 0, 0)) := rfl

/-- Explicit $2 \times 2 \times 2$ channel network rooted at `(0, 0, 0)`. -/
def cubeTwoTree : Digraph (Fin 2 × Fin 2 × Fin 2) :=
  digraphOfParent (0, 0, 0) cubeTwoParent

/-- Definitional unfolding of `cubeTwoTree`. -/
lemma cubeTwoTree_def : cubeTwoTree = digraphOfParent (0, 0, 0) cubeTwoParent := rfl

/-- Adjacency characterization for `cubeTwoTree`. -/
@[simp] theorem cubeTwoTree_adj {u v : Fin 2 × Fin 2 × Fin 2} :
    cubeTwoTree.Adj u v ↔ u ≠ (0, 0, 0) ∧ cubeTwoParent u = v := .rfl

/-- `cubeTwoTree` is a valid channel network on `cubeGridGraph 2` with outlet `(0, 0, 0)`. -/
theorem isChannelNetwork_cubeTwoTree :
    IsChannelNetwork (cubeGridGraph 2) (0, 0, 0) cubeTwoTree := by
  refine isChannelNetwork_digraphOfParent (0, 0, 0) cubeTwoParent
    (fun u ↦ u.1.val + u.2.1.val + u.2.2.val) ?_ ?_
  · intro x hx
    rw [cubeGridGraph_adj, cubeGridDist_def]
    rcases x with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [cubeTwoParent]
  · intro x hx
    rcases x with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [cubeTwoParent]

/-- `cubeTwoTree` is also a valid channel network on `cubeStarGraph 2` with outlet `(0, 0, 0)`. -/
theorem isChannelNetwork_cubeTwoTree_star :
    IsChannelNetwork (cubeStarGraph 2) (0, 0, 0) cubeTwoTree := by
  have h := isChannelNetwork_cubeTwoTree
  rw [isChannelNetwork_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.trans (cubeGridGraph_le_cubeStarGraph 2)⟩

private lemma area_cubeTwoTree_step (x : Fin 2 × Fin 2 × Fin 2)
    (S : Finset (Fin 2 × Fin 2 × Fin 2))
    (hS : ∀ y : Fin 2 × Fin 2 × Fin 2, (y ≠ (0, 0, 0) ∧ cubeTwoParent y = x) ↔ y ∈ S) :
    area cubeTwoTree x = (∑ y ∈ S, area cubeTwoTree y) + 1 := by
  rw [isChannelNetwork_cubeTwoTree.area_eq_sum_children_add_one]
  have hc : children cubeTwoTree x = S := by
    ext y; rw [mem_children_iff, cubeTwoTree_adj]; exact hS y
  rw [hc]

/-- Exact drainage areas for all 8 nodes of the $2 \times 2 \times 2$ channel network
`cubeTwoTree`. -/
theorem area_cubeTwoTree :
    area cubeTwoTree (0, 0, 0) = 8 ∧ area cubeTwoTree (0, 0, 1) = 1 ∧
    area cubeTwoTree (0, 1, 0) = 2 ∧ area cubeTwoTree (0, 1, 1) = 1 ∧
    area cubeTwoTree (1, 0, 0) = 4 ∧ area cubeTwoTree (1, 0, 1) = 1 ∧
    area cubeTwoTree (1, 1, 0) = 2 ∧ area cubeTwoTree (1, 1, 1) = 1 := by
  have h001 : area cubeTwoTree (0, 0, 1) = 1 := by
    rw [area_cubeTwoTree_step (0, 0, 1) ∅ (by decide), Finset.sum_empty]
  have h011 : area cubeTwoTree (0, 1, 1) = 1 := by
    rw [area_cubeTwoTree_step (0, 1, 1) ∅ (by decide), Finset.sum_empty]
  have h101 : area cubeTwoTree (1, 0, 1) = 1 := by
    rw [area_cubeTwoTree_step (1, 0, 1) ∅ (by decide), Finset.sum_empty]
  have h111 : area cubeTwoTree (1, 1, 1) = 1 := by
    rw [area_cubeTwoTree_step (1, 1, 1) ∅ (by decide), Finset.sum_empty]
  have h010 : area cubeTwoTree (0, 1, 0) = 2 := by
    rw [area_cubeTwoTree_step (0, 1, 0) {(0, 1, 1)} (by decide), Finset.sum_singleton, h011]
  have h110 : area cubeTwoTree (1, 1, 0) = 2 := by
    rw [area_cubeTwoTree_step (1, 1, 0) {(1, 1, 1)} (by decide), Finset.sum_singleton, h111]
  have h100 : area cubeTwoTree (1, 0, 0) = 4 := by
    rw [area_cubeTwoTree_step (1, 0, 0) {(1, 0, 1), (1, 1, 0)} (by decide),
      Finset.sum_pair (by decide), h101, h110]
  have h000 : area cubeTwoTree (0, 0, 0) = 8 := by
    rw [area_cubeTwoTree_step (0, 0, 0) {(0, 0, 1), (0, 1, 0), (1, 0, 0)} (by decide)]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), h001, h010, h100]
    norm_num
  exact ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩

/-- Exact root volume `volume cubeTwoTree (0, 0, 0) = 12`. -/
theorem volume_cubeTwoTree_root : volume cubeTwoTree (0, 0, 0) = 12 := by
  classical
  have h := unitEnergy_one_eq_volume_root isChannelNetwork_cubeTwoTree
  rw [unitEnergy_def] at h
  have hsum :
      (@Finset.erase (Fin 2 × Fin 2 × Fin 2) (Classical.decEq _) Finset.univ (0, 0, 0)).sum
        (fun x ↦ (area cubeTwoTree x : ℝ) ^ (1 : ℝ)) =
      (∑ x : Fin 2 × Fin 2 × Fin 2, (area cubeTwoTree x : ℝ)) -
        (area cubeTwoTree (0, 0, 0) : ℝ) := by
    have hadd := @Finset.add_sum_erase (Fin 2 × Fin 2 × Fin 2) ℝ _ (Classical.decEq _)
      Finset.univ (fun x ↦ (area cubeTwoTree x : ℝ) ^ (1 : ℝ)) (0, 0, 0) (Finset.mem_univ _)
    simp only [Real.rpow_one] at hadd ⊢
    linarith
  rw [hsum, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
  rcases area_cubeTwoTree with ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩
  rw [h000, h001, h010, h011, h100, h101, h110, h111] at h
  norm_num at h
  exact_mod_cast h.symm

end CubeGrid

section FigureOneWitness

/-- Parent map for the explicit `4 × 4` orthogonal channel tree on `Fin 4 × Fin 4` with outlet
`(0, 0)`. -/
def fig1OrthParent (u : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if u.1.val ≤ u.2.val then
    if u.2.val = 0 then (0, 0) else (u.1, ⟨u.2.val - 1, by omega⟩)
  else
    (⟨u.1.val - 1, by omega⟩, u.2)

/-- Definitional unfolding of `fig1OrthParent`. -/
lemma fig1OrthParent_def (u : Fin 4 × Fin 4) :
    fig1OrthParent u =
      (if u.1.val ≤ u.2.val then
        if u.2.val = 0 then (0, 0) else (u.1, ⟨u.2.val - 1, by omega⟩)
       else
        (⟨u.1.val - 1, by omega⟩, u.2)) := rfl

/-- The explicit `4 × 4` orthogonal spanning tree `fig1OrthTree : Digraph (Fin 4 × Fin 4)` with
outlet `(0, 0)`. -/
def fig1OrthTree : Digraph (Fin 4 × Fin 4) :=
  digraphOfParent (0, 0) fig1OrthParent

/-- Definitional unfolding of `fig1OrthTree`. -/
lemma fig1OrthTree_def : fig1OrthTree = digraphOfParent (0, 0) fig1OrthParent := rfl

/-- Adjacency characterization for `fig1OrthTree`. -/
@[simp] theorem fig1OrthTree_adj {u v : Fin 4 × Fin 4} :
    fig1OrthTree.Adj u v ↔ u ≠ (0, 0) ∧ fig1OrthParent u = v := .rfl

/-- `fig1OrthTree` is a valid channel network on `Combinatorics.Grid.rectGridGraph 4 4` with
outlet `(0, 0)`. -/
theorem isChannelNetwork_fig1OrthTree :
    IsChannelNetwork (Combinatorics.Grid.rectGridGraph 4 4) (0, 0) fig1OrthTree := by
  refine isChannelNetwork_digraphOfParent (0, 0) fig1OrthParent (fun u ↦ u.1.val + u.2.val) ?_ ?_
  · intro x hx
    rw [Combinatorics.Grid.rectGridGraph_adj_iff]
    rw [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff] at hx
    simp only [Fin.val_zero] at hx
    dsimp only [fig1OrthParent]
    split_ifs with hle h0
    · omega
    · exact Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩
    · exact Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
  · intro x hx
    rw [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff] at hx
    simp only [Fin.val_zero] at hx
    dsimp only [fig1OrthParent]
    split_ifs <;> simp <;> omega

private lemma children_fig1OrthTree_eq (x : Fin 4 × Fin 4) (S : Finset (Fin 4 × Fin 4))
    (hS : ∀ y : Fin 4 × Fin 4, (y ≠ (0, 0) ∧ fig1OrthParent y = x) ↔ y ∈ S) :
    children fig1OrthTree x = S := by
  ext y
  rw [mem_children_iff, fig1OrthTree_adj]
  exact hS y

private lemma area_fig1OrthTree_step (x : Fin 4 × Fin 4) (S : Finset (Fin 4 × Fin 4))
    (hS : ∀ y : Fin 4 × Fin 4, (y ≠ (0, 0) ∧ fig1OrthParent y = x) ↔ y ∈ S) :
    area fig1OrthTree x = (∑ y ∈ S, area fig1OrthTree y) + 1 := by
  rw [isChannelNetwork_fig1OrthTree.area_eq_sum_children_add_one, children_fig1OrthTree_eq x S hS]

/-- Exact drainage areas for all 16 nodes of `fig1OrthTree`. -/
theorem area_fig1OrthTree :
    area fig1OrthTree (0, 0) = 16 ∧ area fig1OrthTree (0, 1) = 3 ∧
    area fig1OrthTree (0, 2) = 2 ∧ area fig1OrthTree (0, 3) = 1 ∧
    area fig1OrthTree (1, 0) = 12 ∧ area fig1OrthTree (1, 1) = 9 ∧
    area fig1OrthTree (1, 2) = 2 ∧ area fig1OrthTree (1, 3) = 1 ∧
    area fig1OrthTree (2, 0) = 2 ∧ area fig1OrthTree (2, 1) = 6 ∧
    area fig1OrthTree (2, 2) = 4 ∧ area fig1OrthTree (2, 3) = 1 ∧
    area fig1OrthTree (3, 0) = 1 ∧ area fig1OrthTree (3, 1) = 1 ∧
    area fig1OrthTree (3, 2) = 2 ∧ area fig1OrthTree (3, 3) = 1 := by
  have h03 : area fig1OrthTree (0, 3) = 1 := by
    rw [area_fig1OrthTree_step (0, 3) ∅ (by decide), Finset.sum_empty]
  have h13 : area fig1OrthTree (1, 3) = 1 := by
    rw [area_fig1OrthTree_step (1, 3) ∅ (by decide), Finset.sum_empty]
  have h23 : area fig1OrthTree (2, 3) = 1 := by
    rw [area_fig1OrthTree_step (2, 3) ∅ (by decide), Finset.sum_empty]
  have h33 : area fig1OrthTree (3, 3) = 1 := by
    rw [area_fig1OrthTree_step (3, 3) ∅ (by decide), Finset.sum_empty]
  have h31 : area fig1OrthTree (3, 1) = 1 := by
    rw [area_fig1OrthTree_step (3, 1) ∅ (by decide), Finset.sum_empty]
  have h30 : area fig1OrthTree (3, 0) = 1 := by
    rw [area_fig1OrthTree_step (3, 0) ∅ (by decide), Finset.sum_empty]
  have h02 : area fig1OrthTree (0, 2) = 2 := by
    rw [area_fig1OrthTree_step (0, 2) {(0, 3)} (by decide), Finset.sum_singleton, h03]
  have h01 : area fig1OrthTree (0, 1) = 3 := by
    rw [area_fig1OrthTree_step (0, 1) {(0, 2)} (by decide), Finset.sum_singleton, h02]
  have h12 : area fig1OrthTree (1, 2) = 2 := by
    rw [area_fig1OrthTree_step (1, 2) {(1, 3)} (by decide), Finset.sum_singleton, h13]
  have h32 : area fig1OrthTree (3, 2) = 2 := by
    rw [area_fig1OrthTree_step (3, 2) {(3, 3)} (by decide), Finset.sum_singleton, h33]
  have h22 : area fig1OrthTree (2, 2) = 4 := by
    rw [area_fig1OrthTree_step (2, 2) {(2, 3), (3, 2)} (by decide),
      Finset.sum_pair (by decide), h23, h32]
  have h21 : area fig1OrthTree (2, 1) = 6 := by
    rw [area_fig1OrthTree_step (2, 1) {(2, 2), (3, 1)} (by decide),
      Finset.sum_pair (by decide), h22, h31]
  have h11 : area fig1OrthTree (1, 1) = 9 := by
    rw [area_fig1OrthTree_step (1, 1) {(1, 2), (2, 1)} (by decide),
      Finset.sum_pair (by decide), h12, h21]
  have h20 : area fig1OrthTree (2, 0) = 2 := by
    rw [area_fig1OrthTree_step (2, 0) {(3, 0)} (by decide), Finset.sum_singleton, h30]
  have h10 : area fig1OrthTree (1, 0) = 12 := by
    rw [area_fig1OrthTree_step (1, 0) {(1, 1), (2, 0)} (by decide),
      Finset.sum_pair (by decide), h11, h20]
  have h00 : area fig1OrthTree (0, 0) = 16 := by
    rw [area_fig1OrthTree_step (0, 0) {(0, 1), (1, 0)} (by decide),
      Finset.sum_pair (by decide), h01, h10]
  exact ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩

/-- Exact unit-link energy `unitEnergy γ fig1OrthTree (0, 0)` for arbitrary exponent `γ`. -/
theorem unitEnergy_fig1OrthTree (γ : ℝ) :
    unitEnergy γ fig1OrthTree (0, 0) =
      6 + 4 * (2 : ℝ) ^ γ + (3 : ℝ) ^ γ + (4 : ℝ) ^ γ +
        (6 : ℝ) ^ γ + (9 : ℝ) ^ γ + (12 : ℝ) ^ γ := by
  classical
  rw [unitEnergy_def]
  have hsum :
      (@Finset.erase (Fin 4 × Fin 4) (Classical.decEq _) Finset.univ (0, 0)).sum
        (fun x ↦ (area fig1OrthTree x : ℝ) ^ γ) =
      (∑ x : Fin 4 × Fin 4, (area fig1OrthTree x : ℝ) ^ γ) -
        (area fig1OrthTree (0, 0) : ℝ) ^ γ := by
    have hadd := @Finset.add_sum_erase (Fin 4 × Fin 4) ℝ _ (Classical.decEq _)
      Finset.univ (fun x ↦ (area fig1OrthTree x : ℝ) ^ γ) (0, 0) (Finset.mem_univ _)
    linarith
  rw [hsum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  rcases area_fig1OrthTree with
    ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  norm_num
  ring

/-- Exact root volume `volume fig1OrthTree (0, 0) = 48`. -/
theorem volume_fig1OrthTree_root : volume fig1OrthTree (0, 0) = 48 := by
  have h := unitEnergy_one_eq_volume_root isChannelNetwork_fig1OrthTree
  rw [unitEnergy_fig1OrthTree 1] at h
  norm_num at h
  exact_mod_cast h.symm

/-- Exact closed-form $\gamma = 1/2$ energy of `fig1OrthTree`:
`11 + 4 * Real.sqrt 2 + 3 * Real.sqrt 3 + Real.sqrt 6`. -/
theorem unitEnergy_half_fig1OrthTree :
    unitEnergy (1 / 2) fig1OrthTree (0, 0) =
      11 + 4 * Real.sqrt 2 + 3 * Real.sqrt 3 + Real.sqrt 6 := by
  rw [unitEnergy_fig1OrthTree (1 / 2)]
  simp only [← Real.sqrt_eq_rpow]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h4, h9, h12]
  ring

/-- Rigorous numerical enclosure
`(24.3024964149 : ℝ) < unitEnergy (1 / 2) fig1OrthTree (0, 0) < 24.3024964150`. -/
theorem unitEnergy_half_fig1OrthTree_bounds :
    (24.3024964149 : ℝ) < unitEnergy (1 / 2) fig1OrthTree (0, 0) ∧
      unitEnergy (1 / 2) fig1OrthTree (0, 0) < 24.3024964150 := by
  rw [unitEnergy_half_fig1OrthTree]
  have hs2_lo : (1.414213562373 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1.414213562374 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_lo : (1.732050807568 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1.732050807569 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs6_lo : (2.449489742783 : ℝ) < Real.sqrt 6 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs6_hi : Real.sqrt 6 < (2.449489742784 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

end FigureOneWitness

section Witnesses

/-- Non-tautology separation between `rectGridGraph`, `triangulatedGridGraph`, `kingGridGraph`,
and between `cubeGridGraph` and `cubeStarGraph`, together with positive and negative corner
witnesses. -/
theorem gridNetwork_separation_witnesses :
    (kingGridGraph 4 4).Adj ((0 : Fin 4), (0 : Fin 4)) ((1 : Fin 4), (1 : Fin 4)) ∧
      ¬ (Combinatorics.Grid.rectGridGraph 4 4).Adj ((0 : Fin 4), (0 : Fin 4))
        ((1 : Fin 4), (1 : Fin 4)) ∧
      (kingGridGraph 4 4).Adj ((0 : Fin 4), (1 : Fin 4)) ((1 : Fin 4), (0 : Fin 4)) ∧
      ¬ (Combinatorics.Grid.triangulatedGridGraph 4 4).Adj ((0 : Fin 4), (1 : Fin 4))
        ((1 : Fin 4), (0 : Fin 4)) ∧
      IsCorner 4 ((3 : Fin 4), (0 : Fin 4)) ∧
      ¬ IsCorner 4 ((1 : Fin 4), (2 : Fin 4)) ∧
      (cubeStarGraph 2).Adj ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2))
        ((1 : Fin 2), (1 : Fin 2), (1 : Fin 2)) ∧
      ¬ (cubeGridGraph 2).Adj ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2))
        ((1 : Fin 2), (1 : Fin 2), (1 : Fin 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kingGridGraph_adj, kingDist_def]; decide
  · rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide
  · rw [kingGridGraph_adj, kingDist_def]; decide
  · rw [Combinatorics.Grid.triangulatedGridGraph_adj_iff,
      Combinatorics.Grid.rectGridGraph_adj_iff]
    decide
  · rw [isCorner_iff]; decide
  · rw [isCorner_iff]; decide
  · rw [cubeStarGraph_adj, cubeStarDist_def]; decide
  · rw [cubeGridGraph_adj, cubeGridDist_def]; decide

end Witnesses

end Papers.arxiv_1210_7572

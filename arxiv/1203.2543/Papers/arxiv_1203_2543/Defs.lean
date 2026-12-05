module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélio B. Macêdo Filho, Simone Dantas,
   Raphael C. S. Machado, Celina M. H. de Figueiredo, "Biclique-colouring verification
   complexity and biclique-colouring power graphs", arXiv:1203.2543,
   https://arxiv.org/abs/1203.2543. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Minimal
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Biclique-Colouring, Star-Colouring, and Power Graphs

This module defines the fundamental graph-theoretic concepts from Macêdo Filho, Dantas, Machado,
and de Figueiredo, *Biclique-colouring verification complexity and biclique-colouring power graphs*
(`arXiv:1203.2543`, `main.tex`, Sections 1, 3, and 6), built on
canonical `Mathlib` and `PaperLib` simple-graph carriers (`SimpleGraph`, `SimpleGraph.pathGraph`,
`SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.HasInducedCycle`,
`SimpleGraph.CliqueFree`, `SimpleGraph.Coloring`, `SimpleGraph.chromaticNumber`).

## Main definitions

* `Papers.arxiv_1203_2543.IsMaximalClique`: maximal clique of size at least `2`.
* `Papers.arxiv_1203_2543.IsCompleteBipartiteSet`, `Papers.arxiv_1203_2543.IsBiclique`:
  vertex sets inducing a complete bipartite subgraph with at least one edge, and maximal such sets.
* `Papers.arxiv_1203_2543.IsInducedStarSet`, `Papers.arxiv_1203_2543.IsMaximalStar`:
  vertex sets inducing a star with at least one edge, and maximal such sets.
* `Papers.arxiv_1203_2543.IsCliqueColoring`, `Papers.arxiv_1203_2543.cliqueChromaticNumber`,
  `Papers.arxiv_1203_2543.IsBicliqueColoring`, `Papers.arxiv_1203_2543.BicliqueColorable`,
  `Papers.arxiv_1203_2543.bicliqueChromaticNumber`,
  `Papers.arxiv_1203_2543.IsStarColoring`, `Papers.arxiv_1203_2543.StarColorable`,
  `Papers.arxiv_1203_2543.starChromaticNumber`.
* `Papers.arxiv_1203_2543.IsInducedP2`, `Papers.arxiv_1203_2543.IsInducedP3`,
  `Papers.arxiv_1203_2543.IsInducedC4`, `Papers.arxiv_1203_2543.IsClawFree`,
  `Papers.arxiv_1203_2543.IsC4K4Free`.
* `Papers.arxiv_1203_2543.cycleReach`, `Papers.arxiv_1203_2543.pathPower`,
  `Papers.arxiv_1203_2543.cyclePower`.

## Main results

* `Papers.arxiv_1203_2543.isCompleteBipartiteSet_iff`: explicit bipartition characterization of
  induced complete bipartite subgraphs with at least one edge.
* `Papers.arxiv_1203_2543.isBiclique_iff_no_extension`: one-vertex maximality criterion for
  bicliques.
* `Papers.arxiv_1203_2543.isBiclique_iff_isMaximalStar_of_not_hasInducedCycle_four`: in any
  induced-$C_4$-free graph, bicliques and maximal stars coincide, hence
  `starChromaticNumber_eq_bicliqueChromaticNumber_of_not_hasInducedCycle_four`.
* `Papers.arxiv_1203_2543.bicliqueChromaticNumber_le_chromaticNumber`,
  `Papers.arxiv_1203_2543.cliqueChromaticNumber_le_chromaticNumber`,
  `Papers.arxiv_1203_2543.bicliqueChromaticNumber_top_fin`: baseline chromatic comparisons and
  exact value $\kappa_B(K_n) = n$.
-/

public section

namespace Papers.arxiv_1203_2543

open SimpleGraph

section CoreDefinitions

variable {V W α β : Type*}

/-- A subset `K ⊆ V` is a **clique** (in the sense of Section 1 of `arXiv:1203.2543`) if it is a
maximal set of vertices of size at least `2` inducing a complete subgraph of `G`. -/
def IsMaximalClique (G : SimpleGraph V) (K : Set V) : Prop :=
  Maximal (fun S : Set V ↦ G.IsClique S ∧ S.Nontrivial) K

/-- A subset `S ⊆ V` induces a complete bipartite subgraph of `G` with at least one edge: `S`
partitions into two nonempty disjoint vertex subsets `A` and `B` with edges in `G` between `A`
and `B` and no edges inside `A` or inside `B`. -/
def IsCompleteBipartiteSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- A **biclique** of `G` (Section 1 of `arXiv:1203.2543`) is a maximal set of vertices inducing
a complete bipartite subgraph of `G` with at least one edge. -/
def IsBiclique (G : SimpleGraph V) (B : Set V) : Prop :=
  Maximal (IsCompleteBipartiteSet G) B

/-- A subset `S ⊆ V` induces a complete bipartite subgraph of `G` with a universal vertex and at
least one edge (an induced star `K_{1, r}` with `r ≥ 1`, realized via `SimpleGraph.starGraph`). -/
def IsInducedStarSet (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ r : S, G.induce S = starGraph r) ∧ S.Nontrivial

/-- A **star** of `G` (Section 6 of `arXiv:1203.2543`) is a maximal set of vertices inducing a
complete bipartite graph with a universal vertex and at least one edge. -/
def IsMaximalStar (G : SimpleGraph V) (S : Set V) : Prop :=
  Maximal (IsInducedStarSet G) S

/-- A **hypergraph** `(V, ℰ)` as a vertex type together with a family of hyperedges
(`Set (Set V)`), matching Section 1 of `arXiv:1203.2543`. -/
@[ext]
structure SimpleHypergraph (V : Type*) where
  /-- The family of hyperedges. -/
  edges : Set (Set V)

/-- A vertex colouring of a hypergraph `ℋ` assigns colours so that no hyperedge is
monochromatic. -/
def IsHypergraphColoring (ℋ : SimpleHypergraph V) (π : V → α) : Prop :=
  ∀ e ∈ ℋ.edges, ∃ u ∈ e, ∃ v ∈ e, π u ≠ π v

/-- The **clique-hypergraph** `ℋ_C(G)` whose hyperedges are the cliques of `G`. -/
def cliqueHypergraph (G : SimpleGraph V) : SimpleHypergraph V where
  edges := {K | IsMaximalClique G K}

/-- The **biclique-hypergraph** `ℋ_B(G)` whose hyperedges are the bicliques of `G`. -/
def bicliqueHypergraph (G : SimpleGraph V) : SimpleHypergraph V where
  edges := {B | IsBiclique G B}

/-- A **clique-colouring** of `G` is a vertex colouring with no monochromatic clique. -/
def IsCliqueColoring (G : SimpleGraph V) (π : V → α) : Prop :=
  ∀ K : Set V, IsMaximalClique G K → ∃ u ∈ K, ∃ v ∈ K, π u ≠ π v

/-- A graph `G` is `c`-clique-colourable if it admits a clique-colouring using `Fin c`. -/
def CliqueColorable (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ π : V → Fin c, IsCliqueColoring G π

/-- The **clique-chromatic number** `κ(G)` is the least `c` for which `G` is `c`-clique-colourable,
or `⊤` if none exists. -/
noncomputable def cliqueChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : CliqueColorable G c), (c : ℕ∞)

/-- A **biclique-colouring** of `G` is a vertex colouring with no monochromatic biclique. -/
def IsBicliqueColoring (G : SimpleGraph V) (π : V → α) : Prop :=
  ∀ B : Set V, IsBiclique G B → ∃ u ∈ B, ∃ v ∈ B, π u ≠ π v

/-- A graph `G` is `c`-biclique-colourable if it admits a biclique-colouring using `Fin c`. -/
def BicliqueColorable (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ π : V → Fin c, IsBicliqueColoring G π

/-- The **biclique-chromatic number** `κ_B(G)` is the least `c` for which `G` is
`c`-biclique-colourable, or `⊤` if none exists. -/
noncomputable def bicliqueChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : BicliqueColorable G c), (c : ℕ∞)

/-- A **star-colouring** of `G` (Section 6 of `arXiv:1203.2543`) is a vertex colouring with no
monochromatic maximal star. -/
def IsStarColoring (G : SimpleGraph V) (π : V → α) : Prop :=
  ∀ S : Set V, IsMaximalStar G S → ∃ u ∈ S, ∃ v ∈ S, π u ≠ π v

/-- A graph `G` is `c`-star-colourable if it admits a star-colouring using `Fin c`. -/
def StarColorable (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ π : V → Fin c, IsStarColoring G π

/-- The **star-chromatic number** `κ_S(G)` is the least `c` for which `G` is `c`-star-colourable,
or `⊤` if none exists. -/
noncomputable def starChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : StarColorable G c), (c : ℕ∞)

/-- A vertex set `S` induces a `P_2` (a single edge) in `G`. -/
def IsInducedP2 (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ S = {u, v}

/-- A vertex set `S` induces a `P_3` (a path on three vertices) in `G`. -/
def IsInducedP3 (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬G.Adj a c ∧ S = {a, b, c}

/-- A vertex set `S` induces a `C_4` (a chordless 4-cycle) in `G`. -/
def IsInducedC4 (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a b c d : V,
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
    a ≠ c ∧ ¬G.Adj a c ∧ b ≠ d ∧ ¬G.Adj b d ∧ S = {a, b, c, d}

/-- A graph `G` is `K_{1,3}`-free (claw-free): no vertex has three pairwise non-adjacent
neighbors. -/
def IsClawFree (G : SimpleGraph V) : Prop :=
  ∀ c x y z : V,
    G.Adj c x → G.Adj c y → G.Adj c z →
    x ≠ y → y ≠ z → x ≠ z →
    G.Adj x y ∨ G.Adj y z ∨ G.Adj x z

/-- A graph `G` is `{C_4, K_4}`-free if it has no induced 4-cycle and no 4-clique. -/
def IsC4K4Free (G : SimpleGraph V) : Prop :=
  ¬G.HasInducedCycle 4 ∧ G.CliqueFree 4

/-- The circular reach (cyclic distance) between two vertices in `C_n^k`:
`min ((u - v).val) ((v - u).val)`. -/
def cycleReach {n : ℕ} (u v : Fin n) : ℕ :=
  min (u - v).val (v - u).val

/-- The `k`-th power of the path `P_n` (`arXiv:1203.2543`, Section 3): vertices `Fin n` with
`u` adjacent to `v` iff `u ≠ v` and `Nat.dist u.val v.val ≤ k`. -/
def pathPower (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ Nat.dist u.val v.val ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Nat.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The `k`-th power of the cycle `C_n` (`arXiv:1203.2543`, Section 3): vertices `Fin n` with
`u` adjacent to `v` iff `u ≠ v` and `cycleReach u v ≤ k`. -/
def cyclePower (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ cycleReach u v ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [cycleReach, min_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end CoreDefinitions

section BasicAPI

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Adjacency characterization in `pathPower n k`. -/
theorem pathPower_adj_iff {n k : ℕ} {u v : Fin n} :
    (pathPower n k).Adj u v ↔ u ≠ v ∧ Nat.dist u.val v.val ≤ k :=
  Iff.rfl

/-- Adjacency characterization in `cyclePower n k`. -/
theorem cyclePower_adj_iff {n k : ℕ} {u v : Fin n} :
    (cyclePower n k).Adj u v ↔ u ≠ v ∧ cycleReach u v ≤ k :=
  Iff.rfl

/-- `cycleReach` is symmetric. -/
theorem cycleReach_comm {n : ℕ} (u v : Fin n) : cycleReach u v = cycleReach v u :=
  min_comm _ _

/-- `cycleReach u u = 0`. -/
@[simp]
theorem cycleReach_self {n : ℕ} (u : Fin n) : cycleReach u u = 0 := by
  have : NeZero n := u.neZero
  simp [cycleReach]

/-- `cycleReach` is invariant under right translation in `Fin n`. -/
theorem cycleReach_add_right {n : ℕ} [NeZero n] (u v c : Fin n) :
    cycleReach (u + c) (v + c) = cycleReach u v := by
  simp [cycleReach, add_sub_add_right_eq_sub]

/-- `cycleReach` is invariant under negation in `Fin n`. -/
theorem cycleReach_neg {n : ℕ} [NeZero n] (u v : Fin n) :
    cycleReach (-u) (-v) = cycleReach u v := by
  simp only [cycleReach]
  have h1 : (-u) - (-v) = v - u := by rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have h2 : (-v) - (-u) = u - v := by rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  rw [h1, h2, min_comm]

/-- `cycleReach u v = 0 ↔ u = v`. -/
theorem cycleReach_eq_zero_iff {n : ℕ} {u v : Fin n} : cycleReach u v = 0 ↔ u = v := by
  have : NeZero n := u.neZero
  simp only [cycleReach, min_eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · have : u - v = 0 := Fin.ext h
      exact sub_eq_zero.mp this
    · have : v - u = 0 := Fin.ext h
      exact (sub_eq_zero.mp this).symm
  · rintro rfl
    exact Or.inl ⟨by simp, le_rfl⟩

/-- `cycleReach u v ≤ n / 2` for all `u, v : Fin n`. -/
theorem cycleReach_le_half {n : ℕ} (u v : Fin n) : cycleReach u v ≤ n / 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hsum : (u - v).val + (v - u).val = n := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have h1 := Fin.coe_sub_iff_lt.mpr hlt
        have h2 := Fin.coe_sub_iff_le.mpr hlt.le
        omega
      · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
        have h2 := Fin.coe_sub_iff_lt.mpr hgt
        omega
    simp only [cycleReach]
    omega

/-- Explicit formula for `cycleReach`. -/
theorem cycleReach_eq_min {n : ℕ} (u v : Fin n) :
    cycleReach u v = min (u - v).val (v - u).val := by
  rfl

/-- Right translation `v ↦ v + c` is an automorphism of `cyclePower n k`. -/
def cyclePowerAddRightIso (n k : ℕ) [NeZero n] (c : Fin n) :
    cyclePower n k ≃g cyclePower n k where
  toEquiv := Equiv.addRight c
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_addRight, cyclePower_adj_iff, ne_eq, add_left_inj, cycleReach_add_right]

@[simp]
theorem cyclePowerAddRightIso_apply (n k : ℕ) [NeZero n] (c v : Fin n) :
    cyclePowerAddRightIso n k c v = v + c := by
  rfl

/-- Reflection `v ↦ -v` is an automorphism of `cyclePower n k`. -/
def cyclePowerNegIso (n k : ℕ) [NeZero n] : cyclePower n k ≃g cyclePower n k where
  toEquiv := Equiv.neg (Fin n)
  map_rel_iff' {u v} := by
    simp only [Equiv.neg_apply, cyclePower_adj_iff, ne_eq, neg_inj, cycleReach_neg]

@[simp]
theorem cyclePowerNegIso_apply (n k : ℕ) [NeZero n] (v : Fin n) :
    cyclePowerNegIso n k v = -v := by
  rfl

/-- Characterization of `IsBiclique`. -/
theorem isBiclique_iff {B : Set V} : IsBiclique G B ↔ Maximal (IsCompleteBipartiteSet G) B :=
  Iff.rfl

/-- Characterization of `IsMaximalStar`. -/
theorem isMaximalStar_iff {S : Set V} : IsMaximalStar G S ↔ Maximal (IsInducedStarSet G) S :=
  Iff.rfl

/-- Characterization of `IsBicliqueColoring`. -/
theorem isBicliqueColoring_iff {π : V → α} :
    IsBicliqueColoring G π ↔ ∀ B : Set V, IsBiclique G B → ∃ u ∈ B, ∃ v ∈ B, π u ≠ π v :=
  Iff.rfl

/-- Characterization of `BicliqueColorable`. -/
theorem bicliqueColorable_iff {c : ℕ} :
    BicliqueColorable G c ↔ ∃ π : V → Fin c, IsBicliqueColoring G π :=
  Iff.rfl

/-- Characterization of `IsStarColoring`. -/
theorem isStarColoring_iff {π : V → α} :
    IsStarColoring G π ↔ ∀ S : Set V, IsMaximalStar G S → ∃ u ∈ S, ∃ v ∈ S, π u ≠ π v :=
  Iff.rfl

/-- Characterization of `StarColorable`. -/
theorem starColorable_iff {c : ℕ} :
    StarColorable G c ↔ ∃ π : V → Fin c, IsStarColoring G π :=
  Iff.rfl

/-- Characterization of `IsInducedP2`. -/
theorem isInducedP2_iff {S : Set V} :
    IsInducedP2 G S ↔ ∃ u v : V, G.Adj u v ∧ S = {u, v} :=
  Iff.rfl

/-- Characterization of `IsInducedP3`. -/
theorem isInducedP3_iff {S : Set V} :
    IsInducedP3 G S ↔
      ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬G.Adj a c ∧ S = {a, b, c} :=
  Iff.rfl

/-- Characterization of `IsInducedC4`. -/
theorem isInducedC4_iff {S : Set V} :
    IsInducedC4 G S ↔
      ∃ a b c d : V,
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
        a ≠ c ∧ ¬G.Adj a c ∧ b ≠ d ∧ ¬G.Adj b d ∧ S = {a, b, c, d} :=
  Iff.rfl

/-- Characterization of `IsClawFree`. -/
theorem isClawFree_iff :
    IsClawFree G ↔
      ∀ c x y z : V,
        G.Adj c x → G.Adj c y → G.Adj c z →
        x ≠ y → y ≠ z → x ≠ z →
        G.Adj x y ∨ G.Adj y z ∨ G.Adj x z :=
  Iff.rfl

/-- Characterization of `IsC4K4Free`. -/
theorem isC4K4Free_iff : IsC4K4Free G ↔ ¬G.HasInducedCycle 4 ∧ G.CliqueFree 4 :=
  Iff.rfl

/-- Clique-colourings of `G` coincide with colourings of its clique-hypergraph `ℋ_C(G)`. -/
theorem isCliqueColoring_iff_isHypergraphColoring (π : V → α) :
    IsCliqueColoring G π ↔ IsHypergraphColoring (cliqueHypergraph G) π :=
  Iff.rfl

/-- Biclique-colourings of `G` coincide with colourings of its biclique-hypergraph `ℋ_B(G)`. -/
theorem isBicliqueColoring_iff_isHypergraphColoring (π : V → α) :
    IsBicliqueColoring G π ↔ IsHypergraphColoring (bicliqueHypergraph G) π :=
  Iff.rfl

/-- Explicit bipartition characterization of `IsCompleteBipartiteSet G S`. -/
theorem isCompleteBipartiteSet_iff {S : Set V} :
    IsCompleteBipartiteSet G S ↔
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
        ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) :=
  Iff.rfl

/-- Every vertex set inducing a complete bipartite subgraph with at least one edge contains an
edge and is nontrivial. -/
theorem IsCompleteBipartiteSet.exists_adj {S : Set V} (hS : IsCompleteBipartiteSet G S) :
    ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
  obtain ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, hunion, hadj⟩ := isCompleteBipartiteSet_iff.mp hS
  have haS : a ∈ S := hunion ▸ Or.inl ha
  have hbS : b ∈ S := hunion ▸ Or.inr hb
  exact ⟨a, haS, b, hbS, (hadj a haS b hbS).mpr (Or.inl ⟨ha, hb⟩)⟩

/-- Every biclique contains an edge. -/
theorem IsBiclique.exists_adj {B : Set V} (hB : IsBiclique G B) :
    ∃ u ∈ B, ∃ v ∈ B, G.Adj u v :=
  hB.prop.exists_adj

/-- Every complete bipartite induced subgraph with bipartition `(A, B)` has `A` and `B`
independent and complete between each other. -/
theorem isCompleteBipartiteSet_of_bipartition {A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hAind : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v)
    (hBind : ∀ u ∈ B, ∀ v ∈ B, ¬G.Adj u v)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    IsCompleteBipartiteSet G (A ∪ B) := by
  rw [isCompleteBipartiteSet_iff]
  refine ⟨A, B, hA, hB, hdisj, rfl, fun u hu v hv ↦ ?_⟩
  constructor
  · intro huv
    rcases hu with huA | huB <;> rcases hv with hvA | hvB
    · exact absurd huv (hAind u huA v hvA)
    · exact Or.inl ⟨huA, hvB⟩
    · exact Or.inr ⟨huB, hvA⟩
    · exact absurd huv (hBind u huB v hvB)
  · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
    · exact hcross u huA v hvB
    · exact (hcross v hvA u huB).symm

/-- A complete bipartite induced subgraph with bipartition `(A, B)` is a **biclique** (maximal)
if and only if no outside vertex `w ∉ A ∪ B` can be added to either `A` or `B`. -/
theorem isBiclique_iff_no_extension {A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hAind : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v)
    (hBind : ∀ u ∈ B, ∀ v ∈ B, ¬G.Adj u v)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    IsBiclique G (A ∪ B) ↔
      ∀ w : V, w ∉ A ∪ B →
        ¬((∀ a ∈ A, ¬G.Adj w a) ∧ (∀ b ∈ B, G.Adj w b)) ∧
        ¬((∀ b ∈ B, ¬G.Adj w b) ∧ (∀ a ∈ A, G.Adj w a)) := by
  have hcb : IsCompleteBipartiteSet G (A ∪ B) :=
    isCompleteBipartiteSet_of_bipartition hA hB hdisj hAind hBind hcross
  constructor
  · intro hmax w hw
    constructor
    · rintro ⟨hwA, hwB⟩
      have hcb' : IsCompleteBipartiteSet G ((insert w A) ∪ B) := by
        apply isCompleteBipartiteSet_of_bipartition (hA.mono (Set.subset_insert w A)) hB
        · rw [Set.disjoint_insert_left]
          exact ⟨fun hwB' ↦ hw (Or.inr hwB'), hdisj⟩
        · intro u hu v hv
          rcases hu with rfl | huA <;> rcases hv with rfl | hvA
          · exact G.loopless.irrefl _
          · exact hwA v hvA
          · exact fun h ↦ hwA u huA h.symm
          · exact hAind u huA v hvA
        · exact hBind
        · intro u hu v hv
          rcases hu with rfl | huA
          · exact hwB v hv
          · exact hcross u huA v hv
      have hsub : A ∪ B ⊆ insert w A ∪ B :=
        Set.union_subset_union_left B (Set.subset_insert w A)
      have hle := hmax.le_of_ge hcb' hsub
      exact hw (hle (Or.inl (Set.mem_insert w A)))
    · rintro ⟨hwB, hwA⟩
      have hcb' : IsCompleteBipartiteSet G (A ∪ (insert w B)) := by
        apply isCompleteBipartiteSet_of_bipartition hA (hB.mono (Set.subset_insert w B))
        · rw [Set.disjoint_insert_right]
          exact ⟨fun hwA' ↦ hw (Or.inl hwA'), hdisj⟩
        · exact hAind
        · intro u hu v hv
          rcases hu with rfl | huB <;> rcases hv with rfl | hvB
          · exact G.loopless.irrefl _
          · exact hwB v hvB
          · exact fun h ↦ hwB u huB h.symm
          · exact hBind u huB v hvB
        · intro u hu v hv
          rcases hv with rfl | hvB
          · exact (hwA u hu).symm
          · exact hcross u hu v hvB
      have hsub : A ∪ B ⊆ A ∪ insert w B :=
        Set.union_subset_union_right A (Set.subset_insert w B)
      have hle := hmax.le_of_ge hcb' hsub
      exact hw (hle (Or.inr (Set.mem_insert w B)))
  · intro hnoext
    refine ⟨hcb, fun S hS hsub w hwS ↦ ?_⟩
    by_contra hwAB
    obtain ⟨X, Y, -, -, hXYdisj, hXYunion, hXYadj⟩ := isCompleteBipartiteSet_iff.mp hS
    obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨b₀, hb₀⟩ := hB
    have ha₀S : a₀ ∈ S := hsub (Or.inl ha₀)
    have hb₀S : b₀ ∈ S := hsub (Or.inr hb₀)
    have ha₀XY : a₀ ∈ X ∪ Y := hXYunion.symm ▸ ha₀S
    have hwXY : w ∈ X ∪ Y := hXYunion.symm ▸ hwS
    rcases ha₀XY with ha₀X | ha₀Y
    · have hBY : B ⊆ Y := fun b hb ↦ by
        have hadj := (hXYadj a₀ ha₀S b (hsub (Or.inr hb))).mp (hcross a₀ ha₀ b hb)
        rcases hadj with ⟨_, hbY⟩ | ⟨ha₀Y', _⟩
        · exact hbY
        · exact absurd ha₀Y' (Set.disjoint_left.mp hXYdisj ha₀X)
      have hAX : A ⊆ X := fun a ha ↦ by
        have hadj := (hXYadj a (hsub (Or.inl ha)) b₀ hb₀S).mp (hcross a ha b₀ hb₀)
        rcases hadj with ⟨haX, _⟩ | ⟨_, hb₀X⟩
        · exact haX
        · exact absurd (hBY hb₀) (Set.disjoint_left.mp hXYdisj hb₀X)
      rcases hwXY with hwX | hwY
      · refine (hnoext w hwAB).1 ⟨fun a ha hadj ↦ ?_, fun b hb ↦ ?_⟩
        · rcases (hXYadj w hwS a (hsub (Or.inl ha))).mp hadj with ⟨_, haY⟩ | ⟨hwY', _⟩
          · exact Set.disjoint_left.mp hXYdisj (hAX ha) haY
          · exact Set.disjoint_left.mp hXYdisj hwX hwY'
        · exact (hXYadj w hwS b (hsub (Or.inr hb))).mpr (Or.inl ⟨hwX, hBY hb⟩)
      · refine (hnoext w hwAB).2 ⟨fun b hb hadj ↦ ?_, fun a ha ↦ ?_⟩
        · rcases (hXYadj w hwS b (hsub (Or.inr hb))).mp hadj with ⟨hwX', _⟩ | ⟨_, hbX⟩
          · exact Set.disjoint_left.mp hXYdisj hwX' hwY
          · exact Set.disjoint_left.mp hXYdisj hbX (hBY hb)
        · exact (hXYadj w hwS a (hsub (Or.inl ha))).mpr (Or.inr ⟨hwY, hAX ha⟩)
    · have hBX : B ⊆ X := fun b hb ↦ by
        have hadj := (hXYadj a₀ ha₀S b (hsub (Or.inr hb))).mp (hcross a₀ ha₀ b hb)
        rcases hadj with ⟨ha₀X', _⟩ | ⟨_, hbX⟩
        · exact absurd ha₀X' (Set.disjoint_right.mp hXYdisj ha₀Y)
        · exact hbX
      have hAY : A ⊆ Y := fun a ha ↦ by
        have hadj := (hXYadj a (hsub (Or.inl ha)) b₀ hb₀S).mp (hcross a ha b₀ hb₀)
        rcases hadj with ⟨_, hb₀Y⟩ | ⟨haY, _⟩
        · exact absurd hb₀Y (Set.disjoint_left.mp hXYdisj (hBX hb₀))
        · exact haY
      rcases hwXY with hwX | hwY
      · refine (hnoext w hwAB).2 ⟨fun b hb hadj ↦ ?_, fun a ha ↦ ?_⟩
        · rcases (hXYadj w hwS b (hsub (Or.inr hb))).mp hadj with ⟨_, hbY⟩ | ⟨hwY', _⟩
          · exact Set.disjoint_left.mp hXYdisj (hBX hb) hbY
          · exact Set.disjoint_left.mp hXYdisj hwX hwY'
        · exact (hXYadj w hwS a (hsub (Or.inl ha))).mpr (Or.inl ⟨hwX, hAY ha⟩)
      · refine (hnoext w hwAB).1 ⟨fun a ha hadj ↦ ?_, fun b hb ↦ ?_⟩
        · rcases (hXYadj w hwS a (hsub (Or.inl ha))).mp hadj with ⟨hwX', _⟩ | ⟨_, haX⟩
          · exact Set.disjoint_left.mp hXYdisj hwX' hwY
          · exact Set.disjoint_left.mp hXYdisj haX (hAY ha)
        · exact (hXYadj w hwS b (hsub (Or.inr hb))).mpr (Or.inr ⟨hwY, hBX hb⟩)

/-- Explicit characterization of `IsInducedStarSet G S`: there is a center `r ∈ S` with at least
one other vertex in `S`, such that edges inside `S` are precisely those incident to `r`. -/
theorem isInducedStarSet_iff {S : Set V} :
    IsInducedStarSet G S ↔
      ∃ r ∈ S, (S \ {r}).Nonempty ∧
        ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r) := by
  constructor
  · rintro ⟨⟨⟨r, hrS⟩, hstar⟩, hnt⟩
    obtain ⟨x, hxS, y, hyS, hxy⟩ := hnt
    have hdiff : (S \ {r}).Nonempty := by
      by_cases hxr : x = r
      · exact ⟨y, hyS, fun hyr ↦ hxy (hxr.trans hyr.symm)⟩
      · exact ⟨x, hxS, hxr⟩
    refine ⟨r, hrS, hdiff, fun u hu v hv ↦ ?_⟩
    have hadj : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔
        (starGraph (⟨r, hrS⟩ : S)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [hstar]
    simp only [induce_adj, starGraph_adj, ne_eq, Subtype.mk.injEq] at hadj
    rw [hadj]
    by_cases hur : u = r <;> by_cases hvr : v = r <;> simp [hur, hvr, Ne.symm]
  · rintro ⟨r, hrS, ⟨x, hxS, hxr⟩, hadj⟩
    refine ⟨⟨⟨r, hrS⟩, ?_⟩, ⟨r, hrS, x, hxS, Ne.symm hxr⟩⟩
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, starGraph_adj, ne_eq, Subtype.mk.injEq, hadj u hu v hv]
    by_cases hur : u = r <;> by_cases hvr : v = r <;> simp [hur, hvr, Ne.symm]

/-- Every induced star with at least one edge is a complete bipartite induced subgraph with at
least one edge. -/
theorem IsInducedStarSet.isCompleteBipartiteSet {S : Set V} (hS : IsInducedStarSet G S) :
    IsCompleteBipartiteSet G S := by
  obtain ⟨r, hrS, hdiff, hadj⟩ := isInducedStarSet_iff.mp hS
  rw [isCompleteBipartiteSet_iff]
  refine ⟨{r}, S \ {r}, ⟨r, rfl⟩, hdiff, Set.disjoint_singleton_left.mpr (by simp), ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [hrS, hx],
      fun hx ↦ by by_cases h : x = r <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]⟩
  · intro u hu v hv
    rw [hadj u hu v hv]
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, hu, hv, true_and]
    tauto

/-- Every maximal star contains an edge. -/
theorem IsMaximalStar.exists_adj {S : Set V} (hS : IsMaximalStar G S) :
    ∃ u ∈ S, ∃ v ∈ S, G.Adj u v :=
  hS.prop.isCompleteBipartiteSet.exists_adj

/-- Explicit characterization of `IsInducedP2 G S`: a pair of adjacent vertices always induces
a complete bipartite subgraph with at least one edge. -/
theorem IsInducedP2.isCompleteBipartiteSet {S : Set V} (hS : IsInducedP2 G S) :
    IsCompleteBipartiteSet G S := by
  obtain ⟨u, v, huv, rfl⟩ := hS
  have h1 : ({u, v} : Set V) = {u} ∪ {v} := by ext x; simp [or_comm]
  rw [h1]
  refine isCompleteBipartiteSet_of_bipartition ⟨u, rfl⟩ ⟨v, rfl⟩
    (Set.disjoint_singleton.mpr huv.ne) ?_ ?_ ?_
  · rintro _ rfl _ rfl; exact G.loopless.irrefl _
  · rintro _ rfl _ rfl; exact G.loopless.irrefl _
  · rintro _ rfl _ rfl; exact huv

/-- Every `IsInducedP2` is an `IsInducedStarSet`. -/
theorem IsInducedP2.isInducedStarSet {S : Set V} (hS : IsInducedP2 G S) :
    IsInducedStarSet G S := by
  obtain ⟨u, v, huv, rfl⟩ := hS
  rw [isInducedStarSet_iff]
  refine ⟨u, Or.inl rfl, ⟨v, Or.inr rfl, huv.ne.symm⟩, fun x hx y hy ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · simp [huv, huv.ne.symm]
  · simp [huv.symm, huv.ne.symm]
  · simp [huv.ne.symm]

/-- Every `IsInducedP3` induces a complete bipartite subgraph with at least one edge. -/
theorem IsInducedP3.isCompleteBipartiteSet {S : Set V} (hS : IsInducedP3 G S) :
    IsCompleteBipartiteSet G S := by
  obtain ⟨a, b, c, hab, hbc, hac, hnadj, rfl⟩ := hS
  have h1 : ({a, b, c} : Set V) = {b} ∪ {a, c} := by ext x; simp [or_comm]
  rw [h1]
  refine isCompleteBipartiteSet_of_bipartition ⟨b, rfl⟩ ⟨a, Or.inl rfl⟩ ?_ ?_ ?_ ?_
  · rw [Set.disjoint_singleton_left]
    rintro (rfl | rfl)
    · exact hab.ne rfl
    · exact hbc.ne rfl
  · rintro _ rfl _ rfl; exact G.loopless.irrefl _
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact G.loopless.irrefl _
    · exact hnadj
    · exact fun h ↦ hnadj h.symm
    · exact G.loopless.irrefl _
  · rintro _ rfl _ (rfl | rfl)
    · exact hab.symm
    · exact hbc

/-- Every `IsInducedP3` is an `IsInducedStarSet`. -/
theorem IsInducedP3.isInducedStarSet {S : Set V} (hS : IsInducedP3 G S) :
    IsInducedStarSet G S := by
  obtain ⟨a, b, c, hab, hbc, hac, hnadj, rfl⟩ := hS
  rw [isInducedStarSet_iff]
  refine ⟨b, Or.inr (Or.inl rfl), ⟨a, Or.inl rfl, hab.ne⟩, fun x hx y hy ↦ ?_⟩
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · simp [hab.ne]
  · simp [hab, hab.ne]
  · simp [hnadj, hab.ne, hbc.ne.symm]
  · simp [hab.symm, hab.ne]
  · simp
  · simp [hbc, hbc.ne.symm]
  · simp only [hab.ne, hbc.ne.symm, false_and, or_self, iff_false]
    exact fun h ↦ hnadj h.symm
  · simp [hbc.symm, hbc.ne.symm]
  · simp [hbc.ne.symm]

/-- Every `IsInducedC4` induces a complete bipartite subgraph with at least one edge. -/
theorem IsInducedC4.isCompleteBipartiteSet {S : Set V} (hS : IsInducedC4 G S) :
    IsCompleteBipartiteSet G S := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd, rfl⟩ := hS
  have h1 : ({a, b, c, d} : Set V) = {a, c} ∪ {b, d} := by
    ext x; simp [or_comm, or_left_comm]
  rw [h1]
  refine isCompleteBipartiteSet_of_bipartition ⟨a, Or.inl rfl⟩ ⟨b, Or.inl rfl⟩ ?_ ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro _ (rfl | rfl) (rfl | rfl)
    · exact hab.ne rfl
    · exact hda.ne rfl
    · exact hbc.ne rfl
    · exact hcd.ne rfl
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact G.loopless.irrefl _
    · exact hnac
    · exact fun h ↦ hnac h.symm
    · exact G.loopless.irrefl _
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact G.loopless.irrefl _
    · exact hnbd
    · exact fun h ↦ hnbd h.symm
    · exact G.loopless.irrefl _
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact hab
    · exact hda.symm
    · exact hbc.symm
    · exact hcd

/-- Tuple characterization of `G.HasInducedCycle 4`. -/
theorem hasInducedCycle_four_iff :
    G.HasInducedCycle 4 ↔
      ∃ a b c d : V,
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
        a ≠ c ∧ ¬G.Adj a c ∧ b ≠ d ∧ ¬G.Adj b d := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f 0, f 1, f 2, f 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact f.map_rel_iff.mpr (by decide)
    · exact f.map_rel_iff.mpr (by decide)
    · exact f.map_rel_iff.mpr (by decide)
    · exact f.map_rel_iff.mpr (by decide)
    · exact f.injective.ne (by decide)
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact f.injective.ne (by decide)
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd⟩
    let fn : Fin 4 → V
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
    have hinj : Function.Injective fn := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [fn] at hij <;> first
        | rfl
        | exact absurd hij hab.ne
        | exact absurd hij hac
        | exact absurd hij hda.ne.symm
        | exact absurd hij hab.ne.symm
        | exact absurd hij hbc.ne
        | exact absurd hij hbd
        | exact absurd hij hac.symm
        | exact absurd hij hbc.ne.symm
        | exact absurd hij hcd.ne
        | exact absurd hij hda.ne
        | exact absurd hij hbd.symm
        | exact absurd hij hcd.ne.symm
    refine ⟨⟨⟨fn, hinj⟩, ?_⟩⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Function.Embedding.coeFn_mk, fn] <;>
      first
        | exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hab⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hab.symm⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hbc⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hbc.symm⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hcd⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hcd.symm⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hda⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ hda.symm⟩
        | exact ⟨fun h ↦ absurd h hnac, fun h ↦ absurd h (by decide)⟩
        | exact ⟨fun h ↦ absurd h.symm hnac, fun h ↦ absurd h (by decide)⟩
        | exact ⟨fun h ↦ absurd h hnbd, fun h ↦ absurd h (by decide)⟩
        | exact ⟨fun h ↦ absurd h.symm hnbd, fun h ↦ absurd h (by decide)⟩

/-- An induced `C_4` exists in `G` if and only if `G.HasInducedCycle 4`. -/
theorem exists_isInducedC4_iff :
    (∃ S : Set V, IsInducedC4 G S) ↔ G.HasInducedCycle 4 := by
  rw [hasInducedCycle_four_iff]
  constructor
  · rintro ⟨_, a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
    exact ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨{a, b, c, d}, a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩

/-- In any induced-`C_4`-free graph, a vertex set induces a complete bipartite subgraph with at
least one edge if and only if it induces a star with at least one edge. -/
theorem isCompleteBipartiteSet_iff_isInducedStarSet_of_not_hasInducedCycle_four
    (hC4 : ¬G.HasInducedCycle 4) {S : Set V} :
    IsCompleteBipartiteSet G S ↔ IsInducedStarSet G S := by
  constructor
  · intro hS
    obtain ⟨A, B, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, hdisj, hunion, hadj⟩ := isCompleteBipartiteSet_iff.mp hS
    by_cases hA : ∀ a ∈ A, a = a₁
    · rw [isInducedStarSet_iff]
      refine ⟨a₁, hunion ▸ Or.inl ha₁, ⟨b₁, hunion ▸ Or.inr hb₁, ?_⟩, fun u hu v hv ↦ ?_⟩
      · rintro rfl; exact Set.disjoint_left.mp hdisj ha₁ hb₁
      · rw [hadj u hu v hv]
        have hu' : u ∈ A ∪ B := hunion.symm ▸ hu
        have hv' : v ∈ A ∪ B := hunion.symm ▸ hv
        constructor
        · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
          · refine Or.inl ⟨hA u huA, ?_⟩
            rintro rfl; exact Set.disjoint_left.mp hdisj ha₁ hvB
          · refine Or.inr ⟨hA v hvA, ?_⟩
            rintro rfl; exact Set.disjoint_left.mp hdisj ha₁ huB
        · rintro (⟨rfl, hvn⟩ | ⟨rfl, hun⟩)
          · refine Or.inl ⟨ha₁, ?_⟩
            rcases hv' with hvA | hvB
            · exact absurd (hA v hvA) hvn
            · exact hvB
          · refine Or.inr ⟨?_, ha₁⟩
            rcases hu' with huA | huB
            · exact absurd (hA u huA) hun
            · exact huB
    · push Not at hA
      obtain ⟨a₂, ha₂, ha₂₁⟩ := hA
      by_cases hB : ∀ b ∈ B, b = b₁
      · rw [isInducedStarSet_iff]
        refine ⟨b₁, hunion ▸ Or.inr hb₁, ⟨a₁, hunion ▸ Or.inl ha₁, ?_⟩, fun u hu v hv ↦ ?_⟩
        · rintro rfl; exact Set.disjoint_left.mp hdisj ha₁ hb₁
        · rw [hadj u hu v hv]
          have hu' : u ∈ A ∪ B := hunion.symm ▸ hu
          have hv' : v ∈ A ∪ B := hunion.symm ▸ hv
          constructor
          · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
            · refine Or.inr ⟨hB v hvB, ?_⟩
              rintro rfl; exact Set.disjoint_left.mp hdisj huA hb₁
            · refine Or.inl ⟨hB u huB, ?_⟩
              rintro rfl; exact Set.disjoint_left.mp hdisj hvA hb₁
          · rintro (⟨rfl, hvn⟩ | ⟨rfl, hun⟩)
            · refine Or.inr ⟨hb₁, ?_⟩
              rcases hv' with hvA | hvB
              · exact hvA
              · exact absurd (hB v hvB) hvn
            · refine Or.inl ⟨?_, hb₁⟩
              rcases hu' with huA | huB
              · exact huA
              · exact absurd (hB u huB) hun
      · push Not at hB
        obtain ⟨b₂, hb₂, hb₂₁⟩ := hB
        exfalso
        apply hC4
        rw [hasInducedCycle_four_iff]
        have ha₁S : a₁ ∈ S := hunion ▸ Or.inl ha₁
        have ha₂S : a₂ ∈ S := hunion ▸ Or.inl ha₂
        have hb₁S : b₁ ∈ S := hunion ▸ Or.inr hb₁
        have hb₂S : b₂ ∈ S := hunion ▸ Or.inr hb₂
        refine ⟨a₁, b₁, a₂, b₂,
          (hadj _ ha₁S _ hb₁S).mpr (Or.inl ⟨ha₁, hb₁⟩),
          (hadj _ hb₁S _ ha₂S).mpr (Or.inr ⟨hb₁, ha₂⟩),
          (hadj _ ha₂S _ hb₂S).mpr (Or.inl ⟨ha₂, hb₂⟩),
          (hadj _ hb₂S _ ha₁S).mpr (Or.inr ⟨hb₂, ha₁⟩),
          ha₂₁.symm, ?_, hb₂₁.symm, ?_⟩
        · rw [hadj _ ha₁S _ ha₂S]
          rintro (⟨_, ha₂B⟩ | ⟨ha₁B, _⟩)
          · exact Set.disjoint_left.mp hdisj ha₂ ha₂B
          · exact Set.disjoint_left.mp hdisj ha₁ ha₁B
        · rw [hadj _ hb₁S _ hb₂S]
          rintro (⟨hb₁A, _⟩ | ⟨_, hb₂A⟩)
          · exact Set.disjoint_left.mp hdisj hb₁A hb₁
          · exact Set.disjoint_left.mp hdisj hb₂A hb₂
  · exact IsInducedStarSet.isCompleteBipartiteSet

/-- In any induced-`C_4`-free graph, the bicliques are precisely the maximal stars. -/
theorem isBiclique_iff_isMaximalStar_of_not_hasInducedCycle_four
    (hC4 : ¬G.HasInducedCycle 4) {B : Set V} :
    IsBiclique G B ↔ IsMaximalStar G B := by
  have heq : IsCompleteBipartiteSet G = IsInducedStarSet G :=
    funext fun S ↦ propext
      (isCompleteBipartiteSet_iff_isInducedStarSet_of_not_hasInducedCycle_four hC4)
  simp only [IsBiclique, IsMaximalStar, heq]

/-- In any induced-`C_4`-free graph, biclique-colourings and star-colourings coincide. -/
theorem isBicliqueColoring_iff_isStarColoring_of_not_hasInducedCycle_four
    (hC4 : ¬G.HasInducedCycle 4) (π : V → α) :
    IsBicliqueColoring G π ↔ IsStarColoring G π := by
  simp only [IsBicliqueColoring, IsStarColoring,
    isBiclique_iff_isMaximalStar_of_not_hasInducedCycle_four hC4]

/-- In any induced-`C_4`-free graph, the star-chromatic number equals the biclique-chromatic
number. -/
theorem starChromaticNumber_eq_bicliqueChromaticNumber_of_not_hasInducedCycle_four
    (hC4 : ¬G.HasInducedCycle 4) :
    starChromaticNumber G = bicliqueChromaticNumber G := by
  have hcol : ∀ c, StarColorable G c ↔ BicliqueColorable G c := fun c ↦ by
    simp only [StarColorable, BicliqueColorable,
      isBicliqueColoring_iff_isStarColoring_of_not_hasInducedCycle_four hC4]
  simp only [starChromaticNumber, bicliqueChromaticNumber, hcol]

/-- In any claw-free graph, every induced complete bipartite subgraph with at least one edge is
either a `P_2`, a `P_3`, or a `C_4`. -/
theorem IsClawFree.isInducedP2_or_isInducedP3_or_isInducedC4
    (hclaw : IsClawFree G) {S : Set V} (hS : IsCompleteBipartiteSet G S) :
    IsInducedP2 G S ∨ IsInducedP3 G S ∨ IsInducedC4 G S := by
  obtain ⟨A, B, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, hdisj, hunion, hadj⟩ := isCompleteBipartiteSet_iff.mp hS
  have ha₁S : a₁ ∈ S := hunion ▸ Or.inl ha₁
  have hb₁S : b₁ ∈ S := hunion ▸ Or.inr hb₁
  have hA_le_two : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x = y ∨ y = z ∨ x = z := by
    intro x hx y hy z hz
    by_contra h
    push Not at h
    rcases h with ⟨hxy, hyz, hxz⟩
    have hxS : x ∈ S := hunion ▸ Or.inl hx
    have hyS : y ∈ S := hunion ▸ Or.inl hy
    have hzS : z ∈ S := hunion ▸ Or.inl hz
    have hcl := hclaw b₁ x y z
      ((hadj _ hb₁S _ hxS).mpr (Or.inr ⟨hb₁, hx⟩))
      ((hadj _ hb₁S _ hyS).mpr (Or.inr ⟨hb₁, hy⟩))
      ((hadj _ hb₁S _ hzS).mpr (Or.inr ⟨hb₁, hz⟩))
      hxy hyz hxz
    rcases hcl with h1 | h2 | h3
    · rcases (hadj _ hxS _ hyS).mp h1 with ⟨_, h'⟩ | ⟨h', _⟩
      · exact Set.disjoint_left.mp hdisj hy h'
      · exact Set.disjoint_left.mp hdisj hx h'
    · rcases (hadj _ hyS _ hzS).mp h2 with ⟨_, h'⟩ | ⟨h', _⟩
      · exact Set.disjoint_left.mp hdisj hz h'
      · exact Set.disjoint_left.mp hdisj hy h'
    · rcases (hadj _ hxS _ hzS).mp h3 with ⟨_, h'⟩ | ⟨h', _⟩
      · exact Set.disjoint_left.mp hdisj hz h'
      · exact Set.disjoint_left.mp hdisj hx h'
  have hB_le_two : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x = y ∨ y = z ∨ x = z := by
    intro x hx y hy z hz
    by_contra h
    push Not at h
    rcases h with ⟨hxy, hyz, hxz⟩
    have hxS : x ∈ S := hunion ▸ Or.inr hx
    have hyS : y ∈ S := hunion ▸ Or.inr hy
    have hzS : z ∈ S := hunion ▸ Or.inr hz
    have hcl := hclaw a₁ x y z
      ((hadj _ ha₁S _ hxS).mpr (Or.inl ⟨ha₁, hx⟩))
      ((hadj _ ha₁S _ hyS).mpr (Or.inl ⟨ha₁, hy⟩))
      ((hadj _ ha₁S _ hzS).mpr (Or.inl ⟨ha₁, hz⟩))
      hxy hyz hxz
    rcases hcl with h1 | h2 | h3
    · rcases (hadj _ hxS _ hyS).mp h1 with ⟨h', _⟩ | ⟨_, h'⟩
      · exact Set.disjoint_left.mp hdisj h' hx
      · exact Set.disjoint_left.mp hdisj h' hy
    · rcases (hadj _ hyS _ hzS).mp h2 with ⟨h', _⟩ | ⟨_, h'⟩
      · exact Set.disjoint_left.mp hdisj h' hy
      · exact Set.disjoint_left.mp hdisj h' hz
    · rcases (hadj _ hxS _ hzS).mp h3 with ⟨h', _⟩ | ⟨_, h'⟩
      · exact Set.disjoint_left.mp hdisj h' hx
      · exact Set.disjoint_left.mp hdisj h' hz
  by_cases hA1 : ∀ a ∈ A, a = a₁
  · by_cases hB1 : ∀ b ∈ B, b = b₁
    · left
      refine ⟨a₁, b₁, (hadj _ ha₁S _ hb₁S).mpr (Or.inl ⟨ha₁, hb₁⟩), ?_⟩
      ext x
      rw [← hunion]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (hxA | hxB)
        · exact Or.inl (hA1 x hxA)
        · exact Or.inr (hB1 x hxB)
      · rintro (rfl | rfl)
        · exact Or.inl ha₁
        · exact Or.inr hb₁
    · push Not at hB1
      obtain ⟨b₂, hb₂, hb₂₁⟩ := hB1
      right; left
      have hb₂S : b₂ ∈ S := hunion ▸ Or.inr hb₂
      refine ⟨b₁, a₁, b₂,
        (hadj _ hb₁S _ ha₁S).mpr (Or.inr ⟨hb₁, ha₁⟩),
        (hadj _ ha₁S _ hb₂S).mpr (Or.inl ⟨ha₁, hb₂⟩),
        hb₂₁.symm, ?_, ?_⟩
      · rw [hadj _ hb₁S _ hb₂S]
        rintro (⟨h', _⟩ | ⟨_, h'⟩)
        · exact Set.disjoint_left.mp hdisj h' hb₁
        · exact Set.disjoint_left.mp hdisj h' hb₂
      · ext x
        rw [← hunion]
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (hxA | hxB)
          · exact Or.inr (Or.inl (hA1 x hxA))
          · rcases hB_le_two b₁ hb₁ b₂ hb₂ x hxB with h | h | h
            · exact absurd h.symm hb₂₁
            · exact Or.inr (Or.inr h.symm)
            · exact Or.inl h.symm
        · rintro (rfl | rfl | rfl)
          · exact Or.inr hb₁
          · exact Or.inl ha₁
          · exact Or.inr hb₂
  · push Not at hA1
    obtain ⟨a₂, ha₂, ha₂₁⟩ := hA1
    have ha₂S : a₂ ∈ S := hunion ▸ Or.inl ha₂
    by_cases hB1 : ∀ b ∈ B, b = b₁
    · right; left
      refine ⟨a₁, b₁, a₂,
        (hadj _ ha₁S _ hb₁S).mpr (Or.inl ⟨ha₁, hb₁⟩),
        (hadj _ hb₁S _ ha₂S).mpr (Or.inr ⟨hb₁, ha₂⟩),
        ha₂₁.symm, ?_, ?_⟩
      · rw [hadj _ ha₁S _ ha₂S]
        rintro (⟨_, h'⟩ | ⟨h', _⟩)
        · exact Set.disjoint_left.mp hdisj ha₂ h'
        · exact Set.disjoint_left.mp hdisj ha₁ h'
      · ext x
        rw [← hunion]
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (hxA | hxB)
          · rcases hA_le_two a₁ ha₁ a₂ ha₂ x hxA with h | h | h
            · exact absurd h.symm ha₂₁
            · exact Or.inr (Or.inr h.symm)
            · exact Or.inl h.symm
          · exact Or.inr (Or.inl (hB1 x hxB))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl ha₁
          · exact Or.inr hb₁
          · exact Or.inl ha₂
    · push Not at hB1
      obtain ⟨b₂, hb₂, hb₂₁⟩ := hB1
      have hb₂S : b₂ ∈ S := hunion ▸ Or.inr hb₂
      right; right
      refine ⟨a₁, b₁, a₂, b₂,
        (hadj _ ha₁S _ hb₁S).mpr (Or.inl ⟨ha₁, hb₁⟩),
        (hadj _ hb₁S _ ha₂S).mpr (Or.inr ⟨hb₁, ha₂⟩),
        (hadj _ ha₂S _ hb₂S).mpr (Or.inl ⟨ha₂, hb₂⟩),
        (hadj _ hb₂S _ ha₁S).mpr (Or.inr ⟨hb₂, ha₁⟩),
        ha₂₁.symm, ?_, hb₂₁.symm, ?_, ?_⟩
      · rw [hadj _ ha₁S _ ha₂S]
        rintro (⟨_, h'⟩ | ⟨h', _⟩)
        · exact Set.disjoint_left.mp hdisj ha₂ h'
        · exact Set.disjoint_left.mp hdisj ha₁ h'
      · rw [hadj _ hb₁S _ hb₂S]
        rintro (⟨h', _⟩ | ⟨_, h'⟩)
        · exact Set.disjoint_left.mp hdisj h' hb₁
        · exact Set.disjoint_left.mp hdisj h' hb₂
      · ext x
        rw [← hunion]
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (hxA | hxB)
          · rcases hA_le_two a₁ ha₁ a₂ ha₂ x hxA with h | h | h
            · exact absurd h.symm ha₂₁
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inl h.symm
          · rcases hB_le_two b₁ hb₁ b₂ hb₂ x hxB with h | h | h
            · exact absurd h.symm hb₂₁
            · exact Or.inr (Or.inr (Or.inr h.symm))
            · exact Or.inr (Or.inl h.symm)
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl ha₁
          · exact Or.inr hb₁
          · exact Or.inl ha₂
          · exact Or.inr hb₂

/-- In any claw-free graph, every induced `C_4` is automatically a biclique (maximal). -/
theorem IsClawFree.isBiclique_of_isInducedC4 (hclaw : IsClawFree G) {S : Set V}
    (hS : IsInducedC4 G S) : IsBiclique G S := by
  refine ⟨hS.isCompleteBipartiteSet, fun T hT hsub ↦ ?_⟩
  obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd, rfl⟩ := hS
  rcases hclaw.isInducedP2_or_isInducedP3_or_isInducedC4 hT with h2 | h3 | h4
  · exfalso
    obtain ⟨u, v, -, rfl⟩ := h2
    have ha : a ∈ ({u, v} : Set V) := hsub (by simp)
    have hb : b ∈ ({u, v} : Set V) := hsub (by simp)
    have hc : c ∈ ({u, v} : Set V) := hsub (by simp)
    rcases ha with rfl | rfl <;> rcases hb with h1 | h1 <;> rcases hc with h2 | h2
    all_goals first | exact hab.ne h1.symm | exact hac h2.symm | exact hbc.ne (h1.trans h2.symm)
  · exfalso
    obtain ⟨x, y, z, -, -, -, -, rfl⟩ := h3
    have ha : a ∈ ({x, y, z} : Set V) := hsub (by simp)
    have hb : b ∈ ({x, y, z} : Set V) := hsub (by simp)
    have hc : c ∈ ({x, y, z} : Set V) := hsub (by simp)
    have hd : d ∈ ({x, y, z} : Set V) := hsub (by simp)
    rcases ha with rfl | rfl | rfl <;> rcases hb with h1 | h1 | h1 <;>
      rcases hc with h2 | h2 | h2 <;> rcases hd with h3 | h3 | h3
    all_goals first
      | exact hab.ne h1.symm | exact hac h2.symm | exact hda.ne h3
      | exact hbc.ne (h1.trans h2.symm) | exact hbd (h1.trans h3.symm)
      | exact hcd.ne (h2.trans h3.symm)
  · obtain ⟨x, y, z, w, -, -, -, -, -, -, -, -, rfl⟩ := h4
    intro t ht
    have ha : a ∈ ({x, y, z, w} : Set V) := hsub (by simp)
    have hb : b ∈ ({x, y, z, w} : Set V) := hsub (by simp)
    have hc : c ∈ ({x, y, z, w} : Set V) := hsub (by simp)
    have hd : d ∈ ({x, y, z, w} : Set V) := hsub (by simp)
    classical
    have h4sub : ({a, b, c, d} : Finset V) ⊆ ({x, y, z, w} : Finset V) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_ ∈ ({x, y, z, w} : Set V)›
    have hcard_l : ({a, b, c, d} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd.ne]
      · simp [hbc.ne, hbd]
      · simp [hab.ne, hac, hda.ne.symm]
    have hcard_r : ({x, y, z, w} : Finset V).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      simp
    have heq := Finset.eq_of_subset_of_card_le h4sub (by omega)
    have ht' : t ∈ ({x, y, z, w} : Finset V) := by simpa using ht
    rw [← heq] at ht'
    simpa using ht'

/-- In any claw-free graph, every induced star with at least one edge is either a `P_2` or a
`P_3`. -/
theorem IsClawFree.isInducedP2_or_isInducedP3_of_star (hclaw : IsClawFree G) {S : Set V}
    (hS : IsInducedStarSet G S) : IsInducedP2 G S ∨ IsInducedP3 G S := by
  rcases hclaw.isInducedP2_or_isInducedP3_or_isInducedC4 hS.isCompleteBipartiteSet with
    h2 | h3 | h4
  · exact Or.inl h2
  · exact Or.inr h3
  · exfalso
    obtain ⟨r, hrS, -, hstar⟩ := isInducedStarSet_iff.mp hS
    obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd, rfl⟩ := h4
    rcases hrS with rfl | rfl | rfl | rfl
    · exact hnac ((hstar r (by simp) c (by simp)).mpr (Or.inl ⟨rfl, hac.symm⟩))
    · exact hnbd ((hstar r (by simp) d (by simp)).mpr (Or.inl ⟨rfl, hbd.symm⟩))
    · exact hnac ((hstar a (by simp) r (by simp)).mpr (Or.inr ⟨rfl, hac⟩))
    · exact hnbd ((hstar b (by simp) r (by simp)).mpr (Or.inr ⟨rfl, hbd⟩))

/-- In any claw-free graph, every induced `P_3` is a maximal star. -/
theorem IsClawFree.isMaximalStar_of_isInducedP3 (hclaw : IsClawFree G) {S : Set V}
    (hS : IsInducedP3 G S) : IsMaximalStar G S := by
  refine ⟨hS.isInducedStarSet, fun T hT hsub ↦ ?_⟩
  obtain ⟨a, b, c, hab, hbc, hac, -, rfl⟩ := hS
  rcases hclaw.isInducedP2_or_isInducedP3_of_star hT with h2 | h3
  · exfalso
    obtain ⟨u, v, -, rfl⟩ := h2
    have ha : a ∈ ({u, v} : Set V) := hsub (by simp)
    have hb : b ∈ ({u, v} : Set V) := hsub (by simp)
    have hc : c ∈ ({u, v} : Set V) := hsub (by simp)
    rcases ha with rfl | rfl <;> rcases hb with h1 | h1 <;> rcases hc with h2 | h2
    all_goals first | exact hab.ne h1.symm | exact hac h2.symm | exact hbc.ne (h1.trans h2.symm)
  · obtain ⟨x, y, z, -, -, -, -, rfl⟩ := h3
    intro t ht
    have ha : a ∈ ({x, y, z} : Set V) := hsub (by simp)
    have hb : b ∈ ({x, y, z} : Set V) := hsub (by simp)
    have hc : c ∈ ({x, y, z} : Set V) := hsub (by simp)
    classical
    have h3sub : ({a, b, c} : Finset V) ⊆ ({x, y, z} : Finset V) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl <;> simpa using ‹_ ∈ ({x, y, z} : Set V)›
    have hcard_l : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc.ne]
      · simp [hab.ne, hac]
    have hcard_r : ({x, y, z} : Finset V).card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      simp
    have heq := Finset.eq_of_subset_of_card_le h3sub (by omega)
    have ht' : t ∈ ({x, y, z} : Finset V) := by simpa using ht
    rw [← heq] at ht'
    simpa using ht'

/-- In any `{K_{1,3}, C_4}`-free graph, every induced `P_3` is a biclique. -/
theorem IsClawFree.isBiclique_of_isInducedP3_of_not_hasInducedCycle_four
    (hclaw : IsClawFree G) (hC4 : ¬G.HasInducedCycle 4) {S : Set V} (hS : IsInducedP3 G S) :
    IsBiclique G S :=
  (isBiclique_iff_isMaximalStar_of_not_hasInducedCycle_four hC4).mpr
    (hclaw.isMaximalStar_of_isInducedP3 hS)

/-- Every induced `C_4` contains an induced `P_3`. -/
theorem IsInducedC4.exists_subset_isInducedP3 {S : Set V} (hS : IsInducedC4 G S) :
    ∃ T ⊆ S, IsInducedP3 G T := by
  obtain ⟨a, b, c, d, hab, hbc, -, -, hac, hnac, -, -, rfl⟩ := hS
  refine ⟨{a, b, c}, ?_, a, b, c, hab, hbc, hac, hnac, rfl⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

end BasicAPI

section ChromaticNumberAPI

variable {V : Type*} {G : SimpleGraph V}

/-- Monotonicity of `CliqueColorable` in the number of colours. -/
theorem CliqueColorable.mono {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) (hc : CliqueColorable G c₁) :
    CliqueColorable G c₂ := by
  obtain ⟨π, hπ⟩ := hc
  refine ⟨fun v ↦ Fin.castLE h (π v), fun K hK ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hne⟩ := hπ K hK
  exact ⟨u, hu, v, hv, fun heq ↦ hne (Fin.castLE_injective h heq)⟩

/-- Monotonicity of `BicliqueColorable` in the number of colours. -/
theorem BicliqueColorable.mono {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) (hc : BicliqueColorable G c₁) :
    BicliqueColorable G c₂ := by
  obtain ⟨π, hπ⟩ := hc
  refine ⟨fun v ↦ Fin.castLE h (π v), fun B hB ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hne⟩ := hπ B hB
  exact ⟨u, hu, v, hv, fun heq ↦ hne (Fin.castLE_injective h heq)⟩

/-- Monotonicity of `StarColorable` in the number of colours. -/
theorem StarColorable.mono {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) (hc : StarColorable G c₁) :
    StarColorable G c₂ := by
  obtain ⟨π, hπ⟩ := hc
  refine ⟨fun v ↦ Fin.castLE h (π v), fun S hS ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hne⟩ := hπ S hS
  exact ⟨u, hu, v, hv, fun heq ↦ hne (Fin.castLE_injective h heq)⟩

private lemma iInf_colorable_le_iff {P : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → P a → P b) {c : ℕ} :
    (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) ≤ c ↔ P c := by
  constructor
  · intro h
    have hne : (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) ≠ ⊤ :=
      (lt_of_le_of_lt h (ENat.natCast_lt_top c)).ne
    have hex : ∃ m : ℕ, P m := by
      by_contra hall
      push Not at hall
      apply hne
      simp [hall]
    classical
    let m₀ := Nat.find hex
    have hle : (m₀ : ℕ∞) ≤ ⨅ (n : ℕ) (_ : P n), (n : ℕ∞) :=
      le_iInf fun k ↦ le_iInf fun hk ↦ Nat.cast_le.mpr (Nat.find_min' hex hk)
    exact hmono (Nat.cast_le.mp (hle.trans h)) (Nat.find_spec hex)
  · intro hc
    exact iInf₂_le c hc

/-- `bicliqueChromaticNumber G ≤ c` if and only if `BicliqueColorable G c`. -/
theorem bicliqueChromaticNumber_le_iff {c : ℕ} :
    bicliqueChromaticNumber G ≤ c ↔ BicliqueColorable G c :=
  iInf_colorable_le_iff (fun h hp ↦ hp.mono h)

/-- `bicliqueChromaticNumber G = c + 1` iff `G` is `(c + 1)`-biclique-colourable and not
`c`-biclique-colourable. -/
theorem bicliqueChromaticNumber_eq_succ_iff {c : ℕ} :
    bicliqueChromaticNumber G = c + 1 ↔
      BicliqueColorable G (c + 1) ∧ ¬BicliqueColorable G c := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top c), ← not_le,
    bicliqueChromaticNumber_le_iff, ← Nat.cast_add_one, bicliqueChromaticNumber_le_iff]

/-- `starChromaticNumber G ≤ c` if and only if `StarColorable G c`. -/
theorem starChromaticNumber_le_iff {c : ℕ} :
    starChromaticNumber G ≤ c ↔ StarColorable G c :=
  iInf_colorable_le_iff (fun h hp ↦ hp.mono h)

/-- `starChromaticNumber G = c + 1` iff `G` is `(c + 1)`-star-colourable and not
`c`-star-colourable. -/
theorem starChromaticNumber_eq_succ_iff {c : ℕ} :
    starChromaticNumber G = c + 1 ↔ StarColorable G (c + 1) ∧ ¬StarColorable G c := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top c), ← not_le,
    starChromaticNumber_le_iff, ← Nat.cast_add_one, starChromaticNumber_le_iff]

/-- `cliqueChromaticNumber G ≤ c` if and only if `CliqueColorable G c`. -/
theorem cliqueChromaticNumber_le_iff {c : ℕ} :
    cliqueChromaticNumber G ≤ c ↔ CliqueColorable G c :=
  iInf_colorable_le_iff (fun h hp ↦ hp.mono h)

/-- Every proper vertex colouring is a clique-colouring (Section 1 of `arXiv:1203.2543`). -/
theorem Coloring.isCliqueColoring {α : Type*} (C : G.Coloring α) : IsCliqueColoring G C := by
  intro K hK
  obtain ⟨u, hu, v, hv, huv⟩ := hK.prop.2
  exact ⟨u, hu, v, hv, C.valid (hK.prop.1 hu hv huv)⟩

/-- Every proper vertex colouring is a biclique-colouring (Section 1 of `arXiv:1203.2543`). -/
theorem Coloring.isBicliqueColoring {α : Type*} (C : G.Coloring α) : IsBicliqueColoring G C := by
  intro B hB
  obtain ⟨u, hu, v, hv, huv⟩ := hB.exists_adj
  exact ⟨u, hu, v, hv, C.valid huv⟩

/-- Every proper vertex colouring is a star-colouring. -/
theorem Coloring.isStarColoring {α : Type*} (C : G.Coloring α) : IsStarColoring G C := by
  intro S hS
  obtain ⟨u, hu, v, hv, huv⟩ := hS.exists_adj
  exact ⟨u, hu, v, hv, C.valid huv⟩

/-- The clique-chromatic number is bounded above by the vertex-chromatic number:
`κ(G) ≤ χ(G)` (Section 1 of `arXiv:1203.2543`). -/
theorem cliqueChromaticNumber_le_chromaticNumber :
    cliqueChromaticNumber G ≤ G.chromaticNumber := by
  rw [SimpleGraph.chromaticNumber]
  refine le_iInf fun c ↦ le_iInf fun hc ↦ ?_
  rw [cliqueChromaticNumber_le_iff]
  obtain ⟨C⟩ := hc
  exact ⟨C, Coloring.isCliqueColoring C⟩

/-- The biclique-chromatic number is bounded above by the vertex-chromatic number:
`κ_B(G) ≤ χ(G)` (Section 1 of `arXiv:1203.2543`). -/
theorem bicliqueChromaticNumber_le_chromaticNumber :
    bicliqueChromaticNumber G ≤ G.chromaticNumber := by
  rw [SimpleGraph.chromaticNumber]
  refine le_iInf fun c ↦ le_iInf fun hc ↦ ?_
  rw [bicliqueChromaticNumber_le_iff]
  obtain ⟨C⟩ := hc
  exact ⟨C, Coloring.isBicliqueColoring C⟩

/-- In any triangle-free graph, clique-chromatic number and vertex-chromatic number coincide
(Section 1 of `arXiv:1203.2543`). -/
theorem cliqueChromaticNumber_eq_chromaticNumber_of_cliqueFree_three (hK3 : G.CliqueFree 3) :
    cliqueChromaticNumber G = G.chromaticNumber := by
  apply le_antisymm cliqueChromaticNumber_le_chromaticNumber
  refine le_iInf fun c ↦ le_iInf fun ⟨π, hπ⟩ ↦ ?_
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  refine ⟨SimpleGraph.Coloring.mk π fun {u v} huv ↦ ?_⟩
  have hmax : IsMaximalClique G {u, v} := by
    refine ⟨⟨?_, ⟨u, Or.inl rfl, v, Or.inr rfl, huv.ne⟩⟩, fun S ⟨hScl, _⟩ hsub w hwS ↦ ?_⟩
    · rintro x (rfl | rfl) y (rfl | rfl) hxy
      · exact absurd rfl hxy
      · exact huv
      · exact huv.symm
      · exact absurd rfl hxy
    · by_contra hw
      have hwu : w ≠ u := fun h ↦ hw (Or.inl h)
      have hwv : w ≠ v := fun h ↦ hw (Or.inr h)
      classical
      refine hK3 {u, v, w} ?_
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        have hxS : x ∈ S := by
          rcases hx with rfl | rfl | rfl
          · exact hsub (Or.inl rfl)
          · exact hsub (Or.inr rfl)
          · exact hwS
        have hyS : y ∈ S := by
          rcases hy with rfl | rfl | rfl
          · exact hsub (Or.inl rfl)
          · exact hsub (Or.inr rfl)
          · exact hwS
        exact hScl hxS hyS hxy
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hwv.symm]
        · simp [huv.ne, hwu.symm]
  obtain ⟨x, hx, y, hy, hxy⟩ := hπ {u, v} hmax
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hxy
  · exact hxy.symm
  · exact absurd rfl hxy

/-- In any induced-`P_3`-free (`K_{1,2}`-free) graph, biclique-chromatic number and
vertex-chromatic number coincide (Section 1 of `arXiv:1203.2543`). -/
theorem bicliqueChromaticNumber_eq_chromaticNumber_of_no_inducedP3
    (hP3 : ∀ S : Set V, ¬IsInducedP3 G S) :
    bicliqueChromaticNumber G = G.chromaticNumber := by
  apply le_antisymm bicliqueChromaticNumber_le_chromaticNumber
  refine le_iInf fun c ↦ le_iInf fun ⟨π, hπ⟩ ↦ ?_
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  refine ⟨SimpleGraph.Coloring.mk π fun {u v} huv ↦ ?_⟩
  have hmax : IsBiclique G {u, v} := by
    have hpair : ({u, v} : Set V) = {u} ∪ {v} := by ext x; simp [or_comm]
    rw [hpair, isBiclique_iff_no_extension ⟨u, rfl⟩ ⟨v, rfl⟩
      (Set.disjoint_singleton.mpr huv.ne)
      (by rintro _ rfl _ rfl; exact G.loopless.irrefl _)
      (by rintro _ rfl _ rfl; exact G.loopless.irrefl _)
      (by rintro _ rfl _ rfl; exact huv)]
    intro w hw
    have hwu : w ≠ u := fun h ↦ hw (Or.inl h)
    have hwv : w ≠ v := fun h ↦ hw (Or.inr h)
    constructor
    · rintro ⟨hwu', hwv'⟩
      exact hP3 {u, v, w} ⟨u, v, w, huv, (hwv' v rfl).symm, hwu.symm,
        fun h ↦ hwu' u rfl h.symm, rfl⟩
    · rintro ⟨hwv', hwu'⟩
      exact hP3 {v, u, w} ⟨v, u, w, huv.symm, (hwu' u rfl).symm, hwv.symm,
        fun h ↦ hwv' v rfl h.symm, rfl⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hπ {u, v} hmax
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hxy
  · exact hxy.symm
  · exact absurd rfl hxy

/-- In the complete graph `⊤` on `V`, the bicliques are precisely all pairs of distinct
vertices. -/
theorem isBiclique_top_iff {B : Set V} :
    IsBiclique (⊤ : SimpleGraph V) B ↔ IsInducedP2 (⊤ : SimpleGraph V) B := by
  constructor
  · intro hB
    obtain ⟨A, B₂, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hunion, hadj⟩ := isCompleteBipartiteSet_iff.mp hB.prop
    have haB : a ∈ B := hunion ▸ Or.inl ha
    have hbB : b ∈ B := hunion ▸ Or.inr hb
    have hA1 : ∀ x ∈ A, x = a := fun x hx ↦ by
      by_contra hne
      have hxB : x ∈ B := hunion ▸ Or.inl hx
      rcases (hadj x hxB a haB).mp hne with ⟨_, haB₂⟩ | ⟨hxB₂, _⟩
      · exact Set.disjoint_left.mp hdisj ha haB₂
      · exact Set.disjoint_left.mp hdisj hx hxB₂
    have hB1 : ∀ y ∈ B₂, y = b := fun y hy ↦ by
      by_contra hne
      have hyB : y ∈ B := hunion ▸ Or.inr hy
      rcases (hadj y hyB b hbB).mp hne with ⟨hyA, _⟩ | ⟨_, hbA⟩
      · exact Set.disjoint_left.mp hdisj hyA hy
      · exact Set.disjoint_left.mp hdisj hbA hb
    refine ⟨a, b, fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hb), ?_⟩
    ext x
    rw [← hunion]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hxA | hxB)
      · exact Or.inl (hA1 x hxA)
      · exact Or.inr (hB1 x hxB)
    · rintro (rfl | rfl)
      · exact Or.inl ha
      · exact Or.inr hb
  · rintro ⟨u, v, huv, rfl⟩
    have hpair : ({u, v} : Set V) = {u} ∪ {v} := by ext x; simp [or_comm]
    rw [hpair, isBiclique_iff_no_extension ⟨u, rfl⟩ ⟨v, rfl⟩
      (Set.disjoint_singleton.mpr huv)
      (by rintro _ rfl _ rfl; exact (⊤ : SimpleGraph V).loopless.irrefl _)
      (by rintro _ rfl _ rfl; exact (⊤ : SimpleGraph V).loopless.irrefl _)
      (by rintro _ rfl _ rfl; exact huv)]
    intro w hw
    have hwu : w ≠ u := fun h ↦ hw (Or.inl h)
    have hwv : w ≠ v := fun h ↦ hw (Or.inr h)
    exact ⟨fun ⟨h, _⟩ ↦ h u rfl hwu, fun ⟨h, _⟩ ↦ h v rfl hwv⟩

/-- The complete graph `⊤` on `Fin n` has biclique-chromatic number `n`. -/
theorem bicliqueChromaticNumber_top_fin (n : ℕ) :
    bicliqueChromaticNumber (⊤ : SimpleGraph (Fin n)) = n := by
  have hnoP3 : ∀ S : Set (Fin n), ¬IsInducedP3 (⊤ : SimpleGraph (Fin n)) S := by
    rintro _ ⟨a, _, c, -, -, hac, hnac, -⟩
    exact hnac hac
  rw [bicliqueChromaticNumber_eq_chromaticNumber_of_no_inducedP3 hnoP3]
  simp

/-- The complete graph `⊤` on `Fin n` has star-chromatic number `n`. -/
theorem starChromaticNumber_top_fin (n : ℕ) :
    starChromaticNumber (⊤ : SimpleGraph (Fin n)) = n := by
  have hC4 : ¬(⊤ : SimpleGraph (Fin n)).HasInducedCycle 4 := by
    rw [hasInducedCycle_four_iff]
    rintro ⟨a, _, c, _, -, -, -, -, hac, hnac, -, -⟩
    exact hnac hac
  rw [starChromaticNumber_eq_bicliqueChromaticNumber_of_not_hasInducedCycle_four hC4,
    bicliqueChromaticNumber_top_fin]

/-- Any graph containing at least one biclique has biclique-chromatic number at least `2`. -/
theorem two_le_bicliqueChromaticNumber_of_exists_isBiclique
    (hB : ∃ B : Set V, IsBiclique G B) :
    2 ≤ bicliqueChromaticNumber G := by
  refine le_iInf fun c ↦ le_iInf fun ⟨π, hπ⟩ ↦ ?_
  obtain ⟨B, hBic⟩ := hB
  obtain ⟨u, hu, v, hv, hne⟩ := hπ B hBic
  have h2 : 2 ≤ c := by
    by_contra hlt
    have hc : c ≤ 1 := by omega
    have hsub : Subsingleton (Fin c) := by
      refine ⟨fun x y ↦ Fin.ext ?_⟩
      omega
    exact hne (Subsingleton.elim (π u) (π v))
  exact_mod_cast h2

/-- Any graph containing at least one maximal star has star-chromatic number at least `2`. -/
theorem two_le_starChromaticNumber_of_exists_isMaximalStar
    (hS : ∃ S : Set V, IsMaximalStar G S) :
    2 ≤ starChromaticNumber G := by
  refine le_iInf fun c ↦ le_iInf fun ⟨π, hπ⟩ ↦ ?_
  obtain ⟨S, hStar⟩ := hS
  obtain ⟨u, hu, v, hv, hne⟩ := hπ S hStar
  have h2 : 2 ≤ c := by
    by_contra hlt
    have hc : c ≤ 1 := by omega
    have hsub : Subsingleton (Fin c) := by
      refine ⟨fun x y ↦ Fin.ext ?_⟩
      omega
    exact hne (Subsingleton.elim (π u) (π v))
  exact_mod_cast h2

/-- Any two distinct universal vertices in a graph form a `P_2` biclique. -/
theorem isBiclique_pair_of_isUniversal {u v : V} (huv : u ≠ v)
    (hu : G.IsUniversal u) (hv : G.IsUniversal v) :
    IsBiclique G {u, v} := by
  have hpair : ({u, v} : Set V) = {u} ∪ {v} := by ext x; simp [or_comm]
  rw [hpair, isBiclique_iff_no_extension ⟨u, rfl⟩ ⟨v, rfl⟩
    (Set.disjoint_singleton.mpr huv)
    (by rintro _ rfl _ rfl; exact G.loopless.irrefl _)
    (by rintro _ rfl _ rfl; exact G.loopless.irrefl _)
    (by rintro _ rfl _ rfl; exact hu huv)]
  intro w hw
  have hwu : w ≠ u := fun h ↦ hw (Or.inl h)
  have hwv : w ≠ v := fun h ↦ hw (Or.inr h)
  exact ⟨fun ⟨h, _⟩ ↦ h u rfl (hu hwu.symm).symm, fun ⟨h, _⟩ ↦ h v rfl (hv hwv.symm).symm⟩

/-- If `U` is a finite set of universal vertices in `G`, then
`U.card ≤ bicliqueChromaticNumber G`. -/
theorem card_le_bicliqueChromaticNumber_of_universal (U : Finset V)
    (hU : ∀ u ∈ U, G.IsUniversal u) :
    (U.card : ℕ∞) ≤ bicliqueChromaticNumber G := by
  refine le_iInf fun c ↦ le_iInf fun ⟨π, hπ⟩ ↦ ?_
  have hinj : Set.InjOn π U := by
    intro u hu v hv hpi
    by_contra huv
    have hbic := isBiclique_pair_of_isUniversal huv (hU u hu) (hU v hv)
    obtain ⟨x, hx, y, hy, hxy⟩ := hπ {u, v} hbic
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hxy hpi
    · exact hxy hpi.symm
    · exact hxy rfl
  have hcard : U.card ≤ c := by
    have := Finset.card_le_card_of_injOn π (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa using this
  exact_mod_cast hcard

end ChromaticNumberAPI

end Papers.arxiv_1203_2543

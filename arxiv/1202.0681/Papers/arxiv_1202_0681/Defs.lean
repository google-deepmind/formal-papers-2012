module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan,
"On maximum matchings in almost regular graphs", arXiv:1202.0681 (v2),
https://arxiv.org/abs/1202.0681v2. Original paper copyright (c) 2012 Petros A. Petrosyan,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Graph.Degree
public import TauCeti.Combinatorics.Graph.Matching.Basic
public import TauCeti.Combinatorics.Graph.Regular

import TauCeti.Combinatorics.Graph.Matching.OrdinaryHall

/-!
# Extremal Degrees, Maximum Matchings, and Structural Lemmas on Multigraphs

This module develops the foundational definitions and shared matching lemmas for the formalization
of Petros A. Petrosyan, *"On maximum matchings in almost regular graphs"* (`arXiv:1202.0681v2`).
All graphs in the paper are finite, undirected, loopless multigraphs modeled directly on
`Graph α β`.

## Main declarations

In `namespace Papers.arxiv_1202_0681`:
* `maxDegree`, `minDegree`: maximum vertex degree `Δ(G)` and minimum vertex degree `δ(G)` of a
  multigraph `G : Graph α β`, with order bounds, attainment on finite nonempty vertex sets, and
  characterizations of `k`-regularity.
* `IsMaximumMatching`, `unsaturatedVerts`, `HasCommonNeighbor`, `UnsaturatedCommonNeighborFree`,
  `AllUnsaturatedShareCommonNeighbor`, `AlmostRegularMatchingProperty`: maximum-cardinality
  matchings, unsaturated vertices, pairwise common-neighbor relations among unsaturated vertices,
  and the matching property of Mkrtchyan, Petrosyan, and Vardanyan.
* `IsBiregularWith`, `IsBiregularBipartite`: `(a, b)`-biregular bipartite multigraphs,
  double-counting identity `#L * a = #R * b`, extremal degree formulas, and Hall saturation of `L`
  by every maximum matching when `1 ≤ b ≤ a`.
* `IsHubTriangleGraph`: general hub-and-triangles multigraph predicate on
  `Fin s ⊕ (Fin m × Fin 3)` together with the exact maximum-matching size `s + m`, hub
  saturation, unsaturated-vertex count `m - s`, and the `Fin 3` subindex pigeonhole principle when
  `s + 4 ≤ m`.

## Source correspondence

Source file: `Newnote.tex` (`arXiv:1202.0681v2`):

* Section 1 (`Newnote.tex`, lines 118–128): `Papers.arxiv_1202_0681.maxDegree`,
  `Papers.arxiv_1202_0681.minDegree`, `Papers.arxiv_1202_0681.IsBiregularWith`,
  `Papers.arxiv_1202_0681.IsBiregularBipartite`.
* `\label{mytheorem1}`, `\label{vahanconjecture}` (`Newnote.tex`,
  lines 133–149): `Papers.arxiv_1202_0681.IsMaximumMatching`,
  `Papers.arxiv_1202_0681.unsaturatedVerts`, `Papers.arxiv_1202_0681.HasCommonNeighbor`,
  `Papers.arxiv_1202_0681.UnsaturatedCommonNeighborFree`,
  `Papers.arxiv_1202_0681.AllUnsaturatedShareCommonNeighbor`,
  `Papers.arxiv_1202_0681.AlmostRegularMatchingProperty`.
* `\label{mytheorem2}` (`Newnote.tex`, lines 202–208):
  `Papers.arxiv_1202_0681.IsBiregularWith.card_le_card_neighborsIn`,
  `Papers.arxiv_1202_0681.IsBiregularWith.exists_isMatching_saturating_left`,
  `Papers.arxiv_1202_0681.IsBiregularWith.ncard_eq_card_left_of_isMaximumMatching`,
  `Papers.arxiv_1202_0681.IsBiregularWith.mem_matchingSupport_left_of_isMaximumMatching`,
  `Papers.arxiv_1202_0681.IsBiregularWith.unsaturatedVerts_subset_right_of_isMaximumMatching`,
  `Papers.arxiv_1202_0681.IsBiregularWith.ncard_unsaturatedVerts_of_isMaximumMatching`.
* `\label{mytheorem3}`, `\label{mytheorem4}` (`Newnote.tex`,
  lines 255–276, 294–298, 330–338): `Papers.arxiv_1202_0681.IsHubTriangleGraph` and its
  maximum-matching and pigeonhole lemmas.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_1202_0681

open Set Finset
open scoped Graph

/-! ### Maximum and Minimum Degrees of Multigraphs -/

section ExtremalDegrees

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The maximum vertex degree `Δ(G)` of a multigraph `G`, defined as `sSup (G.degree '' V(G))`
(evaluating to `0` if `V(G)` is empty or `G.degree '' V(G)` is unbounded above). -/
noncomputable def maxDegree (G : Graph α β) : ℕ :=
  sSup (G.degree '' V(G))

/-- The minimum vertex degree `δ(G)` of a multigraph `G`, defined as `sInf (G.degree '' V(G))`
(evaluating to `0` if `V(G)` is empty). -/
noncomputable def minDegree (G : Graph α β) : ℕ :=
  sInf (G.degree '' V(G))

/-- Unfolding characterization of `maxDegree`. -/
theorem maxDegree_def (G : Graph α β) : maxDegree G = sSup (G.degree '' V(G)) := (rfl)

/-- Unfolding characterization of `minDegree`. -/
theorem minDegree_def (G : Graph α β) : minDegree G = sInf (G.degree '' V(G)) := (rfl)

/-- The empty multigraph `⊥` has maximum degree `0`. -/
@[simp]
theorem maxDegree_bot : maxDegree (⊥ : Graph α β) = 0 := by
  simp [maxDegree_def]

/-- The empty multigraph `⊥` has minimum degree `0`. -/
@[simp]
theorem minDegree_bot : minDegree (⊥ : Graph α β) = 0 := by
  simp [minDegree_def]

/-- Every vertex of a multigraph with finite vertex set has degree at most `maxDegree G`. -/
theorem degree_le_maxDegree (hfin : V(G).Finite) {x : α} (hx : x ∈ V(G)) :
    G.degree x ≤ maxDegree G :=
  le_csSup (hfin.image G.degree).bddAbove ⟨x, hx, rfl⟩

/-- Every vertex of a multigraph has degree at least `minDegree G`. -/
theorem minDegree_le_degree {x : α} (hx : x ∈ V(G)) :
    minDegree G ≤ G.degree x :=
  csInf_le (OrderBot.bddBelow _) ⟨x, hx, rfl⟩

/-- On any finite nonempty vertex set, `minDegree G ≤ maxDegree G`. -/
theorem minDegree_le_maxDegree (hfin : V(G).Finite) (hV : V(G).Nonempty) :
    minDegree G ≤ maxDegree G := by
  obtain ⟨x, hx⟩ := hV
  exact (minDegree_le_degree hx).trans (degree_le_maxDegree hfin hx)

/-- On a finite nonempty vertex set, `maxDegree G ≤ k` holds if and only if every vertex of `G`
has degree at most `k`. -/
theorem maxDegree_le_iff (hfin : V(G).Finite) (hV : V(G).Nonempty) {k : ℕ} :
    maxDegree G ≤ k ↔ ∀ x ∈ V(G), G.degree x ≤ k := by
  rw [maxDegree_def, csSup_le_iff (hfin.image G.degree).bddAbove (hV.image G.degree),
    Set.forall_mem_image]

/-- On a nonempty vertex set, `k ≤ minDegree G` holds if and only if every vertex of `G` has
degree at least `k`. -/
theorem le_minDegree_iff (hV : V(G).Nonempty) {k : ℕ} :
    k ≤ minDegree G ↔ ∀ x ∈ V(G), k ≤ G.degree x := by
  rw [minDegree_def, le_csInf_iff (OrderBot.bddBelow _) (hV.image G.degree),
    Set.forall_mem_image]

private theorem csSup_mem_of_finite_nat {s : Set ℕ} (hs : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  let F := hs.toFinset
  have hF : F.Nonempty := hs.toFinset_nonempty.mpr hne
  have hm : F.max' hF ∈ s := hs.mem_toFinset.mp (Finset.max'_mem F hF)
  have heq : sSup s = F.max' hF :=
    le_antisymm (csSup_le hne fun x hx ↦ Finset.le_max' F x (hs.mem_toFinset.mpr hx))
      (le_csSup hs.bddAbove hm)
  exact heq ▸ hm

/-- On a finite nonempty vertex set, `maxDegree G` is attained at some vertex `x ∈ V(G)`. -/
theorem exists_degree_eq_maxDegree (hfin : V(G).Finite) (hV : V(G).Nonempty) :
    ∃ x ∈ V(G), G.degree x = maxDegree G := by
  simpa only [Set.mem_image, maxDegree_def] using
    csSup_mem_of_finite_nat (hfin.image G.degree) (hV.image G.degree)

/-- On a nonempty vertex set, `minDegree G` is attained at some vertex `x ∈ V(G)`. -/
theorem exists_degree_eq_minDegree (hV : V(G).Nonempty) :
    ∃ x ∈ V(G), G.degree x = minDegree G := by
  simpa only [Set.mem_image, minDegree_def] using Nat.sInf_mem (hV.image G.degree)

/-- In a loopless `k`-regular multigraph, every actual vertex has degree `k`. -/
theorem degree_eq_of_isRegularOfDegree [G.Loopless] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {x : α} (hx : x ∈ V(G)) : G.degree x = k := by
  rw [G.degree_eq_incidenceCount, hreg.incidenceCount_eq hx]

/-- A loopless finite-edge multigraph is `k`-regular if and only if every actual vertex has degree
`k`. -/
theorem isRegularOfDegree_iff_degree_eq [G.Loopless] [Finite E(G)] {k : ℕ} :
    G.IsRegularOfDegree k ↔ ∀ x ∈ V(G), G.degree x = k := by
  rw [G.isRegularOfDegree_iff_incidenceCount_eq (fun x _ ↦ G.finite_incidenceSet x)]
  refine forall₂_congr fun x _ ↦ ?_
  rw [G.degree_eq_incidenceCount]

private theorem degree_image_eq_singleton [G.Loopless] (hV : V(G).Nonempty) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : G.degree '' V(G) = {k} := by
  ext d
  simp only [Set.mem_image, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hd⟩ ↦ hd.symm.trans (degree_eq_of_isRegularOfDegree hreg hx), fun hd ↦ ?_⟩
  obtain ⟨x, hx⟩ := hV
  exact ⟨x, hx, (degree_eq_of_isRegularOfDegree hreg hx).trans hd.symm⟩

/-- A nonempty loopless `k`-regular multigraph has maximum degree `k`. -/
theorem maxDegree_eq_of_isRegularOfDegree [G.Loopless] (hV : V(G).Nonempty) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : maxDegree G = k := by
  rw [maxDegree_def, degree_image_eq_singleton hV hreg, csSup_singleton]

/-- A nonempty loopless `k`-regular multigraph has minimum degree `k`. -/
theorem minDegree_eq_of_isRegularOfDegree [G.Loopless] (hV : V(G).Nonempty) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : minDegree G = k := by
  rw [minDegree_def, degree_image_eq_singleton hV hreg, csInf_singleton]

/-- If a loopless finite multigraph has `maxDegree G = k` and `minDegree G = k`, then it is
`k`-regular. -/
theorem isRegularOfDegree_of_maxDegree_eq_minDegree [G.Loopless] [Finite E(G)]
    (hfin : V(G).Finite) {k : ℕ} (hmax : maxDegree G = k) (hmin : minDegree G = k) :
    G.IsRegularOfDegree k := by
  rw [isRegularOfDegree_iff_degree_eq]
  intro x hx
  exact le_antisymm ((degree_le_maxDegree hfin hx).trans_eq hmax)
    (hmin.symm.trans_le (minDegree_le_degree hx))

end ExtremalDegrees

/-! ### Maximum Matchings, Unsaturated Vertices, and Common Neighbors -/

section MaximumMatchings

variable {α : Type u} {β : Type v} {G : Graph α β} {M : Set E(G)}

/-- A matching `M` of `G` is a maximum matching when every matching `M'` of `G` satisfies
`M'.ncard ≤ M.ncard`. -/
def IsMaximumMatching (G : Graph α β) (M : Set E(G)) : Prop :=
  G.IsMatching M ∧ ∀ M' : Set E(G), G.IsMatching M' → M'.ncard ≤ M.ncard

/-- Unfolding characterization of `IsMaximumMatching`. -/
theorem isMaximumMatching_def (G : Graph α β) (M : Set E(G)) :
    IsMaximumMatching G M ↔
      G.IsMatching M ∧ ∀ M' : Set E(G), G.IsMatching M' → M'.ncard ≤ M.ncard :=
  Iff.rfl

/-- Every maximum matching is a matching. -/
theorem IsMaximumMatching.isMatching (hM : IsMaximumMatching G M) : G.IsMatching M :=
  hM.1

/-- Every matching has cardinality at most that of any maximum matching. -/
theorem IsMaximumMatching.ncard_le (hM : IsMaximumMatching G M) {M' : Set E(G)}
    (hM' : G.IsMatching M') : M'.ncard ≤ M.ncard :=
  hM.2 M' hM'

/-- Every multigraph with finitely many edges admits a maximum matching. -/
theorem exists_isMaximumMatching (G : Graph α β) [Finite E(G)] :
    ∃ M : Set E(G), IsMaximumMatching G M := by
  let S : Set ℕ := {n | ∃ M : Set E(G), G.IsMatching M ∧ M.ncard = n}
  have hne : S.Nonempty := ⟨0, ∅, G.isMatching_empty, Set.ncard_empty E(G)⟩
  have hfinS : S.Finite := by
    refine (Set.finite_Iic (Set.univ : Set E(G)).ncard).subset ?_
    rintro n ⟨M, -, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ M) Set.finite_univ
  obtain ⟨M, hM, hcard⟩ := csSup_mem_of_finite_nat hfinS hne
  refine ⟨M, hM, fun M' hM' ↦ ?_⟩
  rw [hcard]
  exact le_csSup hfinS.bddAbove ⟨M', hM', rfl⟩

private theorem ncard_biUnion_finset_disjoint {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private theorem ncard_inc_set_of_isMatching (hM : G.IsMatching M) {e : E(G)} (he : e ∈ M) :
    ({x : α | G.Inc e.1 x}).Finite ∧ ({x : α | G.Inc e.1 x}).ncard = 2 := by
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
  have huv_ne : u ≠ v := fun h ↦ hM.not_isLoopAt he u (h ▸ huv)
  have hset : {x : α | G.Inc e.1 x} = {u, v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hx.eq_or_eq_of_isLink huv,
      fun hx ↦ hx.elim (fun h ↦ h ▸ huv.inc_left) (fun h ↦ h ▸ huv.inc_right)⟩
  rw [hset]
  exact ⟨Set.toFinite {u, v}, Set.ncard_pair huv_ne⟩

/-- The vertex support of a finite matching `M` has cardinality `2 * M.ncard`. -/
theorem ncard_matchingSupport_eq_two_mul (hM : G.IsMatching M) (hfin : M.Finite) :
    (G.matchingSupport M).ncard = 2 * M.ncard := by
  let F : Finset E(G) := hfin.toFinset
  have hsupp : G.matchingSupport M = ⋃ e ∈ F, {x : α | G.Inc e.1 x} := by
    ext x
    simp [F]
  have hdisj : (F : Set E(G)).PairwiseDisjoint (fun e : E(G) ↦ {x : α | G.Inc e.1 x}) := by
    intro e₁ he₁ e₂ he₂ hne
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Graph.isMatching_def.mp hM).2 e₁ (hfin.mem_toFinset.mp he₁)
        e₂ (hfin.mem_toFinset.mp he₂) hne x ⟨hx₁, hx₂⟩
  rw [hsupp, ncard_biUnion_finset_disjoint F _ hdisj
    (fun e he ↦ (ncard_inc_set_of_isMatching hM (hfin.mem_toFinset.mp he)).1)]
  have hsum : ∑ e ∈ F, ({x : α | G.Inc e.1 x}).ncard = ∑ _e ∈ F, 2 :=
    Finset.sum_congr rfl fun e he ↦ (ncard_inc_set_of_isMatching hM (hfin.mem_toFinset.mp he)).2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : F.card = M.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hcard]

/-- The set of vertices of `G` unsaturated by `M`, defined as `V(G) \ G.matchingSupport M`. -/
def unsaturatedVerts (G : Graph α β) (M : Set E(G)) : Set α :=
  V(G) \ G.matchingSupport M

/-- Unfolding characterization of `unsaturatedVerts`. -/
theorem unsaturatedVerts_def (G : Graph α β) (M : Set E(G)) :
    unsaturatedVerts G M = V(G) \ G.matchingSupport M := (rfl)

@[simp, grind =]
theorem mem_unsaturatedVerts_iff {x : α} :
    x ∈ unsaturatedVerts G M ↔ x ∈ V(G) ∧ ¬ ∃ e ∈ M, G.Inc e x := by
  simp [unsaturatedVerts_def]

/-- Every unsaturated vertex of `G` with respect to `M` belongs to `V(G)`. -/
theorem unsaturatedVerts_subset_vertexSet (G : Graph α β) (M : Set E(G)) :
    unsaturatedVerts G M ⊆ V(G) :=
  Set.sdiff_subset

/-- For a matching `M`, the set of unsaturated vertices is empty if and only if `M` is a perfect
matching of `G`. -/
theorem unsaturatedVerts_eq_empty_iff_isPerfectMatching (hM : G.IsMatching M) :
    unsaturatedVerts G M = ∅ ↔ G.IsPerfectMatching M := by
  rw [Graph.isPerfectMatching_def, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨hM, fun x ↦ ?_⟩, fun ⟨_, hsat⟩ x hx ↦ ?_⟩
  · by_contra hnot
    exact h x.1 (mem_unsaturatedVerts_iff.mpr ⟨x.2, hnot⟩)
  · obtain ⟨hxV, hnot⟩ := mem_unsaturatedVerts_iff.mp hx
    exact hnot (hsat ⟨x, hxV⟩)

/-- Every matching in a multigraph with finitely many vertices is finite. -/
theorem isMatching_finite_of_finite_vertexSet [Finite V(G)] (hM : G.IsMatching M) :
    M.Finite := by
  have hinj : Function.Injective (fun e : M ↦
      (⟨(G.exists_isLink_of_mem_edgeSet e.1.2).choose,
        (G.exists_isLink_of_mem_edgeSet e.1.2).choose_spec.choose_spec.left_mem⟩ : V(G))) := by
    intro e₁ e₂ h
    have hinc₁ : G.Inc e₁.1.1 (G.exists_isLink_of_mem_edgeSet e₁.1.2).choose :=
      (G.exists_isLink_of_mem_edgeSet e₁.1.2).choose_spec.choose_spec.inc_left
    have hinc₂ : G.Inc e₂.1.1 (G.exists_isLink_of_mem_edgeSet e₂.1.2).choose :=
      (G.exists_isLink_of_mem_edgeSet e₂.1.2).choose_spec.choose_spec.inc_left
    have hv : (G.exists_isLink_of_mem_edgeSet e₁.1.2).choose =
        (G.exists_isLink_of_mem_edgeSet e₂.1.2).choose := congrArg Subtype.val h
    exact Subtype.ext (hM.eq_of_inc e₁.2 e₂.2 hinc₁ (hv ▸ hinc₂))
  have : Finite M := Finite.of_injective _ hinj
  exact Set.toFinite M

/-- In a finite multigraph, the number of unsaturated vertices of a matching `M` plus `2 * M.ncard`
equals `V(G).ncard`. -/
theorem ncard_unsaturatedVerts_add_two_mul [Finite V(G)] [Finite E(G)] (hM : G.IsMatching M) :
    (unsaturatedVerts G M).ncard + 2 * M.ncard = V(G).ncard := by
  rw [unsaturatedVerts_def, ← ncard_matchingSupport_eq_two_mul hM (Set.toFinite M)]
  exact Set.ncard_sdiff_add_ncard_of_subset G.matchingSupport_subset_vertexSet (Set.toFinite V(G))

/-- Two distinct vertices unsaturated by a maximum matching in a finite-edge multigraph cannot be
adjacent. -/
theorem not_adj_of_mem_unsaturatedVerts [Finite E(G)] (hM : IsMaximumMatching G M)
    {u v : α} (hu : u ∈ unsaturatedVerts G M) (hv : v ∈ unsaturatedVerts G M) (huv : u ≠ v) :
    ¬ G.Adj u v := by
  rintro ⟨e, he⟩
  let e₀ : E(G) := ⟨e, he.edge_mem⟩
  obtain ⟨-, hu_not⟩ := mem_unsaturatedVerts_iff.mp hu
  obtain ⟨-, hv_not⟩ := mem_unsaturatedVerts_iff.mp hv
  have he₀_notMem : e₀ ∉ M := fun hmem ↦ hu_not ⟨e₀, hmem, he.inc_left⟩
  have hM' : G.IsMatching (insert e₀ M) := by
    rw [Graph.isMatching_def]
    refine ⟨fun f hf x hloop ↦ ?_, fun f₁ hf₁ f₂ hf₂ hne x ⟨h₁, h₂⟩ ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp hf with rfl | hfM
      · rcases he.eq_and_eq_or_eq_and_eq hloop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
      · exact hM.isMatching.not_isLoopAt hfM x hloop
    · rcases Set.mem_insert_iff.mp hf₁ with rfl | hf₁M
      · have hf₂M : f₂ ∈ M := (Set.mem_insert_iff.mp hf₂).resolve_left hne.symm
        rcases h₁.eq_or_eq_of_isLink he with rfl | rfl
        · exact hu_not ⟨f₂, hf₂M, h₂⟩
        · exact hv_not ⟨f₂, hf₂M, h₂⟩
      · rcases Set.mem_insert_iff.mp hf₂ with rfl | hf₂M
        · rcases h₂.eq_or_eq_of_isLink he with rfl | rfl
          · exact hu_not ⟨f₁, hf₁M, h₁⟩
          · exact hv_not ⟨f₁, hf₁M, h₁⟩
        · exact (Graph.isMatching_def.mp hM.isMatching).2 f₁ hf₁M f₂ hf₂M hne x ⟨h₁, h₂⟩
  have hle := hM.ncard_le hM'
  rw [Set.ncard_insert_of_notMem he₀_notMem (Set.toFinite M)] at hle
  omega

/-- Two vertices `u` and `v` have a common neighbor in `G` when there is a vertex `w` adjacent to
both `u` and `v`. -/
def HasCommonNeighbor (G : Graph α β) (u v : α) : Prop :=
  ∃ w, G.Adj u w ∧ G.Adj v w

/-- Unfolding characterization of `HasCommonNeighbor`. -/
theorem hasCommonNeighbor_def (G : Graph α β) (u v : α) :
    HasCommonNeighbor G u v ↔ ∃ w, G.Adj u w ∧ G.Adj v w :=
  Iff.rfl

/-- Symmetry of `HasCommonNeighbor`. -/
theorem HasCommonNeighbor.symm {u v : α} (h : HasCommonNeighbor G u v) :
    HasCommonNeighbor G v u :=
  let ⟨w, hu, hv⟩ := h
  ⟨w, hv, hu⟩

/-- Commutativity of `HasCommonNeighbor`. -/
theorem hasCommonNeighbor_comm {u v : α} :
    HasCommonNeighbor G u v ↔ HasCommonNeighbor G v u :=
  ⟨HasCommonNeighbor.symm, HasCommonNeighbor.symm⟩

/-- A matching `M` has common-neighbor-free unsaturated vertices when no two distinct unsaturated
vertices of `M` share a common neighbor in `G`. -/
def UnsaturatedCommonNeighborFree (G : Graph α β) (M : Set E(G)) : Prop :=
  ∀ u ∈ unsaturatedVerts G M, ∀ v ∈ unsaturatedVerts G M, u ≠ v → ¬ HasCommonNeighbor G u v

/-- Unfolding characterization of `UnsaturatedCommonNeighborFree`. -/
theorem unsaturatedCommonNeighborFree_def (G : Graph α β) (M : Set E(G)) :
    UnsaturatedCommonNeighborFree G M ↔
      ∀ u ∈ unsaturatedVerts G M, ∀ v ∈ unsaturatedVerts G M, u ≠ v → ¬ HasCommonNeighbor G u v :=
  Iff.rfl

/-- Negation of `UnsaturatedCommonNeighborFree`: there exist two distinct unsaturated vertices
sharing a common neighbor. -/
theorem not_unsaturatedCommonNeighborFree_iff :
    ¬ UnsaturatedCommonNeighborFree G M ↔
      ∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M, u ≠ v ∧ HasCommonNeighbor G u v := by
  rw [unsaturatedCommonNeighborFree_def]
  push Not
  rfl

/-- All unsaturated vertices of `M` share a common neighbor (nontrivially) when `M` leaves at
least two distinct vertices unsaturated and every pair of distinct unsaturated vertices has a
common neighbor in `G`. -/
def AllUnsaturatedShareCommonNeighbor (G : Graph α β) (M : Set E(G)) : Prop :=
  (∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M, u ≠ v) ∧
    ∀ u ∈ unsaturatedVerts G M, ∀ v ∈ unsaturatedVerts G M, u ≠ v → HasCommonNeighbor G u v

/-- Unfolding characterization of `AllUnsaturatedShareCommonNeighbor`. -/
theorem allUnsaturatedShareCommonNeighbor_def (G : Graph α β) (M : Set E(G)) :
    AllUnsaturatedShareCommonNeighbor G M ↔
      (∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M, u ≠ v) ∧
        ∀ u ∈ unsaturatedVerts G M, ∀ v ∈ unsaturatedVerts G M, u ≠ v → HasCommonNeighbor G u v :=
  Iff.rfl

/-- If `AllUnsaturatedShareCommonNeighbor G M` holds, then `UnsaturatedCommonNeighborFree G M` is
false. -/
theorem not_unsaturatedCommonNeighborFree_of_allUnsaturatedShareCommonNeighbor
    (h : AllUnsaturatedShareCommonNeighbor G M) :
    ¬ UnsaturatedCommonNeighborFree G M := by
  obtain ⟨⟨u, hu, v, hv, huv⟩, hall⟩ := h
  exact not_unsaturatedCommonNeighborFree_iff.mpr ⟨u, hu, v, hv, huv, hall u hu v hv huv⟩

/-- The matching property investigated in the Mkrtchyan–Petrosyan–Vardanyan conjecture: `G`
contains a maximum matching whose unsaturated vertices do not have a common neighbor. -/
def AlmostRegularMatchingProperty (G : Graph α β) : Prop :=
  ∃ M : Set E(G), IsMaximumMatching G M ∧ UnsaturatedCommonNeighborFree G M

/-- Unfolding characterization of `AlmostRegularMatchingProperty`. -/
theorem almostRegularMatchingProperty_def (G : Graph α β) :
    AlmostRegularMatchingProperty G ↔
      ∃ M : Set E(G), IsMaximumMatching G M ∧ UnsaturatedCommonNeighborFree G M :=
  Iff.rfl

/-- `AlmostRegularMatchingProperty G` fails if and only if for every maximum matching `M` of `G`,
there exist two distinct unsaturated vertices sharing a common neighbor. -/
theorem not_almostRegularMatchingProperty_iff :
    ¬ AlmostRegularMatchingProperty G ↔
      ∀ M : Set E(G), IsMaximumMatching G M →
        ∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M,
          u ≠ v ∧ HasCommonNeighbor G u v := by
  rw [almostRegularMatchingProperty_def]
  push Not
  refine forall₂_congr fun M _ ↦ not_unsaturatedCommonNeighborFree_iff

/-- If every maximum matching of `G` satisfies `AllUnsaturatedShareCommonNeighbor`, then `G` does
not satisfy `AlmostRegularMatchingProperty`. -/
theorem not_almostRegularMatchingProperty_of_forall_allUnsaturatedShareCommonNeighbor
    (h : ∀ M : Set E(G), IsMaximumMatching G M → AllUnsaturatedShareCommonNeighbor G M) :
    ¬ AlmostRegularMatchingProperty G := by
  rintro ⟨M, hM, hfree⟩
  exact not_unsaturatedCommonNeighborFree_of_allUnsaturatedShareCommonNeighbor (h M hM) hfree

end MaximumMatchings

/-! ### `(a, b)`-Biregular Bipartite Multigraphs and Hall Saturation -/

section Biregular

variable {α : Type u} {β : Type v} {G : Graph α β} {L R : Finset V(G)} {a b : ℕ}

/-- The finite vertex sets `L` and `R` form an `(a, b)`-biregular bipartition of `G` when `(L, R)`
is a bipartition of `G`, every vertex in `L` has degree `a`, and every vertex in `R` has degree
`b`. -/
def IsBiregularWith (G : Graph α β) (L R : Finset V(G)) (a b : ℕ) : Prop :=
  G.IsBipartition L R ∧ (∀ x ∈ L, G.degree x.1 = a) ∧ (∀ y ∈ R, G.degree y.1 = b)

/-- A multigraph `G` is an `(a, b)`-biregular bipartite graph when it admits a bipartition `(L, R)`
satisfying `IsBiregularWith G L R a b`. -/
def IsBiregularBipartite (G : Graph α β) (a b : ℕ) : Prop :=
  ∃ L R : Finset V(G), IsBiregularWith G L R a b

/-- Unfolding characterization of `IsBiregularWith`. -/
theorem isBiregularWith_def (G : Graph α β) (L R : Finset V(G)) (a b : ℕ) :
    IsBiregularWith G L R a b ↔
      G.IsBipartition L R ∧ (∀ x ∈ L, G.degree x.1 = a) ∧ (∀ y ∈ R, G.degree y.1 = b) :=
  Iff.rfl

/-- Unfolding characterization of `IsBiregularBipartite`. -/
theorem isBiregularBipartite_def (G : Graph α β) (a b : ℕ) :
    IsBiregularBipartite G a b ↔ ∃ L R : Finset V(G), IsBiregularWith G L R a b :=
  Iff.rfl

private theorem ncard_isMatching_eq_card_filter_left (hLR : G.IsBipartition L R) {M : Set E(G)}
    (hM : G.IsMatching M) [DecidablePred (fun x : V(G) ↦ x.1 ∈ G.matchingSupport M)] :
    M.ncard = (L.filter fun x ↦ x.1 ∈ G.matchingSupport M).card := by
  let S := L.filter fun x ↦ x.1 ∈ G.matchingSupport M
  let φ : M → S := fun e ↦
    ⟨(hLR.existsUnique_mem_left_inc e.1).choose,
      Finset.mem_filter.mpr ⟨(hLR.existsUnique_mem_left_inc e.1).choose_spec.1.1,
        Graph.mem_matchingSupport.mpr
          ⟨e.1, e.2, (hLR.existsUnique_mem_left_inc e.1).choose_spec.1.2⟩⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun e₁ e₂ h ↦ ?_, fun x ↦ ?_⟩
    · have h₁ := (hLR.existsUnique_mem_left_inc e₁.1).choose_spec.1.2
      have h₂ := (hLR.existsUnique_mem_left_inc e₂.1).choose_spec.1.2
      have hv : (hLR.existsUnique_mem_left_inc e₁.1).choose.1 =
          (hLR.existsUnique_mem_left_inc e₂.1).choose.1 :=
        congrArg (fun z : S ↦ z.1.1) h
      exact Subtype.ext (hM.eq_of_inc e₁.2 e₂.2 h₁ (hv ▸ h₂))
    · obtain ⟨hxL, hxSupp⟩ := Finset.mem_filter.mp x.2
      obtain ⟨e, heM, hex⟩ := Graph.mem_matchingSupport.mp hxSupp
      refine ⟨⟨e, heM⟩, Subtype.ext ?_⟩
      exact ((hLR.existsUnique_mem_left_inc e).choose_spec.2 x.1 ⟨hxL, hex⟩).symm
  have : Finite M := Finite.of_injective φ hbij.injective
  rw [← Nat.card_coe_set_eq, Nat.card_eq_of_bijective φ hbij, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Every matching in a bipartite multigraph has size at most the cardinality of the left part. -/
theorem ncard_isMatching_le_card_left (hLR : G.IsBipartition L R) {M : Set E(G)}
    (hM : G.IsMatching M) : M.ncard ≤ L.card := by
  classical
  rw [ncard_isMatching_eq_card_filter_left hLR hM]
  exact Finset.card_filter_le _ _

private theorem ncard_vertexSet_of_isBipartition (hLR : G.IsBipartition L R) :
    V(G).ncard = L.card + R.card := by
  classical
  have : Finite V(G) := hLR.finite
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have huniv : L ∪ R = Finset.univ :=
    Finset.eq_univ_of_forall fun x ↦ Finset.mem_union.mpr (hLR.mem_or_mem x)
  have hcard : Fintype.card V(G) = L.card + R.card := by
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hLR.disjoint]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard]

namespace IsBiregularWith

/-- Underlying bipartition of an `(a, b)`-biregular bipartition. -/
theorem isBipartition (hB : IsBiregularWith G L R a b) : G.IsBipartition L R :=
  hB.1

/-- Every vertex in the left part `L` has degree `a`. -/
theorem degree_left (hB : IsBiregularWith G L R a b) {x : V(G)} (hx : x ∈ L) :
    G.degree x.1 = a :=
  hB.2.1 x hx

/-- Every vertex in the right part `R` has degree `b`. -/
theorem degree_right (hB : IsBiregularWith G L R a b) {y : V(G)} (hy : y ∈ R) :
    G.degree y.1 = b :=
  hB.2.2 y hy

/-- Forgetful implication from `IsBiregularWith G L R a b` to `IsBiregularBipartite G a b`. -/
theorem isBiregularBipartite (hB : IsBiregularWith G L R a b) : IsBiregularBipartite G a b :=
  ⟨L, R, hB⟩

/-- Swapping the two parts of an `(a, b)`-biregular bipartition gives a `(b, a)`-biregular
bipartition. -/
protected theorem symm (hB : IsBiregularWith G L R a b) : IsBiregularWith G R L b a :=
  ⟨hB.1.symm, hB.2.2, hB.2.1⟩

/-- Every multigraph with an `(a, b)`-biregular bipartition is loopless. -/
theorem loopless (hB : IsBiregularWith G L R a b) : G.Loopless :=
  hB.isBipartition.loopless

/-- Every multigraph with an `(a, b)`-biregular bipartition has a finite vertex set. -/
theorem finite_vertexSet (hB : IsBiregularWith G L R a b) : V(G).Finite := by
  have : Finite V(G) := hB.isBipartition.finite
  exact Set.toFinite V(G)

/-- The vertex count of `G` equals `L.card + R.card`. -/
theorem ncard_vertexSet (hB : IsBiregularWith G L R a b) :
    V(G).ncard = L.card + R.card :=
  ncard_vertexSet_of_isBipartition hB.isBipartition

/-- Double-counting the edges across `(L, R)` yields `L.card * a = R.card * b`. -/
theorem card_left_mul_eq_card_right_mul [Finite E(G)] (hB : IsBiregularWith G L R a b) :
    L.card * a = R.card * b := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have : G.Loopless := hB.loopless
  have hL : L.card * a = ∑ _e : E(G), 1 := by
    rw [← hB.isBipartition.sum_sum_incidentEdges_left (fun _ ↦ (1 : ℕ))]
    have hcongr : ∑ x ∈ L, ∑ _e ∈ G.incidentEdges {x}, 1 = ∑ _x ∈ L, a := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one, G.card_incidentEdges_singleton x,
        ← G.degree_eq_incidenceCount, hB.degree_left hx]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hR : R.card * b = ∑ _e : E(G), 1 := by
    rw [← hB.isBipartition.sum_sum_incidentEdges_right (fun _ ↦ (1 : ℕ))]
    have hcongr : ∑ y ∈ R, ∑ _e ∈ G.incidentEdges {y}, 1 = ∑ _y ∈ R, b := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one, G.card_incidentEdges_singleton y,
        ← G.degree_eq_incidenceCount, hB.degree_right hy]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  exact hL.trans hR.symm

private theorem degree_image_eq_pair (hB : IsBiregularWith G L R a b) (hL : L.Nonempty)
    (hR : R.Nonempty) : G.degree '' V(G) = {a, b} := by
  ext d
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    rcases hB.isBipartition.mem_or_mem ⟨v, hv⟩ with hvL | hvR
    · exact Or.inl (hB.degree_left hvL)
    · exact Or.inr (hB.degree_right hvR)
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hL; exact ⟨x.1, x.2, hB.degree_left hx⟩
    · obtain ⟨y, hy⟩ := hR; exact ⟨y.1, y.2, hB.degree_right hy⟩

/-- When both sides `L` and `R` are nonempty, the maximum degree of `G` is `max a b`. -/
theorem maxDegree_eq (hB : IsBiregularWith G L R a b) (hL : L.Nonempty) (hR : R.Nonempty) :
    maxDegree G = max a b := by
  rw [maxDegree_def, hB.degree_image_eq_pair hL hR, csSup_pair]

/-- When both sides `L` and `R` are nonempty, the minimum degree of `G` is `min a b`. -/
theorem minDegree_eq (hB : IsBiregularWith G L R a b) (hL : L.Nonempty) (hR : R.Nonempty) :
    minDegree G = min a b := by
  rw [minDegree_def, hB.degree_image_eq_pair hL hR, csInf_pair]

/-- Hall's neighborhood inequality for an `(a, b)`-biregular bipartition with `1 ≤ b ≤ a`: every
subset `S ⊆ L` satisfies `S.card ≤ (G.neighborsIn S R).card`. -/
theorem card_le_card_neighborsIn [Finite E(G)] (hB : IsBiregularWith G L R a b)
    (hb : 1 ≤ b) (hba : b ≤ a) {S : Finset V(G)} (hS : S ⊆ L) :
    S.card ≤ (G.neighborsIn S R).card := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have : G.Loopless := hB.loopless
  have hedge : ∀ e : E(G),
      ∑ x ∈ S with G.Inc e.1 x.1, (1 : ℕ) ≤
        ∑ y ∈ G.neighborsIn S R with G.Inc e.1 y.1, (1 : ℕ) := by
    intro e
    by_cases hex : ∃ x ∈ S, G.Inc e.1 x.1
    · obtain ⟨x₀, hx₀S, hx₀inc⟩ := hex
      have hsub : ({x ∈ S | G.Inc e.1 x.1} : Finset V(G)) = {x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hxS, hxinc⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hx₀S, hx₀inc⟩⟩
        exact (hB.isBipartition.existsUnique_mem_left_inc e).unique ⟨hS hxS, hxinc⟩
          ⟨hS hx₀S, hx₀inc⟩
      obtain ⟨w, hew⟩ := hx₀inc
      have hwR : ⟨w, hew.right_mem⟩ ∈ R :=
        hB.isBipartition.mem_right_of_isLink (x := x₀) (y := ⟨w, hew.right_mem⟩) hew (hS hx₀S)
      have hwN : ⟨w, hew.right_mem⟩ ∈ G.neighborsIn S R :=
        Graph.mem_neighborsIn.mpr ⟨hwR, x₀, hx₀S, hew.adj⟩
      have hwF : ⟨w, hew.right_mem⟩ ∈ ({y ∈ G.neighborsIn S R | G.Inc e.1 y.1} : Finset V(G)) :=
        Finset.mem_filter.mpr ⟨hwN, hew.inc_right⟩
      rw [hsub, Finset.sum_singleton]
      exact Finset.single_le_sum (f := fun _ ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _) hwF
    · push Not at hex
      have hempty : ({x ∈ S | G.Inc e.1 x.1} : Finset V(G)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact hex x
      rw [hempty, Finset.sum_empty]
      exact Nat.zero_le _
  have hsumL : ∑ x ∈ S, ∑ _e ∈ G.incidentEdges {x}, (1 : ℕ) = S.card * a := by
    have hcongr : ∑ x ∈ S, ∑ _e ∈ G.incidentEdges {x}, (1 : ℕ) = ∑ _x ∈ S, a := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one, G.card_incidentEdges_singleton x,
        ← G.degree_eq_incidenceCount, hB.degree_left (hS hx)]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hsumR :
      ∑ y ∈ G.neighborsIn S R, ∑ _e ∈ G.incidentEdges {y}, (1 : ℕ) =
        (G.neighborsIn S R).card * b := by
    have hcongr :
        ∑ y ∈ G.neighborsIn S R, ∑ _e ∈ G.incidentEdges {y}, (1 : ℕ) =
          ∑ _y ∈ G.neighborsIn S R, b := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one, G.card_incidentEdges_singleton y,
        ← G.degree_eq_incidenceCount, hB.degree_right (Graph.neighborsIn_subset hy)]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hmul : S.card * a ≤ (G.neighborsIn S R).card * a := by
    calc
      S.card * a = ∑ e : E(G), ∑ x ∈ S with G.Inc e.1 x.1, 1 := by
        rw [← hsumL, G.sum_sum_incidentEdges_eq_sum_sum_filter_inc]
      _ ≤ ∑ e : E(G), ∑ y ∈ G.neighborsIn S R with G.Inc e.1 y.1, 1 :=
        Finset.sum_le_sum fun e _ ↦ hedge e
      _ = (G.neighborsIn S R).card * b := by
        rw [← G.sum_sum_incidentEdges_eq_sum_sum_filter_inc, hsumR]
      _ ≤ (G.neighborsIn S R).card * a := Nat.mul_le_mul_left _ hba
  have ha : 0 < a := lt_of_lt_of_le hb hba
  exact Nat.le_of_mul_le_mul_right hmul ha

/-- By Hall's theorem, every finite-edge `(a, b)`-biregular bipartite multigraph with `1 ≤ b ≤ a`
contains a matching of size `L.card` saturating every vertex of `L`. -/
theorem exists_isMatching_saturating_left [Finite E(G)] (hB : IsBiregularWith G L R a b)
    (hb : 1 ≤ b) (hba : b ≤ a) :
    ∃ M : Set E(G), G.IsMatching M ∧ M.ncard = L.card ∧ ∀ x ∈ L, x.1 ∈ G.matchingSupport M := by
  classical
  obtain ⟨M₀, hM₀, hsat⟩ :=
    hB.isBipartition.exists_isMatching_saturating_left_iff.mpr
      fun S hS ↦ hB.card_le_card_neighborsIn hb hba hS
  have hsat' : ∀ x ∈ L, x.1 ∈ G.matchingSupport (M₀ : Set E(G)) := by
    intro x hx
    obtain ⟨e, he, hex⟩ := hsat x hx
    exact Graph.mem_matchingSupport.mpr ⟨e, he, hex⟩
  refine ⟨(M₀ : Set E(G)), hM₀, ?_, hsat'⟩
  rw [ncard_isMatching_eq_card_filter_left hB.isBipartition hM₀,
    Finset.filter_true_of_mem hsat']

/-- In a finite-edge `(a, b)`-biregular bipartite multigraph with `1 ≤ b ≤ a`, every maximum
matching has cardinality `L.card`. -/
theorem ncard_eq_card_left_of_isMaximumMatching [Finite E(G)] (hB : IsBiregularWith G L R a b)
    (hb : 1 ≤ b) (hba : b ≤ a) {M : Set E(G)} (hM : IsMaximumMatching G M) :
    M.ncard = L.card := by
  obtain ⟨M₀, hM₀, hcard₀, -⟩ := hB.exists_isMatching_saturating_left hb hba
  exact le_antisymm (ncard_isMatching_le_card_left hB.isBipartition hM.isMatching)
    (hcard₀ ▸ hM.ncard_le hM₀)

/-- In a finite-edge `(a, b)`-biregular bipartite multigraph with `1 ≤ b ≤ a`, every maximum
matching saturates every vertex of `L`. -/
theorem mem_matchingSupport_left_of_isMaximumMatching [Finite E(G)]
    (hB : IsBiregularWith G L R a b) (hb : 1 ≤ b) (hba : b ≤ a) {M : Set E(G)}
    (hM : IsMaximumMatching G M) {x : V(G)} (hx : x ∈ L) :
    x.1 ∈ G.matchingSupport M := by
  classical
  have hcard := hB.ncard_eq_card_left_of_isMaximumMatching hb hba hM
  rw [ncard_isMatching_eq_card_filter_left hB.isBipartition hM.isMatching] at hcard
  have heq : L.filter (fun z : V(G) ↦ z.1 ∈ G.matchingSupport M) = L :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ L) hcard.symm.le
  have hx' : x ∈ L.filter (fun z : V(G) ↦ z.1 ∈ G.matchingSupport M) := heq.symm ▸ hx
  exact (Finset.mem_filter.mp hx').2

/-- In a finite-edge `(a, b)`-biregular bipartite multigraph with `1 ≤ b ≤ a`, every vertex
unsaturated by a maximum matching belongs to `R`. -/
theorem unsaturatedVerts_subset_right_of_isMaximumMatching [Finite E(G)]
    (hB : IsBiregularWith G L R a b) (hb : 1 ≤ b) (hba : b ≤ a) {M : Set E(G)}
    (hM : IsMaximumMatching G M) :
    unsaturatedVerts G M ⊆ Subtype.val '' (R : Set V(G)) := by
  intro u hu
  obtain ⟨huV, huNot⟩ := mem_unsaturatedVerts_iff.mp hu
  rcases hB.isBipartition.mem_or_mem ⟨u, huV⟩ with huL | huR
  · exact absurd
      (Graph.mem_matchingSupport.mp
        (hB.mem_matchingSupport_left_of_isMaximumMatching hb hba hM huL))
      huNot
  · exact ⟨⟨u, huV⟩, huR, rfl⟩

/-- In a finite-edge `(a, b)`-biregular bipartite multigraph with `1 ≤ b ≤ a`, every maximum
matching leaves exactly `R.card - L.card` unsaturated vertices. -/
theorem ncard_unsaturatedVerts_of_isMaximumMatching [Finite E(G)]
    (hB : IsBiregularWith G L R a b) (hb : 1 ≤ b) (hba : b ≤ a) {M : Set E(G)}
    (hM : IsMaximumMatching G M) :
    (unsaturatedVerts G M).ncard = R.card - L.card := by
  have : Finite V(G) := hB.isBipartition.finite
  have hadd := ncard_unsaturatedVerts_add_two_mul hM.isMatching
  rw [hB.ncard_eq_card_left_of_isMaximumMatching hb hba hM, hB.ncard_vertexSet] at hadd
  omega

end IsBiregularWith

/-- An `(a, b)`-biregular bipartite multigraph is equivalently `(b, a)`-biregular bipartite. -/
theorem isBiregularBipartite_comm :
    IsBiregularBipartite G a b ↔ IsBiregularBipartite G b a :=
  ⟨fun ⟨L, R, h⟩ ↦ ⟨R, L, h.symm⟩, fun ⟨R, L, h⟩ ↦ ⟨L, R, h.symm⟩⟩

/-- Every `(a, b)`-biregular bipartite multigraph is loopless. -/
theorem IsBiregularBipartite.loopless (h : IsBiregularBipartite G a b) : G.Loopless :=
  let ⟨_, _, hB⟩ := h
  hB.loopless

/-- Every `(a, b)`-biregular bipartite multigraph has a finite vertex set. -/
theorem IsBiregularBipartite.finite_vertexSet (h : IsBiregularBipartite G a b) : V(G).Finite :=
  let ⟨_, _, hB⟩ := h
  hB.finite_vertexSet

private theorem IsBiregularWith.nonempty_parts [Finite E(G)] (hB : IsBiregularWith G L R a b)
    (hV : V(G).Nonempty) (ha : 1 ≤ a) (hb : 1 ≤ b) : L.Nonempty ∧ R.Nonempty := by
  have hmul := hB.card_left_mul_eq_card_right_mul
  obtain ⟨v, hv⟩ := hV
  rcases hB.isBipartition.mem_or_mem ⟨v, hv⟩ with hvL | hvR
  · refine ⟨⟨⟨v, hv⟩, hvL⟩, Finset.card_pos.mp ?_⟩
    have hpos : 0 < L.card * a := Nat.mul_pos (Finset.card_pos.mpr ⟨⟨v, hv⟩, hvL⟩) ha
    exact Nat.pos_of_mul_pos_right (hmul ▸ hpos)
  · refine ⟨Finset.card_pos.mp ?_, ⟨⟨v, hv⟩, hvR⟩⟩
    have hpos : 0 < R.card * b := Nat.mul_pos (Finset.card_pos.mpr ⟨⟨v, hv⟩, hvR⟩) hb
    exact Nat.pos_of_mul_pos_right (hmul.symm ▸ hpos)

/-- A nonempty finite-edge `(a, b)`-biregular bipartite multigraph with `1 ≤ a` and `1 ≤ b` has
maximum degree `max a b`. -/
theorem IsBiregularBipartite.maxDegree_eq [Finite E(G)] (h : IsBiregularBipartite G a b)
    (hV : V(G).Nonempty) (ha : 1 ≤ a) (hb : 1 ≤ b) : maxDegree G = max a b := by
  obtain ⟨L, R, hB⟩ := h
  obtain ⟨hL, hR⟩ := hB.nonempty_parts hV ha hb
  exact hB.maxDegree_eq hL hR

/-- A nonempty finite-edge `(a, b)`-biregular bipartite multigraph with `1 ≤ a` and `1 ≤ b` has
minimum degree `min a b`. -/
theorem IsBiregularBipartite.minDegree_eq [Finite E(G)] (h : IsBiregularBipartite G a b)
    (hV : V(G).Nonempty) (ha : 1 ≤ a) (hb : 1 ≤ b) : minDegree G = min a b := by
  obtain ⟨L, R, hB⟩ := h
  obtain ⟨hL, hR⟩ := hB.nonempty_parts hV ha hb
  exact hB.minDegree_eq hL hR

end Biregular

/-! ### Hub-and-Triangles Maximum Matching Engine -/

section HubTriangle

variable {s m : ℕ} {β : Type v} {G : Graph (Fin s ⊕ (Fin m × Fin 3)) β}

/-- A multigraph on `Fin s ⊕ (Fin m × Fin 3)` is a *hub-and-triangles graph* when its vertex set
is `Set.univ`, it is loopless, the `s` hub vertices `Sum.inl x` form an independent set, no edge
joins distinct triples `i ≠ j`, each triple `{Sum.inr (i, a) | a : Fin 3}` induces a triangle, and
there is an injective spoke assignment matching the `s` hubs into `s` distinct triangles. -/
def IsHubTriangleGraph (G : Graph (Fin s ⊕ (Fin m × Fin 3)) β) : Prop :=
  V(G) = Set.univ ∧
    G.Loopless ∧
    (∀ ⦃e : β⦄ ⦃x y : Fin s⦄, ¬ G.IsLink e (.inl x) (.inl y)) ∧
    (∀ ⦃e : β⦄ ⦃i j : Fin m⦄ ⦃a b : Fin 3⦄, i ≠ j → ¬ G.IsLink e (.inr (i, a)) (.inr (j, b))) ∧
    (∀ (i : Fin m) (a b : Fin 3), a ≠ b → G.Adj (.inr (i, a)) (.inr (i, b))) ∧
    (∃ (emb : Fin s ↪ Fin m) (col : Fin s → Fin 3),
      ∀ x : Fin s, G.Adj (.inl x) (.inr (emb x, col x)))

/-- Unfolding characterization of `IsHubTriangleGraph`. -/
theorem isHubTriangleGraph_def (G : Graph (Fin s ⊕ (Fin m × Fin 3)) β) :
    IsHubTriangleGraph G ↔
      V(G) = Set.univ ∧
        G.Loopless ∧
        (∀ ⦃e : β⦄ ⦃x y : Fin s⦄, ¬ G.IsLink e (.inl x) (.inl y)) ∧
        (∀ ⦃e : β⦄ ⦃i j : Fin m⦄ ⦃a b : Fin 3⦄,
          i ≠ j → ¬ G.IsLink e (.inr (i, a)) (.inr (j, b))) ∧
        (∀ (i : Fin m) (a b : Fin 3), a ≠ b → G.Adj (.inr (i, a)) (.inr (i, b))) ∧
        (∃ (emb : Fin s ↪ Fin m) (col : Fin s → Fin 3),
          ∀ x : Fin s, G.Adj (.inl x) (.inr (emb x, col x))) :=
  Iff.rfl

private def otherColors (c : Fin 3) : Fin 3 × Fin 3 :=
  match c with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

private theorem otherColors_fst_ne_snd (c : Fin 3) : (otherColors c).1 ≠ (otherColors c).2 := by
  fin_cases c <;> decide

private theorem otherColors_fst_ne (c : Fin 3) : (otherColors c).1 ≠ c := by
  fin_cases c <;> decide

private theorem otherColors_snd_ne (c : Fin 3) : (otherColors c).2 ≠ c := by
  fin_cases c <;> decide

namespace IsHubTriangleGraph

/-- Constructor for `IsHubTriangleGraph`. -/
theorem mk (hV : V(G) = Set.univ) (hloop : G.Loopless)
    (hhub : ∀ ⦃e : β⦄ ⦃x y : Fin s⦄, ¬ G.IsLink e (.inl x) (.inl y))
    (hdisj : ∀ ⦃e : β⦄ ⦃i j : Fin m⦄ ⦃a b : Fin 3⦄,
      i ≠ j → ¬ G.IsLink e (.inr (i, a)) (.inr (j, b)))
    (htri : ∀ (i : Fin m) (a b : Fin 3), a ≠ b → G.Adj (.inr (i, a)) (.inr (i, b)))
    (hspoke : ∃ (emb : Fin s ↪ Fin m) (col : Fin s → Fin 3),
      ∀ x : Fin s, G.Adj (.inl x) (.inr (emb x, col x))) :
    IsHubTriangleGraph G :=
  ⟨hV, hloop, hhub, hdisj, htri, hspoke⟩

/-- The vertex set of a hub-and-triangles graph is `Set.univ`. -/
theorem vertexSet_eq_univ (hG : IsHubTriangleGraph G) : V(G) = Set.univ :=
  hG.1

/-- Every hub-and-triangles graph is loopless. -/
theorem loopless (hG : IsHubTriangleGraph G) : G.Loopless :=
  hG.2.1

/-- No edge links two hub vertices `Sum.inl x` and `Sum.inl y`. -/
theorem hub_indep (hG : IsHubTriangleGraph G) ⦃e : β⦄ ⦃x y : Fin s⦄ :
    ¬ G.IsLink e (.inl x) (.inl y) :=
  fun h ↦ hG.2.2.1 h

/-- No edge links vertices from distinct triangles `i ≠ j`. -/
theorem triangles_disjoint (hG : IsHubTriangleGraph G) ⦃e : β⦄ ⦃i j : Fin m⦄ ⦃a b : Fin 3⦄
    (hij : i ≠ j) : ¬ G.IsLink e (.inr (i, a)) (.inr (j, b)) :=
  hG.2.2.2.1 hij

/-- Distinct vertices within the `i`-th triple are adjacent. -/
theorem triangle_adj (hG : IsHubTriangleGraph G) (i : Fin m) (a b : Fin 3) (hab : a ≠ b) :
    G.Adj (.inr (i, a)) (.inr (i, b)) :=
  hG.2.2.2.2.1 i a b hab

/-- Existence of an injective spoke assignment from the `s` hubs into `s` distinct triangles. -/
theorem exists_spoke_matching (hG : IsHubTriangleGraph G) :
    ∃ (emb : Fin s ↪ Fin m) (col : Fin s → Fin 3),
      ∀ x : Fin s, G.Adj (.inl x) (.inr (emb x, col x)) :=
  hG.2.2.2.2.2

/-- A hub-and-triangles graph has at least as many triangles as hubs (`s ≤ m`). -/
theorem le_triangles (hG : IsHubTriangleGraph G) : s ≤ m := by
  obtain ⟨emb, -, -⟩ := hG.exists_spoke_matching
  simpa using Fintype.card_le_of_embedding emb

private theorem exists_triangle_isLink_of_not_inc_inl (hG : IsHubTriangleGraph G) (e : E(G))
    (hnot : ¬ ∃ x : Fin s, G.Inc e.1 (.inl x)) :
    ∃ (i : Fin m) (a b : Fin 3), G.IsLink e.1 (.inr (i, a)) (.inr (i, b)) := by
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
  cases u with
  | inl x => exact absurd ⟨x, huv.inc_left⟩ hnot
  | inr ia =>
    cases v with
    | inl y => exact absurd ⟨y, huv.inc_right⟩ hnot
    | inr jb =>
      by_cases hij : ia.1 = jb.1
      · exact ⟨ia.1, ia.2, jb.2, by rwa [← Prod.eta ia, ← Prod.eta jb, ← hij] at huv⟩
      · exact absurd (by rwa [← Prod.eta ia, ← Prod.eta jb] at huv) (hG.triangles_disjoint hij)

private noncomputable def edgeSlot (hG : IsHubTriangleGraph G) (e : E(G)) : Fin s ⊕ Fin m := by
  classical
  exact if h : ∃ x : Fin s, G.Inc e.1 (.inl x) then
    .inl h.choose
  else
    .inr (hG.exists_triangle_isLink_of_not_inc_inl e h).choose

private theorem edgeSlot_injective (hG : IsHubTriangleGraph G) {M : Set E(G)}
    (hM : G.IsMatching M) :
    Function.Injective (fun e : M ↦ hG.edgeSlot e.1) := by
  classical
  intro e₁ e₂ heq
  by_cases h₁ : ∃ x : Fin s, G.Inc e₁.1.1 (.inl x) <;>
    by_cases h₂ : ∃ x : Fin s, G.Inc e₂.1.1 (.inl x) <;>
    simp only [edgeSlot, h₁, h₂, ↓reduceDIte] at heq
  · have hx : h₁.choose = h₂.choose := Sum.inl_injective heq
    exact Subtype.ext (hM.eq_of_inc e₁.2 e₂.2 h₁.choose_spec (hx ▸ h₂.choose_spec))
  · exact absurd heq Sum.inl_ne_inr
  · exact absurd heq Sum.inr_ne_inl
  · have hi : (hG.exists_triangle_isLink_of_not_inc_inl e₁.1 h₁).choose =
        (hG.exists_triangle_isLink_of_not_inc_inl e₂.1 h₂).choose := Sum.inr_injective heq
    obtain ⟨a₁, b₁, hl₁⟩ := (hG.exists_triangle_isLink_of_not_inc_inl e₁.1 h₁).choose_spec
    obtain ⟨a₂, b₂, hl₂⟩ := (hG.exists_triangle_isLink_of_not_inc_inl e₂.1 h₂).choose_spec
    rw [← hi] at hl₂
    have hne₁ : a₁ ≠ b₁ := fun hab ↦ hG.loopless.not_isLoopAt _ _ (hab ▸ hl₁)
    have hne₂ : a₂ ≠ b₂ := fun hab ↦ hG.loopless.not_isLoopAt _ _ (hab ▸ hl₂)
    have hshare : (a₁ = a₂ ∨ a₁ = b₂) ∨ (b₁ = a₂ ∨ b₁ = b₂) := by
      have ha₁ := a₁.isLt; have hb₁ := b₁.isLt; have ha₂ := a₂.isLt; have hb₂ := b₂.isLt
      have hne₁' : (a₁ : ℕ) ≠ b₁ := Fin.val_ne_of_ne hne₁
      have hne₂' : (a₂ : ℕ) ≠ b₂ := Fin.val_ne_of_ne hne₂
      simp only [Fin.ext_iff]
      omega
    rcases hshare with (rfl | rfl) | (rfl | rfl)
    · exact Subtype.ext (hM.eq_of_inc e₁.2 e₂.2 hl₁.inc_left hl₂.inc_left)
    · exact Subtype.ext (hM.eq_of_inc e₁.2 e₂.2 hl₁.inc_left hl₂.inc_right)
    · exact Subtype.ext (hM.eq_of_inc e₁.2 e₂.2 hl₁.inc_right hl₂.inc_left)
    · exact Subtype.ext (hM.eq_of_inc e₁.2 e₂.2 hl₁.inc_right hl₂.inc_right)

/-- Every matching in a hub-and-triangles graph has cardinality at most `s + m`. -/
theorem ncard_isMatching_le (hG : IsHubTriangleGraph G) {M : Set E(G)} (hM : G.IsMatching M) :
    M.ncard ≤ s + m := by
  have hinj := hG.edgeSlot_injective hM
  have : Finite M := Finite.of_injective _ hinj
  let _ : Fintype M := Fintype.ofFinite M
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- Any matching of size `s + m` in a hub-and-triangles graph saturates every hub vertex
`Sum.inl x`. -/
theorem inl_mem_matchingSupport_of_ncard_eq (hG : IsHubTriangleGraph G) {M : Set E(G)}
    (hM : G.IsMatching M) (hcard : M.ncard = s + m) (x : Fin s) :
    (.inl x : Fin s ⊕ (Fin m × Fin 3)) ∈ G.matchingSupport M := by
  classical
  have hinj := hG.edgeSlot_injective hM
  have : Finite M := Finite.of_injective _ hinj
  let _ : Fintype M := Fintype.ofFinite M
  have hcard_eq : Fintype.card M = Fintype.card (Fin s ⊕ Fin m) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hsurj : Function.Surjective (fun e : M ↦ hG.edgeSlot e.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩ |>.surjective
  obtain ⟨e, he⟩ := hsurj (.inl x)
  by_cases h : ∃ y : Fin s, G.Inc e.1.1 (.inl y) <;>
    simp only [edgeSlot, h, ↓reduceDIte] at he
  · have hx : h.choose = x := Sum.inl_injective he
    exact Graph.mem_matchingSupport.mpr ⟨e.1, e.2, hx ▸ h.choose_spec⟩
  · exact absurd he Sum.inr_ne_inl

/-- Every hub-and-triangles graph contains a matching of cardinality `s + m`. -/
theorem exists_isMatching_ncard_eq (hG : IsHubTriangleGraph G) :
    ∃ M : Set E(G), G.IsMatching M ∧ M.ncard = s + m := by
  classical
  obtain ⟨emb, col, hspoke⟩ := hG.exists_spoke_matching
  choose espoke hespoke using fun x : Fin s ↦ hspoke x
  let avoidCol : Fin m → Fin 3 := fun i ↦
    if h : ∃ x : Fin s, emb x = i then col h.choose else 0
  let pairCol : Fin m → Fin 3 × Fin 3 := fun i ↦ otherColors (avoidCol i)
  choose etri hetri using fun i : Fin m ↦
    hG.triangle_adj i (pairCol i).1 (pairCol i).2 (otherColors_fst_ne_snd (avoidCol i))
  let g : Fin s ⊕ Fin m → E(G) := Sum.elim
    (fun x ↦ ⟨espoke x, (hespoke x).edge_mem⟩)
    (fun i ↦ ⟨etri i, (hetri i).edge_mem⟩)
  have hno_cross : ∀ (x : Fin s) (i : Fin m) {w : Fin s ⊕ (Fin m × Fin 3)},
      G.Inc (espoke x) w → G.Inc (etri i) w → False := by
    intro x i w hs ht
    rcases hs.eq_or_eq_of_isLink (hespoke x) with rfl | rfl
    · rcases ht.eq_or_eq_of_isLink (hetri i) with h | h <;> exact Sum.inl_ne_inr h
    · have havoid : avoidCol (emb x) = col x := by
        have hex : ∃ y : Fin s, emb y = emb x := ⟨x, rfl⟩
        have hch : hex.choose = x := emb.injective hex.choose_spec
        simp only [avoidCol, hex, ↓reduceDIte, hch]
      rcases ht.eq_or_eq_of_isLink (hetri i) with h | h <;>
        obtain ⟨hi, hc⟩ := Prod.mk.inj (Sum.inr_injective h) <;> subst hi
      · exact otherColors_fst_ne (avoidCol (emb x)) (hc.symm.trans (havoid ▸ rfl))
      · exact otherColors_snd_ne (avoidCol (emb x)) (hc.symm.trans (havoid ▸ rfl))
  have hdisj_inc : ∀ {z₁ z₂ : Fin s ⊕ Fin m} {w : Fin s ⊕ (Fin m × Fin 3)},
      G.Inc (g z₁).1 w → G.Inc (g z₂).1 w → z₁ = z₂ := by
    intro z₁ z₂ w h₁ h₂
    cases z₁ with
    | inl x₁ =>
      cases z₂ with
      | inl x₂ =>
        rcases h₁.eq_or_eq_of_isLink (hespoke x₁) with rfl | rfl <;>
          rcases h₂.eq_or_eq_of_isLink (hespoke x₂) with h | h
        · exact congrArg Sum.inl (Sum.inl_injective h)
        · exact absurd h Sum.inl_ne_inr
        · exact absurd h Sum.inr_ne_inl
        · exact congrArg Sum.inl (emb.injective (Prod.mk.inj (Sum.inr_injective h)).1)
      | inr i₂ => exact (hno_cross x₁ i₂ h₁ h₂).elim
    | inr i₁ =>
      cases z₂ with
      | inl x₂ => exact (hno_cross x₂ i₁ h₂ h₁).elim
      | inr i₂ =>
        rcases h₁.eq_or_eq_of_isLink (hetri i₁) with rfl | rfl <;>
          rcases h₂.eq_or_eq_of_isLink (hetri i₂) with h | h <;>
          exact congrArg Sum.inr (Prod.mk.inj (Sum.inr_injective h)).1
  have hg_inj : Function.Injective g := by
    intro z₁ z₂ h
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet (g z₁).2
    exact hdisj_inc huv.inc_left (h ▸ huv.inc_left)
  refine ⟨Set.range g, ?_, ?_⟩
  · rw [Graph.isMatching_def]
    refine ⟨fun e _ x hloop ↦ hG.loopless.not_isLoopAt e.1 x hloop, ?_⟩
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne x ⟨h₁, h₂⟩
    exact hne (congrArg g (hdisj_inc h₁ h₂))
  · rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]

/-- Every maximum matching of a hub-and-triangles graph has cardinality `s + m`. -/
theorem ncard_eq_of_isMaximumMatching (hG : IsHubTriangleGraph G) {M : Set E(G)}
    (hM : IsMaximumMatching G M) : M.ncard = s + m := by
  obtain ⟨M₀, hM₀, hcard₀⟩ := hG.exists_isMatching_ncard_eq
  exact le_antisymm (hG.ncard_isMatching_le hM.isMatching) (hcard₀ ▸ hM.ncard_le hM₀)

/-- Every maximum matching of a hub-and-triangles graph saturates every hub vertex `Sum.inl x`. -/
theorem inl_mem_matchingSupport_of_isMaximumMatching (hG : IsHubTriangleGraph G) {M : Set E(G)}
    (hM : IsMaximumMatching G M) (x : Fin s) :
    (.inl x : Fin s ⊕ (Fin m × Fin 3)) ∈ G.matchingSupport M :=
  hG.inl_mem_matchingSupport_of_ncard_eq hM.isMatching (hG.ncard_eq_of_isMaximumMatching hM) x

/-- Every vertex unsaturated by a maximum matching of a hub-and-triangles graph belongs to one of
the `m` triangles (`u = Sum.inr (i, k)`). -/
theorem exists_inr_of_mem_unsaturatedVerts (hG : IsHubTriangleGraph G) {M : Set E(G)}
    (hM : IsMaximumMatching G M) {u : Fin s ⊕ (Fin m × Fin 3)} (hu : u ∈ unsaturatedVerts G M) :
    ∃ (i : Fin m) (k : Fin 3), u = .inr (i, k) := by
  cases u with
  | inl x =>
    exact absurd
      (Graph.mem_matchingSupport.mp (hG.inl_mem_matchingSupport_of_isMaximumMatching hM x))
      (mem_unsaturatedVerts_iff.mp hu).2
  | inr ik => exact ⟨ik.1, ik.2, rfl⟩

/-- Every maximum matching of a hub-and-triangles graph leaves `m - s` unsaturated vertices. -/
theorem ncard_unsaturatedVerts_eq (hG : IsHubTriangleGraph G) {M : Set E(G)}
    (hM : IsMaximumMatching G M) :
    (unsaturatedVerts G M).ncard = m - s := by
  have hfinM : M.Finite := isMatching_finite_of_finite_vertexSet hM.isMatching
  have hadd : (unsaturatedVerts G M).ncard + (G.matchingSupport M).ncard = V(G).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset G.matchingSupport_subset_vertexSet (Set.toFinite V(G))
  have hcardV : V(G).ncard = s + m * 3 := by
    rw [hG.vertexSet_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rw [ncard_matchingSupport_eq_two_mul hM.isMatching hfinM,
    hG.ncard_eq_of_isMaximumMatching hM, hcardV] at hadd
  have hsm := hG.le_triangles
  omega

/-- Pigeonhole corollary on triangle subindices: when `s + 4 ≤ m`, every maximum matching of a
hub-and-triangles graph leaves at least two unsaturated vertices `Sum.inr (i, k)` and
`Sum.inr (j, k)` in distinct triangles `i ≠ j` sharing the same subindex `k : Fin 3`. -/
theorem exists_same_subindex_unsaturatedVerts (hG : IsHubTriangleGraph G) (hm : s + 4 ≤ m)
    {M : Set E(G)} (hM : IsMaximumMatching G M) :
    ∃ (i j : Fin m) (k : Fin 3),
      i ≠ j ∧ .inr (i, k) ∈ unsaturatedVerts G M ∧ .inr (j, k) ∈ unsaturatedVerts G M := by
  let U := (Set.toFinite (unsaturatedVerts G M)).toFinset
  have hU_card : 4 ≤ U.card := by
    have hcard : U.card = (unsaturatedVerts G M).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hcard, hG.ncard_unsaturatedVerts_eq hM]
    omega
  have hlt : (Finset.univ : Finset (Fin 3)).card < U.card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  let subidx : Fin s ⊕ (Fin m × Fin 3) → Fin 3 := Sum.elim (fun _ ↦ 0) Prod.snd
  obtain ⟨u, huU, v, hvU, huv, hmap⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ ↦ Finset.mem_univ (subidx x))
  have hu : u ∈ unsaturatedVerts G M := (Set.Finite.mem_toFinset _).mp huU
  have hv : v ∈ unsaturatedVerts G M := (Set.Finite.mem_toFinset _).mp hvU
  obtain ⟨i, k₁, rfl⟩ := hG.exists_inr_of_mem_unsaturatedVerts hM hu
  obtain ⟨j, k₂, rfl⟩ := hG.exists_inr_of_mem_unsaturatedVerts hM hv
  have hk : k₁ = k₂ := hmap
  subst hk
  have hij : i ≠ j := fun h ↦ huv (h ▸ rfl)
  exact ⟨i, j, k₁, hij, hu, hv⟩

end IsHubTriangleGraph

end HubTriangle

end Papers.arxiv_1202_0681

end

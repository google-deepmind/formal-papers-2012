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
# Odd-Regular and Almost-Regular Hub-and-Triangles Counterexamples

This module constructs the `(2 * r + 1)`-regular multigraphs `oddRegularGraph r` (`G_{2r+1}`)
and the almost-regular multigraphs `oddAlmostRegularGraph r` (`H_{2r+1, 2r}` with maximum degree
`2 * r + 1` and minimum degree `2 * r`), and proves that for `3 ≤ r` neither family satisfies
`AlmostRegularMatchingProperty`: every maximum matching leaves at least two unsaturated vertices
sharing a common hub neighbor.

## Main declarations

In `namespace Papers.arxiv_1202_0681`:
* `OddRegularVert`, `OddRegularEdge`: vertex and edge label types for the hub-and-triangles
  multigraphs on `6 * r + 6` vertices.
* `oddRegularGraph`: the `(2 * r + 1)`-regular multigraph `G_{2r+1}`, together with regularity
  (`isRegularOfDegree_oddRegularGraph`), extremal degrees, parallel-edge multiplicity `r`,
  `isHubTriangleGraph_oddRegularGraph`, absence of perfect matchings
  (`not_isPerfectMatching_oddRegularGraph`), unsaturated count `2 * r - 2`, and
  `not_almostRegularMatchingProperty_oddRegularGraph`.
* `exists_odd_regular_not_almostRegularMatchingProperty`,
  `exists_odd_regular_forall_isMaximumMatching`: existence of `(2 * r + 1)`-regular
  counterexamples for `3 ≤ r`.
* `oddAlmostRegularDeletedEdges`, `oddAlmostRegularGraph`: the edge-deleted multigraph
  `H_{2r+1, 2r}`, together with its exact vertex degrees, `maxDegree_oddAlmostRegularGraph`,
  `minDegree_oddAlmostRegularGraph`, `isHubTriangleGraph_oddAlmostRegularGraph`, unsaturated count
  `2 * r - 2`, and `not_almostRegularMatchingProperty_oddAlmostRegularGraph`.
* `exists_odd_almost_regular_not_almostRegularMatchingProperty`,
  `exists_odd_almost_regular_forall_isMaximumMatching`,
  `exists_odd_regular_and_almost_regular_counterexamples`: existence of almost-regular
  counterexamples with `Δ = 2 * r + 1` and `δ = 2 * r`, and the combined statement for `3 ≤ r`.

## Source correspondence

Source file: `Newnote.tex` (`arXiv:1202.0681v1`):

* Section 1 (`Newnote.tex`, lines 163–169) and `\label{mytheorem3}` part (1) (`Newnote.tex`,
  lines 226–276): `Papers.arxiv_1202_0681.OddRegularVert`,
  `Papers.arxiv_1202_0681.OddRegularEdge`, `Papers.arxiv_1202_0681.oddRegularGraph`,
  `Papers.arxiv_1202_0681.isRegularOfDegree_oddRegularGraph`,
  `Papers.arxiv_1202_0681.ncard_vertexSet_oddRegularGraph`,
  `Papers.arxiv_1202_0681.not_isPerfectMatching_oddRegularGraph`,
  `Papers.arxiv_1202_0681.ncard_unsaturatedVerts_oddRegularGraph`,
  `Papers.arxiv_1202_0681.not_almostRegularMatchingProperty_oddRegularGraph`,
  `Papers.arxiv_1202_0681.exists_odd_regular_not_almostRegularMatchingProperty`,
  `Papers.arxiv_1202_0681.exists_odd_regular_forall_isMaximumMatching`.
* Section 1 (`Newnote.tex`, lines 163–166) and `\label{mytheorem3}` part (2) (`Newnote.tex`,
  lines 226–236, 277–286): `Papers.arxiv_1202_0681.oddAlmostRegularDeletedEdges`,
  `Papers.arxiv_1202_0681.oddAlmostRegularGraph`,
  `Papers.arxiv_1202_0681.maxDegree_oddAlmostRegularGraph`,
  `Papers.arxiv_1202_0681.minDegree_oddAlmostRegularGraph`,
  `Papers.arxiv_1202_0681.not_almostRegularMatchingProperty_oddAlmostRegularGraph`,
  `Papers.arxiv_1202_0681.exists_odd_almost_regular_not_almostRegularMatchingProperty`,
  `Papers.arxiv_1202_0681.exists_odd_almost_regular_forall_isMaximumMatching`,
  `Papers.arxiv_1202_0681.exists_odd_regular_and_almost_regular_counterexamples`,
  `Papers.arxiv_1202_0681.exists_odd_regular_and_almost_regular_forall_isMaximumMatching`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1202_0681

open Set
open scoped Graph

/-! ### Construction and Properties of `G_{2r+1}` -/

/-- Vertex type of `oddRegularGraph r` and `oddAlmostRegularGraph r`: three hub vertices
`Sum.inl k` (`k : Fin 3`) and `2 * r + 1` triples of triangle vertices `Sum.inr (i, k)`. -/
abbrev OddRegularVert (r : ℕ) : Type := Fin 3 ⊕ (Fin (2 * r + 1) × Fin 3)

/-- Edge label type of `oddRegularGraph r`, consisting of spoke edges between hubs and triangle
vertices together with `r` parallel edges along each side of each of the `2 * r + 1` triangles. -/
inductive OddRegularEdge (r : ℕ) : Type
  /-- Spoke edge joining hub `Sum.inl k` with triangle vertex `Sum.inr (i, k)`. -/
  | spoke (i : Fin (2 * r + 1)) (k : Fin 3) : OddRegularEdge r
  /-- The `m`-th parallel edge on side `k` of triangle `i`, linking `Sum.inr (i, k)` with
  `Sum.inr (i, k + 1)`. -/
  | tri (i : Fin (2 * r + 1)) (k : Fin 3) (m : Fin r) : OddRegularEdge r
  deriving DecidableEq

/-- Equivalence identifying `OddRegularEdge r` with a finite sum of `Fin` products. -/
def oddRegularEdgeEquiv (r : ℕ) :
    OddRegularEdge r ≃ (Fin (2 * r + 1) × Fin 3) ⊕ (Fin (2 * r + 1) × Fin 3 × Fin r) where
  toFun
    | .spoke i k => .inl (i, k)
    | .tri i k m => .inr (i, k, m)
  invFun
    | .inl (i, k) => .spoke i k
    | .inr (i, k, m) => .tri i k m
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ⟨i, k⟩ | ⟨i, k, m⟩ <;> rfl

/-- Evaluation of `oddRegularEdgeEquiv` on a spoke edge. -/
@[simp]
theorem oddRegularEdgeEquiv_spoke (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    oddRegularEdgeEquiv r (.spoke i k) = .inl (i, k) := (rfl)

/-- Evaluation of `oddRegularEdgeEquiv` on a triangle edge. -/
@[simp]
theorem oddRegularEdgeEquiv_tri (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) (m : Fin r) :
    oddRegularEdgeEquiv r (.tri i k m) = .inr (i, k, m) := (rfl)

/-- Inverse evaluation of `oddRegularEdgeEquiv` on a spoke pair. -/
@[simp]
theorem oddRegularEdgeEquiv_symm_inl (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    (oddRegularEdgeEquiv r).symm (.inl (i, k)) = .spoke i k := (rfl)

/-- Inverse evaluation of `oddRegularEdgeEquiv` on a triangle triple. -/
@[simp]
theorem oddRegularEdgeEquiv_symm_inr (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) (m : Fin r) :
    (oddRegularEdgeEquiv r).symm (.inr (i, k, m)) = .tri i k m := (rfl)

/-- `OddRegularEdge r` is finite for every `r`. -/
instance instFintypeOddRegularEdge (r : ℕ) : Fintype (OddRegularEdge r) :=
  Fintype.ofEquiv _ (oddRegularEdgeEquiv r).symm

private def oddRegularEnds {r : ℕ} : OddRegularEdge r → OddRegularVert r × OddRegularVert r
  | .spoke i k => (.inl k, .inr (i, k))
  | .tri i k _ => (.inr (i, k), .inr (i, k + 1))

/-- The `(2 * r + 1)`-regular hub-and-triangles multigraph on `6 * r + 6` vertices: three hub
vertices joined by spokes to `2 * r + 1` disjoint triangles with `r` parallel edges per side. -/
def oddRegularGraph (r : ℕ) : Graph (OddRegularVert r) (OddRegularEdge r) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := let p := oddRegularEnds e; (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(oddRegularEnds e).1, (oddRegularEnds e).2, Or.inl ⟨rfl, rfl⟩⟩,
      fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `oddRegularGraph r` is `Set.univ`. -/
@[simp, grind =]
theorem oddRegularGraph_vertexSet (r : ℕ) : V(oddRegularGraph r) = Set.univ := (rfl)

/-- The edge set of `oddRegularGraph r` is `Set.univ`. -/
@[simp, grind =]
theorem oddRegularGraph_edgeSet (r : ℕ) : E(oddRegularGraph r) = Set.univ := (rfl)

/-- Link characterization for spoke edges of `oddRegularGraph r`. -/
@[simp, grind =]
theorem oddRegularGraph_isLink_spoke (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3)
    (u v : OddRegularVert r) :
    (oddRegularGraph r).IsLink (.spoke i k) u v ↔
      (u = .inl k ∧ v = .inr (i, k)) ∨ (u = .inr (i, k) ∧ v = .inl k) :=
  Iff.rfl

/-- Link characterization for triangle edges of `oddRegularGraph r`. -/
@[simp, grind =]
theorem oddRegularGraph_isLink_tri (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) (m : Fin r)
    (u v : OddRegularVert r) :
    (oddRegularGraph r).IsLink (.tri i k m) u v ↔
      (u = .inr (i, k) ∧ v = .inr (i, k + 1)) ∨ (u = .inr (i, k + 1) ∧ v = .inr (i, k)) :=
  Iff.rfl

/-- Incidence characterization for spoke edges of `oddRegularGraph r`. -/
@[simp, grind =]
theorem oddRegularGraph_inc_spoke (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3)
    (u : OddRegularVert r) :
    (oddRegularGraph r).Inc (.spoke i k) u ↔ u = .inl k ∨ u = .inr (i, k) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, ?_⟩
  · rcases (oddRegularGraph_isLink_spoke r i k u v).mp hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨.inr (i, k), (oddRegularGraph_isLink_spoke r i k _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨.inl k, (oddRegularGraph_isLink_spoke r i k _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Incidence characterization for triangle edges of `oddRegularGraph r`. -/
@[simp, grind =]
theorem oddRegularGraph_inc_tri (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) (m : Fin r)
    (u : OddRegularVert r) :
    (oddRegularGraph r).Inc (.tri i k m) u ↔ u = .inr (i, k) ∨ u = .inr (i, k + 1) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, ?_⟩
  · rcases (oddRegularGraph_isLink_tri r i k m u v).mp hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨.inr (i, k + 1), (oddRegularGraph_isLink_tri r i k m _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨.inr (i, k), (oddRegularGraph_isLink_tri r i k m _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The vertex set of `oddRegularGraph r` has cardinality `6 * r + 6`. -/
theorem ncard_vertexSet_oddRegularGraph (r : ℕ) : V(oddRegularGraph r).ncard = 6 * r + 6 := by
  rw [oddRegularGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

private theorem fin3_add_one_or_eq_add_one {a b : Fin 3} (hab : a ≠ b) :
    b = a + 1 ∨ a = b + 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem fin3_add_one_add_one_ne (k : Fin 3) : k + 1 + 1 ≠ k := by
  fin_cases k <;> decide

private theorem fin3_add_one_ne_self (k : Fin 3) : k + 1 ≠ k := by
  fin_cases k <;> decide

private theorem fin3_sub_one_ne_self (k : Fin 3) : k - 1 ≠ k := by
  fin_cases k <;> decide

/-- `oddRegularGraph r` has no loops. -/
theorem oddRegularGraph_loopless (r : ℕ) : (oddRegularGraph r).Loopless := by
  refine ⟨fun e u h ↦ ?_⟩
  cases e with
  | spoke i k =>
    rcases (oddRegularGraph_isLink_spoke r i k u u).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inr_ne_inl (h1.symm.trans h2)
  | tri i k m =>
    rcases (oddRegularGraph_isLink_tri r i k m u u).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk := (Prod.mk.inj (Sum.inr_injective (h1.symm.trans h2))).2
      exact (fin3_add_one_ne_self k).symm hk
    · have hk := (Prod.mk.inj (Sum.inr_injective (h1.symm.trans h2))).2
      exact fin3_add_one_ne_self k hk

/-- `oddRegularGraph r` is loopless. -/
instance instLooplessOddRegularGraph (r : ℕ) : (oddRegularGraph r).Loopless :=
  oddRegularGraph_loopless r

/-- `oddRegularGraph r` has finitely many vertices. -/
theorem oddRegularGraph_finite_vertexSet (r : ℕ) : Finite V(oddRegularGraph r) :=
  inferInstance

/-- `oddRegularGraph r` has finitely many edges. -/
theorem oddRegularGraph_finite_edgeSet (r : ℕ) : Finite E(oddRegularGraph r) :=
  inferInstance

private theorem tri_injective (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    Function.Injective (OddRegularEdge.tri i k) := by
  intro m₁ m₂ h
  cases h
  rfl

private theorem spoke_injective (r : ℕ) (k : Fin 3) :
    Function.Injective (fun i : Fin (2 * r + 1) ↦ OddRegularEdge.spoke i k) := by
  intro i₁ i₂ h
  cases h
  rfl

/-- Each pair of distinct vertices within the `i`-th triangle of `oddRegularGraph r` is joined
by exactly `r` parallel edges. -/
theorem ncard_isLink_oddRegularGraph_tri (r : ℕ) (i : Fin (2 * r + 1)) {a b : Fin 3}
    (hab : a ≠ b) :
    {e | (oddRegularGraph r).IsLink e (.inr (i, a)) (.inr (i, b))}.ncard = r := by
  have hrange : ∀ c : Fin 3,
      {e | (oddRegularGraph r).IsLink e (.inr (i, c)) (.inr (i, c + 1))} =
        Set.range (OddRegularEdge.tri i c) := by
    intro c
    ext e
    cases e with
    | spoke i' k' => simp
    | tri i' k' m =>
      simp only [Set.mem_ofPred_eq, oddRegularGraph_isLink_tri, Sum.inr.injEq, Prod.mk.injEq,
        Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro (⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, hck⟩, ⟨-, hkc⟩⟩)
        · exact ⟨m, rfl⟩
        · rw [hck] at hkc
          exact absurd hkc (fin3_add_one_add_one_ne k')
      · rintro ⟨m', hm'⟩
        cases hm'
        exact Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  rcases fin3_add_one_or_eq_add_one hab with rfl | rfl
  · rw [hrange a, Set.ncard_range_of_injective (tri_injective r i a),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hsymm :
        {e | (oddRegularGraph r).IsLink e (.inr (i, b + 1)) (.inr (i, b))} =
          {e | (oddRegularGraph r).IsLink e (.inr (i, b)) (.inr (i, b + 1))} := by
      ext e
      simp only [Set.mem_ofPred_eq]
      exact Graph.isLink_comm
    rw [hsymm, hrange b, Set.ncard_range_of_injective (tri_injective r i b),
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The edges of `oddRegularGraph r` incident to hub `Sum.inl k` are the `2 * r + 1` spokes
`OddRegularEdge.spoke i k`. -/
theorem incidenceSet_oddRegularGraph_inl (r : ℕ) (k : Fin 3) :
    (oddRegularGraph r).incidenceSet (.inl k) =
      Set.range (fun i : Fin (2 * r + 1) ↦ OddRegularEdge.spoke i k) := by
  ext e
  cases e <;> simp [Graph.mem_incidenceSet, eq_comm]

/-- The edges of `oddRegularGraph r` incident to triangle vertex `Sum.inr (i, k)` consist of the
spoke `OddRegularEdge.spoke i k` and the parallel triangle bundles at sides `k` and `k - 1`. -/
theorem incidenceSet_oddRegularGraph_inr (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    (oddRegularGraph r).incidenceSet (.inr (i, k)) =
      insert (.spoke i k) (Set.range (OddRegularEdge.tri i k) ∪
        Set.range (OddRegularEdge.tri i (k - 1))) := by
  ext e
  cases e with
  | spoke i' k' =>
    simp [Graph.mem_incidenceSet, eq_comm]
  | tri i' k' m =>
    simp only [Graph.mem_incidenceSet, oddRegularGraph_inc_tri, Sum.inr.injEq, Prod.mk.injEq,
      Set.mem_insert_iff, reduceCtorEq, Set.mem_union, Set.mem_range, false_or]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, hk⟩)
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨m, by rw [show k' = k - 1 from eq_sub_of_add_eq hk.symm]⟩
    · rintro (⟨m', hm'⟩ | ⟨m', hm'⟩)
      · cases hm'; exact Or.inl ⟨rfl, rfl⟩
      · cases hm'; exact Or.inr ⟨rfl, by simp⟩

/-- Every hub vertex `Sum.inl k` in `oddRegularGraph r` has degree `2 * r + 1`. -/
theorem degree_oddRegularGraph_inl (r : ℕ) (k : Fin 3) :
    (oddRegularGraph r).degree (.inl k) = 2 * r + 1 := by
  rw [(oddRegularGraph r).degree_eq_incidenceCount, Graph.incidenceCount_def,
    incidenceSet_oddRegularGraph_inl, Set.ncard_range_of_injective (spoke_injective r k),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every triangle vertex `Sum.inr (i, k)` in `oddRegularGraph r` has degree `2 * r + 1`. -/
theorem degree_oddRegularGraph_inr (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    (oddRegularGraph r).degree (.inr (i, k)) = 2 * r + 1 := by
  let S₁ := Set.range (OddRegularEdge.tri i k)
  let S₂ := Set.range (OddRegularEdge.tri i (k - 1))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨m₁, rfl⟩ ⟨m₂, h⟩
    have hk : k - 1 = k := congrArg (fun e : OddRegularEdge r ↦ match e with
      | .spoke _ c => c | .tri _ c _ => c) h
    exact fin3_sub_one_ne_self k hk
  have hnot : OddRegularEdge.spoke i k ∉ S₁ ∪ S₂ := by
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  have hS₁ : S₁.ncard = r := by
    rw [Set.ncard_range_of_injective (tri_injective r i k), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hS₂ : S₂.ncard = r := by
    rw [Set.ncard_range_of_injective (tri_injective r i (k - 1)), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [(oddRegularGraph r).degree_eq_incidenceCount, Graph.incidenceCount_def,
    incidenceSet_oddRegularGraph_inr, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂), hS₁, hS₂]
  omega

/-- `oddRegularGraph r` is `(2 * r + 1)`-regular. -/
theorem isRegularOfDegree_oddRegularGraph (r : ℕ) :
    (oddRegularGraph r).IsRegularOfDegree (2 * r + 1) := by
  rw [isRegularOfDegree_iff_degree_eq]
  rintro (k | ⟨i, k⟩) _
  · exact degree_oddRegularGraph_inl r k
  · exact degree_oddRegularGraph_inr r i k

/-- The maximum degree of `oddRegularGraph r` is `2 * r + 1`. -/
theorem maxDegree_oddRegularGraph (r : ℕ) : maxDegree (oddRegularGraph r) = 2 * r + 1 :=
  maxDegree_eq_of_isRegularOfDegree ⟨.inl 0, Set.mem_univ _⟩ (isRegularOfDegree_oddRegularGraph r)

/-- The minimum degree of `oddRegularGraph r` is `2 * r + 1`. -/
theorem minDegree_oddRegularGraph (r : ℕ) : minDegree (oddRegularGraph r) = 2 * r + 1 :=
  minDegree_eq_of_isRegularOfDegree ⟨.inl 0, Set.mem_univ _⟩ (isRegularOfDegree_oddRegularGraph r)

/-- Every hub vertex `Sum.inl k` is adjacent to `Sum.inr (i, k)` in `oddRegularGraph r`. -/
theorem adj_oddRegularGraph_spoke (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    (oddRegularGraph r).Adj (.inl k) (.inr (i, k)) :=
  ⟨.spoke i k, (oddRegularGraph_isLink_spoke r i k _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- When `1 ≤ r`, `oddRegularGraph r` is a hub-and-triangles graph (`s = 3`, `m = 2 * r + 1`). -/
theorem isHubTriangleGraph_oddRegularGraph {r : ℕ} (hr : 1 ≤ r) :
    IsHubTriangleGraph (oddRegularGraph r) := by
  refine IsHubTriangleGraph.mk (oddRegularGraph_vertexSet r) (oddRegularGraph_loopless r)
    ?_ ?_ ?_ ?_
  · intro e x y h
    cases e with
    | spoke i k =>
      rcases (oddRegularGraph_isLink_spoke r i k _ _).mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Sum.inl_ne_inr h2
      · exact Sum.inl_ne_inr h1
    | tri i k m =>
      rcases (oddRegularGraph_isLink_tri r i k m _ _).mp h with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        exact Sum.inl_ne_inr h1
  · intro e i j a b hij h
    cases e with
    | spoke i' k' =>
      rcases (oddRegularGraph_isLink_spoke r i' k' _ _).mp h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Sum.inr_ne_inl h1
      · exact Sum.inr_ne_inl h2
    | tri i' k' m =>
      rcases (oddRegularGraph_isLink_tri r i' k' m _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij ((Prod.mk.inj (Sum.inr_injective h1)).1.trans
          (Prod.mk.inj (Sum.inr_injective h2)).1.symm)
      · exact hij ((Prod.mk.inj (Sum.inr_injective h1)).1.trans
          (Prod.mk.inj (Sum.inr_injective h2)).1.symm)
  · intro i a b hab
    rcases fin3_add_one_or_eq_add_one hab with rfl | rfl
    · exact ⟨.tri i a ⟨0, hr⟩,
        (oddRegularGraph_isLink_tri r i a ⟨0, hr⟩ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨.tri i b ⟨0, hr⟩,
        (oddRegularGraph_isLink_tri r i b ⟨0, hr⟩ _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · refine ⟨⟨fun x : Fin 3 ↦ ⟨x.1, by omega⟩, fun x y h ↦ Fin.ext (Fin.mk.inj h)⟩, id, ?_⟩
    intro x
    exact adj_oddRegularGraph_spoke r ⟨x.1, by omega⟩ x

private theorem not_isPerfectMatching_of_isHubTriangleGraph
    {r : ℕ} {β : Type*} {G : Graph (OddRegularVert r) β}
    (hG : IsHubTriangleGraph G) (hr : 2 ≤ r) [Finite E(G)] (M : Set E(G)) :
    ¬ G.IsPerfectMatching M := by
  intro hM
  obtain ⟨hMm, -⟩ := Graph.isPerfectMatching_def.mp hM
  have hle := hG.ncard_isMatching_le hMm
  have hempty : unsaturatedVerts G M = ∅ :=
    (unsaturatedVerts_eq_empty_iff_isPerfectMatching hMm).mpr hM
  have hadd : (unsaturatedVerts G M).ncard + 2 * M.ncard = V(G).ncard := by
    have : Finite V(G) := by rw [hG.vertexSet_eq_univ]; infer_instance
    exact ncard_unsaturatedVerts_add_two_mul hMm
  have hV : V(G).ncard = 6 * r + 6 := by
    rw [hG.vertexSet_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [hempty, Set.ncard_empty, hV] at hadd
  omega

/-- For `2 ≤ r`, `oddRegularGraph r` has no perfect matching. -/
theorem not_isPerfectMatching_oddRegularGraph {r : ℕ} (hr : 2 ≤ r)
    (M : Set E(oddRegularGraph r)) :
    ¬ (oddRegularGraph r).IsPerfectMatching M :=
  not_isPerfectMatching_of_isHubTriangleGraph (isHubTriangleGraph_oddRegularGraph (by omega)) hr M

/-- When `1 ≤ r`, every maximum matching of `oddRegularGraph r` leaves `2 * r - 2` unsaturated
vertices. -/
theorem ncard_unsaturatedVerts_oddRegularGraph {r : ℕ} (hr : 1 ≤ r)
    {M : Set E(oddRegularGraph r)} (hM : IsMaximumMatching (oddRegularGraph r) M) :
    (unsaturatedVerts (oddRegularGraph r) M).ncard = 2 * r - 2 := by
  rw [(isHubTriangleGraph_oddRegularGraph hr).ncard_unsaturatedVerts_eq hM]
  omega

private theorem exists_unsaturatedVerts_hasCommonNeighbor_of_isHubTriangleGraph
    {r : ℕ} {β : Type*} {G : Graph (OddRegularVert r) β}
    (hG : IsHubTriangleGraph G) (hr : 3 ≤ r)
    (hspoke : ∀ (i : Fin (2 * r + 1)) (k : Fin 3), G.Adj (.inl k) (.inr (i, k)))
    {M : Set E(G)} (hM : IsMaximumMatching G M) :
    ∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M, u ≠ v ∧ HasCommonNeighbor G u v := by
  obtain ⟨i, j, k, hij, hui, huj⟩ :=
    hG.exists_same_subindex_unsaturatedVerts (by omega) hM
  refine ⟨.inr (i, k), hui, .inr (j, k), huj, fun h ↦ hij (Prod.mk.inj (Sum.inr_injective h)).1,
    (hasCommonNeighbor_def G _ _).mpr ⟨.inl k, (hspoke i k).symm, (hspoke j k).symm⟩⟩

/-- When `3 ≤ r`, every maximum matching of `oddRegularGraph r` leaves two distinct unsaturated
vertices sharing a common hub neighbor. -/
theorem exists_unsaturatedVerts_hasCommonNeighbor_oddRegularGraph {r : ℕ} (hr : 3 ≤ r)
    {M : Set E(oddRegularGraph r)} (hM : IsMaximumMatching (oddRegularGraph r) M) :
    ∃ u ∈ unsaturatedVerts (oddRegularGraph r) M,
      ∃ v ∈ unsaturatedVerts (oddRegularGraph r) M,
        u ≠ v ∧ HasCommonNeighbor (oddRegularGraph r) u v :=
  exists_unsaturatedVerts_hasCommonNeighbor_of_isHubTriangleGraph
    (isHubTriangleGraph_oddRegularGraph (by omega)) hr (adj_oddRegularGraph_spoke r) hM

/-- When `3 ≤ r`, `oddRegularGraph r` does not satisfy `AlmostRegularMatchingProperty`. -/
theorem not_almostRegularMatchingProperty_oddRegularGraph {r : ℕ} (hr : 3 ≤ r) :
    ¬ AlmostRegularMatchingProperty (oddRegularGraph r) :=
  not_almostRegularMatchingProperty_iff.mpr
    (fun _ hM ↦ exists_unsaturatedVerts_hasCommonNeighbor_oddRegularGraph hr hM)

/-- For every `r ≥ 3`, there exists a finite loopless nonempty `(2 * r + 1)`-regular multigraph
failing `AlmostRegularMatchingProperty`. -/
theorem exists_odd_regular_not_almostRegularMatchingProperty {r : ℕ} (hr : 3 ≤ r) :
    ∃ (G : Graph (OddRegularVert r) (OddRegularEdge r)),
      G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ V(G).Nonempty ∧
        G.IsRegularOfDegree (2 * r + 1) ∧ ¬ AlmostRegularMatchingProperty G :=
  ⟨oddRegularGraph r, oddRegularGraph_loopless r, oddRegularGraph_finite_vertexSet r,
    oddRegularGraph_finite_edgeSet r, ⟨.inl 0, Set.mem_univ _⟩,
    isRegularOfDegree_oddRegularGraph r, not_almostRegularMatchingProperty_oddRegularGraph hr⟩

/-- Unpacked form of `exists_odd_regular_not_almostRegularMatchingProperty`: for every `r ≥ 3`,
there exists a finite loopless nonempty `(2 * r + 1)`-regular multigraph in which every maximum
matching leaves two distinct unsaturated vertices with a common neighbor. -/
theorem exists_odd_regular_forall_isMaximumMatching {r : ℕ} (hr : 3 ≤ r) :
    ∃ (G : Graph (OddRegularVert r) (OddRegularEdge r)),
      G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ V(G).Nonempty ∧
        G.IsRegularOfDegree (2 * r + 1) ∧
        ∀ M : Set E(G), IsMaximumMatching G M →
          ∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M,
            u ≠ v ∧ HasCommonNeighbor G u v := by
  obtain ⟨G, hloop, hVfin, hEfin, hVne, hreg, hnot⟩ :=
    exists_odd_regular_not_almostRegularMatchingProperty hr
  exact ⟨G, hloop, hVfin, hEfin, hVne, hreg, not_almostRegularMatchingProperty_iff.mp hnot⟩

/-! ### Construction and Properties of `H_{2r+1, 2r}` -/

/-- The set of `2 * r + 1` triangle edges deleted from `oddRegularGraph r` to form
`oddAlmostRegularGraph r`: one edge `.tri i 2 ⟨0, _⟩` between `Sum.inr (i, 2)` and
`Sum.inr (i, 0)` for each `i : Fin (2 * r + 1)` (empty when `r = 0`). -/
def oddAlmostRegularDeletedEdges (r : ℕ) : Set (OddRegularEdge r) :=
  {e | ∃ (i : Fin (2 * r + 1)) (h : 0 < r), e = .tri i 2 ⟨0, h⟩}

/-- Unfolding characterization of `oddAlmostRegularDeletedEdges`. -/
theorem oddAlmostRegularDeletedEdges_def (r : ℕ) :
    oddAlmostRegularDeletedEdges r =
      {e | ∃ (i : Fin (2 * r + 1)) (h : 0 < r), e = .tri i 2 ⟨0, h⟩} :=
  (rfl)

/-- Membership characterization for `oddAlmostRegularDeletedEdges`. -/
theorem mem_oddAlmostRegularDeletedEdges_iff {r : ℕ} (e : OddRegularEdge r) :
    e ∈ oddAlmostRegularDeletedEdges r ↔
      ∃ (i : Fin (2 * r + 1)) (h : 0 < r), e = .tri i 2 ⟨0, h⟩ :=
  Iff.rfl

/-- No spoke edge belongs to `oddAlmostRegularDeletedEdges r`. -/
@[simp]
theorem spoke_notMem_oddAlmostRegularDeletedEdges (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    OddRegularEdge.spoke i k ∉ oddAlmostRegularDeletedEdges r := by
  rintro ⟨_, _, h⟩
  cases h

/-- A triangle edge `.tri i k m` belongs to `oddAlmostRegularDeletedEdges r` if and only if
`k = 2` and `m.1 = 0`. -/
@[simp, grind =]
theorem tri_mem_oddAlmostRegularDeletedEdges_iff (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3)
    (m : Fin r) :
    OddRegularEdge.tri i k m ∈ oddAlmostRegularDeletedEdges r ↔ k = 2 ∧ m.1 = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i', h, htri⟩
    cases htri
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨i, hm ▸ m.isLt, by congr 1; exact Fin.ext hm⟩

/-- The almost-regular multigraph `H_{2r+1, 2r}` obtained from `oddRegularGraph r` by deleting one
edge between `Sum.inr (i, 2)` and `Sum.inr (i, 0)` for each `i : Fin (2 * r + 1)`. -/
def oddAlmostRegularGraph (r : ℕ) : Graph (OddRegularVert r) (OddRegularEdge r) :=
  (oddRegularGraph r).deleteEdges (oddAlmostRegularDeletedEdges r)

/-- Unfolding characterization of `oddAlmostRegularGraph`. -/
theorem oddAlmostRegularGraph_def (r : ℕ) :
    oddAlmostRegularGraph r = (oddRegularGraph r).deleteEdges (oddAlmostRegularDeletedEdges r) :=
  (rfl)

/-- The vertex set of `oddAlmostRegularGraph r` is `Set.univ`. -/
@[simp, grind =]
theorem oddAlmostRegularGraph_vertexSet (r : ℕ) : V(oddAlmostRegularGraph r) = Set.univ := (rfl)

/-- The edge set of `oddAlmostRegularGraph r` is the complement of
`oddAlmostRegularDeletedEdges r`. -/
@[simp, grind =]
theorem oddAlmostRegularGraph_edgeSet (r : ℕ) :
    E(oddAlmostRegularGraph r) = (oddAlmostRegularDeletedEdges r)ᶜ := by
  rw [oddAlmostRegularGraph_def, Graph.edgeSet_deleteEdges, oddRegularGraph_edgeSet,
    Set.compl_eq_univ_sdiff]

/-- `oddAlmostRegularGraph r` has the same vertex set as `oddRegularGraph r`. -/
theorem oddAlmostRegularGraph_vertexSet_eq (r : ℕ) :
    V(oddAlmostRegularGraph r) = V(oddRegularGraph r) := (rfl)

/-- The vertex set of `oddAlmostRegularGraph r` has cardinality `6 * r + 6`. -/
theorem ncard_vertexSet_oddAlmostRegularGraph (r : ℕ) :
    V(oddAlmostRegularGraph r).ncard = 6 * r + 6 :=
  oddAlmostRegularGraph_vertexSet_eq r ▸ ncard_vertexSet_oddRegularGraph r

/-- Link characterization for spoke edges of `oddAlmostRegularGraph r`. -/
@[simp, grind =]
theorem oddAlmostRegularGraph_isLink_spoke (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3)
    (u v : OddRegularVert r) :
    (oddAlmostRegularGraph r).IsLink (.spoke i k) u v ↔
      (u = .inl k ∧ v = .inr (i, k)) ∨ (u = .inr (i, k) ∧ v = .inl k) := by
  rw [oddAlmostRegularGraph_def, Graph.deleteEdges_isLink, oddRegularGraph_isLink_spoke]
  exact and_iff_left (spoke_notMem_oddAlmostRegularDeletedEdges r i k)

/-- Link characterization for triangle edges of `oddAlmostRegularGraph r`. -/
@[simp, grind =]
theorem oddAlmostRegularGraph_isLink_tri (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) (m : Fin r)
    (u v : OddRegularVert r) :
    (oddAlmostRegularGraph r).IsLink (.tri i k m) u v ↔
      ((u = .inr (i, k) ∧ v = .inr (i, k + 1)) ∨
        (u = .inr (i, k + 1) ∧ v = .inr (i, k))) ∧ ¬ (k = 2 ∧ m.1 = 0) := by
  rw [oddAlmostRegularGraph_def, Graph.deleteEdges_isLink, oddRegularGraph_isLink_tri,
    tri_mem_oddAlmostRegularDeletedEdges_iff]

/-- `oddAlmostRegularGraph r` is a subgraph of `oddRegularGraph r`. -/
theorem oddAlmostRegularGraph_le (r : ℕ) : oddAlmostRegularGraph r ≤ oddRegularGraph r :=
  Graph.deleteEdges_le

/-- `oddAlmostRegularGraph r` is loopless. -/
theorem oddAlmostRegularGraph_loopless (r : ℕ) : (oddAlmostRegularGraph r).Loopless := by
  refine ⟨fun e u h ↦ ?_⟩
  exact (oddRegularGraph_loopless r).not_isLoopAt e u ((oddAlmostRegularGraph_le r).isLink_mono h)

/-- `oddAlmostRegularGraph r` is loopless. -/
instance instLooplessOddAlmostRegularGraph (r : ℕ) : (oddAlmostRegularGraph r).Loopless :=
  oddAlmostRegularGraph_loopless r

/-- `oddAlmostRegularGraph r` has finitely many vertices. -/
theorem oddAlmostRegularGraph_finite_vertexSet (r : ℕ) : Finite V(oddAlmostRegularGraph r) :=
  inferInstance

/-- `oddAlmostRegularGraph r` has finitely many edges. -/
theorem oddAlmostRegularGraph_finite_edgeSet (r : ℕ) : Finite E(oddAlmostRegularGraph r) :=
  inferInstance

/-- Every hub vertex `Sum.inl k` in `oddAlmostRegularGraph r` has degree `2 * r + 1`. -/
theorem degree_oddAlmostRegularGraph_inl (r : ℕ) (k : Fin 3) :
    (oddAlmostRegularGraph r).degree (.inl k) = 2 * r + 1 := by
  have hdeg := (oddRegularGraph r).degree_deleteEdges_add_ncard_inter
    (oddAlmostRegularDeletedEdges r) (x := .inl k) ((oddRegularGraph r).finite_incidenceSet _)
  have hinter :
      (oddRegularGraph r).incidenceSet (.inl k) ∩ oddAlmostRegularDeletedEdges r = ∅ := by
    rw [incidenceSet_oddRegularGraph_inl]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨i, rfl⟩
    exact spoke_notMem_oddAlmostRegularDeletedEdges r i k
  rw [← oddAlmostRegularGraph_def, hinter, Set.ncard_empty,
    (oddRegularGraph r).loopSet_eq_empty (.inl k), Set.empty_inter, Set.ncard_empty,
    degree_oddRegularGraph_inl] at hdeg
  omega

/-- Every middle triangle vertex `Sum.inr (i, 1)` in `oddAlmostRegularGraph r` has degree
`2 * r + 1`. -/
theorem degree_oddAlmostRegularGraph_inr_one (r : ℕ) (i : Fin (2 * r + 1)) :
    (oddAlmostRegularGraph r).degree (.inr (i, 1)) = 2 * r + 1 := by
  have hdeg := (oddRegularGraph r).degree_deleteEdges_add_ncard_inter
    (oddAlmostRegularDeletedEdges r) (x := .inr (i, 1))
    ((oddRegularGraph r).finite_incidenceSet _)
  have hinter :
      (oddRegularGraph r).incidenceSet (.inr (i, 1)) ∩ oddAlmostRegularDeletedEdges r = ∅ := by
    rw [incidenceSet_oddRegularGraph_inr]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_union, Set.mem_range,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact spoke_notMem_oddAlmostRegularDeletedEdges r i 1
    · rw [tri_mem_oddAlmostRegularDeletedEdges_iff]
      rintro ⟨h, -⟩
      exact absurd h (by decide)
    · rw [show (1 : Fin 3) - 1 = 0 from by decide, tri_mem_oddAlmostRegularDeletedEdges_iff]
      rintro ⟨h, -⟩
      exact absurd h (by decide)
  rw [← oddAlmostRegularGraph_def, hinter, Set.ncard_empty,
    (oddRegularGraph r).loopSet_eq_empty (.inr (i, 1)), Set.empty_inter, Set.ncard_empty,
    degree_oddRegularGraph_inr] at hdeg
  omega

private theorem inter_deletedEdges_inr_zero {r : ℕ} (hr : 1 ≤ r) (i : Fin (2 * r + 1)) :
    (oddRegularGraph r).incidenceSet (.inr (i, 0)) ∩ oddAlmostRegularDeletedEdges r =
      {.tri i 2 ⟨0, hr⟩} := by
  rw [incidenceSet_oddRegularGraph_inr]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_union, Set.mem_range,
    Set.mem_singleton_iff]
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩, hdel⟩
    · exact absurd hdel (spoke_notMem_oddAlmostRegularDeletedEdges r i 0)
    · rw [tri_mem_oddAlmostRegularDeletedEdges_iff] at hdel
      exact absurd hdel.1 (by decide)
    · rw [show (0 : Fin 3) - 1 = 2 from by decide] at hdel ⊢
      rw [tri_mem_oddAlmostRegularDeletedEdges_iff] at hdel
      congr 1
      exact Fin.ext hdel.2
  · rw [he]
    refine ⟨Or.inr (Or.inr ⟨⟨0, hr⟩, by rw [show (0 : Fin 3) - 1 = 2 from by decide]⟩), ?_⟩
    exact (tri_mem_oddAlmostRegularDeletedEdges_iff r i 2 ⟨0, hr⟩).mpr ⟨rfl, rfl⟩

private theorem inter_deletedEdges_inr_two {r : ℕ} (hr : 1 ≤ r) (i : Fin (2 * r + 1)) :
    (oddRegularGraph r).incidenceSet (.inr (i, 2)) ∩ oddAlmostRegularDeletedEdges r =
      {.tri i 2 ⟨0, hr⟩} := by
  rw [incidenceSet_oddRegularGraph_inr]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_union, Set.mem_range,
    Set.mem_singleton_iff]
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩, hdel⟩
    · exact absurd hdel (spoke_notMem_oddAlmostRegularDeletedEdges r i 2)
    · rw [tri_mem_oddAlmostRegularDeletedEdges_iff] at hdel
      congr 1
      exact Fin.ext hdel.2
    · rw [show (2 : Fin 3) - 1 = 1 from by decide, tri_mem_oddAlmostRegularDeletedEdges_iff]
        at hdel
      exact absurd hdel.1 (by decide)
  · rw [he]
    refine ⟨Or.inr (Or.inl ⟨⟨0, hr⟩, rfl⟩), ?_⟩
    exact (tri_mem_oddAlmostRegularDeletedEdges_iff r i 2 ⟨0, hr⟩).mpr ⟨rfl, rfl⟩

/-- For `1 ≤ r`, every triangle vertex `Sum.inr (i, 0)` in `oddAlmostRegularGraph r` has degree
`2 * r`. -/
theorem degree_oddAlmostRegularGraph_inr_zero {r : ℕ} (hr : 1 ≤ r) (i : Fin (2 * r + 1)) :
    (oddAlmostRegularGraph r).degree (.inr (i, 0)) = 2 * r := by
  have hdeg := (oddRegularGraph r).degree_deleteEdges_add_ncard_inter
    (oddAlmostRegularDeletedEdges r) (x := .inr (i, 0))
    ((oddRegularGraph r).finite_incidenceSet _)
  rw [← oddAlmostRegularGraph_def, inter_deletedEdges_inr_zero hr i, Set.ncard_singleton,
    (oddRegularGraph r).loopSet_eq_empty (.inr (i, 0)), Set.empty_inter, Set.ncard_empty,
    degree_oddRegularGraph_inr] at hdeg
  omega

/-- For `1 ≤ r`, every triangle vertex `Sum.inr (i, 2)` in `oddAlmostRegularGraph r` has degree
`2 * r`. -/
theorem degree_oddAlmostRegularGraph_inr_two {r : ℕ} (hr : 1 ≤ r) (i : Fin (2 * r + 1)) :
    (oddAlmostRegularGraph r).degree (.inr (i, 2)) = 2 * r := by
  have hdeg := (oddRegularGraph r).degree_deleteEdges_add_ncard_inter
    (oddAlmostRegularDeletedEdges r) (x := .inr (i, 2))
    ((oddRegularGraph r).finite_incidenceSet _)
  rw [← oddAlmostRegularGraph_def, inter_deletedEdges_inr_two hr i, Set.ncard_singleton,
    (oddRegularGraph r).loopSet_eq_empty (.inr (i, 2)), Set.empty_inter, Set.ncard_empty,
    degree_oddRegularGraph_inr] at hdeg
  omega

private theorem degree_image_oddAlmostRegularGraph {r : ℕ} (hr : 1 ≤ r) :
    (oddAlmostRegularGraph r).degree '' V(oddAlmostRegularGraph r) = {2 * r + 1, 2 * r} := by
  ext d
  simp only [Set.mem_image, oddAlmostRegularGraph_vertexSet, Set.mem_univ, true_and,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rcases x with k | ⟨i, k⟩
    · exact Or.inl (degree_oddAlmostRegularGraph_inl r k)
    · fin_cases k
      · exact Or.inr (degree_oddAlmostRegularGraph_inr_zero hr i)
      · exact Or.inl (degree_oddAlmostRegularGraph_inr_one r i)
      · exact Or.inr (degree_oddAlmostRegularGraph_inr_two hr i)
  · rintro (rfl | rfl)
    · exact ⟨.inl 0, degree_oddAlmostRegularGraph_inl r 0⟩
    · exact ⟨.inr (⟨0, by omega⟩, 0), degree_oddAlmostRegularGraph_inr_zero hr ⟨0, by omega⟩⟩

/-- For `1 ≤ r`, the maximum degree of `oddAlmostRegularGraph r` is `2 * r + 1`. -/
theorem maxDegree_oddAlmostRegularGraph {r : ℕ} (hr : 1 ≤ r) :
    maxDegree (oddAlmostRegularGraph r) = 2 * r + 1 := by
  rw [maxDegree_def, degree_image_oddAlmostRegularGraph hr, csSup_pair]
  omega

/-- For `1 ≤ r`, the minimum degree of `oddAlmostRegularGraph r` is `2 * r`. -/
theorem minDegree_oddAlmostRegularGraph {r : ℕ} (hr : 1 ≤ r) :
    minDegree (oddAlmostRegularGraph r) = 2 * r := by
  rw [minDegree_def, degree_image_oddAlmostRegularGraph hr, csInf_pair]
  omega

/-- Every hub vertex `Sum.inl k` remains adjacent to `Sum.inr (i, k)` in
`oddAlmostRegularGraph r`. -/
theorem adj_oddAlmostRegularGraph_spoke (r : ℕ) (i : Fin (2 * r + 1)) (k : Fin 3) :
    (oddAlmostRegularGraph r).Adj (.inl k) (.inr (i, k)) :=
  ⟨.spoke i k, (oddAlmostRegularGraph_isLink_spoke r i k _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- When `2 ≤ r`, `oddAlmostRegularGraph r` is a hub-and-triangles graph
(`s = 3`, `m = 2 * r + 1`). -/
theorem isHubTriangleGraph_oddAlmostRegularGraph {r : ℕ} (hr : 2 ≤ r) :
    IsHubTriangleGraph (oddAlmostRegularGraph r) := by
  have hG := isHubTriangleGraph_oddRegularGraph (by omega : 1 ≤ r)
  refine IsHubTriangleGraph.mk (oddAlmostRegularGraph_vertexSet r)
    (oddAlmostRegularGraph_loopless r) ?_ ?_ ?_ ?_
  · intro e x y h
    exact hG.hub_indep ((oddAlmostRegularGraph_le r).isLink_mono h)
  · intro e i j a b hij h
    exact hG.triangles_disjoint hij ((oddAlmostRegularGraph_le r).isLink_mono h)
  · intro i a b hab
    rcases fin3_add_one_or_eq_add_one hab with rfl | rfl
    · exact ⟨.tri i a ⟨1, hr⟩, (oddAlmostRegularGraph_isLink_tri r i a ⟨1, hr⟩ _ _).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, fun h ↦ Nat.one_ne_zero h.2⟩⟩
    · exact ⟨.tri i b ⟨1, hr⟩, (oddAlmostRegularGraph_isLink_tri r i b ⟨1, hr⟩ _ _).mpr
        ⟨Or.inr ⟨rfl, rfl⟩, fun h ↦ Nat.one_ne_zero h.2⟩⟩
  · refine ⟨⟨fun x : Fin 3 ↦ ⟨x.1, by omega⟩, fun x y h ↦ Fin.ext (Fin.mk.inj h)⟩, id, ?_⟩
    intro x
    exact adj_oddAlmostRegularGraph_spoke r ⟨x.1, by omega⟩ x

/-- For `2 ≤ r`, `oddAlmostRegularGraph r` has no perfect matching. -/
theorem not_isPerfectMatching_oddAlmostRegularGraph {r : ℕ} (hr : 2 ≤ r)
    (M : Set E(oddAlmostRegularGraph r)) :
    ¬ (oddAlmostRegularGraph r).IsPerfectMatching M :=
  not_isPerfectMatching_of_isHubTriangleGraph
    (isHubTriangleGraph_oddAlmostRegularGraph hr) hr M

/-- When `2 ≤ r`, every maximum matching of `oddAlmostRegularGraph r` leaves `2 * r - 2`
unsaturated vertices. -/
theorem ncard_unsaturatedVerts_oddAlmostRegularGraph {r : ℕ} (hr : 2 ≤ r)
    {M : Set E(oddAlmostRegularGraph r)} (hM : IsMaximumMatching (oddAlmostRegularGraph r) M) :
    (unsaturatedVerts (oddAlmostRegularGraph r) M).ncard = 2 * r - 2 := by
  rw [(isHubTriangleGraph_oddAlmostRegularGraph hr).ncard_unsaturatedVerts_eq hM]
  omega

/-- When `3 ≤ r`, every maximum matching of `oddAlmostRegularGraph r` leaves two distinct
unsaturated vertices sharing a common hub neighbor. -/
theorem exists_unsaturatedVerts_hasCommonNeighbor_oddAlmostRegularGraph {r : ℕ} (hr : 3 ≤ r)
    {M : Set E(oddAlmostRegularGraph r)} (hM : IsMaximumMatching (oddAlmostRegularGraph r) M) :
    ∃ u ∈ unsaturatedVerts (oddAlmostRegularGraph r) M,
      ∃ v ∈ unsaturatedVerts (oddAlmostRegularGraph r) M,
        u ≠ v ∧ HasCommonNeighbor (oddAlmostRegularGraph r) u v :=
  exists_unsaturatedVerts_hasCommonNeighbor_of_isHubTriangleGraph
    (isHubTriangleGraph_oddAlmostRegularGraph (by omega)) hr
    (adj_oddAlmostRegularGraph_spoke r) hM

/-- When `3 ≤ r`, `oddAlmostRegularGraph r` does not satisfy `AlmostRegularMatchingProperty`. -/
theorem not_almostRegularMatchingProperty_oddAlmostRegularGraph {r : ℕ} (hr : 3 ≤ r) :
    ¬ AlmostRegularMatchingProperty (oddAlmostRegularGraph r) :=
  not_almostRegularMatchingProperty_iff.mpr
    (fun _ hM ↦ exists_unsaturatedVerts_hasCommonNeighbor_oddAlmostRegularGraph hr hM)

/-- For every `r ≥ 3`, there exists a finite loopless nonempty multigraph `H` with
`maxDegree H = 2 * r + 1` and `minDegree H = 2 * r` failing `AlmostRegularMatchingProperty`. -/
theorem exists_odd_almost_regular_not_almostRegularMatchingProperty {r : ℕ} (hr : 3 ≤ r) :
    ∃ (H : Graph (OddRegularVert r) (OddRegularEdge r)),
      H.Loopless ∧ Finite V(H) ∧ Finite E(H) ∧ V(H).Nonempty ∧
        maxDegree H = 2 * r + 1 ∧ minDegree H = 2 * r ∧
        ¬ AlmostRegularMatchingProperty H :=
  ⟨oddAlmostRegularGraph r, oddAlmostRegularGraph_loopless r,
    oddAlmostRegularGraph_finite_vertexSet r, oddAlmostRegularGraph_finite_edgeSet r,
    ⟨.inl 0, Set.mem_univ _⟩, maxDegree_oddAlmostRegularGraph (by omega),
    minDegree_oddAlmostRegularGraph (by omega),
    not_almostRegularMatchingProperty_oddAlmostRegularGraph hr⟩

/-- Unpacked form of `exists_odd_almost_regular_not_almostRegularMatchingProperty`: for every
`r ≥ 3`, there exists a finite loopless nonempty multigraph `H` with `maxDegree H = 2 * r + 1` and
`minDegree H = 2 * r` in which every maximum matching leaves two distinct unsaturated vertices with
a common neighbor. -/
theorem exists_odd_almost_regular_forall_isMaximumMatching {r : ℕ} (hr : 3 ≤ r) :
    ∃ (H : Graph (OddRegularVert r) (OddRegularEdge r)),
      H.Loopless ∧ Finite V(H) ∧ Finite E(H) ∧ V(H).Nonempty ∧
        maxDegree H = 2 * r + 1 ∧ minDegree H = 2 * r ∧
        ∀ M : Set E(H), IsMaximumMatching H M →
          ∃ u ∈ unsaturatedVerts H M, ∃ v ∈ unsaturatedVerts H M,
            u ≠ v ∧ HasCommonNeighbor H u v := by
  obtain ⟨H, hloop, hVfin, hEfin, hVne, hmax, hmin, hnot⟩ :=
    exists_odd_almost_regular_not_almostRegularMatchingProperty hr
  exact ⟨H, hloop, hVfin, hEfin, hVne, hmax, hmin, not_almostRegularMatchingProperty_iff.mp hnot⟩

/-- Combined existence of both `(2 * r + 1)`-regular and `(2 * r + 1, 2 * r)`-almost-regular
counterexamples to `AlmostRegularMatchingProperty` for every `r ≥ 3`. -/
theorem exists_odd_regular_and_almost_regular_counterexamples {r : ℕ}
    (hr : 3 ≤ r) :
    (∃ (G : Graph (OddRegularVert r) (OddRegularEdge r)),
      G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ V(G).Nonempty ∧
        G.IsRegularOfDegree (2 * r + 1) ∧ ¬ AlmostRegularMatchingProperty G) ∧
    (∃ (H : Graph (OddRegularVert r) (OddRegularEdge r)),
      H.Loopless ∧ Finite V(H) ∧ Finite E(H) ∧ V(H).Nonempty ∧
        maxDegree H = 2 * r + 1 ∧ minDegree H = 2 * r ∧
        ¬ AlmostRegularMatchingProperty H) :=
  ⟨exists_odd_regular_not_almostRegularMatchingProperty hr,
    exists_odd_almost_regular_not_almostRegularMatchingProperty hr⟩

/-- Unpacked form of `exists_odd_regular_and_almost_regular_counterexamples`: for every `r ≥ 3`,
there exist both a `(2 * r + 1)`-regular and a `(2 * r + 1, 2 * r)`-almost-regular finite loopless
nonempty multigraph in which every maximum matching leaves two distinct unsaturated vertices
sharing a common neighbor. -/
theorem exists_odd_regular_and_almost_regular_forall_isMaximumMatching {r : ℕ} (hr : 3 ≤ r) :
    (∃ (G : Graph (OddRegularVert r) (OddRegularEdge r)),
      G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ V(G).Nonempty ∧
        G.IsRegularOfDegree (2 * r + 1) ∧
        ∀ M : Set E(G), IsMaximumMatching G M →
          ∃ u ∈ unsaturatedVerts G M, ∃ v ∈ unsaturatedVerts G M,
            u ≠ v ∧ HasCommonNeighbor G u v) ∧
    (∃ (H : Graph (OddRegularVert r) (OddRegularEdge r)),
      H.Loopless ∧ Finite V(H) ∧ Finite E(H) ∧ V(H).Nonempty ∧
        maxDegree H = 2 * r + 1 ∧ minDegree H = 2 * r ∧
        ∀ M : Set E(H), IsMaximumMatching H M →
          ∃ u ∈ unsaturatedVerts H M, ∃ v ∈ unsaturatedVerts H M,
            u ≠ v ∧ HasCommonNeighbor H u v) :=
  ⟨exists_odd_regular_forall_isMaximumMatching hr,
    exists_odd_almost_regular_forall_isMaximumMatching hr⟩

end Papers.arxiv_1202_0681

end

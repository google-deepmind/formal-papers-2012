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
# Even-Regular Counterexamples to the Mkrtchyan–Petrosyan–Vardanyan Conjecture

This module formalizes the even-regular counterexamples from Section 2 of Petros A. Petrosyan,
*"On maximum matchings in almost regular graphs"* (`arXiv:1202.0681v1`): the `28`-vertex
`8`-regular multigraph and the infinite family of `(2 * r)`-regular multigraphs `F_{2r}`
(`r ≥ 5`) on `3 * r + 3` vertices.

## Main declarations

In `namespace Papers.arxiv_1202_0681`:
* `EightRegularVert`, `EightRegularEdge`, `eightRegularGraph`: the `28`-vertex `8`-regular
  hub-and-triangles multigraph with `4` hubs and `8` triangles.
* `isRegularOfDegree_eightRegularGraph`, `isHubTriangleGraph_eightRegularGraph`,
  `not_almostRegularMatchingProperty_eightRegularGraph`,
  `exists_eight_regular_not_almostRegularMatchingProperty`: proof that every maximum matching of
  `eightRegularGraph` leaves `4` unsaturated triangle vertices, two of which share the same
  subindex and hence a hub neighbor, refuting `AlmostRegularMatchingProperty`.
* `EvenRegularVert`, `EvenRegularEdge`, `evenRegularGraph`: the `(3 * r + 3)`-vertex
  `(2 * r)`-regular hub-and-triangles multigraph `F_{2r}` with `3` hubs and `r` triangles.
* `isRegularOfDegree_evenRegularGraph`, `isHubTriangleGraph_evenRegularGraph`,
  `allUnsaturatedShareCommonNeighbor_evenRegularGraph`,
  `not_almostRegularMatchingProperty_evenRegularGraph`,
  `exists_even_regular_allUnsaturatedShareCommonNeighbor`: proof that for every `r ≥ 5`,
  `evenRegularGraph r` is `(2 * r)`-regular and every maximum matching satisfies
  `AllUnsaturatedShareCommonNeighbor`, refuting `AlmostRegularMatchingProperty`.

## Source correspondence

Source file: `Newnote.tex` (`arXiv:1202.0681v1`):

* `\label{8-regular graph}` (`Newnote.tex`, lines 169–170, 293–305):
  `Papers.arxiv_1202_0681.EightRegularVert`, `Papers.arxiv_1202_0681.EightRegularEdge`,
  `Papers.arxiv_1202_0681.eightRegularGraph`,
  `Papers.arxiv_1202_0681.isRegularOfDegree_eightRegularGraph`,
  `Papers.arxiv_1202_0681.isHubTriangleGraph_eightRegularGraph`,
  `Papers.arxiv_1202_0681.ncard_unsaturatedVerts_eightRegularGraph`,
  `Papers.arxiv_1202_0681.not_almostRegularMatchingProperty_eightRegularGraph`,
  `Papers.arxiv_1202_0681.exists_eight_regular_not_almostRegularMatchingProperty`.
* `\label{mytheorem4}` (`Newnote.tex`, lines 170–173, 307–360):
  `Papers.arxiv_1202_0681.EvenRegularVert`, `Papers.arxiv_1202_0681.EvenRegularEdge`,
  `Papers.arxiv_1202_0681.evenRegularGraph`,
  `Papers.arxiv_1202_0681.isRegularOfDegree_evenRegularGraph`,
  `Papers.arxiv_1202_0681.isHubTriangleGraph_evenRegularGraph`,
  `Papers.arxiv_1202_0681.ncard_unsaturatedVerts_evenRegularGraph`,
  `Papers.arxiv_1202_0681.not_isPerfectMatching_evenRegularGraph`,
  `Papers.arxiv_1202_0681.hasCommonNeighbor_inr_evenRegularGraph`,
  `Papers.arxiv_1202_0681.allUnsaturatedShareCommonNeighbor_evenRegularGraph`,
  `Papers.arxiv_1202_0681.not_almostRegularMatchingProperty_evenRegularGraph`,
  `Papers.arxiv_1202_0681.exists_even_regular_allUnsaturatedShareCommonNeighbor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1202_0681

open Set
open scoped Graph

/-! ### Shared Multigraph Endpoint Helpers -/

private theorem eq_or_eq_of_sym2_eq {α : Type*} {u v u' v' a b : α}
    (h : s(u, v) = s(a, b)) (h' : s(u', v') = s(a, b)) : u = u' ∨ u = v' := by
  have hu : u ∈ s(u', v') := h' ▸ h ▸ Sym2.mem_mk_left u v
  exact Sym2.mem_iff.mp hu

private theorem inc_sym2_iff {α : Type*} {x a b : α} :
    (∃ y : α, s(x, y) = s(a, b)) ↔ x = a ∨ x = b := by
  refine ⟨fun ⟨y, hy⟩ ↦ Sym2.mem_iff.mp (hy ▸ Sym2.mem_mk_left x y), fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨b, rfl⟩
  · exact ⟨a, Sym2.eq_swap⟩

private theorem not_isLoop_sym2 {α : Type*} {x a b : α} (hne : a ≠ b) :
    ¬ s(x, x) = s(a, b) := by
  intro h
  have ha : a ∈ s(x, x) := h ▸ Sym2.mem_mk_left a b
  have hb : b ∈ s(x, x) := h ▸ Sym2.mem_mk_right a b
  simp only [Sym2.mem_iff, or_self] at ha hb
  exact hne (ha.trans hb.symm)

private theorem not_sym2_inl_inl_of_inr {s m : ℕ} {x y : Fin s} {u : Fin s ⊕ (Fin m × Fin 3)}
    {t : Fin m} {k : Fin 3} :
    s((Sum.inl x : Fin s ⊕ (Fin m × Fin 3)), .inl y) ≠ s(u, .inr (t, k)) := by
  intro h
  have ht : (Sum.inr (t, k) : Fin s ⊕ (Fin m × Fin 3)) ∈ s(.inl x, .inl y) :=
    h.symm ▸ Sym2.mem_mk_right _ _
  simp only [Sym2.mem_iff] at ht
  rcases ht with h1 | h1 <;> exact Sum.inr_ne_inl h1

private theorem not_sym2_inr_inr_of_inl {s m : ℕ} {i j : Fin m} {a b : Fin 3}
    {c : Fin s} {v : Fin s ⊕ (Fin m × Fin 3)} :
    s((Sum.inr (i, a) : Fin s ⊕ (Fin m × Fin 3)), .inr (j, b)) ≠ s(.inl c, v) := by
  intro h
  have hc : (Sum.inl c : Fin s ⊕ (Fin m × Fin 3)) ∈ s(.inr (i, a), .inr (j, b)) :=
    h.symm ▸ Sym2.mem_mk_left _ _
  simp only [Sym2.mem_iff] at hc
  rcases hc with h1 | h1 <;> exact Sum.inl_ne_inr h1

private theorem not_sym2_inr_inr_of_same_tri {s m : ℕ} {i j t : Fin m} {a b k₁ k₂ : Fin 3}
    (hij : i ≠ j) :
    s((Sum.inr (i, a) : Fin s ⊕ (Fin m × Fin 3)), .inr (j, b)) ≠
      s(.inr (t, k₁), .inr (t, k₂)) := by
  intro h
  have hi : (Sum.inr (i, a) : Fin s ⊕ (Fin m × Fin 3)) ∈ s(.inr (t, k₁), .inr (t, k₂)) :=
    h ▸ Sym2.mem_mk_left _ _
  have hj : (Sum.inr (j, b) : Fin s ⊕ (Fin m × Fin 3)) ∈ s(.inr (t, k₁), .inr (t, k₂)) :=
    h ▸ Sym2.mem_mk_right _ _
  simp only [Sym2.mem_iff, Sum.inr.injEq, Prod.mk.injEq] at hi hj
  rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hj with ⟨ht, _⟩ | ⟨ht, _⟩ <;> exact hij ht.symm

private theorem incidenceCount_eq_card_of_bij {α β ι : Type*} {G : Graph α β} [Fintype ι]
    {x : α} (f : ι → β) (hf_inj : Function.Injective f)
    (hf_mem : ∀ i, f i ∈ G.incidenceSet x)
    (hf_surj : ∀ e ∈ G.incidenceSet x, ∃ i, f i = e) :
    G.incidenceCount x = Fintype.card ι := by
  let eEquiv : ι ≃ G.incidenceSet x :=
    Equiv.ofBijective (fun i ↦ ⟨f i, hf_mem i⟩)
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h),
       fun ⟨e, he⟩ ↦ let ⟨i, hi⟩ := hf_surj e he; ⟨i, Subtype.ext hi⟩⟩
  rw [Graph.incidenceCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr eEquiv,
    Nat.card_eq_fintype_card]

private theorem incidenceCount_four_sum {α β : Type*} {G : Graph α β} {a b : ℕ} {x : α}
    (f : Unit ⊕ Unit ⊕ Fin a ⊕ Fin b → β) (hinj : Function.Injective f)
    (hmem : ∀ z, f z ∈ G.incidenceSet x)
    (hsurj : ∀ e ∈ G.incidenceSet x, ∃ z, f z = e) :
    G.incidenceCount x = 2 + a + b := by
  have hbij := incidenceCount_eq_card_of_bij f hinj hmem hsurj
  simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hbij
  omega

private theorem incidenceCount_two_fin {α β : Type*} {G : Graph α β} {r : ℕ} {x : α}
    (g₁ g₂ : Fin r → β) (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hdisj : ∀ i j, g₁ i ≠ g₂ j)
    (hmem₁ : ∀ i, g₁ i ∈ G.incidenceSet x) (hmem₂ : ∀ i, g₂ i ∈ G.incidenceSet x)
    (hsurj : ∀ e ∈ G.incidenceSet x, (∃ i, g₁ i = e) ∨ (∃ i, g₂ i = e)) :
    G.incidenceCount x = 2 * r := by
  have hbij := incidenceCount_eq_card_of_bij (Sum.elim g₁ g₂)
    (Function.Injective.sumElim hg₁ hg₂ hdisj)
    (Sum.rec hmem₁ hmem₂)
    (fun e he ↦ (hsurj e he).elim (fun ⟨i, hi⟩ ↦ ⟨.inl i, hi⟩) (fun ⟨i, hi⟩ ↦ ⟨.inr i, hi⟩))
  rw [hbij, Fintype.card_sum, Fintype.card_fin]
  omega

/-! ### The `8`-Regular Hub-and-Triangles Counterexample -/

/-- Vertex type of the `28`-vertex `8`-regular multigraph: `4` hub vertices `Sum.inl c` and `8`
triangles `Sum.inr (i, k)`. -/
abbrev EightRegularVert : Type := Fin 4 ⊕ (Fin 8 × Fin 3)

/-- Triangle vertex subindex contacted by hub `c : Fin 4` in `eightRegularGraph`: hubs `0` and
`3` contact subindex `0`, hub `1` contacts subindex `1`, and hub `2` contacts subindex `2`. -/
def spokeCol (c : Fin 4) : Fin 3 :=
  match c with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0

/-- Spoke subindex value at hub `0`. -/
@[simp, grind =] theorem spokeCol_zero : spokeCol 0 = 0 := (rfl)

/-- Spoke subindex value at hub `1`. -/
@[simp, grind =] theorem spokeCol_one : spokeCol 1 = 1 := (rfl)

/-- Spoke subindex value at hub `2`. -/
@[simp, grind =] theorem spokeCol_two : spokeCol 2 = 2 := (rfl)

/-- Spoke subindex value at hub `3`. -/
@[simp, grind =] theorem spokeCol_three : spokeCol 3 = 0 := (rfl)

/-- Edge type of the `28`-vertex `8`-regular multigraph `eightRegularGraph`. -/
inductive EightRegularEdge : Type
  /-- Spoke edge connecting hub `Sum.inl c` to triangle vertex `Sum.inr (i, spokeCol c)`. -/
  | spoke (c : Fin 4) (i : Fin 8)
  /-- One of `3` parallel edges between `Sum.inr (i, 0)` and `Sum.inr (i, 1)` in triangle `i`. -/
  | tri01 (i : Fin 8) (m : Fin 3)
  /-- One of `3` parallel edges between `Sum.inr (i, 0)` and `Sum.inr (i, 2)` in triangle `i`. -/
  | tri02 (i : Fin 8) (m : Fin 3)
  /-- One of `4` parallel edges between `Sum.inr (i, 1)` and `Sum.inr (i, 2)` in triangle `i`. -/
  | tri12 (i : Fin 8) (m : Fin 4)
  deriving DecidableEq

private def eightRegularEdgeEquiv :
    EightRegularEdge ≃
      (Fin 4 × Fin 8) ⊕ (Fin 8 × Fin 3) ⊕ (Fin 8 × Fin 3) ⊕ (Fin 8 × Fin 4) where
  toFun
    | .spoke c i => .inl (c, i)
    | .tri01 i m => .inr (.inl (i, m))
    | .tri02 i m => .inr (.inr (.inl (i, m)))
    | .tri12 i m => .inr (.inr (.inr (i, m)))
  invFun
    | .inl (c, i) => .spoke c i
    | .inr (.inl (i, m)) => .tri01 i m
    | .inr (.inr (.inl (i, m))) => .tri02 i m
    | .inr (.inr (.inr (i, m))) => .tri12 i m
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

/-- `EightRegularEdge` is finite. -/
instance instFiniteEightRegularEdge : Finite EightRegularEdge :=
  Finite.of_equiv _ eightRegularEdgeEquiv.symm

/-- Ordered pair of endpoint vertices of an edge in `eightRegularGraph`. -/
def eightRegularEnds (e : EightRegularEdge) : EightRegularVert × EightRegularVert :=
  match e with
  | .spoke c i => (.inl c, .inr (i, spokeCol c))
  | .tri01 i _ => (.inr (i, 0), .inr (i, 1))
  | .tri02 i _ => (.inr (i, 0), .inr (i, 2))
  | .tri12 i _ => (.inr (i, 1), .inr (i, 2))

/-- Endpoint pair of a spoke edge in `eightRegularGraph`. -/
@[simp, grind =]
theorem eightRegularEnds_spoke (c : Fin 4) (i : Fin 8) :
    eightRegularEnds (.spoke c i) = (.inl c, .inr (i, spokeCol c)) := (rfl)

/-- Endpoint pair of a `tri01` edge in `eightRegularGraph`. -/
@[simp, grind =]
theorem eightRegularEnds_tri01 (i : Fin 8) (m : Fin 3) :
    eightRegularEnds (.tri01 i m) = (.inr (i, 0), .inr (i, 1)) := (rfl)

/-- Endpoint pair of a `tri02` edge in `eightRegularGraph`. -/
@[simp, grind =]
theorem eightRegularEnds_tri02 (i : Fin 8) (m : Fin 3) :
    eightRegularEnds (.tri02 i m) = (.inr (i, 0), .inr (i, 2)) := (rfl)

/-- Endpoint pair of a `tri12` edge in `eightRegularGraph`. -/
@[simp, grind =]
theorem eightRegularEnds_tri12 (i : Fin 8) (m : Fin 4) :
    eightRegularEnds (.tri12 i m) = (.inr (i, 1), .inr (i, 2)) := (rfl)

private theorem eightRegularEnds_fst_ne_snd (e : EightRegularEdge) :
    (eightRegularEnds e).1 ≠ (eightRegularEnds e).2 := by
  cases e <;> intro h <;> cases h

/-- The `28`-vertex `8`-regular multigraph on `4` hub vertices and `8` triangles. -/
def eightRegularGraph : Graph EightRegularVert EightRegularEdge where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := s(u, v) = s((eightRegularEnds e).1, (eightRegularEnds e).2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := eq_or_eq_of_sym2_eq h h'
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(eightRegularEnds e).1, (eightRegularEnds e).2, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `eightRegularGraph` is `Set.univ`. -/
@[simp, grind =]
theorem eightRegularGraph_vertexSet : V(eightRegularGraph) = Set.univ := (rfl)

/-- The edge set of `eightRegularGraph` is `Set.univ`. -/
@[simp, grind =]
theorem eightRegularGraph_edgeSet : E(eightRegularGraph) = Set.univ := (rfl)

/-- Link characterization for `eightRegularGraph`. -/
@[simp, grind =]
theorem eightRegularGraph_isLink (e : EightRegularEdge) (u v : EightRegularVert) :
    eightRegularGraph.IsLink e u v ↔
      s(u, v) = s((eightRegularEnds e).1, (eightRegularEnds e).2) :=
  Iff.rfl

/-- Incidence characterization for `eightRegularGraph`. -/
@[simp, grind =]
theorem eightRegularGraph_inc_iff (e : EightRegularEdge) (x : EightRegularVert) :
    eightRegularGraph.Inc e x ↔ x = (eightRegularEnds e).1 ∨ x = (eightRegularEnds e).2 :=
  inc_sym2_iff

/-- Adjacency characterization for `eightRegularGraph`. -/
theorem eightRegularGraph_adj_iff (u v : EightRegularVert) :
    eightRegularGraph.Adj u v ↔
      ∃ e : EightRegularEdge, s(u, v) = s((eightRegularEnds e).1, (eightRegularEnds e).2) :=
  Iff.rfl

/-- `eightRegularGraph` has `28` vertices. -/
theorem ncard_vertexSet_eightRegularGraph : V(eightRegularGraph).ncard = 28 := by
  rw [eightRegularGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- `eightRegularGraph` is loopless. -/
theorem eightRegularGraph_loopless : eightRegularGraph.Loopless where
  not_isLoopAt e _ h := not_isLoop_sym2 (eightRegularEnds_fst_ne_snd e) h

/-- `eightRegularGraph` is loopless as a typeclass instance. -/
instance instLooplessEightRegularGraph : eightRegularGraph.Loopless :=
  eightRegularGraph_loopless

private theorem incidenceCount_eightRegularGraph_inl (c : Fin 4) :
    eightRegularGraph.incidenceCount (.inl c) = 8 := by
  have hbij := incidenceCount_eq_card_of_bij (G := eightRegularGraph) (x := .inl c)
    (EightRegularEdge.spoke c)
    (fun _ _ h ↦ by cases h; rfl)
    (fun i ↦ by simp)
    (fun e he ↦ by
      rw [Graph.mem_incidenceSet, eightRegularGraph_inc_iff] at he
      cases e with
      | spoke c' i =>
        rcases he with h | h
        · cases h
          exact ⟨i, rfl⟩
        · exact absurd h Sum.inl_ne_inr
      | tri01 _ _ => rcases he with h | h <;> exact absurd h Sum.inl_ne_inr
      | tri02 _ _ => rcases he with h | h <;> exact absurd h Sum.inl_ne_inr
      | tri12 _ _ => rcases he with h | h <;> exact absurd h Sum.inl_ne_inr)
  simpa using hbij

private theorem incidenceCount_eightRegularGraph_inr0 (i : Fin 8) :
    eightRegularGraph.incidenceCount (.inr (i, 0)) = 8 := by
  let f : Unit ⊕ Unit ⊕ Fin 3 ⊕ Fin 3 → EightRegularEdge
    | .inl () => .spoke 0 i
    | .inr (.inl ()) => .spoke 3 i
    | .inr (.inr (.inl m)) => .tri01 i m
    | .inr (.inr (.inr m)) => .tri02 i m
  have hinj : Function.Injective f := fun a b h ↦ by
    rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> cases h <;> rfl
  have hmem : ∀ z, f z ∈ eightRegularGraph.incidenceSet (.inr (i, 0)) := fun z ↦ by
    rcases z with _ | _ | _ | _ <;> simp [f]
  refine incidenceCount_four_sum f hinj hmem fun e he ↦ ?_
  rw [Graph.mem_incidenceSet, eightRegularGraph_inc_iff] at he
  cases e with
  | spoke c j =>
    rcases he with h | h
    · cases h
    · obtain ⟨rfl, hc⟩ := Prod.mk.inj (Sum.inr_injective h.symm)
      fin_cases c <;> cases hc
      · exact ⟨.inl (), rfl⟩
      · exact ⟨.inr (.inl ()), rfl⟩
  | tri01 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inl m)), rfl⟩
  | tri02 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inr m)), rfl⟩
  | tri12 _ _ => rcases he with h | h <;> cases h

private theorem incidenceCount_eightRegularGraph_inr1 (i : Fin 8) :
    eightRegularGraph.incidenceCount (.inr (i, 1)) = 8 := by
  let f : Unit ⊕ Fin 3 ⊕ Fin 4 → EightRegularEdge
    | .inl () => .spoke 1 i
    | .inr (.inl m) => .tri01 i m
    | .inr (.inr m) => .tri12 i m
  have hinj : Function.Injective f := fun a b h ↦ by
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> cases h <;> rfl
  have hmem : ∀ z, f z ∈ eightRegularGraph.incidenceSet (.inr (i, 1)) := fun z ↦ by
    rcases z with _ | _ | _ <;> simp [f]
  have hsurj : ∀ e ∈ eightRegularGraph.incidenceSet (.inr (i, 1)), ∃ z, f z = e := by
    intro e he
    rw [Graph.mem_incidenceSet, eightRegularGraph_inc_iff] at he
    cases e with
    | spoke c j =>
      rcases he with h | h
      · cases h
      · obtain ⟨rfl, hc⟩ := Prod.mk.inj (Sum.inr_injective h.symm)
        fin_cases c <;> cases hc
        exact ⟨.inl (), rfl⟩
    | tri01 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inl m), rfl⟩
    | tri12 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr m), rfl⟩
    | tri02 _ _ => rcases he with h | h <;> cases h
  simpa [Fintype.card_sum] using incidenceCount_eq_card_of_bij f hinj hmem hsurj

private theorem incidenceCount_eightRegularGraph_inr2 (i : Fin 8) :
    eightRegularGraph.incidenceCount (.inr (i, 2)) = 8 := by
  let f : Unit ⊕ Fin 3 ⊕ Fin 4 → EightRegularEdge
    | .inl () => .spoke 2 i
    | .inr (.inl m) => .tri02 i m
    | .inr (.inr m) => .tri12 i m
  have hinj : Function.Injective f := fun a b h ↦ by
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> cases h <;> rfl
  have hmem : ∀ z, f z ∈ eightRegularGraph.incidenceSet (.inr (i, 2)) := fun z ↦ by
    rcases z with _ | _ | _ <;> simp [f]
  have hsurj : ∀ e ∈ eightRegularGraph.incidenceSet (.inr (i, 2)), ∃ z, f z = e := by
    intro e he
    rw [Graph.mem_incidenceSet, eightRegularGraph_inc_iff] at he
    cases e with
    | spoke c j =>
      rcases he with h | h
      · cases h
      · obtain ⟨rfl, hc⟩ := Prod.mk.inj (Sum.inr_injective h.symm)
        fin_cases c <;> cases hc
        exact ⟨.inl (), rfl⟩
    | tri02 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inl m), rfl⟩
    | tri12 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr m), rfl⟩
    | tri01 _ _ => rcases he with h | h <;> cases h
  simpa [Fintype.card_sum] using incidenceCount_eq_card_of_bij f hinj hmem hsurj

/-- `eightRegularGraph` is `8`-regular. -/
theorem isRegularOfDegree_eightRegularGraph : eightRegularGraph.IsRegularOfDegree 8 := by
  rw [eightRegularGraph.isRegularOfDegree_iff_incidenceCount_eq
    (fun x _ ↦ eightRegularGraph.finite_incidenceSet x)]
  intro x _
  rcases x with c | ⟨i, k⟩
  · exact incidenceCount_eightRegularGraph_inl c
  · fin_cases k
    · exact incidenceCount_eightRegularGraph_inr0 i
    · exact incidenceCount_eightRegularGraph_inr1 i
    · exact incidenceCount_eightRegularGraph_inr2 i

/-- The maximum degree of `eightRegularGraph` is `8`. -/
theorem maxDegree_eightRegularGraph : maxDegree eightRegularGraph = 8 :=
  maxDegree_eq_of_isRegularOfDegree ⟨.inl 0, Set.mem_univ _⟩ isRegularOfDegree_eightRegularGraph

/-- The minimum degree of `eightRegularGraph` is `8`. -/
theorem minDegree_eightRegularGraph : minDegree eightRegularGraph = 8 :=
  minDegree_eq_of_isRegularOfDegree ⟨.inl 0, Set.mem_univ _⟩ isRegularOfDegree_eightRegularGraph

/-- `eightRegularGraph` is a hub-and-triangles graph with `4` hubs and `8` triangles. -/
theorem isHubTriangleGraph_eightRegularGraph : IsHubTriangleGraph eightRegularGraph := by
  refine IsHubTriangleGraph.mk eightRegularGraph_vertexSet eightRegularGraph_loopless ?_ ?_ ?_ ?_
  · intro e x y h
    rw [eightRegularGraph_isLink] at h
    cases e <;> exact not_sym2_inl_inl_of_inr h
  · intro e i j a b hij h
    rw [eightRegularGraph_isLink] at h
    cases e <;>
      first
      | exact not_sym2_inr_inr_of_inl h
      | exact not_sym2_inr_inr_of_same_tri hij h
  · intro i a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨.tri01 i 0, rfl⟩
    · exact ⟨.tri02 i 0, rfl⟩
    · exact ⟨.tri01 i 0, Sym2.eq_swap⟩
    · exact absurd rfl hab
    · exact ⟨.tri12 i 0, rfl⟩
    · exact ⟨.tri02 i 0, Sym2.eq_swap⟩
    · exact ⟨.tri12 i 0, Sym2.eq_swap⟩
    · exact absurd rfl hab
  · refine ⟨⟨fun c ↦ ⟨c.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩, spokeCol, fun c ↦ ?_⟩
    exact ⟨.spoke c ⟨c.1, by omega⟩, rfl⟩

/-- Every maximum matching of `eightRegularGraph` leaves exactly `4` unsaturated vertices. -/
theorem ncard_unsaturatedVerts_eightRegularGraph {M : Set E(eightRegularGraph)}
    (hM : IsMaximumMatching eightRegularGraph M) :
    (unsaturatedVerts eightRegularGraph M).ncard = 4 := by
  simpa using isHubTriangleGraph_eightRegularGraph.ncard_unsaturatedVerts_eq hM

/-- Any two triangle vertices in `eightRegularGraph` sharing the same subindex `k : Fin 3`
have a common hub neighbor. -/
theorem hasCommonNeighbor_same_subindex_eightRegularGraph (i j : Fin 8) (k : Fin 3) :
    HasCommonNeighbor eightRegularGraph (.inr (i, k)) (.inr (j, k)) := by
  rw [hasCommonNeighbor_def]
  fin_cases k
  · exact ⟨.inl 0, ⟨.spoke 0 i, Sym2.eq_swap⟩, ⟨.spoke 0 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 1, ⟨.spoke 1 i, Sym2.eq_swap⟩, ⟨.spoke 1 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 2, ⟨.spoke 2 i, Sym2.eq_swap⟩, ⟨.spoke 2 j, Sym2.eq_swap⟩⟩

/-- Every maximum matching of `eightRegularGraph` leaves two distinct unsaturated vertices
sharing a common neighbor; hence `eightRegularGraph` fails `AlmostRegularMatchingProperty`. -/
theorem not_almostRegularMatchingProperty_eightRegularGraph :
    ¬ AlmostRegularMatchingProperty eightRegularGraph := by
  rw [not_almostRegularMatchingProperty_iff]
  intro M hM
  obtain ⟨i, j, k, hij, hi, hj⟩ :=
    isHubTriangleGraph_eightRegularGraph.exists_same_subindex_unsaturatedVerts (by omega) hM
  refine ⟨.inr (i, k), hi, .inr (j, k), hj, fun h ↦ hij (Prod.mk.inj (Sum.inr_injective h)).1, ?_⟩
  exact hasCommonNeighbor_same_subindex_eightRegularGraph i j k

/-- There exists a finite loopless nonempty `8`-regular multigraph that fails
`AlmostRegularMatchingProperty`. -/
theorem exists_eight_regular_not_almostRegularMatchingProperty :
    ∃ G : Graph EightRegularVert EightRegularEdge,
      G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ V(G).Nonempty ∧
        G.IsRegularOfDegree 8 ∧ ¬ AlmostRegularMatchingProperty G :=
  ⟨eightRegularGraph, eightRegularGraph_loopless, inferInstance, inferInstance,
    ⟨.inl 0, Set.mem_univ _⟩, isRegularOfDegree_eightRegularGraph,
    not_almostRegularMatchingProperty_eightRegularGraph⟩

/-! ### The `(2 * r)`-Regular Family `F_{2r}` -/

/-- Vertex type of the `(3 * r + 3)`-vertex `(2 * r)`-regular multigraph `F_{2r}`: `3` hub vertices
`Sum.inl c` (`x = 0`, `y = 1`, `z = 2`) and `r` triangles `Sum.inr (i, k)`. -/
abbrev EvenRegularVert (r : ℕ) : Type := Fin 3 ⊕ (Fin r × Fin 3)

/-- Edge type of the `(2 * r)`-regular multigraph `evenRegularGraph r`. -/
inductive EvenRegularEdge (r : ℕ) : Type
  /-- Spoke edge connecting hub `Sum.inl 0` (`x`) to `Sum.inr (i, 0)` (`v_1^{(i)}`). -/
  | spokeX0 (i : Fin r)
  /-- Spoke edge connecting hub `Sum.inl 0` (`x`) to `Sum.inr (i, 1)` (`v_2^{(i)}`). -/
  | spokeX1 (i : Fin r)
  /-- Spoke edge connecting hub `Sum.inl 1` (`y`) to `Sum.inr (i, 0)` (`v_1^{(i)}`). -/
  | spokeY0 (i : Fin r)
  /-- Spoke edge connecting hub `Sum.inl 1` (`y`) to `Sum.inr (i, 2)` (`v_3^{(i)}`). -/
  | spokeY2 (i : Fin r)
  /-- Spoke edge connecting hub `Sum.inl 2` (`z`) to `Sum.inr (i, 1)` (`v_2^{(i)}`). -/
  | spokeZ1 (i : Fin r)
  /-- Spoke edge connecting hub `Sum.inl 2` (`z`) to `Sum.inr (i, 2)` (`v_3^{(i)}`). -/
  | spokeZ2 (i : Fin r)
  /-- One of `r - 1` parallel edges between `Sum.inr (i, 0)` and `Sum.inr (i, 1)`. -/
  | tri01 (i : Fin r) (m : Fin (r - 1))
  /-- One of `r - 1` parallel edges between `Sum.inr (i, 1)` and `Sum.inr (i, 2)`. -/
  | tri12 (i : Fin r) (m : Fin (r - 1))
  /-- One of `r - 1` parallel edges between `Sum.inr (i, 2)` and `Sum.inr (i, 0)`. -/
  | tri20 (i : Fin r) (m : Fin (r - 1))
  deriving DecidableEq

private def evenRegularEdgeEquiv (r : ℕ) :
    EvenRegularEdge r ≃
      ((Fin r ⊕ Fin r) ⊕ (Fin r ⊕ Fin r) ⊕ (Fin r ⊕ Fin r)) ⊕
        ((Fin r × Fin (r - 1)) ⊕ (Fin r × Fin (r - 1)) ⊕ (Fin r × Fin (r - 1))) where
  toFun
    | .spokeX0 i => .inl (.inl (.inl i))
    | .spokeX1 i => .inl (.inl (.inr i))
    | .spokeY0 i => .inl (.inr (.inl (.inl i)))
    | .spokeY2 i => .inl (.inr (.inl (.inr i)))
    | .spokeZ1 i => .inl (.inr (.inr (.inl i)))
    | .spokeZ2 i => .inl (.inr (.inr (.inr i)))
    | .tri01 i m => .inr (.inl (i, m))
    | .tri12 i m => .inr (.inr (.inl (i, m)))
    | .tri20 i m => .inr (.inr (.inr (i, m)))
  invFun
    | .inl (.inl (.inl i)) => .spokeX0 i
    | .inl (.inl (.inr i)) => .spokeX1 i
    | .inl (.inr (.inl (.inl i))) => .spokeY0 i
    | .inl (.inr (.inl (.inr i))) => .spokeY2 i
    | .inl (.inr (.inr (.inl i))) => .spokeZ1 i
    | .inl (.inr (.inr (.inr i))) => .spokeZ2 i
    | .inr (.inl (i, m)) => .tri01 i m
    | .inr (.inr (.inl (i, m))) => .tri12 i m
    | .inr (.inr (.inr (i, m))) => .tri20 i m
  left_inv e := by cases e <;> rfl
  right_inv x := by
    rcases x with ((_ | _) | (_ | _) | (_ | _)) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- `EvenRegularEdge r` is finite for every `r : ℕ`. -/
instance instFiniteEvenRegularEdge (r : ℕ) : Finite (EvenRegularEdge r) :=
  Finite.of_equiv _ (evenRegularEdgeEquiv r).symm

/-- Ordered pair of endpoint vertices of an edge in `evenRegularGraph r`. -/
def evenRegularEnds {r : ℕ} (e : EvenRegularEdge r) : EvenRegularVert r × EvenRegularVert r :=
  match e with
  | .spokeX0 i => (.inl 0, .inr (i, 0))
  | .spokeX1 i => (.inl 0, .inr (i, 1))
  | .spokeY0 i => (.inl 1, .inr (i, 0))
  | .spokeY2 i => (.inl 1, .inr (i, 2))
  | .spokeZ1 i => (.inl 2, .inr (i, 1))
  | .spokeZ2 i => (.inl 2, .inr (i, 2))
  | .tri01 i _ => (.inr (i, 0), .inr (i, 1))
  | .tri12 i _ => (.inr (i, 1), .inr (i, 2))
  | .tri20 i _ => (.inr (i, 2), .inr (i, 0))

/-- Endpoint pair of `spokeX0 i`. -/
@[simp, grind =]
theorem evenRegularEnds_spokeX0 {r : ℕ} (i : Fin r) :
    evenRegularEnds (.spokeX0 i) = (.inl 0, .inr (i, 0)) := (rfl)

/-- Endpoint pair of `spokeX1 i`. -/
@[simp, grind =]
theorem evenRegularEnds_spokeX1 {r : ℕ} (i : Fin r) :
    evenRegularEnds (.spokeX1 i) = (.inl 0, .inr (i, 1)) := (rfl)

/-- Endpoint pair of `spokeY0 i`. -/
@[simp, grind =]
theorem evenRegularEnds_spokeY0 {r : ℕ} (i : Fin r) :
    evenRegularEnds (.spokeY0 i) = (.inl 1, .inr (i, 0)) := (rfl)

/-- Endpoint pair of `spokeY2 i`. -/
@[simp, grind =]
theorem evenRegularEnds_spokeY2 {r : ℕ} (i : Fin r) :
    evenRegularEnds (.spokeY2 i) = (.inl 1, .inr (i, 2)) := (rfl)

/-- Endpoint pair of `spokeZ1 i`. -/
@[simp, grind =]
theorem evenRegularEnds_spokeZ1 {r : ℕ} (i : Fin r) :
    evenRegularEnds (.spokeZ1 i) = (.inl 2, .inr (i, 1)) := (rfl)

/-- Endpoint pair of `spokeZ2 i`. -/
@[simp, grind =]
theorem evenRegularEnds_spokeZ2 {r : ℕ} (i : Fin r) :
    evenRegularEnds (.spokeZ2 i) = (.inl 2, .inr (i, 2)) := (rfl)

/-- Endpoint pair of `tri01 i m`. -/
@[simp, grind =]
theorem evenRegularEnds_tri01 {r : ℕ} (i : Fin r) (m : Fin (r - 1)) :
    evenRegularEnds (.tri01 i m) = (.inr (i, 0), .inr (i, 1)) := (rfl)

/-- Endpoint pair of `tri12 i m`. -/
@[simp, grind =]
theorem evenRegularEnds_tri12 {r : ℕ} (i : Fin r) (m : Fin (r - 1)) :
    evenRegularEnds (.tri12 i m) = (.inr (i, 1), .inr (i, 2)) := (rfl)

/-- Endpoint pair of `tri20 i m`. -/
@[simp, grind =]
theorem evenRegularEnds_tri20 {r : ℕ} (i : Fin r) (m : Fin (r - 1)) :
    evenRegularEnds (.tri20 i m) = (.inr (i, 2), .inr (i, 0)) := (rfl)

private theorem evenRegularEnds_fst_ne_snd {r : ℕ} (e : EvenRegularEdge r) :
    (evenRegularEnds e).1 ≠ (evenRegularEnds e).2 := by
  cases e <;> intro h <;> cases h

/-- The `(3 * r + 3)`-vertex multigraph `F_{2r}` on `3` hub vertices and `r` triangles,
`(2 * r)`-regular whenever `1 ≤ r`. -/
def evenRegularGraph (r : ℕ) : Graph (EvenRegularVert r) (EvenRegularEdge r) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := s(u, v) = s((evenRegularEnds e).1, (evenRegularEnds e).2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := eq_or_eq_of_sym2_eq h h'
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(evenRegularEnds e).1, (evenRegularEnds e).2, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `evenRegularGraph r` is `Set.univ`. -/
@[simp, grind =]
theorem evenRegularGraph_vertexSet (r : ℕ) : V(evenRegularGraph r) = Set.univ := (rfl)

/-- The edge set of `evenRegularGraph r` is `Set.univ`. -/
@[simp, grind =]
theorem evenRegularGraph_edgeSet (r : ℕ) : E(evenRegularGraph r) = Set.univ := (rfl)

/-- Link characterization for `evenRegularGraph r`. -/
@[simp, grind =]
theorem evenRegularGraph_isLink {r : ℕ} (e : EvenRegularEdge r) (u v : EvenRegularVert r) :
    (evenRegularGraph r).IsLink e u v ↔
      s(u, v) = s((evenRegularEnds e).1, (evenRegularEnds e).2) :=
  Iff.rfl

/-- Incidence characterization for `evenRegularGraph r`. -/
@[simp, grind =]
theorem evenRegularGraph_inc_iff {r : ℕ} (e : EvenRegularEdge r) (x : EvenRegularVert r) :
    (evenRegularGraph r).Inc e x ↔ x = (evenRegularEnds e).1 ∨ x = (evenRegularEnds e).2 :=
  inc_sym2_iff

/-- Adjacency characterization for `evenRegularGraph r`. -/
theorem evenRegularGraph_adj_iff {r : ℕ} (u v : EvenRegularVert r) :
    (evenRegularGraph r).Adj u v ↔
      ∃ e : EvenRegularEdge r, s(u, v) = s((evenRegularEnds e).1, (evenRegularEnds e).2) :=
  Iff.rfl

/-- `evenRegularGraph r` has `3 * r + 3` vertices. -/
theorem ncard_vertexSet_evenRegularGraph (r : ℕ) : V(evenRegularGraph r).ncard = 3 * r + 3 := by
  rw [evenRegularGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- `evenRegularGraph r` is loopless for every `r : ℕ`. -/
theorem evenRegularGraph_loopless (r : ℕ) : (evenRegularGraph r).Loopless where
  not_isLoopAt e _ h := not_isLoop_sym2 (evenRegularEnds_fst_ne_snd e) h

/-- `evenRegularGraph r` is loopless as a typeclass instance. -/
instance instLooplessEvenRegularGraph (r : ℕ) : (evenRegularGraph r).Loopless :=
  evenRegularGraph_loopless r

private theorem incidenceCount_evenRegularGraph_inl (r : ℕ) (c : Fin 3) :
    (evenRegularGraph r).incidenceCount (.inl c) = 2 * r := by
  fin_cases c
  · refine incidenceCount_two_fin EvenRegularEdge.spokeX0 EvenRegularEdge.spokeX1
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h)
      (fun _ ↦ by simp) (fun _ ↦ by simp) fun e he ↦ ?_
    rw [Graph.mem_incidenceSet, evenRegularGraph_inc_iff] at he
    cases e with
    | spokeX0 i => exact .inl ⟨i, rfl⟩
    | spokeX1 i => exact .inr ⟨i, rfl⟩
    | spokeY0 _ | spokeY2 _ | spokeZ1 _ | spokeZ2 _ | tri01 _ _ | tri12 _ _ | tri20 _ _ =>
      rcases he with h | h <;> cases h
  · refine incidenceCount_two_fin EvenRegularEdge.spokeY0 EvenRegularEdge.spokeY2
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h)
      (fun _ ↦ by simp) (fun _ ↦ by simp) fun e he ↦ ?_
    rw [Graph.mem_incidenceSet, evenRegularGraph_inc_iff] at he
    cases e with
    | spokeY0 i => exact .inl ⟨i, rfl⟩
    | spokeY2 i => exact .inr ⟨i, rfl⟩
    | spokeX0 _ | spokeX1 _ | spokeZ1 _ | spokeZ2 _ | tri01 _ _ | tri12 _ _ | tri20 _ _ =>
      rcases he with h | h <;> cases h
  · refine incidenceCount_two_fin EvenRegularEdge.spokeZ1 EvenRegularEdge.spokeZ2
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h)
      (fun _ ↦ by simp) (fun _ ↦ by simp) fun e he ↦ ?_
    rw [Graph.mem_incidenceSet, evenRegularGraph_inc_iff] at he
    cases e with
    | spokeZ1 i => exact .inl ⟨i, rfl⟩
    | spokeZ2 i => exact .inr ⟨i, rfl⟩
    | spokeX0 _ | spokeX1 _ | spokeY0 _ | spokeY2 _ | tri01 _ _ | tri12 _ _ | tri20 _ _ =>
      rcases he with h | h <;> cases h

private theorem incidenceCount_evenRegularGraph_inr {r : ℕ} (hr : 1 ≤ r) (i : Fin r) (k : Fin 3) :
    (evenRegularGraph r).incidenceCount (.inr (i, k)) = 2 * r := by
  fin_cases k
  · let f : Unit ⊕ Unit ⊕ Fin (r - 1) ⊕ Fin (r - 1) → EvenRegularEdge r
      | .inl () => .spokeX0 i
      | .inr (.inl ()) => .spokeY0 i
      | .inr (.inr (.inl m)) => .tri01 i m
      | .inr (.inr (.inr m)) => .tri20 i m
    have hinj : Function.Injective f := fun a b h ↦ by
      rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> cases h <;> rfl
    have hmem : ∀ z, f z ∈ (evenRegularGraph r).incidenceSet (.inr (i, 0)) := fun z ↦ by
      rcases z with _ | _ | _ | _ <;> simp [f]
    refine Eq.trans (incidenceCount_four_sum f hinj hmem fun e he ↦ ?_) (by omega)
    rw [Graph.mem_incidenceSet, evenRegularGraph_inc_iff] at he
    cases e with
    | spokeX0 j => rcases he with h | h <;> cases h; exact ⟨.inl (), rfl⟩
    | spokeY0 j => rcases he with h | h <;> cases h; exact ⟨.inr (.inl ()), rfl⟩
    | tri01 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inl m)), rfl⟩
    | tri20 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inr m)), rfl⟩
    | spokeX1 _ | spokeY2 _ | spokeZ1 _ | spokeZ2 _ | tri12 _ _ =>
      rcases he with h | h <;> cases h
  · let f : Unit ⊕ Unit ⊕ Fin (r - 1) ⊕ Fin (r - 1) → EvenRegularEdge r
      | .inl () => .spokeX1 i
      | .inr (.inl ()) => .spokeZ1 i
      | .inr (.inr (.inl m)) => .tri01 i m
      | .inr (.inr (.inr m)) => .tri12 i m
    have hinj : Function.Injective f := fun a b h ↦ by
      rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> cases h <;> rfl
    have hmem : ∀ z, f z ∈ (evenRegularGraph r).incidenceSet (.inr (i, 1)) := fun z ↦ by
      rcases z with _ | _ | _ | _ <;> simp [f]
    refine Eq.trans (incidenceCount_four_sum f hinj hmem fun e he ↦ ?_) (by omega)
    rw [Graph.mem_incidenceSet, evenRegularGraph_inc_iff] at he
    cases e with
    | spokeX1 j => rcases he with h | h <;> cases h; exact ⟨.inl (), rfl⟩
    | spokeZ1 j => rcases he with h | h <;> cases h; exact ⟨.inr (.inl ()), rfl⟩
    | tri01 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inl m)), rfl⟩
    | tri12 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inr m)), rfl⟩
    | spokeX0 _ | spokeY0 _ | spokeY2 _ | spokeZ2 _ | tri20 _ _ =>
      rcases he with h | h <;> cases h
  · let f : Unit ⊕ Unit ⊕ Fin (r - 1) ⊕ Fin (r - 1) → EvenRegularEdge r
      | .inl () => .spokeY2 i
      | .inr (.inl ()) => .spokeZ2 i
      | .inr (.inr (.inl m)) => .tri12 i m
      | .inr (.inr (.inr m)) => .tri20 i m
    have hinj : Function.Injective f := fun a b h ↦ by
      rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> cases h <;> rfl
    have hmem : ∀ z, f z ∈ (evenRegularGraph r).incidenceSet (.inr (i, 2)) := fun z ↦ by
      rcases z with _ | _ | _ | _ <;> simp [f]
    refine Eq.trans (incidenceCount_four_sum f hinj hmem fun e he ↦ ?_) (by omega)
    rw [Graph.mem_incidenceSet, evenRegularGraph_inc_iff] at he
    cases e with
    | spokeY2 j => rcases he with h | h <;> cases h; exact ⟨.inl (), rfl⟩
    | spokeZ2 j => rcases he with h | h <;> cases h; exact ⟨.inr (.inl ()), rfl⟩
    | tri12 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inl m)), rfl⟩
    | tri20 j m => rcases he with h | h <;> cases h; exact ⟨.inr (.inr (.inr m)), rfl⟩
    | spokeX0 _ | spokeX1 _ | spokeY0 _ | spokeZ1 _ | tri01 _ _ =>
      rcases he with h | h <;> cases h

/-- For `1 ≤ r`, `evenRegularGraph r` is `(2 * r)`-regular. -/
theorem isRegularOfDegree_evenRegularGraph {r : ℕ} (hr : 1 ≤ r) :
    (evenRegularGraph r).IsRegularOfDegree (2 * r) := by
  rw [(evenRegularGraph r).isRegularOfDegree_iff_incidenceCount_eq
    (fun x _ ↦ (evenRegularGraph r).finite_incidenceSet x)]
  intro x _
  rcases x with c | ⟨i, k⟩
  · exact incidenceCount_evenRegularGraph_inl r c
  · exact incidenceCount_evenRegularGraph_inr hr i k

/-- For `1 ≤ r`, the maximum degree of `evenRegularGraph r` is `2 * r`. -/
theorem maxDegree_evenRegularGraph {r : ℕ} (hr : 1 ≤ r) :
    maxDegree (evenRegularGraph r) = 2 * r :=
  maxDegree_eq_of_isRegularOfDegree ⟨.inl 0, Set.mem_univ _⟩
    (isRegularOfDegree_evenRegularGraph hr)

/-- For `1 ≤ r`, the minimum degree of `evenRegularGraph r` is `2 * r`. -/
theorem minDegree_evenRegularGraph {r : ℕ} (hr : 1 ≤ r) :
    minDegree (evenRegularGraph r) = 2 * r :=
  minDegree_eq_of_isRegularOfDegree ⟨.inl 0, Set.mem_univ _⟩
    (isRegularOfDegree_evenRegularGraph hr)

/-- For `3 ≤ r`, `evenRegularGraph r` is a hub-and-triangles graph with `3` hubs and `r`
triangles. -/
theorem isHubTriangleGraph_evenRegularGraph {r : ℕ} (hr : 3 ≤ r) :
    IsHubTriangleGraph (evenRegularGraph r) := by
  refine IsHubTriangleGraph.mk (evenRegularGraph_vertexSet r)
    (evenRegularGraph_loopless r) ?_ ?_ ?_ ?_
  · intro e x y h
    rw [evenRegularGraph_isLink] at h
    cases e <;> exact not_sym2_inl_inl_of_inr h
  · intro e i j a b hij h
    rw [evenRegularGraph_isLink] at h
    cases e <;>
      first
      | exact not_sym2_inr_inr_of_inl h
      | exact not_sym2_inr_inr_of_same_tri hij h
  · intro i a b hab
    let m₀ : Fin (r - 1) := ⟨0, by omega⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨.tri01 i m₀, rfl⟩
    · exact ⟨.tri20 i m₀, Sym2.eq_swap⟩
    · exact ⟨.tri01 i m₀, Sym2.eq_swap⟩
    · exact absurd rfl hab
    · exact ⟨.tri12 i m₀, rfl⟩
    · exact ⟨.tri20 i m₀, rfl⟩
    · exact ⟨.tri12 i m₀, Sym2.eq_swap⟩
    · exact absurd rfl hab
  · let emb : Fin 3 ↪ Fin r :=
      ⟨fun c ↦ ⟨c.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    let col : Fin 3 → Fin 3
      | 0 => 0
      | 1 => 2
      | 2 => 1
    refine ⟨emb, col, fun c ↦ ?_⟩
    fin_cases c
    · exact ⟨.spokeX0 (emb 0), rfl⟩
    · exact ⟨.spokeY2 (emb 1), rfl⟩
    · exact ⟨.spokeZ1 (emb 2), rfl⟩

/-- For `3 ≤ r`, every maximum matching of `evenRegularGraph r` leaves exactly `r - 3`
unsaturated vertices. -/
theorem ncard_unsaturatedVerts_evenRegularGraph {r : ℕ} (hr : 3 ≤ r)
    {M : Set E(evenRegularGraph r)} (hM : IsMaximumMatching (evenRegularGraph r) M) :
    (unsaturatedVerts (evenRegularGraph r) M).ncard = r - 3 := by
  simpa using (isHubTriangleGraph_evenRegularGraph hr).ncard_unsaturatedVerts_eq hM

/-- For `4 ≤ r`, `evenRegularGraph r` has no perfect matching. -/
theorem not_isPerfectMatching_evenRegularGraph {r : ℕ} (hr : 4 ≤ r)
    (M : Set E(evenRegularGraph r)) :
    ¬ (evenRegularGraph r).IsPerfectMatching M := by
  intro hPM
  have hM : (evenRegularGraph r).IsMatching M := (Graph.isPerfectMatching_def.mp hPM).1
  have hadd := ncard_unsaturatedVerts_add_two_mul hM
  have hemp := (unsaturatedVerts_eq_empty_iff_isPerfectMatching hM).mpr hPM
  have hle := (isHubTriangleGraph_evenRegularGraph (by omega)).ncard_isMatching_le hM
  rw [hemp, Set.ncard_empty, zero_add, ncard_vertexSet_evenRegularGraph] at hadd
  omega

/-- Any two triangle vertices `Sum.inr (i, k₀)` and `Sum.inr (j, k₁)` in `evenRegularGraph r`
have a common hub neighbor. -/
theorem hasCommonNeighbor_inr_evenRegularGraph {r : ℕ} (i j : Fin r) (k₀ k₁ : Fin 3) :
    HasCommonNeighbor (evenRegularGraph r) (.inr (i, k₀)) (.inr (j, k₁)) := by
  rw [hasCommonNeighbor_def]
  fin_cases k₀ <;> fin_cases k₁
  · exact ⟨.inl 0, ⟨.spokeX0 i, Sym2.eq_swap⟩, ⟨.spokeX0 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 0, ⟨.spokeX0 i, Sym2.eq_swap⟩, ⟨.spokeX1 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 1, ⟨.spokeY0 i, Sym2.eq_swap⟩, ⟨.spokeY2 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 0, ⟨.spokeX1 i, Sym2.eq_swap⟩, ⟨.spokeX0 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 0, ⟨.spokeX1 i, Sym2.eq_swap⟩, ⟨.spokeX1 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 2, ⟨.spokeZ1 i, Sym2.eq_swap⟩, ⟨.spokeZ2 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 1, ⟨.spokeY2 i, Sym2.eq_swap⟩, ⟨.spokeY0 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 2, ⟨.spokeZ2 i, Sym2.eq_swap⟩, ⟨.spokeZ1 j, Sym2.eq_swap⟩⟩
  · exact ⟨.inl 1, ⟨.spokeY2 i, Sym2.eq_swap⟩, ⟨.spokeY2 j, Sym2.eq_swap⟩⟩

/-- For `5 ≤ r`, every maximum matching of `evenRegularGraph r` satisfies
`AllUnsaturatedShareCommonNeighbor`. -/
theorem allUnsaturatedShareCommonNeighbor_evenRegularGraph {r : ℕ} (hr : 5 ≤ r)
    {M : Set E(evenRegularGraph r)} (hM : IsMaximumMatching (evenRegularGraph r) M) :
    AllUnsaturatedShareCommonNeighbor (evenRegularGraph r) M := by
  have hhub := isHubTriangleGraph_evenRegularGraph (by omega : 3 ≤ r)
  rw [allUnsaturatedShareCommonNeighbor_def]
  refine ⟨?_, fun u hu v hv _ ↦ ?_⟩
  · let U := (Set.toFinite (unsaturatedVerts (evenRegularGraph r) M)).toFinset
    have hlt : 1 < U.card := by
      have hcard : U.card = (unsaturatedVerts (evenRegularGraph r) M).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hcard, ncard_unsaturatedVerts_evenRegularGraph (by omega) hM]
      omega
    obtain ⟨u, huU, v, hvU, huv⟩ := Finset.one_lt_card.mp hlt
    exact ⟨u, (Set.Finite.mem_toFinset _).mp huU, v, (Set.Finite.mem_toFinset _).mp hvU, huv⟩
  · obtain ⟨i, k₀, rfl⟩ := hhub.exists_inr_of_mem_unsaturatedVerts hM hu
    obtain ⟨j, k₁, rfl⟩ := hhub.exists_inr_of_mem_unsaturatedVerts hM hv
    exact hasCommonNeighbor_inr_evenRegularGraph i j k₀ k₁

/-- For `5 ≤ r`, `evenRegularGraph r` fails `AlmostRegularMatchingProperty`. -/
theorem not_almostRegularMatchingProperty_evenRegularGraph {r : ℕ} (hr : 5 ≤ r) :
    ¬ AlmostRegularMatchingProperty (evenRegularGraph r) :=
  not_almostRegularMatchingProperty_of_forall_allUnsaturatedShareCommonNeighbor
    fun _ hM ↦ allUnsaturatedShareCommonNeighbor_evenRegularGraph hr hM

/-- For every `r ≥ 5`, there exists a finite loopless nonempty `(2 * r)`-regular multigraph in
which every maximum matching leaves at least two unsaturated vertices and every pair of distinct
unsaturated vertices shares a common neighbor. -/
theorem exists_even_regular_allUnsaturatedShareCommonNeighbor {r : ℕ} (hr : 5 ≤ r) :
    ∃ (G : Graph (EvenRegularVert r) (EvenRegularEdge r)),
      G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ V(G).Nonempty ∧
        G.IsRegularOfDegree (2 * r) ∧
        (∀ M : Set E(G), IsMaximumMatching G M → AllUnsaturatedShareCommonNeighbor G M) :=
  ⟨evenRegularGraph r, evenRegularGraph_loopless r, inferInstance, inferInstance,
    ⟨.inl 0, Set.mem_univ _⟩, isRegularOfDegree_evenRegularGraph (by omega),
    fun _ hM ↦ allUnsaturatedShareCommonNeighbor_evenRegularGraph hr hM⟩

end Papers.arxiv_1202_0681

end

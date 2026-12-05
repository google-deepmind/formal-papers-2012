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

import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_1203_2543.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Complexity Problem Definitions and `NP` / `coNP` Membership

This module defines the decision problems of Section 2 and Section 6 of Macêdo Filho, Dantas,
Machado, and de Figueiredo (`arXiv:1203.2543`, `main.tex`) over
`Cslib.Complexity` (`CslibFrontier`), together with their polynomial-time certificate verifiers:

* **Problem 2.1 (`prob:confinamentobicliquemaximal`, `main.tex:209-220`)**:
  `BicliqueContainment` and its `{C_4, K_4}`-free restriction `C4K4FreeBicliqueContainment`,
  proved in `NP` (`bicliqueContainment_mem_NP`, `c4k4FreeBicliqueContainment_mem_NP`).
* **Colouring Verification (`cor:checkbicliquecolouring`, `main.tex:343-347, 1070-1073`)**:
  `BicliqueColoringCheck`, `StarColoringCheck`, and their `{C_4, K_4}`-free restrictions
  `C4K4FreeBicliqueColoringCheck` and `C4K4FreeStarColoringCheck`, proved in `coNP`
  (`bicliqueColoringCheck_mem_coNP`, `c4k4FreeBicliqueColoringCheck_mem_coNP`).
-/

namespace Papers.arxiv_1203_2543

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

section ProblemDefinitions

/-- An instance `(graph, subset)` of **Biclique Containment**
(`prob:confinamentobicliquemaximal`, `main.tex:209-220`). -/
@[ext]
structure BicliqueContainmentInstance where
  /-- The input graph `G = (V, E)`. -/
  graph : Graph
  /-- The target vertex subset `V'`. -/
  subset : List ℕ
  deriving DecidableEq, Inhabited

noncomputable instance : Repr BicliqueContainmentInstance where
  reprPrec x p := Repr.addAppParen
    (Std.Format.text "BicliqueContainmentInstance.mk " ++ repr x.graph ++
      Std.Format.text " " ++ repr x.subset) p

/-- Binary encoding of `BicliqueContainmentInstance` as a framed `(encGraph, encList encNat)`
pair. -/
def encBicliqueContainmentInstance : BicliqueContainmentInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encGraph (encList encNat) (x.graph, x.subset),
   fun a b h ↦ by
     have h' := (encPair encGraph (encList encNat)).injective h
     cases a; cases b; cases h'; rfl⟩

/-- **Problem 2.1 (`prob:confinamentobicliquemaximal`, `main.tex:209-220`)**:
Does `G` contain a biclique `B` with `B ⊆ V'`? -/
def BicliqueContainment : Set BicliqueContainmentInstance :=
  {x | ∃ B : Set {v // v ∈ x.graph.vertices},
    IsBiclique x.graph.induced B ∧ ∀ v ∈ B, v.val ∈ x.subset}

/-- Unfolding lemma for `BicliqueContainment`. -/
theorem mem_bicliqueContainment_iff {x : BicliqueContainmentInstance} :
    x ∈ BicliqueContainment ↔
      ∃ B : Set {v // v ∈ x.graph.vertices},
        IsBiclique x.graph.induced B ∧ ∀ v ∈ B, v.val ∈ x.subset :=
  Iff.rfl

/-- `{C_4, K_4}`-free instances of **Biclique Containment**. -/
abbrev C4K4FreeBicliqueContainmentInstance :=
  {x : BicliqueContainmentInstance // IsC4K4Free x.graph.induced}

/-- Induced binary encoding on `{C_4, K_4}`-free instances of **Biclique Containment**. -/
def encC4K4FreeBicliqueContainmentInstance : C4K4FreeBicliqueContainmentInstance ↪ List Bool :=
  (Function.Embedding.subtype _).trans encBicliqueContainmentInstance

/-- Unfolding lemma for `encC4K4FreeBicliqueContainmentInstance`. -/
theorem encC4K4FreeBicliqueContainmentInstance_apply (x : C4K4FreeBicliqueContainmentInstance) :
    encC4K4FreeBicliqueContainmentInstance x = encBicliqueContainmentInstance x.val := by
  rfl

/-- **Biclique Containment** restricted to `{C_4, K_4}`-free graphs
(`thm:bicliquecoloracaoinvalidanpcompleto`, `main.tex:226-230`). -/
def C4K4FreeBicliqueContainment : Set C4K4FreeBicliqueContainmentInstance :=
  {x | x.val ∈ BicliqueContainment}

/-- Unfolding lemma for `C4K4FreeBicliqueContainment`. -/
theorem mem_c4k4FreeBicliqueContainment_iff {x : C4K4FreeBicliqueContainmentInstance} :
    x ∈ C4K4FreeBicliqueContainment ↔ x.val ∈ BicliqueContainment :=
  Iff.rfl

/-- An instance `(graph, colors)` for checking whether a given vertex colouring is a
biclique-colouring or star-colouring
(`cor:checkbicliquecolouring`, `main.tex:343-347, 1070-1073`). -/
@[ext]
structure GraphColoringInstance where
  /-- The input graph `G = (V, E)`. -/
  graph : Graph
  /-- Colour table indexed by the first occurrence of each vertex in `graph.vertices`. -/
  colors : List ℕ
  deriving DecidableEq, Inhabited

noncomputable instance : Repr GraphColoringInstance where
  reprPrec x p := Repr.addAppParen
    (Std.Format.text "GraphColoringInstance.mk " ++ repr x.graph ++
      Std.Format.text " " ++ repr x.colors) p

/-- Binary encoding of `GraphColoringInstance` as a framed `(encGraph, encList encNat)` pair. -/
def encGraphColoringInstance : GraphColoringInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encGraph (encList encNat) (x.graph, x.colors),
   fun a b h ↦ by
     have h' := (encPair encGraph (encList encNat)).injective h
     cases a; cases b; cases h'; rfl⟩

/-- Colour assigned to a declared vertex `v` by `x.colors` at its first occurrence in
`x.graph.vertices` (default `0`). -/
noncomputable def GraphColoringInstance.colorOf (x : GraphColoringInstance)
    (v : {v // v ∈ x.graph.vertices}) : ℕ :=
  x.colors.getD (x.graph.vertices.idxOf v.val) 0

/-- Unfolding lemma for `GraphColoringInstance.colorOf`. -/
theorem GraphColoringInstance.colorOf_eq (x : GraphColoringInstance)
    (v : {v // v ∈ x.graph.vertices}) :
    x.colorOf v = x.colors.getD (x.graph.vertices.idxOf v.val) 0 := by
  rfl

/-- **Biclique-Colouring Verification** (`cor:checkbicliquecolouring`, `main.tex:343-347`):
is the given vertex colouring `x.colorOf` a biclique-colouring of `x.graph.induced`? -/
def BicliqueColoringCheck : Set GraphColoringInstance :=
  {x | IsBicliqueColoring x.graph.induced x.colorOf}

/-- Unfolding lemma for `BicliqueColoringCheck`. -/
theorem mem_bicliqueColoringCheck_iff {x : GraphColoringInstance} :
    x ∈ BicliqueColoringCheck ↔ IsBicliqueColoring x.graph.induced x.colorOf :=
  Iff.rfl

/-- **Star-Colouring Verification** (`main.tex:1070-1073`):
is the given vertex colouring `x.colorOf` a star-colouring of `x.graph.induced`? -/
def StarColoringCheck : Set GraphColoringInstance :=
  {x | IsStarColoring x.graph.induced x.colorOf}

/-- Unfolding lemma for `StarColoringCheck`. -/
theorem mem_starColoringCheck_iff {x : GraphColoringInstance} :
    x ∈ StarColoringCheck ↔ IsStarColoring x.graph.induced x.colorOf :=
  Iff.rfl

/-- `{C_4, K_4}`-free instances for colouring verification. -/
abbrev C4K4FreeColoringInstance :=
  {x : GraphColoringInstance // IsC4K4Free x.graph.induced}

/-- Induced binary encoding on `{C_4, K_4}`-free colouring verification instances. -/
def encC4K4FreeColoringInstance : C4K4FreeColoringInstance ↪ List Bool :=
  (Function.Embedding.subtype _).trans encGraphColoringInstance

/-- Unfolding lemma for `encC4K4FreeColoringInstance`. -/
theorem encC4K4FreeColoringInstance_apply (x : C4K4FreeColoringInstance) :
    encC4K4FreeColoringInstance x = encGraphColoringInstance x.val := by
  rfl

/-- **Biclique-Colouring Verification** restricted to `{C_4, K_4}`-free graphs. -/
def C4K4FreeBicliqueColoringCheck : Set C4K4FreeColoringInstance :=
  {x | x.val ∈ BicliqueColoringCheck}

/-- Unfolding lemma for `C4K4FreeBicliqueColoringCheck`. -/
theorem mem_c4k4FreeBicliqueColoringCheck_iff {x : C4K4FreeColoringInstance} :
    x ∈ C4K4FreeBicliqueColoringCheck ↔ x.val ∈ BicliqueColoringCheck :=
  Iff.rfl

/-- **Star-Colouring Verification** restricted to `{C_4, K_4}`-free graphs. -/
def C4K4FreeStarColoringCheck : Set C4K4FreeColoringInstance :=
  {x | x.val ∈ StarColoringCheck}

/-- Unfolding lemma for `C4K4FreeStarColoringCheck`. -/
theorem mem_c4k4FreeStarColoringCheck_iff {x : C4K4FreeColoringInstance} :
    x ∈ C4K4FreeStarColoringCheck ↔ x.val ∈ StarColoringCheck :=
  Iff.rfl

end ProblemDefinitions

section PolyTimeStructureHelpers

/-- Extracting the graph component of a `BicliqueContainmentInstance` is polynomial-time. -/
theorem computableInPolyTime_bc_graph {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → BicliqueContainmentInstance}
    (hf : ComputableInPolyTime f enc encBicliqueContainmentInstance) :
    ComputableInPolyTime (fun c ↦ (f c).graph) enc encGraph := by
  have hto : ComputableInPolyTime (fun x : BicliqueContainmentInstance ↦ (x.graph, x.subset))
      encBicliqueContainmentInstance (encPair encGraph (encList encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  simpa only [Function.comp_def] using
    (ComputableInPolyTime.fst encGraph (encList encNat)).comp (hto.comp hf)

/-- Extracting the subset component of a `BicliqueContainmentInstance` is polynomial-time. -/
theorem computableInPolyTime_bc_subset {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → BicliqueContainmentInstance}
    (hf : ComputableInPolyTime f enc encBicliqueContainmentInstance) :
    ComputableInPolyTime (fun c ↦ (f c).subset) enc (encList encNat) := by
  have hto : ComputableInPolyTime (fun x : BicliqueContainmentInstance ↦ (x.graph, x.subset))
      encBicliqueContainmentInstance (encPair encGraph (encList encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  simpa only [Function.comp_def] using
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp (hto.comp hf)

/-- Constructing a `BicliqueContainmentInstance` from polynomial-time components is
polynomial-time. -/
theorem computableInPolyTime_bc_mk {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Graph} {s : γ → List ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime (fun c ↦ BicliqueContainmentInstance.mk (g c) (s c))
      enc encBicliqueContainmentInstance := by
  have hof : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦ BicliqueContainmentInstance.mk p.1 p.2)
      (encPair encGraph (encList encNat)) encBicliqueContainmentInstance :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  simpa only [Function.comp_def] using hof.comp (hg.prod hs)

/-- Extracting the graph component of a `GraphColoringInstance` is polynomial-time. -/
theorem computableInPolyTime_gc_graph {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → GraphColoringInstance}
    (hf : ComputableInPolyTime f enc encGraphColoringInstance) :
    ComputableInPolyTime (fun c ↦ (f c).graph) enc encGraph := by
  have hto : ComputableInPolyTime (fun x : GraphColoringInstance ↦ (x.graph, x.colors))
      encGraphColoringInstance (encPair encGraph (encList encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  simpa only [Function.comp_def] using
    (ComputableInPolyTime.fst encGraph (encList encNat)).comp (hto.comp hf)

/-- Extracting the colour list of a `GraphColoringInstance` is polynomial-time. -/
theorem computableInPolyTime_gc_colors {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → GraphColoringInstance}
    (hf : ComputableInPolyTime f enc encGraphColoringInstance) :
    ComputableInPolyTime (fun c ↦ (f c).colors) enc (encList encNat) := by
  have hto : ComputableInPolyTime (fun x : GraphColoringInstance ↦ (x.graph, x.colors))
      encGraphColoringInstance (encPair encGraph (encList encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  simpa only [Function.comp_def] using
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp (hto.comp hf)

/-- Constructing a `GraphColoringInstance` from polynomial-time components is
polynomial-time. -/
theorem computableInPolyTime_gc_mk {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Graph} {s : γ → List ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime (fun c ↦ GraphColoringInstance.mk (g c) (s c))
      enc encGraphColoringInstance := by
  have hof : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦ GraphColoringInstance.mk p.1 p.2)
      (encPair encGraph (encList encNat)) encGraphColoringInstance :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  simpa only [Function.comp_def] using hof.comp (hg.prod hs)

/-- Unpacks an `IsCompleteBipartiteSet` witness into explicit independent sides and cross edges. -/
theorem isCompleteBipartiteSet_parts {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsCompleteBipartiteSet G S) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬G.Adj u v) ∧
      (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) ∧
      A ∪ B = S := by
  obtain ⟨A, B, hAne, hBne, hdisj, hABeq, hadj⟩ := isCompleteBipartiteSet_iff.mp hS
  refine ⟨A, B, hAne, hBne, hdisj, ?_, ?_, ?_, hABeq⟩
  · intro u hu v hv huv
    rcases (hadj u (hABeq ▸ Or.inl hu) v (hABeq ▸ Or.inl hv)).mp huv with ⟨_, hvB⟩ | ⟨huB, _⟩
    · exact Set.disjoint_left.mp hdisj hv hvB
    · exact Set.disjoint_left.mp hdisj hu huB
  · intro u hu v hv huv
    rcases (hadj u (hABeq ▸ Or.inr hu) v (hABeq ▸ Or.inr hv)).mp huv with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact Set.disjoint_left.mp hdisj huA hu
    · exact Set.disjoint_left.mp hdisj hvA hv
  · intro u hu v hv
    exact (hadj u (hABeq ▸ Or.inl hu) v (hABeq ▸ Or.inr hv)).mpr (Or.inl ⟨hu, hv⟩)

end PolyTimeStructureHelpers

section NPMembership

private def taggedCandidates (G : Graph) : List (ℕ × Bool) :=
  G.vertices.flatMap fun v ↦ [(v, false), (v, true)]

private theorem mem_taggedCandidates_iff {G : Graph} {e : ℕ × Bool} :
    e ∈ taggedCandidates G ↔ e.1 ∈ G.vertices := by
  simp only [taggedCandidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, hv, rfl | rfl⟩ <;> exact hv
  · intro hv
    rcases e with ⟨v, s⟩
    cases s
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩

private theorem computableInPolyTime_taggedCandidates :
    ComputableInPolyTime taggedCandidates encGraph (encList (encPair encNat encBool)) := by
  unfold taggedCandidates
  fun_prop

/-- Executable biclique certificate verifier on a list of side-tagged vertices `(v, side)`. -/
private def checkBicliqueList (G : Graph) (l : List (ℕ × Bool)) : Bool :=
  l.any (fun e ↦ !e.2) &&
  l.any (fun e ↦ e.2) &&
  l.all (fun e₁ ↦ l.all (fun e₂ ↦
    if e₁.2 == e₂.2 then !G.adjBool e₁.1 e₂.1 else G.adjBool e₁.1 e₂.1)) &&
  G.vertices.all (fun w ↦
    l.any (fun e ↦ decide (e.1 = w)) ||
    (l.any (fun e ↦ if !e.2 then G.adjBool w e.1 else !G.adjBool w e.1) &&
     l.any (fun e ↦ if e.2 then G.adjBool w e.1 else !G.adjBool w e.1)))

private theorem computableInPolyTime_checkBicliqueList :
    ComputableInPolyTime (fun p : Graph × List (ℕ × Bool) ↦ checkBicliqueList p.1 p.2)
      (encPair encGraph (encList (encPair encNat encBool))) encBool := by
  unfold checkBicliqueList
  fun_prop

/-- Semantic predicate corresponding to `checkBicliqueList`: `S` encodes a valid bipartition
`(A, B)` of a biclique `A ∪ B` of `G.induced`. -/
private def IsTaggedBiclique (G : Graph) (S : Finset (ℕ × Bool)) : Prop :=
  let A : Set {v // v ∈ G.vertices} := {v | (v.val, false) ∈ S}
  let B : Set {v // v ∈ G.vertices} := {v | (v.val, true) ∈ S}
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ x ∈ A, ∀ y ∈ A, ¬G.induced.Adj x y) ∧
    (∀ x ∈ B, ∀ y ∈ B, ¬G.induced.Adj x y) ∧
    (∀ x ∈ A, ∀ y ∈ B, G.induced.Adj x y) ∧
    IsBiclique G.induced (A ∪ B)

private theorem checkBicliqueList_eq_true_iff (G : Graph) (l : List (ℕ × Bool))
    (hl : ∀ e ∈ l, e.1 ∈ G.vertices) :
    checkBicliqueList G l = true ↔ IsTaggedBiclique G l.toFinset := by
  set A : Set {v // v ∈ G.vertices} := {v | (v.val, false) ∈ l.toFinset}
  set B : Set {v // v ∈ G.vertices} := {v | (v.val, true) ∈ l.toFinset}
  have hmemA : ∀ v : {v // v ∈ G.vertices}, v ∈ A ↔ (v.val, false) ∈ l := fun _ ↦
    List.mem_toFinset
  have hmemB : ∀ v : {v // v ∈ G.vertices}, v ∈ B ↔ (v.val, true) ∈ l := fun _ ↦
    List.mem_toFinset
  simp only [checkBicliqueList, IsTaggedBiclique, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨a0, sa0⟩, ha0l, ha0s⟩, ⟨⟨b0, sb0⟩, hb0l, hb0s⟩⟩, hpair⟩, hmax⟩
    have ha0f : sa0 = false := by cases sa0 <;> simp_all
    subst ha0f
    have hb0t : sb0 = true := hb0s
    subst hb0t
    have hAne : A.Nonempty := ⟨⟨a0, hl _ ha0l⟩, (hmemA _).mpr ha0l⟩
    have hBne : B.Nonempty := ⟨⟨b0, hl _ hb0l⟩, (hmemB _).mpr hb0l⟩
    have hAB : ∀ x ∈ A, ∀ y ∈ B, G.induced.Adj x y := by
      intro x hx y hy
      have h := hpair (x.val, false) ((hmemA x).mp hx) (y.val, true) ((hmemB y).mp hy)
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Graph.adjBool_eq_true_iff] at h
      exact h
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      exact (hAB x hxA x hxB).ne rfl
    have hindA : ∀ x ∈ A, ∀ y ∈ A, ¬G.induced.Adj x y := by
      intro x hx y hy
      have h := hpair (x.val, false) ((hmemA x).mp hx) (y.val, false) ((hmemA y).mp hy)
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true',
        Graph.adjBool_eq_false_iff] at h
      exact h
    have hindB : ∀ x ∈ B, ∀ y ∈ B, ¬G.induced.Adj x y := by
      intro x hx y hy
      have h := hpair (x.val, true) ((hmemB x).mp hx) (y.val, true) ((hmemB y).mp hy)
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true',
        Graph.adjBool_eq_false_iff] at h
      exact h
    refine ⟨hAne, hBne, hdisj, hindA, hindB, hAB, ?_⟩
    rw [isBiclique_iff_no_extension hAne hBne hdisj hindA hindB hAB]
    intro w hw
    have hw_not_mem : ¬∃ e ∈ l, e.1 = w.val := by
      rintro ⟨⟨v, s⟩, he, rfl⟩
      cases s
      · exact hw (Or.inl ((hmemA _).mpr he))
      · exact hw (Or.inr ((hmemB _).mpr he))
    rcases hmax w.val w.2 with hfound | ⟨hAext, hBext⟩
    · exact absurd hfound hw_not_mem
    · constructor
      · rintro ⟨hwnA, hwB⟩
        obtain ⟨⟨v, s⟩, he, hcond⟩ := hAext
        cases s
        · simp only [Bool.not_false, ↓reduceIte, Graph.adjBool_eq_true_iff] at hcond
          exact hwnA ⟨v, hl _ he⟩ ((hmemA _).mpr he) hcond
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
            Graph.adjBool_eq_false_iff] at hcond
          exact hcond (hwB ⟨v, hl _ he⟩ ((hmemB _).mpr he))
      · rintro ⟨hwnB, hwA⟩
        obtain ⟨⟨v, s⟩, he, hcond⟩ := hBext
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
            Graph.adjBool_eq_false_iff] at hcond
          exact hcond (hwA ⟨v, hl _ he⟩ ((hmemA _).mpr he))
        · simp only [↓reduceIte, Graph.adjBool_eq_true_iff] at hcond
          exact hwnB ⟨v, hl _ he⟩ ((hmemB _).mpr he) hcond
  · rintro ⟨hAne, hBne, hdisj, hindA, hindB, hAB, hbic⟩
    rw [isBiclique_iff_no_extension hAne hBne hdisj hindA hindB hAB] at hbic
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0⟩ := hBne
    refine ⟨⟨⟨⟨(a0.val, false), (hmemA a0).mp ha0, rfl⟩,
      ⟨(b0.val, true), (hmemB b0).mp hb0, rfl⟩⟩, ?_⟩, ?_⟩
    · intro ⟨u, su⟩ hu ⟨v, sv⟩ hv
      cases su <;> cases sv
      · simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
        exact hindA ⟨u, hl _ hu⟩ ((hmemA _).mpr hu) ⟨v, hl _ hv⟩ ((hmemA _).mpr hv)
      · simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Graph.adjBool_eq_true_iff]
        exact hAB ⟨u, hl _ hu⟩ ((hmemA _).mpr hu) ⟨v, hl _ hv⟩ ((hmemB _).mpr hv)
      · simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, Graph.adjBool_eq_true_iff]
        exact (hAB ⟨v, hl _ hv⟩ ((hmemA _).mpr hv) ⟨u, hl _ hu⟩ ((hmemB _).mpr hu)).symm
      · simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
        exact hindB ⟨u, hl _ hu⟩ ((hmemB _).mpr hu) ⟨v, hl _ hv⟩ ((hmemB _).mpr hv)
    · intro w hw
      by_cases hmem : (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ A ∪ B
      · left
        rcases hmem with hA | hB
        · exact ⟨(w, false), (hmemA _).mp hA, rfl⟩
        · exact ⟨(w, true), (hmemB _).mp hB, rfl⟩
      · right
        obtain ⟨hnoA, hnoB⟩ := hbic ⟨w, hw⟩ hmem
        constructor
        · by_contra hno
          push Not at hno
          apply hnoA
          refine ⟨fun a ha hadj ↦ ?_, fun b hb ↦ ?_⟩
          · have h := hno (a.val, false) ((hmemA a).mp ha)
            simp only [Bool.not_false, ↓reduceIte] at h
            exact h ((G.adjBool_eq_true_iff w a.val).mpr hadj)
          · have h := hno (b.val, true) ((hmemB b).mp hb)
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_contra hnadj
            exact h (by rw [(G.adjBool_eq_false_iff w b.val).mpr hnadj]; rfl)
        · by_contra hno
          push Not at hno
          apply hnoB
          refine ⟨fun b hb hadj ↦ ?_, fun a ha ↦ ?_⟩
          · have h := hno (b.val, true) ((hmemB b).mp hb)
            simp only [↓reduceIte] at h
            exact h ((G.adjBool_eq_true_iff w b.val).mpr hadj)
          · have h := hno (a.val, false) ((hmemA a).mp ha)
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_contra hnadj
            exact h (by rw [(G.adjBool_eq_false_iff w a.val).mpr hnadj]; rfl)

private theorem exists_taggedBiclique_iff {G : Graph} {Q : Set {v // v ∈ G.vertices} → Prop} :
    (∃ B : Set {v // v ∈ G.vertices}, IsBiclique G.induced B ∧ Q B) ↔
      ∃ S : Finset (ℕ × Bool), (∀ e ∈ S, e ∈ taggedCandidates G) ∧
        IsTaggedBiclique G S ∧
        Q ({v | (v.val, false) ∈ S} ∪ {v | (v.val, true) ∈ S}) := by
  constructor
  · rintro ⟨K, hbic, hQ⟩
    obtain ⟨A, B, hAne, hBne, hdisj, hindA, hindB, hAB, hK⟩ :=
      isCompleteBipartiteSet_parts (isBiclique_iff.mp hbic).1
    classical
    let S : Finset (ℕ × Bool) := (taggedCandidates G).toFinset.filter fun e ↦
      ∃ h : e.1 ∈ G.vertices, if !e.2 then ⟨e.1, h⟩ ∈ A else ⟨e.1, h⟩ ∈ B
    have hA_eq : ({v : {v // v ∈ G.vertices} | (v.val, false) ∈ S} : Set _) = A := by
      ext ⟨v, hv⟩
      simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, List.mem_toFinset,
        mem_taggedCandidates_iff, Bool.not_false, ↓reduceIte]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hv, hv, h⟩⟩
    have hB_eq : ({v : {v // v ∈ G.vertices} | (v.val, true) ∈ S} : Set _) = B := by
      ext ⟨v, hv⟩
      simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, List.mem_toFinset,
        mem_taggedCandidates_iff, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hv, hv, h⟩⟩
    refine ⟨S, fun e he ↦ List.mem_toFinset.mp (Finset.mem_filter.mp he).1, ?_, ?_⟩
    · simp only [IsTaggedBiclique, hA_eq, hB_eq, hK]
      exact ⟨hAne, hBne, hdisj, hindA, hindB, hAB, hbic⟩
    · rwa [hA_eq, hB_eq, hK]
  · rintro ⟨S, _, htag, hQ⟩
    exact ⟨_, htag.2.2.2.2.2.2, hQ⟩

/-- **Biclique Containment** belongs to `NP` (`main.tex:233-235`). -/
theorem bicliqueContainment_mem_NP :
    BicliqueContainment ∈ NP encBicliqueContainmentInstance := by
  have hset : BicliqueContainment =
      {x : BicliqueContainmentInstance |
        ∃ S : Finset (ℕ × Bool), (∀ e ∈ S, e ∈ taggedCandidates x.graph) ∧
          (IsTaggedBiclique x.graph S ∧ ∀ e ∈ S, e.1 ∈ x.subset)} := by
    ext x
    rw [mem_bicliqueContainment_iff, exists_taggedBiclique_iff]
    refine exists_congr fun S ↦ and_congr_right fun hScand ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro h e he
      rcases e with ⟨v, s⟩
      have hv : v ∈ x.graph.vertices := mem_taggedCandidates_iff.mp (hScand _ he)
      cases s
      · exact h ⟨v, hv⟩ (Or.inl he)
      · exact h ⟨v, hv⟩ (Or.inr he)
    · rintro h ⟨v, hv⟩ (hA | hB)
      · exact h (v, false) hA
      · exact h (v, true) hB
  rw [hset]
  let check : BicliqueContainmentInstance × List (ℕ × Bool) → Bool := fun p ↦
    checkBicliqueList p.1.graph p.2 && p.2.all (fun e ↦ decide (e.1 ∈ p.1.subset))
  have hvs : ComputableInPolyTime (fun x : BicliqueContainmentInstance ↦ taggedCandidates x.graph)
      encBicliqueContainmentInstance (encList (encPair encNat encBool)) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_taggedCandidates.comp (computableInPolyTime_bc_graph id')
  have hcheck : ComputableInPolyTime check
      (encWithEntries encBicliqueContainmentInstance (encPair encNat encBool)) encBool := by
    unfold check
    have h1 : ComputableInPolyTime
        (fun p : BicliqueContainmentInstance × List (ℕ × Bool) ↦ checkBicliqueList p.1.graph p.2)
        (encPair encBicliqueContainmentInstance (encList (encPair encNat encBool))) encBool := by
      simpa only [Function.comp_def] using
        computableInPolyTime_checkBicliqueList.comp
          ((computableInPolyTime_bc_graph (fst _ _)).prod (snd _ _))
    exact bool_and' h1
      (allWithInput (snd _ _)
        (decide_mem (computableInPolyTime_bc_subset (fst _ _).fst') (snd _ _).fst'))
  refine mem_NP_of_subsetWitness hvs hcheck fun x l _ hl ↦ ?_
  have hl' : ∀ e ∈ l, e.1 ∈ x.graph.vertices := fun e he ↦ mem_taggedCandidates_iff.mp (hl e he)
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    checkBicliqueList_eq_true_iff x.graph l hl', List.mem_toFinset]

/-- `{C_4, K_4}`-free **Biclique Containment** belongs to `NP`. -/
theorem c4k4FreeBicliqueContainment_mem_NP :
    C4K4FreeBicliqueContainment ∈ NP encC4K4FreeBicliqueContainmentInstance := by
  have hred : PolyTimeReducible encC4K4FreeBicliqueContainmentInstance
      encBicliqueContainmentInstance C4K4FreeBicliqueContainment BicliqueContainment :=
    ⟨Subtype.val, ComputableInPolyTime.of_eq fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  exact hred.mem_NP bicliqueContainment_mem_NP

/-- **Biclique-Colouring Verification** belongs to `coNP`. -/
theorem bicliqueColoringCheck_mem_coNP :
    BicliqueColoringCheck ∈ coNP encGraphColoringInstance := by
  rw [mem_coNP]
  have hset : BicliqueColoringCheckᶜ =
      {x : GraphColoringInstance |
        ∃ S : Finset (ℕ × Bool), (∀ e ∈ S, e ∈ taggedCandidates x.graph) ∧
          (IsTaggedBiclique x.graph S ∧
            ∀ e₁ ∈ S, ∀ e₂ ∈ S,
              x.colors.getD (x.graph.vertices.idxOf e₁.1) 0 =
                x.colors.getD (x.graph.vertices.idxOf e₂.1) 0)} := by
    ext x
    have hcompl : x ∈ BicliqueColoringCheckᶜ ↔
        ∃ B : Set {v // v ∈ x.graph.vertices}, IsBiclique x.graph.induced B ∧
          ∀ u ∈ B, ∀ v ∈ B, x.colorOf u = x.colorOf v := by
      simp only [Set.mem_compl_iff, BicliqueColoringCheck, Set.mem_ofPred_eq,
        isBicliqueColoring_iff]
      push Not
      rfl
    rw [hcompl, exists_taggedBiclique_iff]
    refine exists_congr fun S ↦ and_congr_right fun hScand ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro h e₁ he₁ e₂ he₂
      rcases e₁ with ⟨u, su⟩
      rcases e₂ with ⟨v, sv⟩
      have hu : u ∈ x.graph.vertices := mem_taggedCandidates_iff.mp (hScand _ he₁)
      have hv : v ∈ x.graph.vertices := mem_taggedCandidates_iff.mp (hScand _ he₂)
      have h1 : (⟨u, hu⟩ : {w // w ∈ x.graph.vertices}) ∈
          ({w | (w.val, false) ∈ S} ∪ {w | (w.val, true) ∈ S}) := by
        cases su <;> [exact Or.inl he₁; exact Or.inr he₁]
      have h2 : (⟨v, hv⟩ : {w // w ∈ x.graph.vertices}) ∈
          ({w | (w.val, false) ∈ S} ∪ {w | (w.val, true) ∈ S}) := by
        cases sv <;> [exact Or.inl he₂; exact Or.inr he₂]
      exact h ⟨u, hu⟩ h1 ⟨v, hv⟩ h2
    · intro h u hu v hv
      rcases hu with huA | huB <;> rcases hv with hvA | hvB
      · exact h (u.val, false) huA (v.val, false) hvA
      · exact h (u.val, false) huA (v.val, true) hvB
      · exact h (u.val, true) huB (v.val, false) hvA
      · exact h (u.val, true) huB (v.val, true) hvB
  rw [hset]
  let check : GraphColoringInstance × List (ℕ × Bool) → Bool := fun p ↦
    checkBicliqueList p.1.graph p.2 &&
    p.2.all (fun e₁ ↦ p.2.all (fun e₂ ↦
      decide (p.1.colors.getD (p.1.graph.vertices.idxOf e₁.1) 0 =
        p.1.colors.getD (p.1.graph.vertices.idxOf e₂.1) 0)))
  have hvs : ComputableInPolyTime (fun x : GraphColoringInstance ↦ taggedCandidates x.graph)
      encGraphColoringInstance (encList (encPair encNat encBool)) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_taggedCandidates.comp (computableInPolyTime_gc_graph id')
  have hcolLookup :
      ComputableInPolyTime
        (fun q : GraphColoringInstance × (ℕ × Bool) ↦
          q.1.colors.getD (q.1.graph.vertices.idxOf q.2.1) 0)
        (encPair encGraphColoringInstance (encPair encNat encBool)) encNat :=
    listGetDWithInput (computableInPolyTime_gc_colors (fst _ _))
      (idxOfWithInput (encGraph_vertices_polyTime (computableInPolyTime_gc_graph (fst _ _)))
        (snd _ _).fst') 0
  have hcheck : ComputableInPolyTime check
      (encWithEntries encGraphColoringInstance (encPair encNat encBool)) encBool := by
    unfold check
    have h1 : ComputableInPolyTime
        (fun p : GraphColoringInstance × List (ℕ × Bool) ↦ checkBicliqueList p.1.graph p.2)
        (encPair encGraphColoringInstance (encList (encPair encNat encBool))) encBool := by
      simpa only [Function.comp_def] using
        computableInPolyTime_checkBicliqueList.comp
          ((computableInPolyTime_gc_graph (fst _ _)).prod (snd _ _))
    refine bool_and' h1 (allWithInput (snd _ _) (allWithInput (fst _ _).snd' ?_))
    have hL : ComputableInPolyTime
        (fun q : ((GraphColoringInstance × List (ℕ × Bool)) × (ℕ × Bool)) × (ℕ × Bool) ↦
          q.1.1.1.colors.getD (q.1.1.1.graph.vertices.idxOf q.1.2.1) 0)
        (encPair (encPair (encPair encGraphColoringInstance (encList (encPair encNat encBool)))
          (encPair encNat encBool)) (encPair encNat encBool)) encNat := by
      simpa only [Function.comp_def] using
        hcolLookup.comp ((fst _ _).fst'.fst'.prod (fst _ _).snd')
    have hR : ComputableInPolyTime
        (fun q : ((GraphColoringInstance × List (ℕ × Bool)) × (ℕ × Bool)) × (ℕ × Bool) ↦
          q.1.1.1.colors.getD (q.1.1.1.graph.vertices.idxOf q.2.1) 0)
        (encPair (encPair (encPair encGraphColoringInstance (encList (encPair encNat encBool)))
          (encPair encNat encBool)) (encPair encNat encBool)) encNat := by
      simpa only [Function.comp_def] using
        hcolLookup.comp ((fst _ _).fst'.fst'.prod (snd _ _))
    exact decide_eq' hL hR
  refine mem_NP_of_subsetWitness hvs hcheck fun x l _ hl ↦ ?_
  have hl' : ∀ e ∈ l, e.1 ∈ x.graph.vertices := fun e he ↦ mem_taggedCandidates_iff.mp (hl e he)
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    checkBicliqueList_eq_true_iff x.graph l hl', List.mem_toFinset]

/-- `{C_4, K_4}`-free **Biclique-Colouring Verification** belongs to `coNP`. -/
theorem c4k4FreeBicliqueColoringCheck_mem_coNP :
    C4K4FreeBicliqueColoringCheck ∈ coNP encC4K4FreeColoringInstance := by
  have hred : PolyTimeReducible encC4K4FreeColoringInstance encGraphColoringInstance
      C4K4FreeBicliqueColoringCheck BicliqueColoringCheck :=
    ⟨Subtype.val, ComputableInPolyTime.of_eq fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  exact hred.mem_coNP bicliqueColoringCheck_mem_coNP

end NPMembership

end Papers.arxiv_1203_2543

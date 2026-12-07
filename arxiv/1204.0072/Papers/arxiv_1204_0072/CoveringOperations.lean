module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangming Lang, Qingguo Li, Lankun Guo,
   "Generalized fuzzy rough sets based on fuzzy coverings", arXiv:1204.0072 (v2),
   https://arxiv.org/abs/1204.0072. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_1204_0072.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

/-!
# Partition Remarks, Illustrative Examples, and Intersectionality Core

This module formalizes the Section 2 partition remarks, illustrative covering information system
examples from Sections 2–3.1, and the intersectionality core reduction from Section 3.4 (items
3.42–3.46) of `arXiv:1204.0072v2` (*Generalized fuzzy rough sets based on fuzzy coverings*, by
Guangming Lang, Qingguo Li, and Lankun Guo; `main.tex`). Algebraic
operations on coverings, lattice/topology counterexamples, and roughness measures (items 3.47–3.61)
belong to `Papers/arxiv_1204_0072/CoveringAlgebra.lean`.

1. **Classical partition remarks and minimality (Section 2, `main.tex:251–252`, `280–283`)**:
   embedding any `Setoid.IsPartition` as a `FuzzySet.ClassicalCovering`, minimality of
   neighborhoods in `Cov(𝒞)` and `Cov(Δ)`, and preservation of `Setoid.IsPartition` under
   `classicalFamilyInducedCovering`.
2. **Illustrative covering systems (Examples 2.4, 2.5 with Table 1, 2.9, 3.5, 3.7)**: classical
   and fuzzy multi-specialist house evaluation systems, the incomplete information system of Table 1
   (`main.tex:2812–2825`), and explicit computations of `Cov(𝒞₁)` and `Cov(Δ)`.
3. **Intersectionality and core reduction (Section 3.4: Definition 3.42, Example 3.43, Proposition
   3.44, Example 3.45, Theorem 3.46)**: removal of intersectional elements `removeIntersectional`,
   invariance of neighborhoods and intersectionality, construction of `nonIntersectionalCore`
   (`IS(𝒞)`) for finite fuzzy coverings, idempotency `IS(IS(𝒞)) = IS(𝒞)`, neighborhood and
   lower-approximation comparison, and exactness/sharpness on `Fin 4` for upper approximations.

## Main declarations

- `Papers.arxiv_1204_0072.exists_classicalCovering_of_isPartition`,
  `Papers.arxiv_1204_0072.classicalFamilyNeighborhood_subset_of_mem`,
  `Papers.arxiv_1204_0072.classicalFamilyInducedCovering_isPartition`
- `Papers.arxiv_1204_0072.ex2_4_C_price`, `Papers.arxiv_1204_0072.ex2_5_Delta`,
  `Papers.arxiv_1204_0072.ex2_9_Delta`, `Papers.arxiv_1204_0072.ex3_5_neighborhoods`,
  `Papers.arxiv_1204_0072.ex3_7_familyNeighborhoods`
- `Papers.arxiv_1204_0072.removeIntersectional`,
  `Papers.arxiv_1204_0072.neighborhood_removeIntersectional`,
  `Papers.arxiv_1204_0072.isIntersectionalElem_removeIntersectional_iff`,
  `Papers.arxiv_1204_0072.isNonIntersectionalElem_removeIntersectional_iff`,
  `Papers.arxiv_1204_0072.nonIntersectionalCore`,
  `Papers.arxiv_1204_0072.nonIntersectionalSet_idem`,
  `Papers.arxiv_1204_0072.nonIntersectionalCore_idem`,
  `Papers.arxiv_1204_0072.neighborhood_nonIntersectionalCore`,
  `Papers.arxiv_1204_0072.lowerApprox_nonIntersectionalCore_le`

## Source correspondence

Section 2 (`main.tex:251–252`, `280–286`; Examples 2.4, 2.5, Table 1 at `main.tex:2812–2825`,
Example 2.9), Section 3.1 (Examples 3.5, 3.7), and Section 3.4 (Definition 3.42 through Theorem
3.46, `main.tex:1406–1488`) of `main.tex` (`arXiv:1204.0072v2`).

## Formalization notes

None in the sections covered by this module (see `README.md` under `## Formalization Notes` for
statement discrepancies in downstream results).
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section Helpers

/-- Construct an element of `unitInterval` from a real number in `[0, 1]`. -/
@[expose] def mkUnit (r : ℝ) (h0 : 0 ≤ r := by norm_num) (h1 : r ≤ 1 := by norm_num) :
    unitInterval :=
  ⟨r, h0, h1⟩

/-- Real coercion of `mkUnit` recovers the underlying real number. -/
@[simp] lemma coe_mkUnit (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ((mkUnit r h0 h1 : unitInterval) : ℝ) = r := rfl

/-- Four-element function constructor on `Fin 4`. -/
@[expose] def fn4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3

@[simp] private lemma fn4_0 {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 0 = a0 := rfl
@[simp] private lemma fn4_1 {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 1 = a1 := rfl
@[simp] private lemma fn4_2 {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 2 = a2 := rfl
@[simp] private lemma fn4_3 {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 3 = a3 := rfl

/-- Six-element function constructor on `Fin 6`. -/
@[expose] def fn6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5

@[simp] private lemma fn6_0 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    fn6 a0 a1 a2 a3 a4 a5 0 = a0 := rfl
@[simp] private lemma fn6_1 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    fn6 a0 a1 a2 a3 a4 a5 1 = a1 := rfl
@[simp] private lemma fn6_2 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    fn6 a0 a1 a2 a3 a4 a5 2 = a2 := rfl
@[simp] private lemma fn6_3 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    fn6 a0 a1 a2 a3 a4 a5 3 = a3 := rfl
@[simp] private lemma fn6_4 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    fn6 a0 a1 a2 a3 a4 a5 4 = a4 := rfl
@[simp] private lemma fn6_5 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    fn6 a0 a1 a2 a3 a4 a5 5 = a5 := rfl

/-- Eight-element function constructor on `Fin 8`. -/
@[expose] def fn8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Fin 8 → α
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7

@[simp] private lemma fn8_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 0 = a0 := rfl
@[simp] private lemma fn8_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 1 = a1 := rfl
@[simp] private lemma fn8_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 2 = a2 := rfl
@[simp] private lemma fn8_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 3 = a3 := rfl
@[simp] private lemma fn8_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 4 = a4 := rfl
@[simp] private lemma fn8_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 5 = a5 := rfl
@[simp] private lemma fn8_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 6 = a6 := rfl
@[simp] private lemma fn8_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 7 = a7 := rfl

private lemma fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma fin6_eq (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x <;> simp

private lemma fin8_eq (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  fin_cases x <;> simp

private lemma fin4_le {A B : Fin 4 → unitInterval}
    (h0 : (A 0 : ℝ) ≤ B 0) (h1 : (A 1 : ℝ) ≤ B 1)
    (h2 : (A 2 : ℝ) ≤ B 2) (h3 : (A 3 : ℝ) ≤ B 3) : A ≤ B :=
  fun i ↦ by
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private lemma ne_of_apply_coe_ne {α : Type*} {A B : α → unitInterval} (x : α)
    (h : (A x : ℝ) ≠ (B x : ℝ)) : A ≠ B :=
  fun heq ↦ h (congrArg Subtype.val (congrFun heq x))

end Helpers

section ClassicalPartitions

/-! ### Classical partitions and induced family coverings (`main.tex:251–252`, `280–283`) -/

variable {U : Type*}

/-- Every partition of `U` realizes the carrier of a classical covering of `U`. -/
theorem exists_classicalCovering_of_isPartition {P : Set (Set U)} (hP : Setoid.IsPartition P) :
    ∃ 𝒞 : ClassicalCovering U, 𝒞.carrier = P :=
  ⟨⟨P, fun _ hC ↦ Setoid.nonempty_of_mem_partition hP hC, hP.sUnion_eq_univ⟩, rfl⟩

/-- If `x` lies in `𝒞.neighborhood y`, then `𝒞.neighborhood x ⊆ 𝒞.neighborhood y`. -/
theorem classicalNeighborhood_subset_of_mem {𝒞 : ClassicalCovering U} {x y : U}
    (hx : x ∈ 𝒞.neighborhood y) : 𝒞.neighborhood x ⊆ 𝒞.neighborhood y := by
  intro z hz
  rw [ClassicalCovering.mem_neighborhood_iff] at hz hx ⊢
  exact fun C hC hyC ↦ hz C hC (hx C hC hyC)

/-- The neighborhood `classicalFamilyNeighborhood Δ x` is minimal among members of
`classicalFamilyInducedCovering Δ` containing `x`. -/
theorem classicalFamilyNeighborhood_subset_of_mem {Δ : Set (ClassicalCovering U)} {x : U}
    {A : Set U} (hA : A ∈ classicalFamilyInducedCovering Δ) (hx : x ∈ A) :
    classicalFamilyNeighborhood Δ x ⊆ A := by
  obtain ⟨y, rfl⟩ := hA
  intro z hz
  rw [mem_classicalFamilyNeighborhood_iff] at hx hz ⊢
  exact fun 𝒞 h𝒞 ↦ classicalNeighborhood_subset_of_mem (hx 𝒞 h𝒞) (hz 𝒞 h𝒞)

private lemma classicalNeighborhood_eq_of_mem_of_isPartition {𝒞 : ClassicalCovering U}
    (hP : Setoid.IsPartition 𝒞.carrier) {x y : U} (hy : y ∈ 𝒞.neighborhood x) :
    𝒞.neighborhood y = 𝒞.neighborhood x := by
  refine Set.Subset.antisymm (classicalNeighborhood_subset_of_mem hy) fun z hz ↦ ?_
  rw [ClassicalCovering.mem_neighborhood_iff] at hz ⊢
  intro D hD hyD
  obtain ⟨C, hC, hxC⟩ := 𝒞.exists_mem x
  have hyC : y ∈ C := ClassicalCovering.mem_neighborhood_iff.mp hy C hC hxC
  have hDC : D = C := hP.pairwiseDisjoint.eq hD hC (Set.not_disjoint_iff.mpr ⟨y, hyD, hyC⟩)
  exact hDC ▸ hz C hC hxC

/-- If every classical covering in `Δ` is a partition of `U`, then the induced covering
`classicalFamilyInducedCovering Δ` is also a partition of `U`. -/
theorem classicalFamilyInducedCovering_isPartition {Δ : Set (ClassicalCovering U)}
    (hΔ : ∀ 𝒞 ∈ Δ, Setoid.IsPartition 𝒞.carrier) :
    Setoid.IsPartition (classicalFamilyInducedCovering Δ).carrier := by
  refine ⟨?_, fun a ↦ ⟨classicalFamilyNeighborhood Δ a, ⟨⟨a, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact ((classicalFamilyInducedCovering Δ).nonempty_mem ∅ ⟨x, hx⟩).ne_empty rfl
  · exact mem_classicalFamilyNeighborhood_iff.mpr fun 𝒞 _ ↦ 𝒞.mem_neighborhood_self a
  · rintro _ ⟨⟨x, rfl⟩, ha⟩
    ext z
    simp only [mem_classicalFamilyNeighborhood_iff]
    refine ⟨fun hz 𝒞 h𝒞 ↦ ?_, fun hz 𝒞 h𝒞 ↦ ?_⟩
    · exact classicalNeighborhood_eq_of_mem_of_isPartition (hΔ 𝒞 h𝒞)
        (mem_classicalFamilyNeighborhood_iff.mp ha 𝒞 h𝒞) ▸ hz 𝒞 h𝒞
    · exact (classicalNeighborhood_eq_of_mem_of_isPartition (hΔ 𝒞 h𝒞)
        (mem_classicalFamilyNeighborhood_iff.mp ha 𝒞 h𝒞)).symm ▸ hz 𝒞 h𝒞

end ClassicalPartitions

section IllustrativeExamples2And31

/-! ### Examples 2.4, 2.5 (with Table 1), 2.9, 3.5, and 3.7 -/

/-- Houses rated high-price by specialist A in the crisp house evaluation system. -/
@[expose] def ex2_4_highA : Set (Fin 8) := {0, 3, 4, 6}
/-- Houses rated middle-price by specialist A in the crisp house evaluation system. -/
@[expose] def ex2_4_middleA : Set (Fin 8) := {1, 7}
/-- Houses rated low-price by specialist A in the crisp house evaluation system. -/
@[expose] def ex2_4_lowA : Set (Fin 8) := {2, 5}
/-- Houses rated good-color by specialist A in the crisp house evaluation system. -/
@[expose] def ex2_4_goodA : Set (Fin 8) := {0, 1, 2, 5}
/-- Houses rated bad-color by specialist A in the crisp house evaluation system. -/
@[expose] def ex2_4_badA : Set (Fin 8) := {3, 4, 6, 7}
/-- Houses rated high-price by specialist B in the crisp house evaluation system. -/
@[expose] def ex2_4_highB : Set (Fin 8) := {0, 1, 3, 6, 7}
/-- Houses rated middle-price by specialist B in the crisp house evaluation system. -/
@[expose] def ex2_4_middleB : Set (Fin 8) := {4}
/-- Houses rated low-price by specialist B in the crisp house evaluation system. -/
@[expose] def ex2_4_lowB : Set (Fin 8) := {2, 5}
/-- Houses rated good-color by specialist B in the crisp house evaluation system. -/
@[expose] def ex2_4_goodB : Set (Fin 8) := {0, 1, 2, 4}
/-- Houses rated bad-color by specialist B in the crisp house evaluation system. -/
@[expose] def ex2_4_badB : Set (Fin 8) := {3, 5, 6, 7}
/-- Combined high-price house class from specialists A and B. -/
@[expose] def ex2_4_highAB : Set (Fin 8) := ex2_4_highA ∪ ex2_4_highB
/-- Combined middle-price house class from specialists A and B. -/
@[expose] def ex2_4_middleAB : Set (Fin 8) := ex2_4_middleA ∪ ex2_4_middleB
/-- Combined low-price house class from specialists A and B. -/
@[expose] def ex2_4_lowAB : Set (Fin 8) := ex2_4_lowA ∪ ex2_4_lowB
/-- Combined good-color house class from specialists A and B. -/
@[expose] def ex2_4_goodAB : Set (Fin 8) := ex2_4_goodA ∪ ex2_4_goodB
/-- Combined bad-color house class from specialists A and B. -/
@[expose] def ex2_4_badAB : Set (Fin 8) := ex2_4_badA ∪ ex2_4_badB

/-- Explicit membership evaluation for the combined crisp house-evaluation classes. -/
lemma ex2_4_sets_eq :
    ex2_4_highAB = {0, 1, 3, 4, 6, 7} ∧ ex2_4_middleAB = {1, 4, 7} ∧
    ex2_4_lowAB = {2, 5} ∧ ex2_4_goodAB = {0, 1, 2, 4, 5} ∧
    ex2_4_badAB = {3, 4, 5, 6, 7} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext x; fin_cases x <;>
        simp [ex2_4_highAB, ex2_4_middleAB, ex2_4_lowAB, ex2_4_goodAB, ex2_4_badAB,
          ex2_4_highA, ex2_4_middleA, ex2_4_lowA, ex2_4_goodA, ex2_4_badA,
          ex2_4_highB, ex2_4_middleB, ex2_4_lowB, ex2_4_goodB, ex2_4_badB]

/-- Classical price-attribute covering in the multi-specialist house evaluation system. -/
@[expose] def ex2_4_C_price : ClassicalCovering (Fin 8) where
  carrier := {ex2_4_highAB, ex2_4_middleAB, ex2_4_lowAB}
  nonempty_mem C hC := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨0, Or.inl (by simp [ex2_4_highA])⟩
    · exact ⟨1, Or.inl (by simp [ex2_4_middleA])⟩
    · exact ⟨2, Or.inl (by simp [ex2_4_lowA])⟩
  sUnion_eq := Set.eq_univ_of_forall fun x ↦ by
    fin_cases x <;>
      simp [ex2_4_highAB, ex2_4_middleAB, ex2_4_lowAB, ex2_4_highA, ex2_4_middleA, ex2_4_lowA]

/-- Classical color-attribute covering in the multi-specialist house evaluation system. -/
@[expose] def ex2_4_C_color : ClassicalCovering (Fin 8) where
  carrier := {ex2_4_goodAB, ex2_4_badAB}
  nonempty_mem C hC := by
    rcases hC with rfl | rfl
    · exact ⟨0, Or.inl (by simp [ex2_4_goodA])⟩
    · exact ⟨3, Or.inl (by simp [ex2_4_badA])⟩
  sUnion_eq := Set.eq_univ_of_forall fun x ↦ by
    fin_cases x <;> simp [ex2_4_goodAB, ex2_4_badAB, ex2_4_goodA, ex2_4_badA]

/-- Classical covering information system formed by the price and color coverings. -/
@[expose] def ex2_4_Delta : Set (ClassicalCovering (Fin 8)) := {ex2_4_C_price, ex2_4_C_color}

/-- Incomplete-table column values (`none` denotes missing value) for the six-object system. -/
@[expose] def ex2_5_table (attr : Fin 3) : Fin 6 → Option Bool :=
  match attr with
  | 0 => fn6 (some false) none (some true) (some false) (some true) none
  | 1 => fn6 (some true) (some true) (some false) (some false) none (some false)
  | 2 => fn6 (some false) (some true) (some true) none (some false) none

/-- Classical structure-attribute covering induced by the incomplete information system. -/
@[expose] def ex2_5_C_structure : ClassicalCovering (Fin 6) where
  carrier := {{0, 1, 3, 5}, {1, 2, 4, 5}}
  nonempty_mem C hC := by rcases hC with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
  sUnion_eq := Set.eq_univ_of_forall fun x ↦ by
    rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Classical color-attribute covering induced by the incomplete information system. -/
@[expose] def ex2_5_C_color : ClassicalCovering (Fin 6) where
  carrier := {{0, 1, 4}, {2, 3, 4, 5}}
  nonempty_mem C hC := by rcases hC with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨2, by simp⟩]
  sUnion_eq := Set.eq_univ_of_forall fun x ↦ by
    rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Classical price-attribute covering induced by the incomplete information system. -/
@[expose] def ex2_5_C_price : ClassicalCovering (Fin 6) where
  carrier := {{0, 3, 4, 5}, {1, 2, 3, 5}}
  nonempty_mem C hC := by rcases hC with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
  sUnion_eq := Set.eq_univ_of_forall fun x ↦ by
    rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Verification that the attribute tolerance blocks of the incomplete table agree with the
carriers of `ex2_5_C_structure`, `ex2_5_C_color`, and `ex2_5_C_price`. -/
lemma ex2_5_tolerance_sets :
    let block (a : Fin 3) (b : Bool) : Set (Fin 6) :=
      {x : Fin 6 | ex2_5_table a x = some b ∨ ex2_5_table a x = none}
    ex2_5_C_structure.carrier = {block 0 false, block 0 true} ∧
    ex2_5_C_color.carrier = {block 1 true, block 1 false} ∧
    ex2_5_C_price.carrier = {block 2 false, block 2 true} := by
  dsimp only
  have hb0f : {x : Fin 6 | ex2_5_table 0 x = some false ∨ ex2_5_table 0 x = none} =
      {0, 1, 3, 5} := by
    ext x; rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex2_5_table]
  have hb0t : {x : Fin 6 | ex2_5_table 0 x = some true ∨ ex2_5_table 0 x = none} =
      {1, 2, 4, 5} := by
    ext x; rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex2_5_table]
  have hb1t : {x : Fin 6 | ex2_5_table 1 x = some true ∨ ex2_5_table 1 x = none} =
      {0, 1, 4} := by
    ext x; rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex2_5_table]
  have hb1f : {x : Fin 6 | ex2_5_table 1 x = some false ∨ ex2_5_table 1 x = none} =
      {2, 3, 4, 5} := by
    ext x; rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex2_5_table]
  have hb2f : {x : Fin 6 | ex2_5_table 2 x = some false ∨ ex2_5_table 2 x = none} =
      {0, 3, 4, 5} := by
    ext x; rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex2_5_table]
  have hb2t : {x : Fin 6 | ex2_5_table 2 x = some true ∨ ex2_5_table 2 x = none} =
      {1, 2, 3, 5} := by
    ext x; rcases fin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex2_5_table]
  rw [hb0f, hb0t, hb1t, hb1f, hb2f, hb2t]
  exact ⟨rfl, rfl, rfl⟩

/-- Classical covering information system derived from the six-object incomplete table. -/
@[expose] def ex2_5_Delta : Set (ClassicalCovering (Fin 6)) :=
  {ex2_5_C_structure, ex2_5_C_color, ex2_5_C_price}

/-- Fuzzy high-price evaluation by specialist A in the fuzzy house evaluation system. -/
@[expose] def ex2_9_highA : Fin 8 → unitInterval :=
  fn8 1 (mkUnit 0.7) 0 1 1 0 1 (mkUnit 0.65)
/-- Fuzzy middle-price evaluation by specialist A in the fuzzy house evaluation system. -/
@[expose] def ex2_9_middleA : Fin 8 → unitInterval :=
  fn8 (mkUnit 0.6) 1 (mkUnit 0.4) (mkUnit 0.4) (mkUnit 0.45) (mkUnit 0.5) (mkUnit 0.5) 1
/-- Fuzzy low-price evaluation by specialist A in the fuzzy house evaluation system. -/
@[expose] def ex2_9_lowA : Fin 8 → unitInterval :=
  fn8 0 (mkUnit 0.5) 1 0 (mkUnit 0.5) 1 0 (mkUnit 0.5)
/-- Fuzzy good-color evaluation by specialist A in the fuzzy house evaluation system. -/
@[expose] def ex2_9_goodA : Fin 8 → unitInterval :=
  fn8 1 1 1 (mkUnit 0.5) (mkUnit 0.6) 1 0 0
/-- Fuzzy bad-color evaluation by specialist A in the fuzzy house evaluation system. -/
@[expose] def ex2_9_badA : Fin 8 → unitInterval :=
  fn8 0 (mkUnit 0.4) 0 1 1 (mkUnit 0.2) 1 1
/-- Fuzzy high-price evaluation by specialist B in the fuzzy house evaluation system. -/
@[expose] def ex2_9_highB : Fin 8 → unitInterval :=
  fn8 (mkUnit 0.9) (mkUnit 0.7) 0 1 1 0 1 (mkUnit 0.8)
/-- Fuzzy middle-price evaluation by specialist B in the fuzzy house evaluation system. -/
@[expose] def ex2_9_middleB : Fin 8 → unitInterval :=
  fn8 (mkUnit 0.6) 1 (mkUnit 0.4) (mkUnit 0.4) (mkUnit 0.45) (mkUnit 0.7) (mkUnit 0.5) 1
/-- Fuzzy low-price evaluation by specialist B in the fuzzy house evaluation system. -/
@[expose] def ex2_9_lowB : Fin 8 → unitInterval :=
  fn8 0 (mkUnit 0.5) 1 0 (mkUnit 0.5) (mkUnit 0.9) 0 (mkUnit 0.5)
/-- Fuzzy good-color evaluation by specialist B in the fuzzy house evaluation system. -/
@[expose] def ex2_9_goodB : Fin 8 → unitInterval :=
  fn8 (mkUnit 0.8) 1 (mkUnit 0.9) (mkUnit 0.5) (mkUnit 0.6) 1 0 0
/-- Fuzzy bad-color evaluation by specialist B in the fuzzy house evaluation system. -/
@[expose] def ex2_9_badB : Fin 8 → unitInterval :=
  fn8 0 (mkUnit 0.4) (mkUnit 0.4) 1 1 (mkUnit 0.2) (mkUnit 0.9) 1

/-- Combined fuzzy high-price set from specialists A and B. -/
@[expose] def ex2_9_C_high : Fin 8 → unitInterval := ex2_9_highA ⊔ ex2_9_highB
/-- Combined fuzzy middle-price set from specialists A and B. -/
@[expose] def ex2_9_C_middle : Fin 8 → unitInterval := ex2_9_middleA ⊔ ex2_9_middleB
/-- Combined fuzzy low-price set from specialists A and B. -/
@[expose] def ex2_9_C_low : Fin 8 → unitInterval := ex2_9_lowA ⊔ ex2_9_lowB
/-- Combined fuzzy good-color set from specialists A and B. -/
@[expose] def ex2_9_C_good : Fin 8 → unitInterval := ex2_9_goodA ⊔ ex2_9_goodB
/-- Combined fuzzy bad-color set from specialists A and B. -/
@[expose] def ex2_9_C_bad : Fin 8 → unitInterval := ex2_9_badA ⊔ ex2_9_badB

/-- Explicit membership values for the combined fuzzy house-evaluation sets. -/
lemma ex2_9_fuzzy_sets_eq :
    ex2_9_C_high = fn8 1 (mkUnit 0.7) 0 1 1 0 1 (mkUnit 0.8) ∧
    ex2_9_C_middle = fn8 (mkUnit 0.6) 1 (mkUnit 0.4) (mkUnit 0.4)
      (mkUnit 0.45) (mkUnit 0.7) (mkUnit 0.5) 1 ∧
    ex2_9_C_low = fn8 0 (mkUnit 0.5) 1 0 (mkUnit 0.5) 1 0 (mkUnit 0.5) ∧
    ex2_9_C_good = fn8 1 1 1 (mkUnit 0.5) (mkUnit 0.6) 1 0 0 ∧
    ex2_9_C_bad = fn8 0 (mkUnit 0.4) (mkUnit 0.4) 1 1 (mkUnit 0.2) 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext x
      rcases fin8_eq x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only [ex2_9_C_high, ex2_9_C_middle, ex2_9_C_low, ex2_9_C_good, ex2_9_C_bad,
            ex2_9_highA, ex2_9_middleA, ex2_9_lowA, ex2_9_goodA, ex2_9_badA, ex2_9_highB,
            ex2_9_middleB, ex2_9_lowB, ex2_9_goodB, ex2_9_badB]
          simp only [Pi.sup_apply, fn8_0, fn8_1, fn8_2, fn8_3, fn8_4, fn8_5, fn8_6, fn8_7]
          change max (_ : ℝ) _ = (_ : ℝ)
          rw [max_def]
          simp only [Set.Icc.coe_one, Set.Icc.coe_zero, coe_mkUnit]
          split_ifs <;> norm_num

/-- Fuzzy price-attribute covering in the multi-specialist fuzzy house evaluation system. -/
@[expose] def ex2_9_C_price : FuzzyCovering (Fin 8) where
  carrier := {ex2_9_C_high, ex2_9_C_middle, ex2_9_C_low}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨0, by change (0 : ℝ) < max 1 0.9; norm_num⟩
    · exact ⟨1, by change (0 : ℝ) < max 1 1; norm_num⟩
    · exact ⟨2, by change (0 : ℝ) < max 1 1; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr (by
    refine ⟨ex2_9_C_middle x, ⟨ex2_9_C_middle, Or.inr (Or.inl rfl), rfl⟩, ?_⟩
    rcases fin8_eq x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · change (0 : ℝ) < max _ _; simp only [ex2_9_middleA, ex2_9_middleB,
          fn8_0, fn8_1, fn8_2, fn8_3, fn8_4, fn8_5, fn8_6, fn8_7,
          Set.Icc.coe_one, coe_mkUnit, lt_max_iff]
        left; norm_num)

/-- Fuzzy color-attribute covering in the multi-specialist fuzzy house evaluation system. -/
@[expose] def ex2_9_C_color : FuzzyCovering (Fin 8) where
  carrier := {ex2_9_C_good, ex2_9_C_bad}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl
    · exact ⟨0, by change (0 : ℝ) < max 1 0.8; norm_num⟩
    · exact ⟨3, by change (0 : ℝ) < max 1 1; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr (by
    rcases fin8_eq x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, ⟨ex2_9_C_good, Or.inl rfl, rfl⟩, by change (0 : ℝ) < max 1 0.8; norm_num⟩
    · exact ⟨_, ⟨ex2_9_C_good, Or.inl rfl, rfl⟩, by change (0 : ℝ) < max 1 1; norm_num⟩
    · exact ⟨_, ⟨ex2_9_C_good, Or.inl rfl, rfl⟩, by change (0 : ℝ) < max 1 0.9; norm_num⟩
    · exact ⟨_, ⟨ex2_9_C_bad, Or.inr rfl, rfl⟩, by change (0 : ℝ) < max 1 1; norm_num⟩
    · exact ⟨_, ⟨ex2_9_C_bad, Or.inr rfl, rfl⟩, by change (0 : ℝ) < max 1 1; norm_num⟩
    · exact ⟨_, ⟨ex2_9_C_good, Or.inl rfl, rfl⟩, by change (0 : ℝ) < max 1 1; norm_num⟩
    · exact ⟨_, ⟨ex2_9_C_bad, Or.inr rfl, rfl⟩, by change (0 : ℝ) < max 1 0.9; norm_num⟩
    · exact ⟨_, ⟨ex2_9_C_bad, Or.inr rfl, rfl⟩, by change (0 : ℝ) < max 1 1; norm_num⟩)

/-- Fuzzy covering information system formed by the fuzzy price and color coverings. -/
@[expose] def ex2_9_Delta : Set (FuzzyCovering (Fin 8)) := {ex2_9_C_price, ex2_9_C_color}

/-- First fuzzy covering member on `Fin 4` illustrating induced fuzzy coverings. -/
@[expose] def ex3_5_C1' : Fin 4 → unitInterval := fn4 1 (mkUnit 0.5) 1 (mkUnit 0.5)
/-- Second fuzzy covering member on `Fin 4` illustrating induced fuzzy coverings. -/
@[expose] def ex3_5_C2' : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.5) (mkUnit 0.6) (mkUnit 0.5) (mkUnit 0.6)
/-- Third fuzzy covering member on `Fin 4` illustrating induced fuzzy coverings. -/
@[expose] def ex3_5_C3' : Fin 4 → unitInterval := fn4 0 (mkUnit 0.5) 0 (mkUnit 0.5)

/-- Illustrative three-member fuzzy covering on `Fin 4`. -/
@[expose] def ex3_5_covering : FuzzyCovering (Fin 4) where
  carrier := {ex3_5_C1', ex3_5_C2', ex3_5_C3'}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨0, zero_lt_one⟩
    · exact ⟨0, by change (0 : ℝ) < 0.5; norm_num⟩
    · exact ⟨1, by change (0 : ℝ) < 0.5; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr ⟨_, ⟨ex3_5_C2', Or.inr (Or.inl rfl), rfl⟩, by
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;>
      · change (0 : ℝ) < _; norm_num [ex3_5_C2']⟩

/-- Finiteness of `ex3_5_covering`. -/
lemma ex3_5_covering_finite : ex3_5_covering.carrier.Finite :=
  ((Set.finite_singleton ex3_5_C3').insert ex3_5_C2').insert ex3_5_C1'

/-- Exact evaluation of all four point neighborhoods of `ex3_5_covering`. -/
lemma ex3_5_neighborhoods :
    ex3_5_covering.neighborhood 0 = fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) ∧
    ex3_5_covering.neighborhood 2 = fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) ∧
    ex3_5_covering.neighborhood 1 = fn4 0 (mkUnit 0.5) 0 (mkUnit 0.5) ∧
    ex3_5_covering.neighborhood 3 = fn4 0 (mkUnit 0.5) 0 (mkUnit 0.5) := by
  have h02 : ∀ x : Fin 4, (x = 0 ∨ x = 2) →
      ex3_5_covering.neighborhood x = fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) := by
    intro x hx
    refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr fun C hC hpos ↦ ?_)
    · have h1 := ex3_5_covering.neighborhood_le_of_mem_of_pos (Or.inl rfl) (x := x)
        (by rcases hx with rfl | rfl <;> exact zero_lt_one)
      have h2 := ex3_5_covering.neighborhood_le_of_mem_of_pos (Or.inr (Or.inl rfl)) (x := x)
        (by rcases hx with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num)
      intro i
      rcases fin4_eq i with rfl | rfl | rfl | rfl
      · exact h2 0
      · exact h1 1
      · exact h2 2
      · exact h1 3
    · rcases hC with rfl | rfl | rfl
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_5_C1']
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_5_C2']
      · exfalso; rcases hx with rfl | rfl <;> exact lt_irrefl (0 : unitInterval) hpos
  have h13 : ∀ x : Fin 4, (x = 1 ∨ x = 3) →
      ex3_5_covering.neighborhood x = fn4 0 (mkUnit 0.5) 0 (mkUnit 0.5) := by
    intro x hx
    refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ ↦ ?_)
    · exact ex3_5_covering.neighborhood_le_of_mem_of_pos (Or.inr (Or.inr rfl)) (x := x)
        (by rcases hx with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num)
    · rcases hC with rfl | rfl | rfl <;>
        refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_5_C1', ex3_5_C2', ex3_5_C3']
  exact ⟨h02 0 (Or.inl rfl), h02 2 (Or.inr rfl), h13 1 (Or.inl rfl), h13 3 (Or.inr rfl)⟩

/-- Carrier of the induced fuzzy covering of `ex3_5_covering`. -/
lemma ex3_5_inducedCovering_carrier :
    (ex3_5_covering.inducedCovering ex3_5_covering_finite).carrier =
      {fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5),
        fn4 0 (mkUnit 0.5) 0 (mkUnit 0.5)} := by
  rw [FuzzyCovering.inducedCovering_carrier]; ext A
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hx
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact Or.inl ex3_5_neighborhoods.1
    · exact Or.inr ex3_5_neighborhoods.2.2.1
    · exact Or.inl ex3_5_neighborhoods.2.1
    · exact Or.inr ex3_5_neighborhoods.2.2.2
  · rcases h with rfl | rfl
    · exact ⟨0, ex3_5_neighborhoods.1⟩
    · exact ⟨1, ex3_5_neighborhoods.2.2.1⟩

/-- First fuzzy set in the first covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C4 : Fin 4 → unitInterval := fn4 1 1 (mkUnit 0.5) (mkUnit 0.5)
/-- Second fuzzy set in the first covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C5 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.6) (mkUnit 0.6)
/-- Third fuzzy set in the first covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C6 : Fin 4 → unitInterval := fn4 0 0 (mkUnit 0.5) (mkUnit 0.5)
/-- First fuzzy set in the second covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C7 : Fin 4 → unitInterval := fn4 0 0 1 1
/-- Second fuzzy set in the second covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C8 : Fin 4 → unitInterval := fn4 1 1 (mkUnit 0.7) (mkUnit 0.7)
/-- Third fuzzy set in the second covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C9 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.6) (mkUnit 0.6) (mkUnit 0.5) (mkUnit 0.5)
/-- First fuzzy set in the third covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C10 : Fin 4 → unitInterval := fn4 1 1 1 1
/-- Second fuzzy set in the third covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C11 : Fin 4 → unitInterval := fn4 (mkUnit 0.5) (mkUnit 0.5) 1 1
/-- Third fuzzy set in the third covering of the three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C12 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.8) (mkUnit 0.8) (mkUnit 0.7) (mkUnit 0.7)

/-- First fuzzy covering in the illustrative three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C1 : FuzzyCovering (Fin 4) where
  carrier := {ex3_7_C4, ex3_7_C5, ex3_7_C6}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨0, zero_lt_one⟩
    · exact ⟨0, by change (0 : ℝ) < 0.5; norm_num⟩
    · exact ⟨2, by change (0 : ℝ) < 0.5; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr ⟨_, ⟨ex3_7_C5, Or.inr (Or.inl rfl), rfl⟩, by
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;>
      · change (0 : ℝ) < _; norm_num [ex3_7_C5]⟩

/-- Second fuzzy covering in the illustrative three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C2 : FuzzyCovering (Fin 4) where
  carrier := {ex3_7_C7, ex3_7_C8, ex3_7_C9}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨2, zero_lt_one⟩
    · exact ⟨0, zero_lt_one⟩
    · exact ⟨0, by change (0 : ℝ) < 0.6; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr ⟨_, ⟨ex3_7_C9, Or.inr (Or.inr rfl), rfl⟩, by
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;>
      · change (0 : ℝ) < _; norm_num [ex3_7_C9]⟩

/-- Third fuzzy covering in the illustrative three-covering family on `Fin 4`. -/
@[expose] def ex3_7_C3 : FuzzyCovering (Fin 4) where
  carrier := {ex3_7_C10, ex3_7_C11, ex3_7_C12}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨0, zero_lt_one⟩
    · exact ⟨0, by change (0 : ℝ) < 0.5; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.8; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr ⟨_, ⟨ex3_7_C10, Or.inl rfl, rfl⟩, by
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;> exact zero_lt_one⟩

/-- Illustrative three-covering family `Δ` on `Fin 4`. -/
@[expose] def ex3_7_Delta : Set (FuzzyCovering (Fin 4)) := {ex3_7_C1, ex3_7_C2, ex3_7_C3}

/-- Finiteness of `ex3_7_Delta`. -/
lemma ex3_7_Delta_finite : ex3_7_Delta.Finite :=
  ((Set.finite_singleton ex3_7_C3).insert ex3_7_C2).insert ex3_7_C1

/-- Finiteness of every member covering in `ex3_7_Delta`. -/
lemma ex3_7_Delta_members_finite : ∀ 𝒞 ∈ ex3_7_Delta, 𝒞.carrier.Finite := by
  rintro 𝒞 (rfl | rfl | rfl)
  · exact ((Set.finite_singleton ex3_7_C6).insert ex3_7_C5).insert ex3_7_C4
  · exact ((Set.finite_singleton ex3_7_C9).insert ex3_7_C8).insert ex3_7_C7
  · exact ((Set.finite_singleton ex3_7_C12).insert ex3_7_C11).insert ex3_7_C10

/-- Exact evaluation of all four family neighborhoods of `ex3_7_Delta`. -/
lemma ex3_7_familyNeighborhoods :
    familyNeighborhood ex3_7_Delta 0 =
      fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) ∧
    familyNeighborhood ex3_7_Delta 1 =
      fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) ∧
    familyNeighborhood ex3_7_Delta 2 = fn4 0 0 (mkUnit 0.5) (mkUnit 0.5) ∧
    familyNeighborhood ex3_7_Delta 3 = fn4 0 0 (mkUnit 0.5) (mkUnit 0.5) := by
  have hle01 : ∀ x : Fin 4, (x = 0 ∨ x = 1) →
      familyNeighborhood ex3_7_Delta x =
        fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) := by
    intro x hx
    refine le_antisymm ?_ (le_familyNeighborhood_iff.mpr fun 𝒞 h𝒞 ↦ ?_)
    · refine (familyNeighborhood_le_of_mem (Or.inl rfl) x).trans fun i ↦ ?_
      have h4 := ex3_7_C1.neighborhood_le_of_mem_of_pos (Or.inl rfl) (x := x)
        (by rcases hx with rfl | rfl <;> exact zero_lt_one)
      have h5 := ex3_7_C1.neighborhood_le_of_mem_of_pos (Or.inr (Or.inl rfl)) (x := x)
        (by rcases hx with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num)
      rcases fin4_eq i with rfl | rfl | rfl | rfl
      · exact h5 0
      · exact h5 1
      · exact h4 2
      · exact h4 3
    · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC hpos ↦ ?_
      rcases h𝒞 with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_7_C4]
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_7_C5]
      · exfalso; rcases hx with rfl | rfl <;> exact lt_irrefl (0 : unitInterval) hpos
      · exfalso; rcases hx with rfl | rfl <;> exact lt_irrefl (0 : unitInterval) hpos
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_7_C8]
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_7_C9]
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_7_C10]
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_7_C11]
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_7_C12]
  have hle23 : ∀ x : Fin 4, (x = 2 ∨ x = 3) →
      familyNeighborhood ex3_7_Delta x = fn4 0 0 (mkUnit 0.5) (mkUnit 0.5) := by
    intro x hx
    refine le_antisymm ?_ (le_familyNeighborhood_iff.mpr fun 𝒞 h𝒞 ↦ ?_)
    · refine (familyNeighborhood_le_of_mem (Or.inl rfl) x).trans ?_
      exact ex3_7_C1.neighborhood_le_of_mem_of_pos (Or.inr (Or.inr rfl)) (x := x)
        (by rcases hx with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num)
    · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ ↦ ?_
      rcases h𝒞 with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;>
        refine fin4_le ?_ ?_ ?_ ?_ <;>
        norm_num [ex3_7_C4, ex3_7_C5, ex3_7_C6, ex3_7_C7, ex3_7_C8, ex3_7_C9,
          ex3_7_C10, ex3_7_C11, ex3_7_C12]
  exact ⟨hle01 0 (Or.inl rfl), hle01 1 (Or.inr rfl), hle23 2 (Or.inl rfl), hle23 3 (Or.inr rfl)⟩

/-- Carrier of the induced fuzzy covering `Cov(Δ)` for `ex3_7_Delta`. -/
lemma ex3_7_familyInducedCovering_carrier :
    (familyInducedCovering ex3_7_Delta ex3_7_Delta_finite ex3_7_Delta_members_finite).carrier =
      {fn4 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5),
        fn4 0 0 (mkUnit 0.5) (mkUnit 0.5)} := by
  rw [familyInducedCovering_carrier]; ext A
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hx
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact Or.inl ex3_7_familyNeighborhoods.1
    · exact Or.inl ex3_7_familyNeighborhoods.2.1
    · exact Or.inr ex3_7_familyNeighborhoods.2.2.1
    · exact Or.inr ex3_7_familyNeighborhoods.2.2.2
  · rcases h with rfl | rfl
    · exact ⟨0, ex3_7_familyNeighborhoods.1⟩
    · exact ⟨2, ex3_7_familyNeighborhoods.2.2.1⟩

end IllustrativeExamples2And31

section IntersectionalityAndCore

variable {U : Type*}

/-! ### Intersectionality and core reduction (Section 3.4: 3.42–3.46) -/

/-- Removing an intersectional element `C` from a fuzzy covering `𝒞` yields a fuzzy covering
with carrier `𝒞.carrier \ {C}`. -/
@[expose] noncomputable def removeIntersectional (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsIntersectionalElem 𝒞 C) : FuzzyCovering U where
  carrier := 𝒞.carrier \ {C}
  nonNull_mem _ hD := 𝒞.nonNull_mem _ hD.1
  cover_pos x := by
    obtain ⟨S, hSsub, ⟨D₀, hD₀S⟩, hCeq⟩ := (isIntersectionalElem_iff.mp hC).2
    obtain ⟨B, hB, hBx⟩ := 𝒞.exists_pos x
    by_cases hBC : B = C
    · have hle : C ≤ D₀ := hCeq ▸ sInf_le hD₀S
      exact lt_sSup_iff.mpr ⟨D₀ x, ⟨D₀, hSsub hD₀S, rfl⟩, (hBC ▸ hBx).trans_le (hle x)⟩
    · exact lt_sSup_iff.mpr ⟨B x, ⟨B, ⟨hB, hBC⟩, rfl⟩, hBx⟩

/-- Carrier of `removeIntersectional`. -/
@[simp, grind =] lemma removeIntersectional_carrier (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsIntersectionalElem 𝒞 C) :
    (removeIntersectional 𝒞 hC).carrier = 𝒞.carrier \ {C} := rfl

/-- Membership characterization for `removeIntersectional`. -/
@[simp, grind =] lemma mem_removeIntersectional_iff {𝒞 : FuzzyCovering U} {C D : U → unitInterval}
    (hC : IsIntersectionalElem 𝒞 C) :
    D ∈ removeIntersectional 𝒞 hC ↔ D ∈ 𝒞 ∧ D ≠ C := Iff.rfl

/-- Removing an intersectional element from a finite fuzzy covering preserves finiteness. -/
lemma removeIntersectional_finite {𝒞 : FuzzyCovering U} (hfin : 𝒞.carrier.Finite)
    {C : U → unitInterval} (hC : IsIntersectionalElem 𝒞 C) :
    (removeIntersectional 𝒞 hC).carrier.Finite :=
  hfin.sdiff

/-- Removing an intersectional element `C` leaves every point neighborhood `𝒞.neighborhood x`
unchanged. -/
theorem neighborhood_removeIntersectional (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsIntersectionalElem 𝒞 C) (x : U) :
    (removeIntersectional 𝒞 hC).neighborhood x = 𝒞.neighborhood x := by
  refine le_antisymm ?_ ?_
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun D hD hDx ↦ ?_
    by_cases hDC : D = C
    · subst hDC
      obtain ⟨S, hSsub, _, hCeq⟩ := (isIntersectionalElem_iff.mp hC).2
      refine le_trans (le_sInf fun E hES ↦ ?_) hCeq.ge
      have hDE : D ≤ E := hCeq ▸ sInf_le hES
      exact FuzzyCovering.neighborhood_le_of_mem_of_pos
        ((mem_removeIntersectional_iff hC).mpr (hSsub hES)) (hDx.trans_le (hDE x))
    · exact FuzzyCovering.neighborhood_le_of_mem_of_pos
        ((mem_removeIntersectional_iff hC).mpr ⟨hD, hDC⟩) hDx
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun D hD hDx ↦ ?_
    exact FuzzyCovering.neighborhood_le_of_mem_of_pos
      ((mem_removeIntersectional_iff hC).mp hD).1 hDx

/-- Removing an intersectional element `C` preserves intersectionality of every remaining
element `C₀ ∈ 𝒞.carrier \ {C}`. -/
theorem isIntersectionalElem_removeIntersectional_iff (𝒞 : FuzzyCovering U)
    {C C₀ : U → unitInterval} (hC : IsIntersectionalElem 𝒞 C)
    (hC₀ : C₀ ∈ 𝒞.carrier \ {C}) :
    IsIntersectionalElem 𝒞 C₀ ↔ IsIntersectionalElem (removeIntersectional 𝒞 hC) C₀ := by
  classical
  constructor
  · intro hInt₀
    obtain ⟨_, T, hTsub, hTne, hC₀eq⟩ := isIntersectionalElem_iff.mp hInt₀
    by_cases hCinT : C ∈ T
    · obtain ⟨_, S, hSsub, hSne, hCeq⟩ := isIntersectionalElem_iff.mp hC
      have hC₀notS : C₀ ∉ S := fun hC₀S ↦ by
        have hle1 : C₀ ≤ C := hC₀eq ▸ sInf_le hCinT
        have hle2 : C ≤ C₀ := hCeq ▸ sInf_le hC₀S
        exact hC₀.2 (le_antisymm hle1 hle2)
      refine isIntersectionalElem_iff.mpr ⟨(mem_removeIntersectional_iff hC).mpr hC₀,
        (T \ {C}) ∪ S, ?_, hSne.mono Set.subset_union_right, ?_⟩
      · rintro D (⟨hDT, hDC⟩ | hDS)
        · exact ⟨⟨(hTsub hDT).1, hDC⟩, (hTsub hDT).2⟩
        · exact ⟨hSsub hDS, fun hDC₀ ↦ hC₀notS (hDC₀ ▸ hDS)⟩
      · refine le_antisymm ?_ ?_
        · refine le_sInf ?_; rintro D (⟨hDT, _⟩ | hDS)
          · exact hC₀eq ▸ sInf_le hDT
          · exact (hC₀eq ▸ sInf_le hCinT).trans (hCeq ▸ sInf_le hDS)
        · rw [hC₀eq]; refine le_sInf fun D hDT ↦ ?_
          by_cases hDC : D = C
          · subst hDC; rw [hCeq]; exact le_sInf fun _ hES ↦ sInf_le (Or.inr hES)
          · exact sInf_le (Or.inl ⟨hDT, hDC⟩)
    · refine isIntersectionalElem_iff.mpr
        ⟨(mem_removeIntersectional_iff hC).mpr hC₀, T, ?_, hTne, hC₀eq⟩
      exact fun D hDT ↦ ⟨⟨(hTsub hDT).1, fun hDC ↦ hCinT (hDC ▸ hDT)⟩, (hTsub hDT).2⟩
  · intro hInt₀
    obtain ⟨_, T, hTsub, hTne, hC₀eq⟩ := isIntersectionalElem_iff.mp hInt₀
    exact isIntersectionalElem_iff.mpr ⟨hC₀.1, T, fun D hDT ↦ ⟨(hTsub hDT).1.1, (hTsub hDT).2⟩,
      hTne, hC₀eq⟩

/-- Removing an intersectional element `C` preserves non-intersectionality of every remaining
element `C₀ ∈ 𝒞.carrier \ {C}`. -/
theorem isNonIntersectionalElem_removeIntersectional_iff (𝒞 : FuzzyCovering U)
    {C C₀ : U → unitInterval} (hC : IsIntersectionalElem 𝒞 C)
    (hC₀ : C₀ ∈ 𝒞.carrier \ {C}) :
    IsNonIntersectionalElem 𝒞 C₀ ↔ IsNonIntersectionalElem (removeIntersectional 𝒞 hC) C₀ := by
  have hnc := not_congr (isIntersectionalElem_removeIntersectional_iff 𝒞 hC hC₀)
  exact ⟨fun h ↦ ⟨(mem_removeIntersectional_iff hC).mpr hC₀, hnc.mp h.2⟩,
    fun h ↦ ⟨hC₀.1, hnc.mpr h.2⟩⟩

/-- Removing an intersectional element leaves `nonIntersectionalSet` unchanged. -/
@[simp, grind =] theorem nonIntersectionalSet_removeIntersectional (𝒞 : FuzzyCovering U)
    {C : U → unitInterval} (hC : IsIntersectionalElem 𝒞 C) :
    nonIntersectionalSet (removeIntersectional 𝒞 hC) = nonIntersectionalSet 𝒞 := by
  ext C₀
  simp only [mem_nonIntersectionalSet_iff]
  by_cases hC₀C : C₀ = C
  · subst hC₀C
    exact ⟨fun h ↦ ((mem_removeIntersectional_iff hC).mp h.1).2 rfl |>.elim,
      fun h ↦ (h.2 hC).elim⟩
  · constructor
    · intro h
      have hmem : C₀ ∈ 𝒞.carrier \ {C} := (mem_removeIntersectional_iff hC).mp h.1
      exact (isNonIntersectionalElem_removeIntersectional_iff 𝒞 hC hmem).mpr h
    · intro h
      have hmem : C₀ ∈ 𝒞.carrier \ {C} := ⟨h.1, hC₀C⟩
      exact (isNonIntersectionalElem_removeIntersectional_iff 𝒞 hC hmem).mp h

private lemma exists_fuzzyCovering_nonIntersectionalSet_aux :
    ∀ (n : ℕ) (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite), hfin.toFinset.card ≤ n →
      ∃ 𝒟 : FuzzyCovering U, 𝒟.carrier = nonIntersectionalSet 𝒞 ∧
        ∀ x : U, 𝒟.neighborhood x = 𝒞.neighborhood x := by
  classical
  intro n
  induction n with
  | zero =>
    intro 𝒞 hfin hcard
    have hcard0 : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hempty : 𝒞.carrier = ∅ := by
      ext C
      simpa only [Set.mem_empty_iff_false, iff_false, ← hfin.mem_toFinset, hcard0] using
        Finset.notMem_empty C
    refine ⟨𝒞, ?_, fun _ ↦ rfl⟩
    ext C
    rw [FuzzyCovering.mem_carrier_iff, mem_nonIntersectionalSet_iff, isNonIntersectionalElem_iff]
    exact ⟨fun h ↦ (Set.notMem_empty C (hempty ▸ h)).elim, fun h ↦ h.1⟩
  | succ n ih =>
    intro 𝒞 hfin hcard
    by_cases hInt : ∃ C : U → unitInterval, IsIntersectionalElem 𝒞 C
    · obtain ⟨C, hC⟩ := hInt
      let 𝒞' := removeIntersectional 𝒞 hC
      have hfin' : 𝒞'.carrier.Finite := removeIntersectional_finite hfin hC
      have hCmem : C ∈ hfin.toFinset := hfin.mem_toFinset.mpr (isIntersectionalElem_iff.mp hC).1
      have hfs_eq : hfin'.toFinset = hfin.toFinset.erase C := by
        ext D
        simp only [𝒞', Set.Finite.mem_toFinset, removeIntersectional_carrier, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.mem_erase, and_comm]
      have hlt : hfin'.toFinset.card < hfin.toFinset.card := by
        rw [hfs_eq]; exact Finset.card_erase_lt_of_mem hCmem
      obtain ⟨𝒟, h𝒟_car, h𝒟_nb⟩ := ih 𝒞' hfin' (by omega)
      exact ⟨𝒟, h𝒟_car.trans (nonIntersectionalSet_removeIntersectional 𝒞 hC),
        fun x ↦ (h𝒟_nb x).trans (neighborhood_removeIntersectional 𝒞 hC x)⟩
    · refine ⟨𝒞, ?_, fun _ ↦ rfl⟩
      ext C
      rw [FuzzyCovering.mem_carrier_iff, mem_nonIntersectionalSet_iff, isNonIntersectionalElem_iff]
      exact ⟨fun h ↦ ⟨h, fun hi ↦ hInt ⟨C, hi⟩⟩, fun h ↦ h.1⟩

/-- The non-intersectional core `IS(𝒞)` of a finite fuzzy covering `𝒞`. -/
@[expose] noncomputable def nonIntersectionalCore (𝒞 : FuzzyCovering U)
    (hfin : 𝒞.carrier.Finite) : FuzzyCovering U where
  carrier := nonIntersectionalSet 𝒞
  nonNull_mem _ hC := 𝒞.nonNull_mem _ hC.1
  cover_pos x := by
    obtain ⟨𝒟, h𝒟_car, _⟩ :=
      exists_fuzzyCovering_nonIntersectionalSet_aux hfin.toFinset.card 𝒞 hfin le_rfl
    rw [← h𝒟_car]; exact 𝒟.cover_pos x

/-- Carrier of `nonIntersectionalCore`. -/
@[simp, grind =] lemma nonIntersectionalCore_carrier (𝒞 : FuzzyCovering U)
    (hfin : 𝒞.carrier.Finite) :
    (nonIntersectionalCore 𝒞 hfin).carrier = nonIntersectionalSet 𝒞 := rfl

/-- Membership characterization for `nonIntersectionalCore`. -/
@[simp, grind =] lemma mem_nonIntersectionalCore_iff {𝒞 : FuzzyCovering U}
    (hfin : 𝒞.carrier.Finite) {C : U → unitInterval} :
    C ∈ nonIntersectionalCore 𝒞 hfin ↔ IsNonIntersectionalElem 𝒞 C := Iff.rfl

/-- Finiteness of `nonIntersectionalCore`. -/
lemma nonIntersectionalCore_finite (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    (nonIntersectionalCore 𝒞 hfin).carrier.Finite :=
  hfin.subset fun _ hC ↦ hC.1

/-- Every element of `IS(𝒞)` is non-intersectional in `IS(𝒞)`. -/
theorem isNonIntersectionalElem_of_mem_nonIntersectionalCore {𝒞 : FuzzyCovering U}
    (hfin : 𝒞.carrier.Finite) {C : U → unitInterval} (hC : C ∈ nonIntersectionalCore 𝒞 hfin) :
    IsNonIntersectionalElem (nonIntersectionalCore 𝒞 hfin) C :=
  isNonIntersectionalElem_iff.mpr ⟨hC, fun ⟨_, S, hSsub, hSne, hCeq⟩ ↦
    hC.2 ⟨hC.1, S, fun _ hD ↦ ⟨(hSsub hD).1.1, (hSsub hD).2⟩, hSne, hCeq⟩⟩

/-- Idempotency of `IS` at the set level on finite fuzzy coverings: `IS(IS(𝒞)) = IS(𝒞)`. -/
@[simp, grind =] theorem nonIntersectionalSet_idem (𝒞 : FuzzyCovering U)
    (hfin : 𝒞.carrier.Finite) :
    nonIntersectionalSet (nonIntersectionalCore 𝒞 hfin) = nonIntersectionalSet 𝒞 := by
  ext C
  simp only [mem_nonIntersectionalSet_iff]
  exact ⟨fun h ↦ h.1, fun hC ↦ isNonIntersectionalElem_of_mem_nonIntersectionalCore hfin hC⟩

/-- Idempotency of `nonIntersectionalCore` as a fuzzy covering. -/
theorem nonIntersectionalCore_idem (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    nonIntersectionalCore (nonIntersectionalCore 𝒞 hfin)
      (nonIntersectionalCore_finite 𝒞 hfin) = nonIntersectionalCore 𝒞 hfin :=
  FuzzyCovering.ext (nonIntersectionalSet_idem 𝒞 hfin)

/-- Point neighborhoods induced by `IS(𝒞)` coincide with those induced by `𝒞`. -/
theorem neighborhood_nonIntersectionalCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    (x : U) : (nonIntersectionalCore 𝒞 hfin).neighborhood x = 𝒞.neighborhood x := by
  obtain ⟨𝒟, h𝒟_car, h𝒟_nb⟩ :=
    exists_fuzzyCovering_nonIntersectionalSet_aux hfin.toFinset.card 𝒞 hfin le_rfl
  have hEq : nonIntersectionalCore 𝒞 hfin = 𝒟 := FuzzyCovering.ext h𝒟_car.symm
  rw [hEq]
  exact h𝒟_nb x

/-- The set supremum of neighborhoods over the positive support of `X` agrees for `𝒞` and
`IS(𝒞)`. -/
theorem sSup_neighborhood_nonIntersectionalCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    (X : U → unitInterval) :
    sSup {A : U → unitInterval | ∃ x : U, 0 < X x ∧ A = 𝒞.neighborhood x} =
      sSup {A : U → unitInterval |
        ∃ x : U, 0 < X x ∧ A = (nonIntersectionalCore 𝒞 hfin).neighborhood x} := by
  simp only [neighborhood_nonIntersectionalCore]

/-- Indexed supremum of neighborhoods over the positive support of `X` agrees for `𝒞` and
`IS(𝒞)`. -/
theorem iSup_neighborhood_nonIntersectionalCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    (X : U → unitInterval) :
    (⨆ (x : U) (_ : 0 < X x), 𝒞.neighborhood x) =
      ⨆ (x : U) (_ : 0 < X x), (nonIntersectionalCore 𝒞 hfin).neighborhood x :=
  iSup_congr fun x ↦ iSup_congr fun _ ↦ (neighborhood_nonIntersectionalCore 𝒞 hfin x).symm

/-- Lower approximations in `IS(𝒞)` are contained in lower approximations in `𝒞`. -/
theorem lowerApprox_nonIntersectionalCore_le (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    (X : U → unitInterval) :
    lowerApprox (nonIntersectionalCore 𝒞 hfin) X ≤ lowerApprox 𝒞 X :=
  lowerApprox_le_iff.mpr fun _ hC hCX ↦ le_lowerApprox_of_mem_of_le hC.1 hCX

private lemma abs_le {a b : unitInterval} (hle : a ≤ b) (hlt : (b : ℝ) < (a : ℝ)) : False :=
  hlt.not_ge hle

private lemma isIntersectional_pair {𝒞 : FuzzyCovering (Fin 4)} {C D₁ D₂ : Fin 4 → unitInterval}
    (hC : C ∈ 𝒞) (hD₁ : D₁ ∈ 𝒞) (hD₂ : D₂ ∈ 𝒞) (hne₁ : D₁ ≠ C) (hne₂ : D₂ ≠ C)
    (h0 : (C 0 : ℝ) = min (D₁ 0) (D₂ 0)) (h1 : (C 1 : ℝ) = min (D₁ 1) (D₂ 1))
    (h2 : (C 2 : ℝ) = min (D₁ 2) (D₂ 2)) (h3 : (C 3 : ℝ) = min (D₁ 3) (D₂ 3)) :
    IsIntersectionalElem 𝒞 C := by
  refine isIntersectionalElem_iff.mpr ⟨hC, {D₁, D₂}, ?_, ⟨D₁, Or.inl rfl⟩, ?_⟩
  · rintro D (rfl | rfl) <;> [exact ⟨hD₁, hne₁⟩; exact ⟨hD₂, hne₂⟩]
  · rw [sInf_pair]
    ext i
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;> assumption

private lemma isIntersectional_triple {𝒞 : FuzzyCovering (Fin 4)}
    {C D₁ D₂ D₃ : Fin 4 → unitInterval} (hC : C ∈ 𝒞) (hD₁ : D₁ ∈ 𝒞) (hD₂ : D₂ ∈ 𝒞)
    (hD₃ : D₃ ∈ 𝒞) (hne₁ : D₁ ≠ C) (hne₂ : D₂ ≠ C) (hne₃ : D₃ ≠ C)
    (h0 : (C 0 : ℝ) = min (D₁ 0) (min (D₂ 0) (D₃ 0)))
    (h1 : (C 1 : ℝ) = min (D₁ 1) (min (D₂ 1) (D₃ 1)))
    (h2 : (C 2 : ℝ) = min (D₁ 2) (min (D₂ 2) (D₃ 2)))
    (h3 : (C 3 : ℝ) = min (D₁ 3) (min (D₂ 3) (D₃ 3))) :
    IsIntersectionalElem 𝒞 C := by
  refine isIntersectionalElem_iff.mpr ⟨hC, {D₁, D₂, D₃}, ?_, ⟨D₁, Or.inl rfl⟩, ?_⟩
  · rintro D (rfl | rfl | rfl) <;>
      [exact ⟨hD₁, hne₁⟩; exact ⟨hD₂, hne₂⟩; exact ⟨hD₃, hne₃⟩]
  · rw [sInf_insert, sInf_pair]
    ext i
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;> assumption

private lemma not_isIntersectional_of_no_ge {𝒞 : FuzzyCovering U} {C : U → unitInterval}
    (h : ∀ B ∈ 𝒞, B ≠ C → ¬ C ≤ B) : ¬ IsIntersectionalElem 𝒞 C := by
  rintro ⟨_, S, hS, ⟨B, hBS⟩, hCeq⟩
  exact h B (hS hBS).1 (hS hBS).2 (hCeq ▸ sInf_le hBS)

/-! ### Illustrative intersectionality examples -/

/-- First basis-like fuzzy set on `Fin 4` used in the five-element intersectionality witness. -/
@[expose] def ex3_13_C17 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.2) (mkUnit 0.1) (mkUnit 0.1) (mkUnit 0.1)
/-- Second basis-like fuzzy set on `Fin 4` used in the five-element intersectionality witness. -/
@[expose] def ex3_13_C18 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.1) (mkUnit 0.2) (mkUnit 0.1) (mkUnit 0.1)
/-- Third basis-like fuzzy set on `Fin 4` used in the five-element intersectionality witness. -/
@[expose] def ex3_13_C19 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.1) (mkUnit 0.1) (mkUnit 0.2) (mkUnit 0.1)
/-- Fourth basis-like fuzzy set on `Fin 4` used in the five-element intersectionality witness. -/
@[expose] def ex3_13_C20 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.1) (mkUnit 0.1) (mkUnit 0.1) (mkUnit 0.2)
/-- Constant `0.1` fuzzy set on `Fin 4` acting as the intersectional element. -/
@[expose] def ex3_43_C31 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.1) (mkUnit 0.1) (mkUnit 0.1) (mkUnit 0.1)

/-- Five-element fuzzy covering on `Fin 4` containing four non-intersectional elements and one
intersectional element. -/
@[expose] def ex3_43_covering : FuzzyCovering (Fin 4) where
  carrier := {ex3_13_C17, ex3_13_C18, ex3_13_C19, ex3_13_C20, ex3_43_C31}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by change (0 : ℝ) < 0.2; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr ⟨_, ⟨ex3_43_C31, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, by
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;>
      · change (0 : ℝ) < 0.1; norm_num⟩

private lemma ex3_43_C31_isIntersectional : IsIntersectionalElem ex3_43_covering ex3_43_C31 :=
  isIntersectional_pair (𝒞 := ex3_43_covering)
    (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl))
    (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl)))
    (ne_of_apply_coe_ne 0 (by norm_num [ex3_13_C17, ex3_43_C31]))
    (ne_of_apply_coe_ne 1 (by norm_num [ex3_13_C18, ex3_43_C31]))
    (by norm_num [ex3_43_C31, ex3_13_C17, ex3_13_C18])
    (by norm_num [ex3_43_C31, ex3_13_C17, ex3_13_C18])
    (by norm_num [ex3_43_C31, ex3_13_C17, ex3_13_C18])
    (by norm_num [ex3_43_C31, ex3_13_C17, ex3_13_C18])

/-- Exact characterization of `nonIntersectionalSet ex3_43_covering`. -/
lemma ex3_43_nonIntersectionalSet :
    nonIntersectionalSet ex3_43_covering =
      {ex3_13_C17, ex3_13_C18, ex3_13_C19, ex3_13_C20} := by
  ext D
  rw [mem_nonIntersectionalSet_iff, isNonIntersectionalElem_iff]
  refine ⟨fun ⟨hDmem, hDn⟩ ↦ ?_, fun hD ↦ ?_⟩
  · rcases hDmem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (hDn ex3_43_C31_isIntersectional).elim
  · have hDmem : D ∈ ex3_43_covering := by
      rw [← FuzzyCovering.mem_carrier_iff]
      rcases hD with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨hDmem, not_isIntersectional_of_no_ge fun B hB hne hle ↦ ?_⟩
    rcases hD with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact abs_le (hle 0) (by norm_num [ex3_13_C17, ex3_13_C18])
    · exact abs_le (hle 0) (by norm_num [ex3_13_C17, ex3_13_C19])
    · exact abs_le (hle 0) (by norm_num [ex3_13_C17, ex3_13_C20])
    · exact abs_le (hle 0) (by norm_num [ex3_13_C17, ex3_43_C31])
    · exact abs_le (hle 1) (by norm_num [ex3_13_C18, ex3_13_C17])
    · exact hne rfl
    · exact abs_le (hle 1) (by norm_num [ex3_13_C18, ex3_13_C19])
    · exact abs_le (hle 1) (by norm_num [ex3_13_C18, ex3_13_C20])
    · exact abs_le (hle 1) (by norm_num [ex3_13_C18, ex3_43_C31])
    · exact abs_le (hle 2) (by norm_num [ex3_13_C19, ex3_13_C17])
    · exact abs_le (hle 2) (by norm_num [ex3_13_C19, ex3_13_C18])
    · exact hne rfl
    · exact abs_le (hle 2) (by norm_num [ex3_13_C19, ex3_13_C20])
    · exact abs_le (hle 2) (by norm_num [ex3_13_C19, ex3_43_C31])
    · exact abs_le (hle 3) (by norm_num [ex3_13_C20, ex3_13_C17])
    · exact abs_le (hle 3) (by norm_num [ex3_13_C20, ex3_13_C18])
    · exact abs_le (hle 3) (by norm_num [ex3_13_C20, ex3_13_C19])
    · exact hne rfl
    · exact abs_le (hle 3) (by norm_num [ex3_13_C20, ex3_43_C31])

/-- First member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C32 : Fin 4 → unitInterval := fn4 (mkUnit 0.1) 0 0 0
/-- Second member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C33 : Fin 4 → unitInterval := fn4 0 (mkUnit 0.1) 0 0
/-- Third member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C34 : Fin 4 → unitInterval := fn4 (mkUnit 0.1) (mkUnit 0.2) 0 0
/-- Fourth member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C35 : Fin 4 → unitInterval := fn4 (mkUnit 0.1) 0 (mkUnit 0.1) 0
/-- Fifth member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C36 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.4) (mkUnit 0.2) (mkUnit 0.1) 0
/-- Sixth member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C37 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.1) (mkUnit 0.2) 0 (mkUnit 0.1)
/-- Seventh member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C38 : Fin 4 → unitInterval :=
  fn4 (mkUnit 0.1) 0 (mkUnit 0.1) (mkUnit 0.5)
/-- Eighth member of the eight-element fuzzy covering witnessing non-monotonicity of upper
approximations under core reduction. -/
@[expose] def ex3_45_C39 : Fin 4 → unitInterval :=
  fn4 0 (mkUnit 0.1) (mkUnit 0.4) (mkUnit 0.4)

/-- Eight-element fuzzy covering on `Fin 4` witnessing that `X̄_𝒞 ≤ X̄_{IS(𝒞)}` fails in
general. -/
@[expose] def ex3_45_covering : FuzzyCovering (Fin 4) where
  carrier := {ex3_45_C32, ex3_45_C33, ex3_45_C34, ex3_45_C35,
    ex3_45_C36, ex3_45_C37, ex3_45_C38, ex3_45_C39}
  nonNull_mem C hC := by
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨1, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.4; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨1, by change (0 : ℝ) < 0.1; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr (by
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact ⟨_, ⟨ex3_45_C36, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩,
        by change (0 : ℝ) < 0.4; norm_num⟩
    · exact ⟨_, ⟨ex3_45_C36, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩,
        by change (0 : ℝ) < 0.2; norm_num⟩
    · exact ⟨_, ⟨ex3_45_C39, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
        rfl⟩, by change (0 : ℝ) < 0.4; norm_num⟩
    · exact ⟨_, ⟨ex3_45_C38, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        rfl⟩, by change (0 : ℝ) < 0.5; norm_num⟩)

/-- Finiteness of `ex3_45_covering`. -/
lemma ex3_45_covering_finite : ex3_45_covering.carrier.Finite :=
  (((((((Set.finite_singleton ex3_45_C39).insert ex3_45_C38).insert ex3_45_C37).insert
    ex3_45_C36).insert ex3_45_C35).insert ex3_45_C34).insert ex3_45_C33).insert ex3_45_C32

/-- Target fuzzy set on `Fin 4` separating `X̄_𝒞` from `X̄_{IS(𝒞)}`. -/
@[expose] def ex3_45_X : Fin 4 → unitInterval := fn4 (mkUnit 0.4) (mkUnit 0.2) 0 0

/-- Exact characterization of `nonIntersectionalSet ex3_45_covering`. -/
lemma ex3_45_nonIntersectionalSet :
    nonIntersectionalSet ex3_45_covering =
      {ex3_45_C36, ex3_45_C37, ex3_45_C38, ex3_45_C39} := by
  have hm32 : ex3_45_C32 ∈ ex3_45_covering := FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl)
  have hm33 : ex3_45_C33 ∈ ex3_45_covering :=
    FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl))
  have hm34 : ex3_45_C34 ∈ ex3_45_covering :=
    FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr (Or.inl rfl)))
  have hm35 : ex3_45_C35 ∈ ex3_45_covering :=
    FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hm36 : ex3_45_C36 ∈ ex3_45_covering :=
    FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hm37 : ex3_45_C37 ∈ ex3_45_covering :=
    FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hm38 : ex3_45_C38 ∈ ex3_45_covering :=
    FuzzyCovering.mem_carrier_iff.mp
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hm39 : ex3_45_C39 ∈ ex3_45_covering :=
    FuzzyCovering.mem_carrier_iff.mp
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have h32 : IsIntersectionalElem ex3_45_covering ex3_45_C32 :=
    isIntersectional_triple hm32 hm36 hm37 hm38
      (ne_of_apply_coe_ne 0 (by norm_num [ex3_45_C36, ex3_45_C32]))
      (ne_of_apply_coe_ne 1 (by norm_num [ex3_45_C37, ex3_45_C32]))
      (ne_of_apply_coe_ne 2 (by norm_num [ex3_45_C38, ex3_45_C32]))
      (by norm_num [ex3_45_C32, ex3_45_C36, ex3_45_C37, ex3_45_C38])
      (by norm_num [ex3_45_C32, ex3_45_C36, ex3_45_C37, ex3_45_C38])
      (by norm_num [ex3_45_C32, ex3_45_C36, ex3_45_C37, ex3_45_C38])
      (by norm_num [ex3_45_C32, ex3_45_C36, ex3_45_C37, ex3_45_C38])
  have h33 : IsIntersectionalElem ex3_45_covering ex3_45_C33 :=
    isIntersectional_triple hm33 hm36 hm37 hm39
      (ne_of_apply_coe_ne 0 (by norm_num [ex3_45_C36, ex3_45_C33]))
      (ne_of_apply_coe_ne 0 (by norm_num [ex3_45_C37, ex3_45_C33]))
      (ne_of_apply_coe_ne 2 (by norm_num [ex3_45_C39, ex3_45_C33]))
      (by norm_num [ex3_45_C33, ex3_45_C36, ex3_45_C37, ex3_45_C39])
      (by norm_num [ex3_45_C33, ex3_45_C36, ex3_45_C37, ex3_45_C39])
      (by norm_num [ex3_45_C33, ex3_45_C36, ex3_45_C37, ex3_45_C39])
      (by norm_num [ex3_45_C33, ex3_45_C36, ex3_45_C37, ex3_45_C39])
  have h34 : IsIntersectionalElem ex3_45_covering ex3_45_C34 :=
    isIntersectional_pair hm34 hm36 hm37
      (ne_of_apply_coe_ne 0 (by norm_num [ex3_45_C36, ex3_45_C34]))
      (ne_of_apply_coe_ne 3 (by norm_num [ex3_45_C37, ex3_45_C34]))
      (by norm_num [ex3_45_C34, ex3_45_C36, ex3_45_C37])
      (by norm_num [ex3_45_C34, ex3_45_C36, ex3_45_C37])
      (by norm_num [ex3_45_C34, ex3_45_C36, ex3_45_C37])
      (by norm_num [ex3_45_C34, ex3_45_C36, ex3_45_C37])
  have h35 : IsIntersectionalElem ex3_45_covering ex3_45_C35 :=
    isIntersectional_pair hm35 hm36 hm38
      (ne_of_apply_coe_ne 0 (by norm_num [ex3_45_C36, ex3_45_C35]))
      (ne_of_apply_coe_ne 3 (by norm_num [ex3_45_C38, ex3_45_C35]))
      (by norm_num [ex3_45_C35, ex3_45_C36, ex3_45_C38])
      (by norm_num [ex3_45_C35, ex3_45_C36, ex3_45_C38])
      (by norm_num [ex3_45_C35, ex3_45_C36, ex3_45_C38])
      (by norm_num [ex3_45_C35, ex3_45_C36, ex3_45_C38])
  ext D
  rw [mem_nonIntersectionalSet_iff, isNonIntersectionalElem_iff]
  refine ⟨fun ⟨hDmem, hDn⟩ ↦ ?_, fun hD ↦ ?_⟩
  · rcases hDmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hDn h32).elim
    · exact (hDn h33).elim
    · exact (hDn h34).elim
    · exact (hDn h35).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · refine ⟨?_, not_isIntersectional_of_no_ge fun B hB hne hle ↦ ?_⟩
    · rcases hD with rfl | rfl | rfl | rfl
      · exact hm36
      · exact hm37
      · exact hm38
      · exact hm39
    · rcases hD with rfl | rfl | rfl | rfl <;>
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact abs_le (hle 0) (by norm_num [ex3_45_C36, ex3_45_C32])
      · exact abs_le (hle 0) (by norm_num [ex3_45_C36, ex3_45_C33])
      · exact abs_le (hle 0) (by norm_num [ex3_45_C36, ex3_45_C34])
      · exact abs_le (hle 0) (by norm_num [ex3_45_C36, ex3_45_C35])
      · exact hne rfl
      · exact abs_le (hle 0) (by norm_num [ex3_45_C36, ex3_45_C37])
      · exact abs_le (hle 0) (by norm_num [ex3_45_C36, ex3_45_C38])
      · exact abs_le (hle 0) (by norm_num [ex3_45_C36, ex3_45_C39])
      · exact abs_le (hle 1) (by norm_num [ex3_45_C37, ex3_45_C32])
      · exact abs_le (hle 1) (by norm_num [ex3_45_C37, ex3_45_C33])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C37, ex3_45_C34])
      · exact abs_le (hle 1) (by norm_num [ex3_45_C37, ex3_45_C35])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C37, ex3_45_C36])
      · exact hne rfl
      · exact abs_le (hle 1) (by norm_num [ex3_45_C37, ex3_45_C38])
      · exact abs_le (hle 1) (by norm_num [ex3_45_C37, ex3_45_C39])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C38, ex3_45_C32])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C38, ex3_45_C33])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C38, ex3_45_C34])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C38, ex3_45_C35])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C38, ex3_45_C36])
      · exact abs_le (hle 3) (by norm_num [ex3_45_C38, ex3_45_C37])
      · exact hne rfl
      · exact abs_le (hle 3) (by norm_num [ex3_45_C38, ex3_45_C39])
      · exact abs_le (hle 2) (by norm_num [ex3_45_C39, ex3_45_C32])
      · exact abs_le (hle 2) (by norm_num [ex3_45_C39, ex3_45_C33])
      · exact abs_le (hle 2) (by norm_num [ex3_45_C39, ex3_45_C34])
      · exact abs_le (hle 2) (by norm_num [ex3_45_C39, ex3_45_C35])
      · exact abs_le (hle 2) (by norm_num [ex3_45_C39, ex3_45_C36])
      · exact abs_le (hle 2) (by norm_num [ex3_45_C39, ex3_45_C37])
      · exact abs_le (hle 2) (by norm_num [ex3_45_C39, ex3_45_C38])
      · exact hne rfl

/-- Exact evaluation of `upperApprox ex3_45_covering ex3_45_X`. -/
lemma ex3_45_upperApprox :
    upperApprox ex3_45_covering ex3_45_X = fn4 (mkUnit 0.1) (mkUnit 0.2) 0 0 := by
  have hlow : lowerApprox ex3_45_covering ex3_45_X = fn4 (mkUnit 0.1) (mkUnit 0.2) 0 0 := by
    refine le_antisymm (lowerApprox_le_iff.mpr fun C hC hCX ↦ ?_) ?_
    · rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C32]
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C33]
      · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C34]
      · exact (abs_le (hCX 2) (by norm_num [ex3_45_C35, ex3_45_X])).elim
      · exact (abs_le (hCX 2) (by norm_num [ex3_45_C36, ex3_45_X])).elim
      · exact (abs_le (hCX 3) (by norm_num [ex3_45_C37, ex3_45_X])).elim
      · exact (abs_le (hCX 2) (by norm_num [ex3_45_C38, ex3_45_X])).elim
      · exact (abs_le (hCX 2) (by norm_num [ex3_45_C39, ex3_45_X])).elim
    · exact le_lowerApprox_of_mem_of_le
        (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr (Or.inl rfl))))
        (by refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C34, ex3_45_X])
  refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, hlow.le⟩)
    (hlow.ge.trans (lowerApprox_le_upperApprox _ _))
  rw [hlow] at hlx
  exfalso
  rcases fin4_eq x with rfl | rfl | rfl | rfl
  · have : (0.1 : ℝ) = 0 := congrArg Subtype.val hlx; norm_num at this
  · have : (0.2 : ℝ) = 0 := congrArg Subtype.val hlx; norm_num at this
  · exact lt_irrefl (0 : unitInterval) hx
  · exact lt_irrefl (0 : unitInterval) hx

/-- Exact evaluation of `upperApprox (nonIntersectionalCore ex3_45_covering ...) ex3_45_X`. -/
lemma ex3_45_upperApprox_core :
    upperApprox (nonIntersectionalCore ex3_45_covering ex3_45_covering_finite) ex3_45_X =
      fn4 (mkUnit 0.1) (mkUnit 0.1) 0 0 := by
  have hcore_low :
      lowerApprox (nonIntersectionalCore ex3_45_covering ex3_45_covering_finite) ex3_45_X = ⊥ := by
    refine le_antisymm (lowerApprox_le_iff.mpr fun C hC hCX ↦ ?_) bot_le
    exfalso
    have hmem : C ∈ ({ex3_45_C36, ex3_45_C37, ex3_45_C38, ex3_45_C39} :
        Set (Fin 4 → unitInterval)) := by
      rw [← ex3_45_nonIntersectionalSet]; exact hC
    rcases hmem with rfl | rfl | rfl | rfl
    · exact abs_le (hCX 2) (by norm_num [ex3_45_C36, ex3_45_X])
    · exact abs_le (hCX 3) (by norm_num [ex3_45_C37, ex3_45_X])
    · exact abs_le (hCX 2) (by norm_num [ex3_45_C38, ex3_45_X])
    · exact abs_le (hCX 2) (by norm_num [ex3_45_C39, ex3_45_X])
  have hnb0 : ex3_45_covering.neighborhood 0 = ex3_45_C32 := by
    refine le_antisymm (ex3_45_covering.neighborhood_le_of_mem_of_pos
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl))
      (by change (0 : ℝ) < 0.1; norm_num))
      (FuzzyCovering.le_neighborhood_iff.mpr fun C hC hpos ↦ ?_)
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact (lt_irrefl (0 : unitInterval) hpos).elim
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C32, ex3_45_C34]
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C32, ex3_45_C35]
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C32, ex3_45_C36]
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C32, ex3_45_C37]
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C32, ex3_45_C38]
    · exact (lt_irrefl (0 : unitInterval) hpos).elim
  have hnb1 : ex3_45_covering.neighborhood 1 = ex3_45_C33 := by
    refine le_antisymm (ex3_45_covering.neighborhood_le_of_mem_of_pos
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl)))
      (by change (0 : ℝ) < 0.1; norm_num))
      (FuzzyCovering.le_neighborhood_iff.mpr fun C hC hpos ↦ ?_)
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (lt_irrefl (0 : unitInterval) hpos).elim
    · exact le_rfl
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C33, ex3_45_C34]
    · exact (lt_irrefl (0 : unitInterval) hpos).elim
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C33, ex3_45_C36]
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C33, ex3_45_C37]
    · exact (lt_irrefl (0 : unitInterval) hpos).elim
    · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C33, ex3_45_C39]
  refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x hx _ ↦ ?_, hcore_low ▸ bot_le⟩) ?_
  · rw [neighborhood_nonIntersectionalCore ex3_45_covering ex3_45_covering_finite x]
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · rw [hnb0]; refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C32]
    · rw [hnb1]; refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex3_45_C33]
    · exact (lt_irrefl (0 : unitInterval) hx).elim
    · exact (lt_irrefl (0 : unitInterval) hx).elim
  · have h0 := neighborhood_le_upperApprox (x := 0)
      (nonIntersectionalCore ex3_45_covering ex3_45_covering_finite) ex3_45_X
      (by change (0 : ℝ) < 0.4; norm_num) (congrFun hcore_low 0)
    have h1 := neighborhood_le_upperApprox (x := 1)
      (nonIntersectionalCore ex3_45_covering ex3_45_covering_finite) ex3_45_X
      (by change (0 : ℝ) < 0.2; norm_num) (congrFun hcore_low 1)
    rw [neighborhood_nonIntersectionalCore, hnb0] at h0
    rw [neighborhood_nonIntersectionalCore, hnb1] at h1
    intro i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h0 0
    · exact h1 1
    · exact unitInterval.nonneg _
    · exact unitInterval.nonneg _

/-- Upper approximation of `ex3_45_X` in `ex3_45_covering` is not contained in its upper
approximation in `nonIntersectionalCore ex3_45_covering`. -/
lemma ex3_45_not_upperApprox_le :
    ¬ upperApprox ex3_45_covering ex3_45_X ≤
      upperApprox (nonIntersectionalCore ex3_45_covering ex3_45_covering_finite) ex3_45_X := by
  rw [ex3_45_upperApprox, ex3_45_upperApprox_core]
  intro hle
  have h1 : ((mkUnit 0.2 : unitInterval) : ℝ) ≤ (mkUnit 0.1 : unitInterval) := hle 1
  norm_num [coe_mkUnit] at h1

end IntersectionalityAndCore

end Papers.arxiv_1204_0072

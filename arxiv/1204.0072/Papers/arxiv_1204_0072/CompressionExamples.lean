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
public import Papers.arxiv_1204_0072.Compression
public import Papers.arxiv_1204_0072.CoveringOperations

import Mathlib.Tactic.FinCases

/-!
# Eight-Car Evaluation System (Example 5.8 and Table 3)

Formalizes Example 5.8 and Table 3 (`main.tex`, lines 2371–2488
and 2847–2866) of `arXiv:1204.0072v2` (*Generalized fuzzy rough sets based on fuzzy coverings*, by
Guangming Lang, Qingguo Li, and Lankun Guo):

- Construction of the four attribute fuzzy coverings (`ex5_8_C_price`, `ex5_8_C_structure`,
  `ex5_8_C_size`, `ex5_8_C_appearance`) and combined system `ex5_8_Delta` on `Fin 8`.
- Exact computation of all five equivalence-class partitions in Table 3 (`ex5_8_table3_partitions`).
- Construction of the compression surjection `ex5_8_f : Fin 8 → Fin 4`, proof of
  `ex5_8_isHomomorphism`, exact pushforward coverings (`ex5_8_pushforward_carriers`), superfluity
  of the appearance attribute (`ex5_8_appearance_superfluous`), and reduct equivalence
  (`ex5_8_reduct`).

## Source correspondence

Example 5.8 (`main.tex:2371–2488`) and Table 3 (`main.tex:2847–2866`) of
`main.tex` (`arXiv:1204.0072v2`).
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section PrivateHelpers

@[simp] private lemma fn4_0' {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 0 = a0 := rfl
@[simp] private lemma fn4_1' {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 1 = a1 := rfl
@[simp] private lemma fn4_2' {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 2 = a2 := rfl
@[simp] private lemma fn4_3' {α : Type*} (a0 a1 a2 a3 : α) : fn4 a0 a1 a2 a3 3 = a3 := rfl
@[simp] private lemma fn8_0' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 0 = a0 := rfl
@[simp] private lemma fn8_1' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 1 = a1 := rfl
@[simp] private lemma fn8_2' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 2 = a2 := rfl
@[simp] private lemma fn8_3' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 3 = a3 := rfl
@[simp] private lemma fn8_4' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 4 = a4 := rfl
@[simp] private lemma fn8_5' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 5 = a5 := rfl
@[simp] private lemma fn8_6' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 6 = a6 := rfl
@[simp] private lemma fn8_7' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    fn8 a0 a1 a2 a3 a4 a5 a6 a7 7 = a7 := rfl

private lemma fin8_eq (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by fin_cases x <;> simp

private lemma fin8_le {A B : Fin 8 → unitInterval}
    (h0 : (A 0 : ℝ) ≤ B 0) (h1 : (A 1 : ℝ) ≤ B 1)
    (h2 : (A 2 : ℝ) ≤ B 2) (h3 : (A 3 : ℝ) ≤ B 3)
    (h4 : (A 4 : ℝ) ≤ B 4) (h5 : (A 5 : ℝ) ≤ B 5)
    (h6 : (A 6 : ℝ) ≤ B 6) (h7 : (A 7 : ℝ) ≤ B 7) : A ≤ B := fun i ↦ by
  rcases fin8_eq i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma ne_of_apply_coe_ne {α : Type*} {A B : α → unitInterval} (x : α)
    (h : (A x : ℝ) ≠ (B x : ℝ)) : A ≠ B :=
  fun heq ↦ h (congrArg Subtype.val (congrFun heq x))

private lemma familyInducedCovering_congr {U : Type*} {Δ₁ Δ₂ : Set (FuzzyCovering U)}
    (hEq : Δ₁ = Δ₂) (h₁ : Δ₁.Finite) (hfin₁ : ∀ 𝒞 ∈ Δ₁, 𝒞.carrier.Finite)
    (h₂ : Δ₂.Finite) (hfin₂ : ∀ 𝒞 ∈ Δ₂, 𝒞.carrier.Finite) :
    familyInducedCovering Δ₁ h₁ hfin₁ = familyInducedCovering Δ₂ h₂ hfin₂ := by
  subst hEq; rfl

end PrivateHelpers

section Example5_8

private noncomputable def ex5_8_p1 : Fin 8 → unitInterval :=
  fn8 1 1 (mkUnit 0.5) 1 (mkUnit 0.5) 1 1 1
private noncomputable def ex5_8_p2 : Fin 8 → unitInterval :=
  fn8 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) 1 (mkUnit 0.5) (mkUnit 0.5) 1 1
private noncomputable def ex5_8_p3 : Fin 8 → unitInterval :=
  fn8 0 0 1 (mkUnit 0.5) 1 1 (mkUnit 0.5) (mkUnit 0.5)

private noncomputable def ex5_8_st1 : Fin 8 → unitInterval :=
  fn8 0 0 1 0 1 0 0 0
private noncomputable def ex5_8_st2 : Fin 8 → unitInterval :=
  fn8 1 1 (mkUnit 0.5) 1 (mkUnit 0.5) 1 1 1
private noncomputable def ex5_8_st3 : Fin 8 → unitInterval :=
  fn8 1 1 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) 0 (mkUnit 0.5) (mkUnit 0.5)

private noncomputable def ex5_8_sz1 : Fin 8 → unitInterval :=
  fn8 1 1 1 0 1 1 0 0
private noncomputable def ex5_8_sz2 : Fin 8 → unitInterval :=
  fn8 (mkUnit 0.5) (mkUnit 0.5) 1 (mkUnit 0.5) 1 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5)
private noncomputable def ex5_8_sz3 : Fin 8 → unitInterval :=
  fn8 1 1 1 1 1 (mkUnit 0.5) 1 1

private noncomputable def ex5_8_ap1 : Fin 8 → unitInterval :=
  fn8 1 1 (mkUnit 0.5) 1 (mkUnit 0.5) 1 1 1
private noncomputable def ex5_8_ap2 : Fin 8 → unitInterval :=
  fn8 1 1 (mkUnit 0.5) 1 (mkUnit 0.5) 1 1 1
private noncomputable def ex5_8_ap3 : Fin 8 → unitInterval :=
  fn8 1 1 1 1 1 (mkUnit 0.5) 1 1

/-- Price-attribute fuzzy covering of the eight-car universe `Fin 8`. -/
noncomputable def ex5_8_C_price : FuzzyCovering (Fin 8) where
  carrier := {ex5_8_p1, ex5_8_p2, ex5_8_p3}
  nonNull_mem := by
    rintro _ (rfl | rfl | rfl) <;> [exact ⟨0, zero_lt_one⟩; exact ⟨3, zero_lt_one⟩;
      exact ⟨2, zero_lt_one⟩]
  cover_pos x := lt_sSup_iff.mpr ⟨ex5_8_p1 x, ⟨ex5_8_p1, Or.inl rfl, rfl⟩, by
    fin_cases x <;> change (0 : ℝ) < _ <;> norm_num [ex5_8_p1, coe_mkUnit]⟩

/-- Structure-attribute fuzzy covering of the eight-car universe `Fin 8`. -/
noncomputable def ex5_8_C_structure : FuzzyCovering (Fin 8) where
  carrier := {ex5_8_st1, ex5_8_st2, ex5_8_st3}
  nonNull_mem := by
    rintro _ (rfl | rfl | rfl) <;> [exact ⟨2, zero_lt_one⟩; exact ⟨0, zero_lt_one⟩;
      exact ⟨0, zero_lt_one⟩]
  cover_pos x := lt_sSup_iff.mpr ⟨ex5_8_st2 x, ⟨ex5_8_st2, Or.inr (Or.inl rfl), rfl⟩, by
    fin_cases x <;> change (0 : ℝ) < _ <;> norm_num [ex5_8_st2, coe_mkUnit]⟩

/-- Size-attribute fuzzy covering of the eight-car universe `Fin 8`. -/
noncomputable def ex5_8_C_size : FuzzyCovering (Fin 8) where
  carrier := {ex5_8_sz1, ex5_8_sz2, ex5_8_sz3}
  nonNull_mem := by
    rintro _ (rfl | rfl | rfl) <;> [exact ⟨0, zero_lt_one⟩; exact ⟨2, zero_lt_one⟩;
      exact ⟨0, zero_lt_one⟩]
  cover_pos x := lt_sSup_iff.mpr ⟨ex5_8_sz3 x, ⟨ex5_8_sz3, Or.inr (Or.inr rfl), rfl⟩, by
    fin_cases x <;> change (0 : ℝ) < _ <;> norm_num [ex5_8_sz3, coe_mkUnit]⟩

/-- Appearance-attribute fuzzy covering of the eight-car universe `Fin 8`. -/
noncomputable def ex5_8_C_appearance : FuzzyCovering (Fin 8) where
  carrier := {ex5_8_ap1, ex5_8_ap2, ex5_8_ap3}
  nonNull_mem := by rintro _ (rfl | rfl | rfl) <;> exact ⟨0, zero_lt_one⟩
  cover_pos x := lt_sSup_iff.mpr ⟨ex5_8_ap1 x, ⟨ex5_8_ap1, Or.inl rfl, rfl⟩, by
    fin_cases x <;> change (0 : ℝ) < _ <;> norm_num [ex5_8_ap1, coe_mkUnit]⟩

private lemma ex5_8_C_price_carrier :
    ex5_8_C_price.carrier = {ex5_8_p1, ex5_8_p2, ex5_8_p3} := rfl
private lemma ex5_8_C_structure_carrier :
    ex5_8_C_structure.carrier = {ex5_8_st1, ex5_8_st2, ex5_8_st3} := rfl
private lemma ex5_8_C_size_carrier :
    ex5_8_C_size.carrier = {ex5_8_sz1, ex5_8_sz2, ex5_8_sz3} := rfl
private lemma ex5_8_C_appearance_carrier :
    ex5_8_C_appearance.carrier = {ex5_8_ap1, ex5_8_ap2, ex5_8_ap3} := rfl

/-- Complete four-attribute fuzzy covering system for the eight-car evaluation problem. -/
noncomputable def ex5_8_Delta : Set (FuzzyCovering (Fin 8)) :=
  {ex5_8_C_price, ex5_8_C_structure, ex5_8_C_size, ex5_8_C_appearance}

/-- Finiteness of `ex5_8_Delta`. -/
lemma ex5_8_Delta_finite : ex5_8_Delta.Finite :=
  (((Set.finite_singleton ex5_8_C_appearance).insert ex5_8_C_size).insert
    ex5_8_C_structure).insert ex5_8_C_price

/-- Every covering in `ex5_8_Delta` has a finite carrier. -/
lemma ex5_8_Delta_members_finite : ∀ 𝒞 ∈ ex5_8_Delta, 𝒞.carrier.Finite := by
  rintro _ (rfl | rfl | rfl | rfl)
  · rw [ex5_8_C_price_carrier]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  · rw [ex5_8_C_structure_carrier]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  · rw [ex5_8_C_size_carrier]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  · rw [ex5_8_C_appearance_carrier]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))

private noncomputable def ex5_8_price_nbhd_rest : Fin 8 → unitInterval :=
  fn8 0 0 (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5) (mkUnit 0.5)

private noncomputable def ex5_8_st_nbhd_mid : Fin 8 → unitInterval :=
  fn8 0 0 (mkUnit 0.5) 0 (mkUnit 0.5) 0 0 0

private noncomputable def ex5_8_sz_nbhd_main : Fin 8 → unitInterval :=
  fn8 (mkUnit 0.5) (mkUnit 0.5) 1 0 1 (mkUnit 0.5) 0 0

private noncomputable def ex5_8_ap_nbhd_all : Fin 8 → unitInterval :=
  fn8 1 1 (mkUnit 0.5) 1 (mkUnit 0.5) (mkUnit 0.5) 1 1

private lemma ex5_8_price_nbhd_01 (x : Fin 8) (hx : x = 0 ∨ x = 1) :
    ex5_8_C_price.neighborhood x = ex5_8_p2 := by
  refine le_antisymm (ex5_8_C_price.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl))) ?_) ?_
  · rcases hx with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC hCx i ↦ ?_
    rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_price_carrier] at hC
    rcases hC with rfl | rfl | rfl
    · fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_p2, ex5_8_p1, coe_mkUnit])
    · exact le_rfl
    · exfalso; rcases hx with rfl | rfl <;> exact lt_irrefl (0 : unitInterval) hCx

private lemma ex5_8_price_nbhd_rest_eq (x : Fin 8)
    (hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) :
    ex5_8_C_price.neighborhood x = ex5_8_price_nbhd_rest := by
  refine le_antisymm ?_ ?_
  · have h1 := ex5_8_C_price.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl)) (by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
          norm_num [ex5_8_p1, coe_mkUnit])
    have h2 := ex5_8_C_price.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl))) (by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
          norm_num [ex5_8_p2, coe_mkUnit])
    have h3 := ex5_8_C_price.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr rfl))) (by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
          norm_num [ex5_8_p3, coe_mkUnit])
    exact fin8_le (h3 0) (h3 1) (h1 2) (h3 3) (h1 4) (h2 5) (h3 6) (h3 7)
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ i ↦ ?_
    rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_price_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> fin_cases i <;>
      exact Subtype.coe_le_coe.mp (by
        norm_num [ex5_8_price_nbhd_rest, ex5_8_p1, ex5_8_p2, ex5_8_p3, coe_mkUnit])

private lemma ex5_8_structure_nbhd_main (x : Fin 8)
    (hx : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 6 ∨ x = 7) :
    ex5_8_C_structure.neighborhood x = ex5_8_st3 := by
  refine le_antisymm (ex5_8_C_structure.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr rfl))) ?_) ?_
  · rcases hx with rfl | rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
      norm_num [ex5_8_st3, coe_mkUnit]
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC hCx i ↦ ?_
    rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_structure_carrier] at hC
    rcases hC with rfl | rfl | rfl
    · exfalso; rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact lt_irrefl (0 : unitInterval) hCx
    · fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_st3, ex5_8_st2, coe_mkUnit])
    · exact le_rfl

private lemma ex5_8_structure_nbhd_24 (x : Fin 8) (hx : x = 2 ∨ x = 4) :
    ex5_8_C_structure.neighborhood x = ex5_8_st_nbhd_mid := by
  refine le_antisymm ?_ ?_
  · have h1 := ex5_8_C_structure.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl))
      (by rcases hx with rfl | rfl <;> exact zero_lt_one)
    have h2 := ex5_8_C_structure.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl)))
      (by rcases hx with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num)
    exact fin8_le (h1 0) (h1 1) (h2 2) (h1 3) (h2 4) (h1 5) (h1 6) (h1 7)
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ i ↦ ?_
    rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_structure_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> fin_cases i <;>
      exact Subtype.coe_le_coe.mp (by
        norm_num [ex5_8_st_nbhd_mid, ex5_8_st1, ex5_8_st2, ex5_8_st3, coe_mkUnit])

private lemma ex5_8_structure_nbhd_5 : ex5_8_C_structure.neighborhood 5 = ex5_8_st2 := by
  refine le_antisymm (ex5_8_C_structure.neighborhood_le_of_mem_of_pos (x := 5)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl))) zero_lt_one) ?_
  refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC hCx ↦ ?_
  rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_structure_carrier] at hC
  rcases hC with rfl | rfl | rfl
  · exact False.elim (lt_irrefl (0 : unitInterval) hCx)
  · exact le_rfl
  · exact False.elim (lt_irrefl (0 : unitInterval) hCx)

private lemma ex5_8_size_nbhd_main_eq (x : Fin 8)
    (hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5) :
    ex5_8_C_size.neighborhood x = ex5_8_sz_nbhd_main := by
  refine le_antisymm ?_ ?_
  · have h1 := ex5_8_C_size.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl))
      (by rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact zero_lt_one)
    have h2 := ex5_8_C_size.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl))) (by
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
          norm_num [ex5_8_sz2, coe_mkUnit])
    exact fin8_le (h2 0) (h2 1) (h1 2) (h1 3) (h1 4) (h2 5) (h1 6) (h1 7)
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ i ↦ ?_
    rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_size_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> fin_cases i <;>
      exact Subtype.coe_le_coe.mp (by
        norm_num [ex5_8_sz_nbhd_main, ex5_8_sz1, ex5_8_sz2, ex5_8_sz3, coe_mkUnit])

private lemma ex5_8_size_nbhd_367 (x : Fin 8) (hx : x = 3 ∨ x = 6 ∨ x = 7) :
    ex5_8_C_size.neighborhood x = ex5_8_sz2 := by
  refine le_antisymm (ex5_8_C_size.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl))) ?_) ?_
  · rcases hx with rfl | rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC hCx i ↦ ?_
    rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_size_carrier] at hC
    rcases hC with rfl | rfl | rfl
    · exfalso; rcases hx with rfl | rfl | rfl <;> exact lt_irrefl (0 : unitInterval) hCx
    · exact le_rfl
    · fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_sz2, ex5_8_sz3, coe_mkUnit])

private lemma ex5_8_appearance_nbhd (x : Fin 8) :
    ex5_8_C_appearance.neighborhood x = ex5_8_ap_nbhd_all := by
  refine le_antisymm ?_ ?_
  · have h1 := ex5_8_C_appearance.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl)) (by
        fin_cases x <;> change (0 : ℝ) < _ <;> norm_num [ex5_8_ap1, coe_mkUnit])
    have h3 := ex5_8_C_appearance.neighborhood_le_of_mem_of_pos (x := x)
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr rfl))) (by
        fin_cases x <;> change (0 : ℝ) < _ <;> norm_num [ex5_8_ap3, coe_mkUnit])
    exact fin8_le (h1 0) (h1 1) (h1 2) (h1 3) (h1 4) (h3 5) (h1 6) (h1 7)
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ i ↦ ?_
    rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_appearance_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> fin_cases i <;>
      exact Subtype.coe_le_coe.mp (by
        norm_num [ex5_8_ap_nbhd_all, ex5_8_ap1, ex5_8_ap2, ex5_8_ap3, coe_mkUnit])

private lemma ex5_8_price_r_iff (x y : Fin 8) :
    ex5_8_C_price.neighborhood x = ex5_8_C_price.neighborhood y ↔
      ((x = 0 ∨ x = 1) ↔ (y = 0 ∨ y = 1)) := by
  have hne : ex5_8_p2 ≠ ex5_8_price_nbhd_rest :=
    ne_of_apply_coe_ne 0 (by norm_num [ex5_8_p2, ex5_8_price_nbhd_rest, coe_mkUnit])
  rcases fin8_eq x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin8_eq y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ex5_8_price_nbhd_01, ex5_8_price_nbhd_rest_eq, hne, hne.symm]

private lemma ex5_8_structure_r_iff (x y : Fin 8) :
    ex5_8_C_structure.neighborhood x = ex5_8_C_structure.neighborhood y ↔
      ((x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 6 ∨ x = 7) ∧ (y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 6 ∨ y = 7)) ∨
        ((x = 2 ∨ x = 4) ∧ (y = 2 ∨ y = 4)) ∨ (x = 5 ∧ y = 5) := by
  have h3m : ex5_8_st3 ≠ ex5_8_st_nbhd_mid :=
    ne_of_apply_coe_ne 0 (by norm_num [ex5_8_st3, ex5_8_st_nbhd_mid, coe_mkUnit])
  have h32 : ex5_8_st3 ≠ ex5_8_st2 :=
    ne_of_apply_coe_ne 5 (by norm_num [ex5_8_st3, ex5_8_st2, coe_mkUnit])
  have hm2 : ex5_8_st_nbhd_mid ≠ ex5_8_st2 :=
    ne_of_apply_coe_ne 0 (by norm_num [ex5_8_st_nbhd_mid, ex5_8_st2, coe_mkUnit])
  rcases fin8_eq x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin8_eq y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ex5_8_structure_nbhd_main, ex5_8_structure_nbhd_24, ex5_8_structure_nbhd_5,
      h3m, h3m.symm, h32, h32.symm, hm2, hm2.symm]

private lemma ex5_8_size_r_iff (x y : Fin 8) :
    ex5_8_C_size.neighborhood x = ex5_8_C_size.neighborhood y ↔
      ((x = 3 ∨ x = 6 ∨ x = 7) ↔ (y = 3 ∨ y = 6 ∨ y = 7)) := by
  have hne : ex5_8_sz_nbhd_main ≠ ex5_8_sz2 :=
    ne_of_apply_coe_ne 3 (by norm_num [ex5_8_sz_nbhd_main, ex5_8_sz2, coe_mkUnit])
  rcases fin8_eq x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin8_eq y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ex5_8_size_nbhd_main_eq, ex5_8_size_nbhd_367, hne, hne.symm]

/-- Exact covering partitions of the eight-car evaluation system matching the four attribute
coverings and the combined family partition. -/
theorem ex5_8_table3_partitions :
    (coveringSetoid ex5_8_C_price).classes =
        ({({0, 1} : Set (Fin 8)), {2, 3, 4, 5, 6, 7}} : Set (Set (Fin 8))) ∧
      (coveringSetoid ex5_8_C_structure).classes =
        ({({0, 1, 3, 6, 7} : Set (Fin 8)), {2, 4}, {5}} : Set (Set (Fin 8))) ∧
      (coveringSetoid ex5_8_C_size).classes =
        ({({0, 1, 2, 4, 5} : Set (Fin 8)), {3, 6, 7}} : Set (Set (Fin 8))) ∧
      (coveringSetoid ex5_8_C_appearance).classes = ({Set.univ} : Set (Set (Fin 8))) ∧
      (systemSetoid ex5_8_Delta).classes =
        ({({0, 1} : Set (Fin 8)), {2, 4}, {3, 6, 7}, {5}} : Set (Set (Fin 8))) := by
  have hp : ∀ y : Fin 8, {z : Fin 8 | (coveringSetoid ex5_8_C_price) z y} =
      if y = 0 ∨ y = 1 then {0, 1} else {2, 3, 4, 5, 6, 7} := fun y ↦ by
    ext z; change (coveringSetoid ex5_8_C_price).r z y ↔ _
    rw [coveringSetoid_rel_iff, ex5_8_price_r_iff]; fin_cases y <;> fin_cases z <;> simp
  have hst : ∀ y : Fin 8, {z : Fin 8 | (coveringSetoid ex5_8_C_structure) z y} =
      if y = 2 ∨ y = 4 then {2, 4} else if y = 5 then {5} else {0, 1, 3, 6, 7} := fun y ↦ by
    ext z; change (coveringSetoid ex5_8_C_structure).r z y ↔ _
    rw [coveringSetoid_rel_iff, ex5_8_structure_r_iff]
    fin_cases y <;> fin_cases z <;> simp
  have hsz : ∀ y : Fin 8, {z : Fin 8 | (coveringSetoid ex5_8_C_size) z y} =
      if y = 3 ∨ y = 6 ∨ y = 7 then {3, 6, 7} else {0, 1, 2, 4, 5} := fun y ↦ by
    ext z; change (coveringSetoid ex5_8_C_size).r z y ↔ _
    rw [coveringSetoid_rel_iff, ex5_8_size_r_iff]; fin_cases y <;> fin_cases z <;> simp
  have hΔ : ∀ y : Fin 8, {z : Fin 8 | (systemSetoid ex5_8_Delta) z y} =
      if y = 0 ∨ y = 1 then {0, 1}
      else if y = 2 ∨ y = 4 then {2, 4}
      else if y = 5 then {5} else {3, 6, 7} := fun y ↦ by
    ext z; change (systemSetoid ex5_8_Delta).r z y ↔ _
    simp only [systemSetoid_rel_iff, ex5_8_Delta, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, ex5_8_price_r_iff, ex5_8_structure_r_iff, ex5_8_size_r_iff,
      ex5_8_appearance_nbhd]
    fin_cases y <;> fin_cases z <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext s; simp only [Setoid.classes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, rfl⟩; rw [hp y]; split_ifs <;> simp,
      by rintro (rfl | rfl); exacts [⟨0, (hp 0).symm.trans rfl⟩, ⟨2, (hp 2).symm.trans rfl⟩]⟩
  · ext s; simp only [Setoid.classes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, rfl⟩; rw [hst y]; split_ifs <;> simp,
      by rintro (rfl | rfl | rfl); exacts [⟨0, (hst 0).symm.trans rfl⟩,
        ⟨2, (hst 2).symm.trans rfl⟩, ⟨5, (hst 5).symm.trans rfl⟩]⟩
  · ext s; simp only [Setoid.classes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, rfl⟩; rw [hsz y]; split_ifs <;> simp,
      by rintro (rfl | rfl); exacts [⟨0, (hsz 0).symm.trans rfl⟩, ⟨3, (hsz 3).symm.trans rfl⟩]⟩
  · have happ : ∀ y : Fin 8, {z : Fin 8 | (coveringSetoid ex5_8_C_appearance) z y} = Set.univ :=
      fun y ↦ Set.eq_univ_of_forall fun z ↦ by
        change (coveringSetoid ex5_8_C_appearance).r z y
        simp [ex5_8_appearance_nbhd]
    ext s; simp only [Setoid.classes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, rfl⟩; exact happ y, by rintro rfl; exact ⟨0, (happ 0).symm⟩⟩
  · ext s; simp only [Setoid.classes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, rfl⟩; rw [hΔ y]; split_ifs <;> simp,
      by rintro (rfl | rfl | rfl | rfl); exacts [⟨0, (hΔ 0).symm.trans rfl⟩,
        ⟨2, (hΔ 2).symm.trans rfl⟩, ⟨3, (hΔ 3).symm.trans rfl⟩, ⟨5, (hΔ 5).symm.trans rfl⟩]⟩

/-- Compression mapping `Fin 8 → Fin 4` sending `{0,1} ↦ 0`, `{2,4} ↦ 1`, `{3,6,7} ↦ 2`, and
`{5} ↦ 3`. -/
def ex5_8_f : Fin 8 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 3
  | 6 => 2
  | 7 => 2

/-- Surjectivity of `ex5_8_f`. -/
lemma ex5_8_f_surjective : Function.Surjective ex5_8_f := fun y ↦ by
  fin_cases y <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨5, rfl⟩]

private lemma ex5_8_fiber_eq (C : Fin 8 → unitInterval)
    (h01 : C 0 = C 1) (h24 : C 2 = C 4) (h36 : C 3 = C 6) (h37 : C 3 = C 7) :
    ∀ x y : Fin 8, ex5_8_f x = ex5_8_f y → C x = C y := fun x y hxy ↦ by
  fin_cases x <;> fin_cases y <;> simp_all [ex5_8_f]

/-- `ex5_8_f` is a homomorphism from `(Fin 8, ex5_8_Delta)` to its `ex5_8_f`-induced system. -/
theorem ex5_8_isHomomorphism : IsHomomorphism ex5_8_f ex5_8_Delta := by
  refine ⟨ex5_8_f_surjective, ?_⟩
  rintro _ (rfl | rfl | rfl | rfl) x y hxy C hC
  · rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_price_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> exact ex5_8_fiber_eq _ rfl rfl rfl rfl x y hxy
  · rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_structure_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> exact ex5_8_fiber_eq _ rfl rfl rfl rfl x y hxy
  · rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_size_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> exact ex5_8_fiber_eq _ rfl rfl rfl rfl x y hxy
  · rw [← FuzzyCovering.mem_carrier_iff, ex5_8_C_appearance_carrier] at hC
    rcases hC with rfl | rfl | rfl <;> exact ex5_8_fiber_eq _ rfl rfl rfl rfl x y hxy

private lemma fuzzyPushforward_ex5_8_f (a0 a1 a2 a3 : unitInterval) :
    fuzzyPushforward ex5_8_f (fn8 a0 a0 a1 a2 a1 a3 a2 a2) = fn4 a0 a1 a2 a3 := by
  funext y
  rw [fuzzyPushforward_apply]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    fin_cases y <;> fin_cases x <;> simp [ex5_8_f] at hx ⊢
  · fin_cases y
    · exact le_sSup ⟨0, rfl, rfl⟩
    · exact le_sSup ⟨2, rfl, rfl⟩
    · exact le_sSup ⟨3, rfl, rfl⟩
    · exact le_sSup ⟨5, rfl, rfl⟩

/-- Exact compressed coverings on `Fin 4` obtained by pushing forward the four attribute
coverings along `ex5_8_f`. -/
theorem ex5_8_pushforward_carriers :
    (coveringPushforward ex5_8_f ex5_8_f_surjective ex5_8_C_price).carrier =
        {fn4 1 (mkUnit 0.5) 1 1, fn4 (mkUnit 0.5) (mkUnit 0.5) 1 (mkUnit 0.5),
          fn4 0 1 (mkUnit 0.5) 1} ∧
      (coveringPushforward ex5_8_f ex5_8_f_surjective ex5_8_C_structure).carrier =
        {fn4 0 1 0 0, fn4 1 (mkUnit 0.5) 1 1, fn4 1 (mkUnit 0.5) (mkUnit 0.5) 0} ∧
      (coveringPushforward ex5_8_f ex5_8_f_surjective ex5_8_C_size).carrier =
        {fn4 1 1 0 1, fn4 (mkUnit 0.5) 1 (mkUnit 0.5) (mkUnit 0.5),
          fn4 1 1 1 (mkUnit 0.5)} ∧
      (coveringPushforward ex5_8_f ex5_8_f_surjective ex5_8_C_appearance).carrier =
        {fn4 1 (mkUnit 0.5) 1 1, fn4 1 1 1 (mkUnit 0.5)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext T
    simp only [coveringPushforward_carrier, Set.mem_image, ex5_8_C_price_carrier,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> [left; (right; left); (right; right)] <;>
        exact fuzzyPushforward_ex5_8_f _ _ _ _,
      by rintro (rfl | rfl | rfl) <;> [exact ⟨ex5_8_p1, Or.inl rfl, fuzzyPushforward_ex5_8_f ..⟩;
        exact ⟨ex5_8_p2, Or.inr (Or.inl rfl), fuzzyPushforward_ex5_8_f ..⟩;
        exact ⟨ex5_8_p3, Or.inr (Or.inr rfl), fuzzyPushforward_ex5_8_f ..⟩]⟩
  · ext T
    simp only [coveringPushforward_carrier, Set.mem_image, ex5_8_C_structure_carrier,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> [left; (right; left); (right; right)] <;>
        exact fuzzyPushforward_ex5_8_f _ _ _ _,
      by rintro (rfl | rfl | rfl) <;> [exact ⟨ex5_8_st1, Or.inl rfl, fuzzyPushforward_ex5_8_f ..⟩;
        exact ⟨ex5_8_st2, Or.inr (Or.inl rfl), fuzzyPushforward_ex5_8_f ..⟩;
        exact ⟨ex5_8_st3, Or.inr (Or.inr rfl), fuzzyPushforward_ex5_8_f ..⟩]⟩
  · ext T
    simp only [coveringPushforward_carrier, Set.mem_image, ex5_8_C_size_carrier,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> [left; (right; left); (right; right)] <;>
        exact fuzzyPushforward_ex5_8_f _ _ _ _,
      by rintro (rfl | rfl | rfl) <;> [exact ⟨ex5_8_sz1, Or.inl rfl, fuzzyPushforward_ex5_8_f ..⟩;
        exact ⟨ex5_8_sz2, Or.inr (Or.inl rfl), fuzzyPushforward_ex5_8_f ..⟩;
        exact ⟨ex5_8_sz3, Or.inr (Or.inr rfl), fuzzyPushforward_ex5_8_f ..⟩]⟩
  · ext T
    simp only [coveringPushforward_carrier, Set.mem_image, ex5_8_C_appearance_carrier,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> [left; left; right] <;>
        exact fuzzyPushforward_ex5_8_f _ _ _ _,
      by rintro (rfl | rfl) <;> [exact ⟨ex5_8_ap1, Or.inl rfl, fuzzyPushforward_ex5_8_f ..⟩;
        exact ⟨ex5_8_ap3, Or.inr (Or.inr rfl), fuzzyPushforward_ex5_8_f ..⟩]⟩

private lemma ex5_8_ne_appearance :
    ex5_8_C_price ≠ ex5_8_C_appearance ∧ ex5_8_C_structure ≠ ex5_8_C_appearance ∧
      ex5_8_C_size ≠ ex5_8_C_appearance := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (h ▸ Or.inr (Or.inr rfl) : ex5_8_p3 ∈ ex5_8_C_appearance.carrier) with hm | hm | hm
    · exact ne_of_apply_coe_ne 0 (by norm_num [ex5_8_p3, ex5_8_ap1, coe_mkUnit]) hm
    · exact ne_of_apply_coe_ne 0 (by norm_num [ex5_8_p3, ex5_8_ap2, coe_mkUnit]) hm
    · exact ne_of_apply_coe_ne 0 (by norm_num [ex5_8_p3, ex5_8_ap3, coe_mkUnit]) hm
  · rcases (h ▸ Or.inl rfl : ex5_8_st1 ∈ ex5_8_C_appearance.carrier) with hm | hm | hm
    · exact ne_of_apply_coe_ne 0 (by norm_num [ex5_8_st1, ex5_8_ap1, coe_mkUnit]) hm
    · exact ne_of_apply_coe_ne 0 (by norm_num [ex5_8_st1, ex5_8_ap2, coe_mkUnit]) hm
    · exact ne_of_apply_coe_ne 0 (by norm_num [ex5_8_st1, ex5_8_ap3, coe_mkUnit]) hm
  · rcases (h ▸ Or.inl rfl : ex5_8_sz1 ∈ ex5_8_C_appearance.carrier) with hm | hm | hm
    · exact ne_of_apply_coe_ne 3 (by norm_num [ex5_8_sz1, ex5_8_ap1, coe_mkUnit]) hm
    · exact ne_of_apply_coe_ne 3 (by norm_num [ex5_8_sz1, ex5_8_ap2, coe_mkUnit]) hm
    · exact ne_of_apply_coe_ne 3 (by norm_num [ex5_8_sz1, ex5_8_ap3, coe_mkUnit]) hm

private lemma ex5_8_price_nbhd_le_appearance (x : Fin 8) :
    ex5_8_C_price.neighborhood x ≤ ex5_8_C_appearance.neighborhood x := by
  rw [ex5_8_appearance_nbhd x]
  rcases fin8_eq x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex5_8_price_nbhd_01 0 (Or.inl rfl)]
    intro i; fin_cases i <;> exact Subtype.coe_le_coe.mp (by
      norm_num [ex5_8_p2, ex5_8_ap_nbhd_all, coe_mkUnit])
  · rw [ex5_8_price_nbhd_01 1 (Or.inr rfl)]
    intro i; fin_cases i <;> exact Subtype.coe_le_coe.mp (by
      norm_num [ex5_8_p2, ex5_8_ap_nbhd_all, coe_mkUnit])
  all_goals
    rw [ex5_8_price_nbhd_rest_eq _ (by tauto)]
    intro i; fin_cases i <;> exact Subtype.coe_le_coe.mp (by
      norm_num [ex5_8_price_nbhd_rest, ex5_8_ap_nbhd_all, coe_mkUnit])

/-- `ex5_8_C_appearance` is genuinely superfluous in `ex5_8_Delta`, and its superfluity is
equivalent in `ex5_8_Delta` and in `systemPushforward ex5_8_f ex5_8_f_surjective ex5_8_Delta`. -/
theorem ex5_8_appearance_superfluous :
    IsSuperfluous ex5_8_Delta ex5_8_Delta_finite ex5_8_Delta_members_finite ex5_8_C_appearance ∧
      (IsSuperfluous ex5_8_Delta ex5_8_Delta_finite ex5_8_Delta_members_finite ex5_8_C_appearance ↔
        IsSuperfluous
          (systemPushforward ex5_8_f ex5_8_f_surjective ex5_8_Delta)
          (systemPushforward_finite ex5_8_f ex5_8_f_surjective ex5_8_Delta_finite)
          (systemPushforward_members_finite ex5_8_f ex5_8_f_surjective
            ex5_8_Delta_members_finite)
          (coveringPushforward ex5_8_f ex5_8_f_surjective ex5_8_C_appearance)) := by
  have hapMem : ex5_8_C_appearance ∈ ex5_8_Delta := Or.inr (Or.inr (Or.inr rfl))
  have hiff := isSuperfluous_systemPushforward_iff ex5_8_isHomomorphism ex5_8_Delta_finite
    ex5_8_Delta_members_finite hapMem
  refine ⟨⟨hapMem, ?_⟩, hiff⟩
  ext A
  simp only [FuzzyCovering.mem_carrier_iff, mem_familyInducedCovering_iff]
  refine exists_congr fun x ↦ ?_
  have hEq : familyNeighborhood (ex5_8_Delta \ {ex5_8_C_appearance}) x =
      familyNeighborhood ex5_8_Delta x := by
    refine le_antisymm (le_familyNeighborhood_iff.mpr fun 𝒟 h𝒟 ↦ ?_)
      (le_familyNeighborhood_iff.mpr fun 𝒟 h𝒟 ↦ familyNeighborhood_le_of_mem h𝒟.1 x)
    rcases h𝒟 with rfl | rfl | rfl | rfl
    · refine familyNeighborhood_le_of_mem (Δ := ex5_8_Delta \ {ex5_8_C_appearance})
        ⟨Or.inl rfl, ex5_8_ne_appearance.1⟩ x
    · refine familyNeighborhood_le_of_mem (Δ := ex5_8_Delta \ {ex5_8_C_appearance})
        ⟨Or.inr (Or.inl rfl), ex5_8_ne_appearance.2.1⟩ x
    · refine familyNeighborhood_le_of_mem (Δ := ex5_8_Delta \ {ex5_8_C_appearance})
        ⟨Or.inr (Or.inr (Or.inl rfl)), ex5_8_ne_appearance.2.2⟩ x
    · refine (familyNeighborhood_le_of_mem (Δ := ex5_8_Delta \ {ex5_8_C_appearance})
        ⟨Or.inl rfl, ex5_8_ne_appearance.1⟩ x).trans (ex5_8_price_nbhd_le_appearance x)
  rw [hEq]

private lemma ex5_8_Delta_coord0_zero {x : Fin 8} (hx : x ≠ 0 ∧ x ≠ 1) :
    familyNeighborhood ex5_8_Delta x 0 = 0 := by
  have hle := (familyNeighborhood_le_of_mem (Δ := ex5_8_Delta) (Or.inl rfl) x) 0
  have hx' : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by fin_cases x <;> simp_all
  rw [ex5_8_price_nbhd_rest_eq x hx'] at hle
  exact le_antisymm hle (unitInterval.nonneg _)

private lemma ex5_8_Delta_coord3_zero {x : Fin 8} (hx : x = 0 ∨ x = 1) :
    familyNeighborhood ex5_8_Delta x 3 = 0 := by
  have hle := (familyNeighborhood_le_of_mem (Δ := ex5_8_Delta) (Or.inr (Or.inr (Or.inl rfl))) x) 3
  rw [ex5_8_size_nbhd_main_eq x (by tauto)] at hle
  exact le_antisymm hle (unitInterval.nonneg _)

private lemma ex5_8_Delta_coord5_zero {x : Fin 8} (hx : x ≠ 5) :
    familyNeighborhood ex5_8_Delta x 5 = 0 := by
  have hle := (familyNeighborhood_le_of_mem (Δ := ex5_8_Delta) (Or.inr (Or.inl rfl)) x) 5
  by_cases h24 : x = 2 ∨ x = 4
  · rw [ex5_8_structure_nbhd_24 x h24] at hle; exact le_antisymm hle (unitInterval.nonneg _)
  · have hx' : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 6 ∨ x = 7 := by fin_cases x <;> simp_all
    rw [ex5_8_structure_nbhd_main x hx'] at hle; exact le_antisymm hle (unitInterval.nonneg _)

/-- The three-attribute subfamily `{ex5_8_C_price, ex5_8_C_structure, ex5_8_C_size}` is a reduct
of `ex5_8_Delta`, and reducthood is equivalent between `ex5_8_Delta` and its `ex5_8_f`-image. -/
theorem ex5_8_reduct :
    let P : Set (FuzzyCovering (Fin 8)) := {ex5_8_C_price, ex5_8_C_structure, ex5_8_C_size}
    IsReduct ex5_8_Delta ex5_8_Delta_finite ex5_8_Delta_members_finite P ∧
      (IsReduct ex5_8_Delta ex5_8_Delta_finite ex5_8_Delta_members_finite P ↔
        IsReduct
          (systemPushforward ex5_8_f ex5_8_f_surjective ex5_8_Delta)
          (systemPushforward_finite ex5_8_f ex5_8_f_surjective ex5_8_Delta_finite)
          (systemPushforward_members_finite ex5_8_f ex5_8_f_surjective
            ex5_8_Delta_members_finite)
          (systemPushforward ex5_8_f ex5_8_f_surjective P)) := by
  dsimp only
  let P : Set (FuzzyCovering (Fin 8)) := {ex5_8_C_price, ex5_8_C_structure, ex5_8_C_size}
  have hPsub : P ⊆ ex5_8_Delta := by rintro 𝒞 (rfl | rfl | rfl) <;> simp [ex5_8_Delta]
  have hiff := isReduct_systemPushforward_iff ex5_8_isHomomorphism ex5_8_Delta_finite
    ex5_8_Delta_members_finite hPsub
  refine ⟨⟨hPsub, ?_, ?_⟩, hiff⟩
  · have hPeq : P = ex5_8_Delta \ {ex5_8_C_appearance} := by
      ext 𝒞
      simp only [P, ex5_8_Delta, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨Or.inl rfl, ex5_8_ne_appearance.1⟩,
          ⟨Or.inr (Or.inl rfl), ex5_8_ne_appearance.2.1⟩,
          ⟨Or.inr (Or.inr (Or.inl rfl)), ex5_8_ne_appearance.2.2⟩],
        by rintro ⟨rfl | rfl | rfl | rfl, hne⟩; exacts [Or.inl rfl, Or.inr (Or.inl rfl),
          Or.inr (Or.inr rfl), False.elim (hne rfl)]⟩
    exact (familyInducedCovering_congr hPeq _ _ _ _).trans ex5_8_appearance_superfluous.1.2
  · rintro 𝒞 (rfl | rfl | rfl) hBad
    · obtain ⟨x, hx⟩ : familyNeighborhood (P \ {ex5_8_C_price}) 3 ∈
          familyInducedCovering ex5_8_Delta ex5_8_Delta_finite ex5_8_Delta_members_finite :=
        hBad ▸ ⟨3, rfl⟩
      have hfn : fn8 (mkUnit 0.5) 0 0 (mkUnit 0.5) 0 0 0 0 ≤
          familyNeighborhood (P \ {ex5_8_C_price}) 3 := le_familyNeighborhood_iff.mpr (by
        rintro _ ⟨rfl | rfl | rfl, hne⟩ i
        · exact False.elim (hne rfl)
        · rw [ex5_8_structure_nbhd_main 3 (Or.inr (Or.inr (Or.inl rfl)))]
          fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_st3, coe_mkUnit])
        · rw [ex5_8_size_nbhd_367 3 (Or.inl rfl)]
          fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_sz2, coe_mkUnit]))
      rw [← hx] at hfn
      have h0 : (0.5 : ℝ) ≤ familyNeighborhood ex5_8_Delta x 0 := hfn 0
      have h3 : (0.5 : ℝ) ≤ familyNeighborhood ex5_8_Delta x 3 := hfn 3
      by_cases hx01 : x = 0 ∨ x = 1
      · rw [ex5_8_Delta_coord3_zero hx01] at h3; norm_num at h3
      · push Not at hx01; rw [ex5_8_Delta_coord0_zero hx01] at h0; norm_num at h0
    · obtain ⟨x, hx⟩ : familyNeighborhood (P \ {ex5_8_C_structure}) 0 ∈
          familyInducedCovering ex5_8_Delta ex5_8_Delta_finite ex5_8_Delta_members_finite :=
        hBad ▸ ⟨0, rfl⟩
      have hfn : fn8 (mkUnit 0.5) 0 0 0 0 (mkUnit 0.5) 0 0 ≤
          familyNeighborhood (P \ {ex5_8_C_structure}) 0 := le_familyNeighborhood_iff.mpr (by
        rintro _ ⟨rfl | rfl | rfl, hne⟩ i
        · rw [ex5_8_price_nbhd_01 0 (Or.inl rfl)]
          fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_p2, coe_mkUnit])
        · exact False.elim (hne rfl)
        · rw [ex5_8_size_nbhd_main_eq 0 (Or.inl rfl)]
          fin_cases i <;> exact Subtype.coe_le_coe.mp (by
            norm_num [ex5_8_sz_nbhd_main, coe_mkUnit]))
      rw [← hx] at hfn
      have h0 : (0.5 : ℝ) ≤ familyNeighborhood ex5_8_Delta x 0 := hfn 0
      have h5 : (0.5 : ℝ) ≤ familyNeighborhood ex5_8_Delta x 5 := hfn 5
      by_cases hx5 : x = 5
      · rw [hx5, ex5_8_Delta_coord0_zero (x := 5) ⟨by decide, by decide⟩] at h0; norm_num at h0
      · rw [ex5_8_Delta_coord5_zero hx5] at h5; norm_num at h5
    · obtain ⟨x, hx⟩ : familyNeighborhood (P \ {ex5_8_C_size}) 0 ∈
          familyInducedCovering ex5_8_Delta ex5_8_Delta_finite ex5_8_Delta_members_finite :=
        hBad ▸ ⟨0, rfl⟩
      have hfn : fn8 (mkUnit 0.5) 0 0 (mkUnit 0.5) 0 0 0 0 ≤
          familyNeighborhood (P \ {ex5_8_C_size}) 0 := le_familyNeighborhood_iff.mpr (by
        rintro _ ⟨rfl | rfl | rfl, hne⟩ i
        · rw [ex5_8_price_nbhd_01 0 (Or.inl rfl)]
          fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_p2, coe_mkUnit])
        · rw [ex5_8_structure_nbhd_main 0 (Or.inl rfl)]
          fin_cases i <;> exact Subtype.coe_le_coe.mp (by norm_num [ex5_8_st3, coe_mkUnit])
        · exact False.elim (hne rfl))
      rw [← hx] at hfn
      have h0 : (0.5 : ℝ) ≤ familyNeighborhood ex5_8_Delta x 0 := hfn 0
      have h3 : (0.5 : ℝ) ≤ familyNeighborhood ex5_8_Delta x 3 := hfn 3
      by_cases hx01 : x = 0 ∨ x = 1
      · rw [ex5_8_Delta_coord3_zero hx01] at h3; norm_num at h3
      · push Not at hx01; rw [ex5_8_Delta_coord0_zero hx01] at h0; norm_num at h0

end Example5_8

end Papers.arxiv_1204_0072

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

public import Papers.arxiv_1204_0072.Basic

import Mathlib.Data.Set.Card

/-!
# Reducible and Irreducible Elements of Fuzzy Coverings

This module formalizes Section 3.3 of `arXiv:1204.0072v2` (*Generalized fuzzy rough sets based on
fuzzy coverings*, by Guangming Lang, Qingguo Li, and Lankun Guo;
`main.tex`), covering Definitions 3.24 and 3.26 through Theorem 3.41:

1. **Removing reducible elements**: `removeReducible` (Proposition 3.25), characterization of
   reducible coverings `not_isIrreducibleCovering_iff` (Definition 3.26), reducibility invariance
   `isReducibleElem_removeReducible_iff` (Theorem 3.27), approximation invariance
   `lowerApprox_removeReducible` (Theorem 3.28) and `upperApprox_removeReducible` (Corollary 3.29),
   and neighborhood invariance `neighborhood_removeReducible` (Theorem 3.38).
2. **Irreducible core `RED(𝒞)`**: `irreducibleCore` for finite coverings, idempotence
   `irreducibleSet_irreducibleCore` and `irreducibleCore_irreducibleCore`, approximation invariance
   (Corollaries 3.30–3.31), and neighborhood invariance (Corollaries 3.39–3.40).
3. **Uniqueness, formalization notes, example, union closure, and neighborhoods**: Theorem 3.32,
   `Fin 2` counterexamples and sharp repairs for Corollary 3.33 (`cor3_33_counterexample`,
   `cor3_33_repaired`, `cor3_33_repaired_of_upperApprox`) and Corollary 3.36
   (`cor3_36_counterexample`, `cor3_36_backward`, `cor3_36_repaired_iff`), Theorem 3.34,
   Example 3.35 (`ex3_35_covering₁`, `ex3_35_covering₂`, `ex3_35_irreducibleSet_eq`,
   `ex3_35_lowerApprox_eq`), Corollary 3.37 (`unionClosure`), Theorem 3.41
   (`iSup_neighborhood_eq_of_upperApprox_mem_eq`), and `neighborhood_eq_of_lowerApprox_mem_eq`
   (`main.tex:1386–1388`).

## Formalization notes

- **Corollary 3.33 (`main.tex:1236–1241`)**: Distinct finite irreducible fuzzy coverings on `Fin 2`
  can share the same upper approximations (`cor3_33_counterexample`); repaired via lower
  approximations on members (`cor3_33_repaired`) or cross-covering support positivity
  (`cor3_33_repaired_of_upperApprox`).
- **Corollary 3.36 (`main.tex:1289–1295`)**: Equal upper approximations do not force equal
  irreducible sets (`cor3_36_counterexample`), though the backward implication holds for finite
  coverings (`cor3_36_backward`) and the equivalence holds under cross-covering support positivity
  (`cor3_36_repaired_iff`).
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section LocalHelpers

variable {U : Type*}

private lemma lowerApprox_mem_self {𝒞 : FuzzyCovering U} {C : U → unitInterval} (hC : C ∈ 𝒞) :
    lowerApprox 𝒞 C = C :=
  le_antisymm (lowerApprox_le 𝒞 C) (le_lowerApprox_of_mem_of_le hC le_rfl)

private lemma upperApprox_mem_self {𝒞 : FuzzyCovering U} {C : U → unitInterval} (hC : C ∈ 𝒞) :
    upperApprox 𝒞 C = C := by
  refine le_antisymm (upperApprox_le_iff.mpr
      ⟨fun _ hx _ ↦ FuzzyCovering.neighborhood_le_of_mem_of_pos hC hx, lowerApprox_le 𝒞 C⟩) ?_
  exact (lowerApprox_mem_self hC).symm.le.trans (lowerApprox_le_upperApprox 𝒞 C)

private lemma neighborhood_le_upperApprox_of_pos (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    {x : U} (hx : 0 < X x) : 𝒞.neighborhood x ≤ upperApprox 𝒞 X := by
  by_cases hlx : lowerApprox 𝒞 X x = 0
  · exact neighborhood_le_upperApprox 𝒞 X hx hlx
  · have hpos : 0 < lowerApprox 𝒞 X x :=
      lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hlx)
    rw [lowerApprox_apply] at hpos
    obtain ⟨v, ⟨D, ⟨hD, hDX⟩, rfl⟩, hv⟩ := lt_sSup_iff.mp hpos
    exact (FuzzyCovering.neighborhood_le_of_mem_of_pos hD hv).trans
      ((le_lowerApprox_of_mem_of_le hD hDX).trans (lowerApprox_le_upperApprox 𝒞 X))

private lemma lowerApprox_eq_of_mem_union {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hlower : ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, lowerApprox 𝒞₁ C = lowerApprox 𝒞₂ C)
    (X : U → unitInterval) : lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X := by
  have hle {𝒟₁ 𝒟₂ : FuzzyCovering U}
      (h : ∀ C ∈ 𝒟₁.carrier, lowerApprox 𝒟₁ C = lowerApprox 𝒟₂ C) :
      lowerApprox 𝒟₁ X ≤ lowerApprox 𝒟₂ X := lowerApprox_le_iff.mpr fun C hC hCX ↦ by
    rw [(lowerApprox_mem_self hC).symm.trans (h C hC), lowerApprox_le_iff]
    exact fun D hD hDC ↦ le_lowerApprox_of_mem_of_le hD (hDC.trans hCX)
  exact le_antisymm (hle fun C hC ↦ hlower C (Or.inl hC))
    (hle fun C hC ↦ (hlower C (Or.inr hC)).symm)

private lemma neighborhood_eq_of_lowerApprox_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hlower : ∀ X : U → unitInterval, lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X) (x : U) :
    𝒞₁.neighborhood x = 𝒞₂.neighborhood x := by
  have hle {𝒟₁ 𝒟₂ : FuzzyCovering U}
      (h : ∀ Y : U → unitInterval, lowerApprox 𝒟₁ Y = lowerApprox 𝒟₂ Y) :
      𝒟₁.neighborhood x ≤ 𝒟₂.neighborhood x :=
    FuzzyCovering.le_neighborhood_iff.mpr fun C hC hx ↦ by
      have hpos : 0 < lowerApprox 𝒟₁ C x := by rwa [h C, lowerApprox_mem_self hC]
      rw [lowerApprox_apply] at hpos
      obtain ⟨v, ⟨D, ⟨hD, hDC⟩, rfl⟩, hv⟩ := lt_sSup_iff.mp hpos
      exact (FuzzyCovering.neighborhood_le_of_mem_of_pos hD hv).trans hDC
  exact le_antisymm (hle hlower) (hle fun Y ↦ (hlower Y).symm)

private lemma upperApprox_eq_of_lowerApprox_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hlower : ∀ X : U → unitInterval, lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X)
    (X : U → unitInterval) : upperApprox 𝒞₁ X = upperApprox 𝒞₂ X := by
  have hnbhd := neighborhood_eq_of_lowerApprox_eq hlower
  rw [upperApprox_def, upperApprox_def, hlower X]
  congr 1; ext A; simp only [hnbhd]

private lemma lowerApprox_eq_of_upperApprox_mem_eq_of_pos {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hupper : ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, upperApprox 𝒞₁ C = upperApprox 𝒞₂ C)
    (hpos₁ : ∀ C ∈ 𝒞₁, ∀ x : U, 0 < C x → 0 < lowerApprox 𝒞₂ C x)
    (hpos₂ : ∀ C ∈ 𝒞₂, ∀ x : U, 0 < C x → 0 < lowerApprox 𝒞₁ C x) :
    ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, lowerApprox 𝒞₁ C = lowerApprox 𝒞₂ C := by
  have no_zero {𝒟 : FuzzyCovering U} {C : U → unitInterval}
      (h𝒟 : ∀ x : U, 0 < C x → 0 < lowerApprox 𝒟 C x) :
      upperApprox 𝒟 C = lowerApprox 𝒟 C := le_antisymm
    (upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ((h𝒟 x hx).ne' hlx).elim, le_rfl⟩)
    (lowerApprox_le_upperApprox 𝒟 C)
  intro C hC
  rcases hC with hC₁ | hC₂
  · rw [lowerApprox_mem_self hC₁, ← no_zero (hpos₁ C hC₁), ← hupper C (Or.inl hC₁),
      upperApprox_mem_self hC₁]
  · rw [lowerApprox_mem_self hC₂, ← no_zero (hpos₂ C hC₂), hupper C (Or.inr hC₂),
      upperApprox_mem_self hC₂]

private lemma irreducibleSet_eq_carrier {𝒞 : FuzzyCovering U} (hirr : IsIrreducibleCovering 𝒞) :
    irreducibleSet 𝒞 = 𝒞.carrier := by
  ext C; rw [mem_irreducibleSet_iff, FuzzyCovering.mem_carrier_iff]
  exact ⟨fun hC ↦ (isIrreducibleElem_iff.mp hC).1,
    fun hC ↦ (isIrreducibleCovering_iff.mp hirr) C hC⟩

end LocalHelpers

section RemoveReducible

variable {U : Type*}

/-- Removing a reducible element `C` from a fuzzy covering `𝒞` yields a fuzzy covering
`𝒞.carrier \ {C}` of `U`. -/
def removeReducible (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) : FuzzyCovering U where
  carrier := 𝒞.carrier \ {C}
  nonNull_mem _ hD := 𝒞.nonNull_mem _ hD.1
  cover_pos x := by
    obtain ⟨D, hD, hx⟩ := 𝒞.exists_pos x
    by_cases hDC : D = C
    · subst hDC
      obtain ⟨_, S, hS, hCsup⟩ := isReducibleElem_iff.mp hC
      have hx' : 0 < (sSup S) x := hCsup ▸ hx
      rw [sSup_apply] at hx'
      obtain ⟨⟨E, hES⟩, hEx⟩ := lt_iSup_iff.mp hx'
      exact lt_sSup_iff.mpr ⟨E x, ⟨E, hS hES, rfl⟩, hEx⟩
    · exact lt_sSup_iff.mpr ⟨D x, ⟨D, ⟨hD, hDC⟩, rfl⟩, hx⟩

/-- Carrier characterization for `removeReducible`. -/
@[simp, grind =] lemma removeReducible_carrier (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) : (removeReducible 𝒞 hC).carrier = 𝒞.carrier \ {C} := by rfl

/-- Membership characterization for `removeReducible`. -/
@[simp, grind =] lemma mem_removeReducible_iff {𝒞 : FuzzyCovering U} {C D : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) : D ∈ removeReducible 𝒞 hC ↔ D ∈ 𝒞 ∧ D ≠ C := by exact Iff.rfl

/-- Removing a reducible element from a finite fuzzy covering preserves finiteness. -/
lemma removeReducible_finite {𝒞 : FuzzyCovering U} (hfin : 𝒞.carrier.Finite)
    {C : U → unitInterval} (hC : IsReducibleElem 𝒞 C) :
    (removeReducible 𝒞 hC).carrier.Finite :=
  hfin.sdiff

/-- A fuzzy covering fails to be irreducible if and only if it contains a reducible element. -/
theorem not_isIrreducibleCovering_iff {𝒞 : FuzzyCovering U} :
    ¬ IsIrreducibleCovering 𝒞 ↔ ∃ C ∈ 𝒞, IsReducibleElem 𝒞 C := by
  rw [isIrreducibleCovering_iff]; push Not
  constructor
  · rintro ⟨C, hCmem, hCnot⟩
    exact ⟨C, hCmem, by by_contra hred; exact hCnot (isIrreducibleElem_iff.mpr ⟨hCmem, hred⟩)⟩
  · rintro ⟨C, hCmem, hCred⟩
    exact ⟨C, hCmem, fun hCirr ↦ (isIrreducibleElem_iff.mp hCirr).2 hCred⟩

/-- For `C₀ ∈ 𝒞 \ {C}` with `C` reducible in `𝒞`, `C₀` is reducible in `𝒞` if and only if
it is reducible in `𝒞 \ {C}`. -/
theorem isReducibleElem_removeReducible_iff {𝒞 : FuzzyCovering U} {C C₀ : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) (hC₀ : C₀ ∈ removeReducible 𝒞 hC) :
    IsReducibleElem 𝒞 C₀ ↔ IsReducibleElem (removeReducible 𝒞 hC) C₀ := by
  rw [mem_removeReducible_iff] at hC₀
  rw [isReducibleElem_iff, isReducibleElem_iff, mem_removeReducible_iff]
  constructor
  · rintro ⟨_, S, hS, hC₀sup⟩
    refine ⟨hC₀, ?_⟩
    by_cases hCS : C ∈ S
    · obtain ⟨_, T, hT, hCsup⟩ := isReducibleElem_iff.mp hC
      refine ⟨(S \ {C}) ∪ T, fun E hE ↦ ?_, le_antisymm ?_ ?_⟩
      · rcases hE with ⟨hES, hEC⟩ | hET
        · exact ⟨⟨(hS hES).1, hEC⟩, (hS hES).2⟩
        · exact ⟨hT hET, fun hEC₀ ↦ hC₀.2 (le_antisymm (by rw [← hEC₀, hCsup]; exact le_sSup hET)
            (by rw [hC₀sup]; exact le_sSup hCS))⟩
      · rw [hC₀sup]; refine sSup_le fun E hE ↦ ?_
        by_cases hEC : E = C
        · rw [hEC, hCsup]; exact sSup_le_sSup Set.subset_union_right
        · exact le_sSup (s := (S \ {C}) ∪ T) (Or.inl ⟨hE, hEC⟩)
      · refine sSup_le fun E hE ↦ ?_
        rcases hE with ⟨hES, _⟩ | hET
        · rw [hC₀sup]; exact le_sSup hES
        · exact (le_sSup hET).trans (hCsup ▸ hC₀sup ▸ le_sSup hCS)
    · exact ⟨S, fun E hE ↦ ⟨⟨(hS hE).1, fun hEC ↦ hCS (hEC ▸ hE)⟩, (hS hE).2⟩, hC₀sup⟩
  · rintro ⟨_, S, hS, hC₀sup⟩
    exact ⟨hC₀.1, S, fun E hE ↦ ⟨(hS hE).1.1, (hS hE).2⟩, hC₀sup⟩

/-- For `C₀ ∈ 𝒞 \ {C}` with `C` reducible in `𝒞`, `C₀` is irreducible in `𝒞` if and only if
it is irreducible in `𝒞 \ {C}`. -/
theorem isIrreducibleElem_removeReducible_iff {𝒞 : FuzzyCovering U} {C C₀ : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) (hC₀ : C₀ ∈ removeReducible 𝒞 hC) :
    IsIrreducibleElem 𝒞 C₀ ↔ IsIrreducibleElem (removeReducible 𝒞 hC) C₀ := by
  have hmem : C₀ ∈ 𝒞 := ((mem_removeReducible_iff hC).mp hC₀).1
  simp only [isIrreducibleElem_iff, hmem, hC₀, true_and,
    isReducibleElem_removeReducible_iff hC hC₀]

/-- Removing a reducible element preserves `irreducibleSet` (`RED(𝒞 \ {C}) = RED(𝒞)`). -/
@[simp, grind =] theorem irreducibleSet_removeReducible (𝒞 : FuzzyCovering U)
    {C : U → unitInterval} (hC : IsReducibleElem 𝒞 C) :
    irreducibleSet (removeReducible 𝒞 hC) = irreducibleSet 𝒞 := by
  ext D; simp only [mem_irreducibleSet_iff]; constructor
  · intro hD
    exact (isIrreducibleElem_removeReducible_iff hC (isIrreducibleElem_iff.mp hD).1).mpr hD
  · intro hD
    obtain ⟨hDmem, hDnot⟩ := isIrreducibleElem_iff.mp hD
    exact (isIrreducibleElem_removeReducible_iff hC
      ((mem_removeReducible_iff hC).mpr ⟨hDmem, fun hEq ↦ hDnot (hEq ▸ hC)⟩)).mp hD

/-- Removing a reducible element leaves every lower approximation unchanged. -/
theorem lowerApprox_removeReducible (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) (X : U → unitInterval) :
    lowerApprox 𝒞 X = lowerApprox (removeReducible 𝒞 hC) X := by
  refine le_antisymm ?_ ?_
  · refine lowerApprox_le_iff.mpr fun D hD hDX ↦ ?_
    by_cases hDC : D = C
    · obtain ⟨_, T, hT, hCsup⟩ := isReducibleElem_iff.mp hC
      calc
        D = C := hDC
        _ = sSup T := hCsup
        _ ≤ lowerApprox (removeReducible 𝒞 hC) X := sSup_le fun E hE ↦
          le_lowerApprox_of_mem_of_le ((mem_removeReducible_iff hC).mpr (hT hE))
            ((hCsup ▸ le_sSup hE).trans (hDC ▸ hDX))
    · exact le_lowerApprox_of_mem_of_le ((mem_removeReducible_iff hC).mpr ⟨hD, hDC⟩) hDX
  · exact lowerApprox_le_iff.mpr fun D hD hDX ↦
      le_lowerApprox_of_mem_of_le ((mem_removeReducible_iff hC).mp hD).1 hDX

private lemma neighborhood_removeReducible_aux (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) (x : U) :
    (removeReducible 𝒞 hC).neighborhood x = 𝒞.neighborhood x := by
  refine le_antisymm ?_ ?_
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun D hD hx ↦ ?_
    by_cases hDC : D = C
    · subst hDC
      obtain ⟨_, T, hT, hCsup⟩ := isReducibleElem_iff.mp hC
      have hx' : 0 < (sSup T) x := hCsup ▸ hx
      rw [sSup_apply] at hx'
      obtain ⟨⟨E, hET⟩, hEx⟩ := lt_iSup_iff.mp hx'
      exact (FuzzyCovering.neighborhood_le_of_mem_of_pos
        ((mem_removeReducible_iff hC).mpr (hT hET)) hEx).trans (hCsup ▸ le_sSup hET)
    · exact FuzzyCovering.neighborhood_le_of_mem_of_pos
        ((mem_removeReducible_iff hC).mpr ⟨hD, hDC⟩) hx
  · exact FuzzyCovering.le_neighborhood_iff.mpr fun D hD hx ↦
      FuzzyCovering.neighborhood_le_of_mem_of_pos ((mem_removeReducible_iff hC).mp hD).1 hx

/-- Removing a reducible element leaves every upper approximation unchanged. -/
theorem upperApprox_removeReducible (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) (X : U → unitInterval) :
    upperApprox 𝒞 X = upperApprox (removeReducible 𝒞 hC) X := by
  have hlow := lowerApprox_removeReducible 𝒞 hC X
  have hnbhd := neighborhood_removeReducible_aux 𝒞 hC
  rw [upperApprox_def, upperApprox_def, hlow]; congr 1; ext A; simp only [hnbhd]

end RemoveReducible

section IrreducibleCore

variable {U : Type*}

private lemma removeReducible_ncard_lt {𝒞 : FuzzyCovering U} (hfin : 𝒞.carrier.Finite)
    {C : U → unitInterval} (hC : IsReducibleElem 𝒞 C) :
    (removeReducible 𝒞 hC).carrier.ncard < 𝒞.carrier.ncard :=
  removeReducible_carrier 𝒞 hC ▸
    Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr (isReducibleElem_iff.mp hC).1) hfin

private theorem exists_irreducibleCore_aux :
    ∀ n : ℕ, ∀ (𝒞 : FuzzyCovering U), 𝒞.carrier.Finite → 𝒞.carrier.ncard = n →
      (∀ x : U, 0 < sSup ((fun C : U → unitInterval ↦ C x) '' irreducibleSet 𝒞)) ∧
      ∀ C ∈ irreducibleSet 𝒞, ¬ ∃ S ⊆ irreducibleSet 𝒞 \ {C}, C = sSup S := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒞 hfin hn
    by_cases hirr : IsIrreducibleCovering 𝒞
    · rw [irreducibleSet_eq_carrier hirr]
      exact ⟨𝒞.cover_pos, fun C hC ⟨S, hS, hCsup⟩ ↦
        (isIrreducibleElem_iff.mp ((isIrreducibleCovering_iff.mp hirr) C hC)).2
          ((isReducibleElem_iff).mpr ⟨hC, S, hS, hCsup⟩)⟩
    · obtain ⟨C₀, _, hC₀red⟩ := not_isIrreducibleCovering_iff.mp hirr
      let 𝒞' := removeReducible 𝒞 hC₀red
      have hlt : 𝒞'.carrier.ncard < n := hn ▸ removeReducible_ncard_lt hfin hC₀red
      simpa only [𝒞', irreducibleSet_removeReducible] using
        ih 𝒞'.carrier.ncard hlt 𝒞' (removeReducible_finite hfin hC₀red) rfl

/-- The irreducible core `RED(𝒞)` of a finite fuzzy covering `𝒞`, forming an irreducible fuzzy
covering of `U`. -/
def irreducibleCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) : FuzzyCovering U where
  carrier := irreducibleSet 𝒞
  nonNull_mem _ hC := 𝒞.nonNull_mem _ (isIrreducibleElem_iff.mp hC).1
  cover_pos := (exists_irreducibleCore_aux 𝒞.carrier.ncard 𝒞 hfin rfl).1

/-- Carrier characterization for `irreducibleCore`. -/
@[simp, grind =] lemma irreducibleCore_carrier (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    (irreducibleCore 𝒞 hfin).carrier = irreducibleSet 𝒞 := by rfl

/-- Membership characterization for `irreducibleCore`. -/
@[simp, grind =] lemma mem_irreducibleCore_iff {𝒞 : FuzzyCovering U} (hfin : 𝒞.carrier.Finite)
    {C : U → unitInterval} : C ∈ irreducibleCore 𝒞 hfin ↔ IsIrreducibleElem 𝒞 C := by exact Iff.rfl

/-- The irreducible core of a finite fuzzy covering is finite. -/
lemma irreducibleCore_finite (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    (irreducibleCore 𝒞 hfin).carrier.Finite :=
  hfin.subset fun _ hC ↦ (isIrreducibleElem_iff.mp hC).1

/-- The irreducible core `RED(𝒞)` is an irreducible fuzzy covering of `U`. -/
theorem isIrreducibleCovering_irreducibleCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    IsIrreducibleCovering (irreducibleCore 𝒞 hfin) := by
  rw [isIrreducibleCovering_iff]; intro C hC
  rw [isIrreducibleElem_iff, isReducibleElem_iff]
  exact ⟨hC, fun ⟨_, S, hS, hCsup⟩ ↦ (exists_irreducibleCore_aux 𝒞.carrier.ncard 𝒞 hfin rfl).2
    C ((mem_irreducibleSet_iff).mpr hC) ⟨S, hS, hCsup⟩⟩

/-- Idempotence at the set level: `RED(RED(𝒞)) = RED(𝒞)` for finite `𝒞`. -/
@[simp, grind =] theorem irreducibleSet_irreducibleCore (𝒞 : FuzzyCovering U)
    (hfin : 𝒞.carrier.Finite) :
    irreducibleSet (irreducibleCore 𝒞 hfin) = irreducibleSet 𝒞 := by
  ext C; rw [mem_irreducibleSet_iff, mem_irreducibleSet_iff]
  exact ⟨fun hC ↦ (isIrreducibleElem_iff.mp hC).1,
    fun hC ↦ isIrreducibleCovering_iff.mp (isIrreducibleCovering_irreducibleCore 𝒞 hfin) C hC⟩

/-- Idempotence at the covering level: `irreducibleCore (irreducibleCore 𝒞) = irreducibleCore 𝒞`. -/
theorem irreducibleCore_irreducibleCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    irreducibleCore (irreducibleCore 𝒞 hfin) (irreducibleCore_finite 𝒞 hfin) =
      irreducibleCore 𝒞 hfin := by
  apply FuzzyCovering.ext
  rw [irreducibleCore_carrier, irreducibleCore_carrier, irreducibleSet_irreducibleCore]

private theorem eq_irreducibleCore_of_invariant {α : Type*} (f : FuzzyCovering U → α)
    (hf : ∀ (𝒞 : FuzzyCovering U) {C : U → unitInterval} (hC : IsReducibleElem 𝒞 C),
      f 𝒞 = f (removeReducible 𝒞 hC))
    (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    f 𝒞 = f (irreducibleCore 𝒞 hfin) := by
  suffices h : ∀ n : ℕ, ∀ (𝒟 : FuzzyCovering U) (h𝒟 : 𝒟.carrier.Finite),
      𝒟.carrier.ncard = n → f 𝒟 = f (irreducibleCore 𝒟 h𝒟) from
    h 𝒞.carrier.ncard 𝒞 hfin rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟fin hn
    by_cases hirr : IsIrreducibleCovering 𝒟
    · have hcore : irreducibleCore 𝒟 h𝒟fin = 𝒟 := by
        apply FuzzyCovering.ext; rw [irreducibleCore_carrier, irreducibleSet_eq_carrier hirr]
      rw [hcore]
    · obtain ⟨C₀, _, hC₀red⟩ := not_isIrreducibleCovering_iff.mp hirr
      let 𝒟' := removeReducible 𝒟 hC₀red
      have h𝒟'fin : 𝒟'.carrier.Finite := removeReducible_finite h𝒟fin hC₀red
      have hlt : 𝒟'.carrier.ncard < n := hn ▸ removeReducible_ncard_lt h𝒟fin hC₀red
      have hcore : irreducibleCore 𝒟' h𝒟'fin = irreducibleCore 𝒟 h𝒟fin := by
        apply FuzzyCovering.ext
        rw [irreducibleCore_carrier, irreducibleCore_carrier, irreducibleSet_removeReducible]
      exact (hf 𝒟 hC₀red).trans ((ih 𝒟'.carrier.ncard hlt 𝒟' h𝒟'fin rfl).trans (by rw [hcore]))

/-- Replacing a finite fuzzy covering `𝒞` by its irreducible core preserves lower approximations. -/
theorem lowerApprox_irreducibleCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    (X : U → unitInterval) : lowerApprox 𝒞 X = lowerApprox (irreducibleCore 𝒞 hfin) X :=
  eq_irreducibleCore_of_invariant (fun 𝒟 ↦ lowerApprox 𝒟 X)
    (fun 𝒟 _ hC ↦ lowerApprox_removeReducible 𝒟 hC X) 𝒞 hfin

/-- Replacing a finite fuzzy covering `𝒞` by its irreducible core preserves upper approximations. -/
theorem upperApprox_irreducibleCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    (X : U → unitInterval) : upperApprox 𝒞 X = upperApprox (irreducibleCore 𝒞 hfin) X :=
  eq_irreducibleCore_of_invariant (fun 𝒟 ↦ upperApprox 𝒟 X)
    (fun 𝒟 _ hC ↦ upperApprox_removeReducible 𝒟 hC X) 𝒞 hfin

end IrreducibleCore

section UniquenessAndErrata

variable {U : Type*}

/-- Two irreducible fuzzy coverings generating the same lower approximation for every fuzzy set
are equal. -/
theorem eq_of_isIrreducibleCovering_of_lowerApprox_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (h₁ : IsIrreducibleCovering 𝒞₁) (h₂ : IsIrreducibleCovering 𝒞₂)
    (hlower : ∀ X : U → unitInterval, lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X) : 𝒞₁ = 𝒞₂ := by
  have hsub {𝒟₁ 𝒟₂ : FuzzyCovering U} (h𝒟₁ : IsIrreducibleCovering 𝒟₁)
      (h𝒟eq : ∀ X : U → unitInterval, lowerApprox 𝒟₁ X = lowerApprox 𝒟₂ X) :
      𝒟₁.carrier ⊆ 𝒟₂.carrier := fun C hC ↦ by
    let S₂ : Set (U → unitInterval) := {D : U → unitInterval | D ∈ 𝒟₂.carrier ∧ D ≤ C}
    let T : Set (U → unitInterval) := ⋃ D ∈ S₂, {E : U → unitInterval | E ∈ 𝒟₁.carrier ∧ E ≤ D}
    have hCsup₂ : C = sSup S₂ :=
      (lowerApprox_mem_self hC).symm.trans ((h𝒟eq C).trans (lowerApprox_def 𝒟₂ C))
    have hCsupT : C = sSup T := by
      refine le_antisymm ?_ (sSup_le fun E hE ↦ ?_)
      · rw [hCsup₂]; refine sSup_le fun D hD ↦ ?_
        have hDsup : D = sSup {E : U → unitInterval | E ∈ 𝒟₁.carrier ∧ E ≤ D} :=
          (lowerApprox_mem_self hD.1).symm.trans ((h𝒟eq D).symm.trans (lowerApprox_def 𝒟₁ D))
        rw [hDsup]
        exact sSup_le_sSup (Set.subset_biUnion_of_mem
          (u := fun D : U → unitInterval ↦ {E : U → unitInterval | E ∈ 𝒟₁.carrier ∧ E ≤ D}) hD)
      · obtain ⟨D, hDS₂, hED⟩ := Set.mem_iUnion₂.mp hE
        exact hED.2.trans hDS₂.2
    have hCT : C ∈ T := by
      by_contra hCnot
      have hTsub : T ⊆ 𝒟₁.carrier \ {C} := fun E hE ↦ by
        obtain ⟨_, _, hED⟩ := Set.mem_iUnion₂.mp hE
        exact ⟨hED.1, fun hEC ↦ hCnot (hEC ▸ hE)⟩
      exact (isIrreducibleElem_iff.mp ((isIrreducibleCovering_iff.mp h𝒟₁) C hC)).2
        ((isReducibleElem_iff).mpr ⟨hC, T, hTsub, hCsupT⟩)
    obtain ⟨D, hDS₂, hCD⟩ := Set.mem_iUnion₂.mp hCT
    exact (le_antisymm hCD.2 hDS₂.2) ▸ hDS₂.1
  exact FuzzyCovering.ext (Set.Subset.antisymm (hsub h₁ hlower) (hsub h₂ fun X ↦ (hlower X).symm))

private lemma isIrreducibleElem_of_forall_le_lt {𝒞 : FuzzyCovering U} {C : U → unitInterval}
    (hC : C ∈ 𝒞) {x : U} {α : unitInterval} (hα : α < C x)
    (hbound : ∀ D ∈ 𝒞, D ≠ C → D ≤ C → D x ≤ α) : IsIrreducibleElem 𝒞 C := by
  rw [isIrreducibleElem_iff]
  refine ⟨hC, fun hred ↦ ?_⟩
  obtain ⟨_, S, hS, hCsup⟩ := isReducibleElem_iff.mp hred
  refine hα.not_ge ?_
  rw [hCsup, sSup_apply]
  exact iSup_le fun D ↦ hbound D.1 (hS D.2).1 (hS D.2).2 (hCsup ▸ le_sSup D.2)

private noncomputable def ceA : Fin 2 → unitInterval :=
  fun i ↦ if i = 0 then 1 else halfUnitInterval

private noncomputable def ceB : Fin 2 → unitInterval :=
  fun i ↦ if i = 0 then halfUnitInterval else 1

private noncomputable def ceM : Fin 2 → unitInterval := fun _ ↦ halfUnitInterval

private noncomputable def ceCov₂ : FuzzyCovering (Fin 2) where
  carrier := {ceA, ceB}
  nonNull_mem D hD := by
    rcases hD with rfl | rfl
    · exact ⟨0, zero_lt_one⟩
    · exact ⟨1, zero_lt_one⟩
  cover_pos x := by
    fin_cases x
    · exact lt_sSup_iff.mpr ⟨1, ⟨ceA, Set.mem_insert _ _, rfl⟩, zero_lt_one⟩
    · exact lt_sSup_iff.mpr ⟨1, ⟨ceB, Set.mem_insert_of_mem _ rfl, rfl⟩, zero_lt_one⟩

private noncomputable def ceCov₁ : FuzzyCovering (Fin 2) where
  carrier := {ceA, ceB, ceM}
  nonNull_mem D hD := by
    rcases hD with rfl | rfl | rfl
    · exact ⟨0, zero_lt_one⟩
    · exact ⟨1, zero_lt_one⟩
    · exact ⟨0, zero_lt_halfUnitInterval⟩
  cover_pos x := by
    fin_cases x
    · exact lt_sSup_iff.mpr ⟨1, ⟨ceA, Set.mem_insert _ _, rfl⟩, zero_lt_one⟩
    · exact lt_sSup_iff.mpr
        ⟨1, ⟨ceB, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩, zero_lt_one⟩

private lemma ceCov₂_irreducible : IsIrreducibleCovering ceCov₂ := by
  rw [isIrreducibleCovering_iff]; intro C hC
  rcases hC with rfl | rfl
  · refine isIrreducibleElem_of_forall_le_lt (Set.mem_insert _ _)
      (x := 0) halfUnitInterval_lt_one fun D hD hne _ ↦ ?_
    rcases hD with rfl | rfl <;> first | exact (hne rfl).elim | exact le_rfl
  · refine isIrreducibleElem_of_forall_le_lt (Set.mem_insert_of_mem _ rfl)
      (x := 1) halfUnitInterval_lt_one fun D hD hne _ ↦ ?_
    rcases hD with rfl | rfl <;> first | exact (hne rfl).elim | exact le_rfl

private lemma ceCov₁_irreducible : IsIrreducibleCovering ceCov₁ := by
  rw [isIrreducibleCovering_iff]; intro C hC
  rcases hC with rfl | rfl | rfl
  · refine isIrreducibleElem_of_forall_le_lt (Set.mem_insert _ _)
      (x := 0) halfUnitInterval_lt_one fun D hD hne _ ↦ ?_
    rcases hD with rfl | rfl | rfl <;> first | exact (hne rfl).elim | exact le_rfl
  · refine isIrreducibleElem_of_forall_le_lt (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (x := 1) halfUnitInterval_lt_one fun D hD hne _ ↦ ?_
    rcases hD with rfl | rfl | rfl <;> first | exact (hne rfl).elim | exact le_rfl
  · refine isIrreducibleElem_of_forall_le_lt
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      (x := 0) zero_lt_halfUnitInterval fun D hD hne hle ↦ ?_
    rcases hD with rfl | rfl | rfl
    · exact (halfUnitInterval_lt_one.not_ge (hle 0)).elim
    · exact (halfUnitInterval_lt_one.not_ge (hle 1)).elim
    · exact (hne rfl).elim

private lemma ceCov_neighborhood (x : Fin 2) :
    ceCov₁.neighborhood x = ceM ∧ ceCov₂.neighborhood x = ceM := by
  have hceM : ∀ D ∈ ceCov₁, ceM ≤ D := fun D hD y ↦ by
    rcases hD with rfl | rfl | rfl
    · dsimp [ceM, ceA]; split_ifs <;> [exact unitInterval.le_one _; exact le_rfl]
    · dsimp [ceM, ceB]; split_ifs <;> [exact le_rfl; exact unitInterval.le_one _]
    · exact le_rfl
  have h1 : ceCov₁.neighborhood x = ceM := le_antisymm
    (FuzzyCovering.neighborhood_le_of_mem_of_pos
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) zero_lt_halfUnitInterval)
    (FuzzyCovering.le_neighborhood_iff.mpr fun D hD _ ↦ hceM D hD)
  have h2 : ceCov₂.neighborhood x = ceM := by
    refine le_antisymm (fun y ↦ ?_) (FuzzyCovering.le_neighborhood_iff.mpr fun D hD _ ↦ hceM D ?_)
    · fin_cases y
      · exact (FuzzyCovering.neighborhood_le_of_mem_of_pos (C := ceB) (Set.mem_insert_of_mem _ rfl)
          (by fin_cases x <;> first | exact zero_lt_one | exact zero_lt_halfUnitInterval)) 0
      · exact (FuzzyCovering.neighborhood_le_of_mem_of_pos (C := ceA) (Set.mem_insert _ _)
          (by fin_cases x <;> first | exact zero_lt_one | exact zero_lt_halfUnitInterval)) 1
    · rcases hD with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  exact ⟨h1, h2⟩

private lemma ceCov_upperApprox_eq (X : Fin 2 → unitInterval) :
    upperApprox ceCov₁ X = upperApprox ceCov₂ X := by
  have hsub : ceCov₂.carrier ⊆ ceCov₁.carrier := fun D hD ↦ by
    rcases hD with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hlowle : lowerApprox ceCov₂ X ≤ lowerApprox ceCov₁ X :=
    lowerApprox_le_iff.mpr fun D hD hDX ↦ le_lowerApprox_of_mem_of_le (hsub hD) hDX
  refine le_antisymm ?_ ?_
  · refine upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, lowerApprox_le_iff.mpr fun D hD hDX ↦ ?_⟩
    · have hlx2 : lowerApprox ceCov₂ X x = 0 :=
        le_antisymm (hlx ▸ hlowle x) (unitInterval.nonneg _)
      rw [(ceCov_neighborhood x).1, ← (ceCov_neighborhood x).2]
      exact neighborhood_le_upperApprox ceCov₂ X hx hlx2
    · rcases hD with rfl | rfl | rfl
      · exact (le_lowerApprox_of_mem_of_le (Set.mem_insert _ _) hDX).trans
          (lowerApprox_le_upperApprox ceCov₂ X)
      · exact (le_lowerApprox_of_mem_of_le (Set.mem_insert_of_mem _ rfl) hDX).trans
          (lowerApprox_le_upperApprox ceCov₂ X)
      · rw [← (ceCov_neighborhood 0).2]
        exact neighborhood_le_upperApprox_of_pos ceCov₂ X
          (lt_of_lt_of_le zero_lt_halfUnitInterval (hDX 0))
  · refine upperApprox_le_iff.mpr ⟨fun x hx _ ↦ ?_,
        hlowle.trans (lowerApprox_le_upperApprox ceCov₁ X)⟩
    rw [(ceCov_neighborhood x).2, ← (ceCov_neighborhood x).1]
    exact neighborhood_le_upperApprox_of_pos ceCov₁ X hx

private lemma ceCov₁_ne_ceCov₂ : ceCov₁ ≠ ceCov₂ := by
  intro h
  have hmem : ceM ∈ ceCov₂ := h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  rcases hmem with h1 | h2
  · exact halfUnitInterval_ne_one (congrFun h1 0)
  · exact halfUnitInterval_ne_one (congrFun h2 1)

/-- Counterexample showing that two distinct finite irreducible fuzzy coverings on `Fin 2` can
share the exact same upper approximation operator. -/
theorem cor3_33_counterexample :
    ∃ 𝒞₁ 𝒞₂ : FuzzyCovering (Fin 2),
      𝒞₁.carrier.Finite ∧ 𝒞₂.carrier.Finite ∧
        IsIrreducibleCovering 𝒞₁ ∧ IsIrreducibleCovering 𝒞₂ ∧
          𝒞₁ ≠ 𝒞₂ ∧ ∀ X : Fin 2 → unitInterval, upperApprox 𝒞₁ X = upperApprox 𝒞₂ X :=
  ⟨ceCov₁, ceCov₂, ((Set.finite_singleton ceM).insert ceB).insert ceA,
    (Set.finite_singleton ceB).insert ceA, ceCov₁_irreducible, ceCov₂_irreducible,
    ceCov₁_ne_ceCov₂, ceCov_upperApprox_eq⟩

/-- Two irreducible fuzzy coverings whose lower approximations agree on all members of `𝒞₁ ∪ 𝒞₂`
are equal. -/
theorem cor3_33_repaired {𝒞₁ 𝒞₂ : FuzzyCovering U} (h₁ : IsIrreducibleCovering 𝒞₁)
    (h₂ : IsIrreducibleCovering 𝒞₂)
    (hlower : ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, lowerApprox 𝒞₁ C = lowerApprox 𝒞₂ C) :
    𝒞₁ = 𝒞₂ :=
  eq_of_isIrreducibleCovering_of_lowerApprox_eq h₁ h₂ (lowerApprox_eq_of_mem_union hlower)

/-- Sharp uniqueness criterion via upper approximations: if `𝒞₁` and `𝒞₂` are irreducible, agree
on upper approximations of elements in `𝒞₁ ∪ 𝒞₂`, and each member has strictly positive
cross-covering lower approximation wherever it is positive, then `𝒞₁ = 𝒞₂`. -/
theorem cor3_33_repaired_of_upperApprox {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (h₁ : IsIrreducibleCovering 𝒞₁) (h₂ : IsIrreducibleCovering 𝒞₂)
    (hupper : ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, upperApprox 𝒞₁ C = upperApprox 𝒞₂ C)
    (hpos₁ : ∀ C ∈ 𝒞₁, ∀ x : U, 0 < C x → 0 < lowerApprox 𝒞₂ C x)
    (hpos₂ : ∀ C ∈ 𝒞₂, ∀ x : U, 0 < C x → 0 < lowerApprox 𝒞₁ C x) : 𝒞₁ = 𝒞₂ :=
  cor3_33_repaired h₁ h₂ (lowerApprox_eq_of_upperApprox_mem_eq_of_pos hupper hpos₁ hpos₂)

/-- Two finite fuzzy coverings generate the same lower approximation for every fuzzy set if and
only if they have the same irreducible elements (`RED(𝒞₁) = RED(𝒞₂)`). -/
theorem lowerApprox_eq_iff_irreducibleSet_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hfin₁ : 𝒞₁.carrier.Finite) (hfin₂ : 𝒞₂.carrier.Finite) :
    (∀ X : U → unitInterval, lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X) ↔
      irreducibleSet 𝒞₁ = irreducibleSet 𝒞₂ := by
  constructor
  · intro hlower
    have hcore : irreducibleCore 𝒞₁ hfin₁ = irreducibleCore 𝒞₂ hfin₂ := by
      refine eq_of_isIrreducibleCovering_of_lowerApprox_eq
        (isIrreducibleCovering_irreducibleCore 𝒞₁ hfin₁)
        (isIrreducibleCovering_irreducibleCore 𝒞₂ hfin₂) fun X ↦ ?_
      rw [← lowerApprox_irreducibleCore 𝒞₁ hfin₁ X, ← lowerApprox_irreducibleCore 𝒞₂ hfin₂ X]
      exact hlower X
    rw [← irreducibleCore_carrier 𝒞₁ hfin₁, ← irreducibleCore_carrier 𝒞₂ hfin₂, hcore]
  · intro hred X
    have hcore : irreducibleCore 𝒞₁ hfin₁ = irreducibleCore 𝒞₂ hfin₂ := by
      apply FuzzyCovering.ext; rw [irreducibleCore_carrier, irreducibleCore_carrier, hred]
    rw [lowerApprox_irreducibleCore 𝒞₁ hfin₁ X, lowerApprox_irreducibleCore 𝒞₂ hfin₂ X, hcore]

private noncomputable def exVal01 : unitInterval := ⟨1 / 10, by norm_num⟩
private noncomputable def exVal02 : unitInterval := ⟨1 / 5, by norm_num⟩
private lemma exVal01_pos : 0 < exVal01 := Subtype.mk_lt_mk.mpr (by norm_num [exVal01])
private lemma exVal01_lt_exVal02 : exVal01 < exVal02 :=
  Subtype.mk_lt_mk.mpr (by norm_num [exVal01, exVal02])
private noncomputable def exBasis (k : Fin 4) : Fin 4 → unitInterval :=
  fun i ↦ if i = k then exVal02 else exVal01
private noncomputable def exPair (k₁ k₂ : Fin 4) : Fin 4 → unitInterval :=
  fun i ↦ if i = k₁ ∨ i = k₂ then exVal02 else exVal01

/-- First singleton-peak fuzzy set on `Fin 4` peaking at coordinate `0`. -/
noncomputable def ex3_35_C₁₇ : Fin 4 → unitInterval := exBasis 0
/-- Second singleton-peak fuzzy set on `Fin 4` peaking at coordinate `1`. -/
noncomputable def ex3_35_C₁₈ : Fin 4 → unitInterval := exBasis 1
/-- Third singleton-peak fuzzy set on `Fin 4` peaking at coordinate `2`. -/
noncomputable def ex3_35_C₁₉ : Fin 4 → unitInterval := exBasis 2
/-- Fourth singleton-peak fuzzy set on `Fin 4` peaking at coordinate `3`. -/
noncomputable def ex3_35_C₂₀ : Fin 4 → unitInterval := exBasis 3
/-- Pair-peak fuzzy set on `Fin 4` peaking at coordinates `0` and `1`. -/
noncomputable def ex3_35_C₂₇ : Fin 4 → unitInterval := exPair 0 1
/-- Pair-peak fuzzy set on `Fin 4` peaking at coordinates `0` and `2`. -/
noncomputable def ex3_35_C₂₈ : Fin 4 → unitInterval := exPair 0 2
/-- Pair-peak fuzzy set on `Fin 4` peaking at coordinates `2` and `3`. -/
noncomputable def ex3_35_C₂₉ : Fin 4 → unitInterval := exPair 2 3
/-- Pair-peak fuzzy set on `Fin 4` peaking at coordinates `1` and `3`. -/
noncomputable def ex3_35_C₃₀ : Fin 4 → unitInterval := exPair 1 3

private lemma exBasis_pos (k x : Fin 4) : 0 < exBasis k x := by
  by_cases h : x = k <;> simp only [exBasis, h, ↓reduceIte, exVal01_pos,
    exVal01_pos.trans exVal01_lt_exVal02]

private lemma exPair_pos (a b x : Fin 4) : 0 < exPair a b x := by
  by_cases h : x = a ∨ x = b <;> simp only [exPair, h, ↓reduceIte, exVal01_pos,
    exVal01_pos.trans exVal01_lt_exVal02]

private lemma exCovering_mem_pos {a₁ b₁ a₂ b₂ : Fin 4} {C : Fin 4 → unitInterval}
    (hC : C ∈ ({exBasis 0, exBasis 1, exBasis 2, exBasis 3, exPair a₁ b₁, exPair a₂ b₂} :
      Set (Fin 4 → unitInterval))) : 0 < C 0 := by
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact exBasis_pos _ 0 | exact exPair_pos _ _ 0

/-- First sample fuzzy covering `{C₁₇, C₁₈, C₁₉, C₂₀, C₂₇, C₂₈}` on `Fin 4`. -/
noncomputable def ex3_35_covering₁ : FuzzyCovering (Fin 4) where
  carrier := {ex3_35_C₁₇, ex3_35_C₁₈, ex3_35_C₁₉, ex3_35_C₂₀, ex3_35_C₂₇, ex3_35_C₂₈}
  nonNull_mem _ hC := ⟨0, exCovering_mem_pos hC⟩
  cover_pos x := lt_sSup_iff.mpr
    ⟨ex3_35_C₁₇ x, ⟨ex3_35_C₁₇, Set.mem_insert _ _, rfl⟩, exBasis_pos 0 x⟩

/-- Second sample fuzzy covering `{C₁₇, C₁₈, C₁₉, C₂₀, C₂₉, C₃₀}` on `Fin 4`. -/
noncomputable def ex3_35_covering₂ : FuzzyCovering (Fin 4) where
  carrier := {ex3_35_C₁₇, ex3_35_C₁₈, ex3_35_C₁₉, ex3_35_C₂₀, ex3_35_C₂₉, ex3_35_C₃₀}
  nonNull_mem _ hC := ⟨0, exCovering_mem_pos hC⟩
  cover_pos x := lt_sSup_iff.mpr
    ⟨ex3_35_C₁₇ x, ⟨ex3_35_C₁₇, Set.mem_insert _ _, rfl⟩, exBasis_pos 0 x⟩

private lemma exBasis_irreducible {𝒞 : FuzzyCovering (Fin 4)} {k : Fin 4} (hk : exBasis k ∈ 𝒞)
    (hshape : ∀ D ∈ 𝒞, (∃ j, D = exBasis j) ∨ (∃ a b, a ≠ b ∧ D = exPair a b)) :
    IsIrreducibleElem 𝒞 (exBasis k) := by
  refine isIrreducibleElem_of_forall_le_lt hk (x := k) (α := exVal01)
    (by simp only [exBasis, ↓reduceIte, exVal01_lt_exVal02]) fun D hD hne hle ↦ ?_
  rcases hshape D hD with ⟨j, rfl⟩ | ⟨a, b, hab, rfl⟩
  · have hjk : j ≠ k := fun h ↦ hne (h ▸ rfl)
    simp only [exBasis, hjk.symm, ↓reduceIte, le_rfl]
  · have hka : k ≠ a := fun h ↦ by
      have hbad := hle b
      simp only [exPair, exBasis, or_true, ↓reduceIte, h, hab.symm] at hbad
      exact exVal01_lt_exVal02.not_ge hbad
    have hkb : k ≠ b := fun h ↦ by
      have hbad := hle a
      simp only [exPair, exBasis, true_or, ↓reduceIte, h, hab] at hbad
      exact exVal01_lt_exVal02.not_ge hbad
    simp only [exPair, hka, hkb, or_self, ↓reduceIte, le_rfl]

private lemma exPair_reducible {𝒞 : FuzzyCovering (Fin 4)} {a b : Fin 4} (hab : a ≠ b)
    (ha : exBasis a ∈ 𝒞) (hb : exBasis b ∈ 𝒞) (habmem : exPair a b ∈ 𝒞) :
    IsReducibleElem 𝒞 (exPair a b) := by
  refine (isReducibleElem_iff).mpr ⟨habmem, {exBasis a, exBasis b}, ?_, ?_⟩
  · rintro D (rfl | rfl)
    · refine ⟨ha, fun h ↦ exVal01_lt_exVal02.ne ?_⟩
      have hb' := congrFun h b
      simp only [exBasis, exPair, hab.symm, ↓reduceIte, or_true] at hb'
      exact hb'
    · refine ⟨hb, fun h ↦ exVal01_lt_exVal02.ne ?_⟩
      have ha' := congrFun h a
      simp only [exBasis, exPair, hab, ↓reduceIte, true_or] at ha'
      exact ha'
  · rw [sSup_pair]; funext i
    by_cases hia : i = a
    · subst hia
      simp only [exPair, exBasis, Pi.sup_apply, ↓reduceIte, true_or, hab,
        max_eq_left exVal01_lt_exVal02.le]
    · by_cases hib : i = b
      · subst hib
        simp only [exPair, exBasis, Pi.sup_apply, ↓reduceIte, or_true, hia,
          max_eq_right exVal01_lt_exVal02.le]
      · simp only [exPair, exBasis, Pi.sup_apply, hia, hib, or_self, ↓reduceIte, max_self]

private lemma exCovering_irreducibleSet {𝒞 : FuzzyCovering (Fin 4)} {a₁ b₁ a₂ b₂ : Fin 4}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (hcar : 𝒞.carrier =
      {exBasis 0, exBasis 1, exBasis 2, exBasis 3, exPair a₁ b₁, exPair a₂ b₂}) :
    irreducibleSet 𝒞 = {exBasis 0, exBasis 1, exBasis 2, exBasis 3} := by
  have hmem (D : Fin 4 → unitInterval) :
      D ∈ 𝒞 ↔ D = exBasis 0 ∨ D = exBasis 1 ∨ D = exBasis 2 ∨ D = exBasis 3 ∨
        D = exPair a₁ b₁ ∨ D = exPair a₂ b₂ := by
    rw [← FuzzyCovering.mem_carrier_iff, hcar]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hshape : ∀ D ∈ 𝒞, (∃ j, D = exBasis j) ∨ (∃ a b, a ≠ b ∧ D = exPair a b) := fun D hD ↦ by
    rcases (hmem D).mp hD with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, _, h₁, rfl⟩ | exact Or.inr ⟨_, _, h₂, rfl⟩
  have hbasis (k : Fin 4) : exBasis k ∈ 𝒞 := by
    rw [hmem]; fin_cases k <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hp₁ : IsReducibleElem 𝒞 (exPair a₁ b₁) := exPair_reducible h₁ (hbasis a₁) (hbasis b₁)
    ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hp₂ : IsReducibleElem 𝒞 (exPair a₂ b₂) := exPair_reducible h₂ (hbasis a₂) (hbasis b₂)
    ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  ext C; rw [mem_irreducibleSet_iff]
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · rcases (hmem C).mp (isIrreducibleElem_iff.mp hC).1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
        exact ((isIrreducibleElem_iff.mp hC).2 hp₁).elim |
        exact ((isIrreducibleElem_iff.mp hC).2 hp₂).elim
  · rcases hC with rfl | rfl | rfl | rfl <;> exact exBasis_irreducible (hbasis _) hshape

/-- Both sample coverings on `Fin 4` share the irreducible element set `{C₁₇, C₁₈, C₁₉, C₂₀}`. -/
theorem ex3_35_irreducibleSet_eq :
    irreducibleSet ex3_35_covering₁ = {ex3_35_C₁₇, ex3_35_C₁₈, ex3_35_C₁₉, ex3_35_C₂₀} ∧
      irreducibleSet ex3_35_covering₂ = {ex3_35_C₁₇, ex3_35_C₁₈, ex3_35_C₁₉, ex3_35_C₂₀} :=
  ⟨exCovering_irreducibleSet (by decide) (by decide) rfl,
    exCovering_irreducibleSet (by decide) (by decide) rfl⟩

/-- Lower approximations coincide for the two sample coverings on `Fin 4`. -/
theorem ex3_35_lowerApprox_eq (X : Fin 4 → unitInterval) :
    lowerApprox ex3_35_covering₁ X = lowerApprox ex3_35_covering₂ X :=
  (lowerApprox_eq_iff_irreducibleSet_eq
    ((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _)
    ((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _)).mpr
    (ex3_35_irreducibleSet_eq.1.trans ex3_35_irreducibleSet_eq.2.symm) X

/-- Counterexample showing that two finite fuzzy coverings on `Fin 2` can agree on all upper
approximations while having distinct sets of irreducible elements. -/
theorem cor3_36_counterexample :
    ∃ 𝒞₁ 𝒞₂ : FuzzyCovering (Fin 2),
      𝒞₁.carrier.Finite ∧ 𝒞₂.carrier.Finite ∧
        (∀ X : Fin 2 → unitInterval, upperApprox 𝒞₁ X = upperApprox 𝒞₂ X) ∧
          irreducibleSet 𝒞₁ ≠ irreducibleSet 𝒞₂ := by
  refine ⟨ceCov₁, ceCov₂, ((Set.finite_singleton ceM).insert ceB).insert ceA,
    (Set.finite_singleton ceB).insert ceA, ceCov_upperApprox_eq, fun hred ↦ ?_⟩
  rw [irreducibleSet_eq_carrier ceCov₁_irreducible,
    irreducibleSet_eq_carrier ceCov₂_irreducible] at hred
  exact ceCov₁_ne_ceCov₂ (FuzzyCovering.ext hred)

/-- If two finite fuzzy coverings have the same irreducible elements, then they have identical
upper approximations for every fuzzy set. -/
theorem cor3_36_backward {𝒞₁ 𝒞₂ : FuzzyCovering U} (hfin₁ : 𝒞₁.carrier.Finite)
    (hfin₂ : 𝒞₂.carrier.Finite) (hred : irreducibleSet 𝒞₁ = irreducibleSet 𝒞₂)
    (X : U → unitInterval) : upperApprox 𝒞₁ X = upperApprox 𝒞₂ X :=
  upperApprox_eq_of_lowerApprox_eq
    ((lowerApprox_eq_iff_irreducibleSet_eq hfin₁ hfin₂).mpr hred) X

/-- Sharp equivalence for finite fuzzy coverings: under cross-covering positive lower approximations
along member supports, equality of all upper approximations is equivalent to equality of
irreducible element sets. -/
theorem cor3_36_repaired_iff {𝒞₁ 𝒞₂ : FuzzyCovering U} (hfin₁ : 𝒞₁.carrier.Finite)
    (hfin₂ : 𝒞₂.carrier.Finite)
    (hpos₁ : ∀ C ∈ 𝒞₁, ∀ x : U, 0 < C x → 0 < lowerApprox 𝒞₂ C x)
    (hpos₂ : ∀ C ∈ 𝒞₂, ∀ x : U, 0 < C x → 0 < lowerApprox 𝒞₁ C x) :
    (∀ X : U → unitInterval, upperApprox 𝒞₁ X = upperApprox 𝒞₂ X) ↔
      irreducibleSet 𝒞₁ = irreducibleSet 𝒞₂ :=
  ⟨fun hupper ↦ (lowerApprox_eq_iff_irreducibleSet_eq hfin₁ hfin₂).mp
    (lowerApprox_eq_of_mem_union
      (lowerApprox_eq_of_upperApprox_mem_eq_of_pos (fun C _ ↦ hupper C) hpos₁ hpos₂)),
    fun hred ↦ cor3_36_backward hfin₁ hfin₂ hred⟩

end UniquenessAndErrata

section UnionClosureAndNeighborhoods

variable {U : Type*}

/-- Union closure `{⋃ C ∈ 𝒞' | ∅ ≠ 𝒞' ⊆ 𝒞₁}` of a fuzzy covering `𝒞₁`. -/
noncomputable def unionClosure (𝒞₁ : FuzzyCovering U) : FuzzyCovering U where
  carrier := {A : U → unitInterval | ∃ S ⊆ 𝒞₁.carrier, S.Nonempty ∧ A = sSup S}
  nonNull_mem _ hA := by
    obtain ⟨S, hS, ⟨C, hCS⟩, rfl⟩ := hA
    obtain ⟨x, hx⟩ := 𝒞₁.isNonNull_of_mem (hS hCS)
    exact ⟨x, hx.trans_le ((le_sSup hCS) x)⟩
  cover_pos x := by
    obtain ⟨C, hC, hx⟩ := 𝒞₁.exists_pos x
    refine lt_sSup_iff.mpr ⟨C x, ⟨C, ⟨{C}, Set.singleton_subset_iff.mpr hC,
      Set.singleton_nonempty C, sSup_singleton.symm⟩, rfl⟩, hx⟩

/-- Carrier characterization for `unionClosure`. -/
@[simp, grind =] lemma unionClosure_carrier (𝒞₁ : FuzzyCovering U) :
    (unionClosure 𝒞₁).carrier =
      {A : U → unitInterval | ∃ S ⊆ 𝒞₁.carrier, S.Nonempty ∧ A = sSup S} := by rfl

/-- Membership characterization for `unionClosure`. -/
@[simp, grind =] lemma mem_unionClosure_iff {𝒞₁ : FuzzyCovering U} {A : U → unitInterval} :
    A ∈ unionClosure 𝒞₁ ↔ ∃ S ⊆ 𝒞₁.carrier, S.Nonempty ∧ A = sSup S := by exact Iff.rfl

/-- Union closure of a finite fuzzy covering is finite. -/
lemma unionClosure_finite {𝒞₁ : FuzzyCovering U} (hfin : 𝒞₁.carrier.Finite) :
    (unionClosure 𝒞₁).carrier.Finite :=
  (hfin.powerset.image sSup).subset fun _ ⟨S, hS, _, hA⟩ ↦ ⟨S, Set.mem_powerset hS, hA.symm⟩

/-- Every covering `𝒞₁` has the same irreducible elements as its union closure. -/
theorem irreducibleSet_unionClosure (𝒞₁ : FuzzyCovering U) :
    irreducibleSet 𝒞₁ = irreducibleSet (unionClosure 𝒞₁) := by
  have hsub : 𝒞₁.carrier ⊆ (unionClosure 𝒞₁).carrier :=
    fun C hC ↦ ⟨{C}, Set.singleton_subset_iff.mpr hC, Set.singleton_nonempty C, sSup_singleton.symm⟩
  ext C; simp only [mem_irreducibleSet_iff, isIrreducibleElem_iff, isReducibleElem_iff]; constructor
  · rintro ⟨hC, hnot⟩
    refine ⟨hsub hC, fun ⟨_, T, hT, hCsup⟩ ↦ hnot ⟨hC, ?_⟩⟩
    choose S hS _ hAsup using fun A (hA : A ∈ T) ↦ (mem_unionClosure_iff.mp (hT hA).1)
    refine ⟨⋃ A : T, S A.1 A.2, fun E hE ↦ ?_, le_antisymm ?_ ?_⟩
    · obtain ⟨⟨A, hAT⟩, hEA⟩ := Set.mem_iUnion.mp hE
      exact ⟨hS A hAT hEA, fun hEC ↦ (hT hAT).2
        (le_antisymm (hCsup ▸ le_sSup hAT) (by rw [← hEC, hAsup A hAT]; exact le_sSup hEA))⟩
    · rw [hCsup]; refine sSup_le fun A hAT ↦ ?_; rw [hAsup A hAT]
      exact sSup_le_sSup (Set.subset_iUnion (fun B : T ↦ S B.1 B.2) ⟨A, hAT⟩)
    · refine sSup_le fun E hE ↦ ?_; obtain ⟨⟨A, hAT⟩, hEA⟩ := Set.mem_iUnion.mp hE
      exact (le_sSup hEA).trans (hAsup A hAT ▸ hCsup ▸ le_sSup hAT)
  · rintro ⟨hC, hnot⟩
    obtain ⟨S, hS, _, hCsup⟩ := mem_unionClosure_iff.mp hC
    have hCS : C ∈ S := by
      by_contra hCnot
      exact hnot ⟨hC, S, fun E hE ↦ ⟨hsub (hS hE), fun hEC ↦ hCnot (hEC ▸ hE)⟩, hCsup⟩
    exact ⟨hS hCS, fun ⟨_, T, hT, hTsup⟩ ↦
      hnot ⟨hC, T, fun E hE ↦ ⟨hsub (hT hE).1, (hT hE).2⟩, hTsup⟩⟩

/-- Lower approximations coincide for `𝒞₁` and its union closure. -/
theorem lowerApprox_unionClosure (𝒞₁ : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞₁ X = lowerApprox (unionClosure 𝒞₁) X := by
  refine le_antisymm ?_ ?_
  · exact lowerApprox_le_iff.mpr fun C hC hCX ↦
      le_lowerApprox_of_mem_of_le (mem_unionClosure_iff.mpr
        ⟨{C}, Set.singleton_subset_iff.mpr hC, Set.singleton_nonempty C, sSup_singleton.symm⟩)
        hCX
  · refine lowerApprox_le_iff.mpr fun A hA hAX ↦ ?_
    obtain ⟨S, hS, _, hAsup⟩ := mem_unionClosure_iff.mp hA
    rw [hAsup]
    exact sSup_le fun C hCS ↦ le_lowerApprox_of_mem_of_le (hS hCS)
      ((hAsup ▸ le_sSup hCS).trans hAX)

/-- Upper approximations coincide for `𝒞₁` and its union closure. -/
theorem upperApprox_unionClosure (𝒞₁ : FuzzyCovering U) (X : U → unitInterval) :
    upperApprox 𝒞₁ X = upperApprox (unionClosure 𝒞₁) X := by
  have hnbhd (x : U) : (unionClosure 𝒞₁).neighborhood x = 𝒞₁.neighborhood x := by
    refine le_antisymm (FuzzyCovering.le_neighborhood_iff.mpr fun C hC hx ↦
      FuzzyCovering.neighborhood_le_of_mem_of_pos (mem_unionClosure_iff.mpr
        ⟨{C}, Set.singleton_subset_iff.mpr hC, Set.singleton_nonempty C, sSup_singleton.symm⟩) hx)
      (FuzzyCovering.le_neighborhood_iff.mpr fun A hA hx ↦ ?_)
    obtain ⟨S, hS, _, hAsup⟩ := mem_unionClosure_iff.mp hA
    have hx' : 0 < (sSup S) x := hAsup ▸ hx
    rw [sSup_apply] at hx'
    obtain ⟨⟨C, hCS⟩, hCx⟩ := lt_iSup_iff.mp hx'
    exact (FuzzyCovering.neighborhood_le_of_mem_of_pos (hS hCS) hCx).trans (hAsup ▸ le_sSup hCS)
  rw [upperApprox_def, upperApprox_def, lowerApprox_unionClosure 𝒞₁ X]
  congr 1; ext A; simp only [hnbhd]

/-- Removing a reducible element preserves all neighborhoods `𝒞.neighborhood x`. -/
theorem neighborhood_removeReducible (𝒞 : FuzzyCovering U) {C : U → unitInterval}
    (hC : IsReducibleElem 𝒞 C) (x : U) :
    (removeReducible 𝒞 hC).neighborhood x = 𝒞.neighborhood x :=
  neighborhood_removeReducible_aux 𝒞 hC x

/-- Passing to the irreducible core of a finite fuzzy covering preserves all neighborhoods
`𝒞.neighborhood x`. -/
theorem neighborhood_irreducibleCore (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) (x : U) :
    (irreducibleCore 𝒞 hfin).neighborhood x = 𝒞.neighborhood x :=
  (eq_irreducibleCore_of_invariant (fun 𝒟 ↦ 𝒟.neighborhood x)
    (fun 𝒟 _ hC ↦ (neighborhood_removeReducible 𝒟 hC x).symm) 𝒞 hfin).symm

/-- Two finite fuzzy coverings with the same irreducible elements (`RED(𝒞₁) = RED(𝒞₂)`) generate
the same neighborhoods `𝒞₁.neighborhood x = 𝒞₂.neighborhood x`. -/
theorem neighborhood_eq_of_irreducibleSet_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hfin₁ : 𝒞₁.carrier.Finite) (hfin₂ : 𝒞₂.carrier.Finite)
    (hred : irreducibleSet 𝒞₁ = irreducibleSet 𝒞₂) (x : U) :
    𝒞₁.neighborhood x = 𝒞₂.neighborhood x := by
  have hcore : irreducibleCore 𝒞₁ hfin₁ = irreducibleCore 𝒞₂ hfin₂ := by
    apply FuzzyCovering.ext; rw [irreducibleCore_carrier, irreducibleCore_carrier, hred]
  rw [← neighborhood_irreducibleCore 𝒞₁ hfin₁ x, ← neighborhood_irreducibleCore 𝒞₂ hfin₂ x, hcore]

/-- If two fuzzy coverings agree on the upper approximations of all elements in `𝒞₁ ∪ 𝒞₂`, then
they generate the same neighborhood at every point `x : U`. -/
theorem neighborhood_eq_of_upperApprox_mem_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hupper : ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, upperApprox 𝒞₁ C = upperApprox 𝒞₂ C) (x : U) :
    𝒞₁.neighborhood x = 𝒞₂.neighborhood x := by
  have hle {𝒟₁ 𝒟₂ : FuzzyCovering U}
      (hup : ∀ C ∈ 𝒟₁.carrier ∪ 𝒟₂.carrier, upperApprox 𝒟₁ C = upperApprox 𝒟₂ C) :
      𝒟₁.neighborhood x ≤ 𝒟₂.neighborhood x := FuzzyCovering.le_neighborhood_iff.mpr fun C hC hx ↦
    (neighborhood_le_upperApprox_of_pos 𝒟₁ C hx).trans
      ((hup C (Or.inr hC)).trans (upperApprox_mem_self hC)).le
  exact le_antisymm (hle hupper) (hle fun C hC ↦ (hupper C hC.symm).symm)

/-- If two fuzzy coverings agree on the upper approximations of all elements in `𝒞₁ ∪ 𝒞₂`, then
`⋃ {C₁ₓ | X(x) > 0} = ⋃ {C₂ₓ | X(x) > 0}` for every fuzzy set `X`. -/
theorem iSup_neighborhood_eq_of_upperApprox_mem_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hupper : ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, upperApprox 𝒞₁ C = upperApprox 𝒞₂ C)
    (X : U → unitInterval) :
    sSup {A : U → unitInterval | ∃ x : U, 0 < X x ∧ A = 𝒞₁.neighborhood x} =
      sSup {A : U → unitInterval | ∃ x : U, 0 < X x ∧ A = 𝒞₂.neighborhood x} := by
  have hnbhd := neighborhood_eq_of_upperApprox_mem_eq hupper
  congr 1; ext A; simp only [hnbhd]

/-- If two fuzzy coverings agree on the lower approximations of all elements in `𝒞₁ ∪ 𝒞₂`, then
they generate the same neighborhood at every point `x : U`. -/
theorem neighborhood_eq_of_lowerApprox_mem_eq {𝒞₁ 𝒞₂ : FuzzyCovering U}
    (hlower : ∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, lowerApprox 𝒞₁ C = lowerApprox 𝒞₂ C) (x : U) :
    𝒞₁.neighborhood x = 𝒞₂.neighborhood x :=
  neighborhood_eq_of_lowerApprox_eq (lowerApprox_eq_of_mem_union hlower) x

end UnionClosureAndNeighborhoods

end Papers.arxiv_1204_0072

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

public import PaperLib.Logic.ManyValued.FuzzyCovering

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Core Definitions for Fuzzy Covering Rough Sets and Information Systems

This module defines the paper-specific operators and predicates from Sections 2–5 of
`arXiv:1204.0072v2` (*Generalized fuzzy rough sets based on fuzzy coverings*, by Guangming Lang,
Qingguo Li, and Lankun Guo; `main.tex`) on top of the canonical
`FuzzySet.ClassicalCovering` and `FuzzySet.FuzzyCovering` carriers in
`PaperLib.Logic.ManyValued.FuzzyCovering`:

1. **Family neighborhoods and induced coverings**: classical and fuzzy family neighborhoods
   `classicalFamilyNeighborhood`, `familyNeighborhood` ($\Delta_x$), and `familyInducedCovering`
   ($\mathrm{Cov}(\Delta)$).
2. **Fuzzy covering approximation operators**: `lowerApprox` ($\underline{X}_{\mathscr{C}}$),
   `upperApprox` ($\overline{X}_{\mathscr{C}}$), `fuzzySubcoverings` ($FC(X)$), reducibility
   (`IsReducibleElem`, `IsIrreducibleElem`, `IsIrreducibleCovering`, `irreducibleSet`), and
   intersectionality (`IsIntersectionalElem`, `IsNonIntersectionalElem`, `nonIntersectionalSet`).
3. **Covering operations and roughness measures**: `coveringUnion`, `coveringInter`,
   `coveringCoarser`, `fuzzyCard`, `roughnessMeasure` ($\mu_{\mathscr{C}}$), and
   `alphaBetaRoughness` ($\mu^{\alpha\beta}_{\mathscr{C}}$).
4. **Consistent maps, homomorphisms, and reducts**: `IsFuzzyRelConsistent`, `IsConsistent`,
   Zadeh pushforward/pullback `fuzzyPushforward`, `fuzzyPullback`, `coveringPushforward`,
   `coveringPullback`, `IsHomomorphism`, `systemPushforward`, `IsSuperfluous`, `IsIndispensable`,
   `systemCore`, `IsReduct`, `coveringSetoid`, and `systemSetoid`.

## Main declarations

- `Papers.arxiv_1204_0072.familyNeighborhood`, `Papers.arxiv_1204_0072.familyInducedCovering`
- `Papers.arxiv_1204_0072.lowerApprox`, `Papers.arxiv_1204_0072.upperApprox`
- `Papers.arxiv_1204_0072.fuzzySubcoverings`, `Papers.arxiv_1204_0072.IsReducibleElem`,
  `Papers.arxiv_1204_0072.IsIntersectionalElem`
- `Papers.arxiv_1204_0072.coveringUnion`, `Papers.arxiv_1204_0072.coveringInter`,
  `Papers.arxiv_1204_0072.coveringCoarser`
- `Papers.arxiv_1204_0072.roughnessMeasure`, `Papers.arxiv_1204_0072.alphaBetaRoughness`
- `Papers.arxiv_1204_0072.IsConsistent`, `Papers.arxiv_1204_0072.fuzzyPushforward`,
  `Papers.arxiv_1204_0072.fuzzyPullback`, `Papers.arxiv_1204_0072.coveringPushforward`
- `Papers.arxiv_1204_0072.IsHomomorphism`, `Papers.arxiv_1204_0072.IsReduct`,
  `Papers.arxiv_1204_0072.coveringSetoid`, `Papers.arxiv_1204_0072.systemSetoid`

## Source correspondence

Definitions 2.3, 2.7, 3.6, 3.8, 3.20, 3.24, 3.26, 3.42, 3.47, 3.50, 3.53, 3.59, 3.60, 4.1,
4.5, 4.15, 5.1, 5.2, 5.3, and 5.6 of `main.tex` (`arXiv:1204.0072v2`).

## Formalization notes

None in the definitions collected in this foundational module (see `README.md` under
`## Formalization Notes` for statement discrepancies in downstream results).
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section FamilyCoverings

variable {U U₁ U₂ : Type*}

/-- Classical neighborhood `Δ_x = ⋂ 𝒞 ∈ Δ, 𝒞.neighborhood x` of `x` induced by a family `Δ` of
classical coverings. -/
@[expose] def classicalFamilyNeighborhood (Δ : Set (ClassicalCovering U)) (x : U) : Set U :=
  ⋂ 𝒞 ∈ Δ, 𝒞.neighborhood x

/-- Definitional unfolding of `classicalFamilyNeighborhood`. -/
lemma classicalFamilyNeighborhood_def (Δ : Set (ClassicalCovering U)) (x : U) :
    classicalFamilyNeighborhood Δ x = ⋂ 𝒞 ∈ Δ, 𝒞.neighborhood x := rfl

/-- Membership characterization for `classicalFamilyNeighborhood`. -/
@[simp, grind =] lemma mem_classicalFamilyNeighborhood_iff {Δ : Set (ClassicalCovering U)}
    {x y : U} : y ∈ classicalFamilyNeighborhood Δ x ↔ ∀ 𝒞 ∈ Δ, y ∈ 𝒞.neighborhood x := by
  simp only [classicalFamilyNeighborhood_def, Set.mem_iInter]

/-- Classical covering `Cov(Δ) = {Δ_x | x ∈ U}` induced by a family `Δ` of classical
coverings. -/
@[expose] def classicalFamilyInducedCovering (Δ : Set (ClassicalCovering U)) :
    ClassicalCovering U where
  carrier := Set.range (classicalFamilyNeighborhood Δ)
  nonempty_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, mem_classicalFamilyNeighborhood_iff.mpr fun 𝒞 _ ↦ 𝒞.mem_neighborhood_self x⟩
  sUnion_eq := Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.mpr
    ⟨classicalFamilyNeighborhood Δ x, ⟨x, rfl⟩,
      mem_classicalFamilyNeighborhood_iff.mpr fun 𝒞 _ ↦ 𝒞.mem_neighborhood_self x⟩

/-- Carrier characterization for `classicalFamilyInducedCovering`. -/
@[simp, grind =] lemma classicalFamilyInducedCovering_carrier
    (Δ : Set (ClassicalCovering U)) :
    (classicalFamilyInducedCovering Δ).carrier = Set.range (classicalFamilyNeighborhood Δ) := rfl

/-- Membership characterization for `classicalFamilyInducedCovering`. -/
@[simp, grind =] lemma mem_classicalFamilyInducedCovering_iff
    {Δ : Set (ClassicalCovering U)} {S : Set U} :
    S ∈ classicalFamilyInducedCovering Δ ↔ ∃ x : U, classicalFamilyNeighborhood Δ x = S :=
  Iff.rfl

/-- Crisp indicator of an intersection equals the pointwise infimum of crisp indicators. -/
lemma crispFuzzySet_inter (S T : Set U) :
    crispFuzzySet (S ∩ T) = crispFuzzySet S ⊓ crispFuzzySet T := by
  classical
  ext x
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;>
    simp only [crispFuzzySet_apply, Pi.inf_apply, Set.mem_inter_iff, hS, hT, and_self,
      and_true, and_false, ↓reduceIte, min_self, min_zero, zero_min]

/-- The fuzzy neighborhood of an embedded classical covering `𝒞.toFuzzyCovering` coincides with the
crisp indicator of the classical neighborhood `𝒞.neighborhood x`. -/
theorem ClassicalCovering.toFuzzyCovering_neighborhood (𝒞 : ClassicalCovering U) (x : U) :
    𝒞.toFuzzyCovering.neighborhood x = crispFuzzySet (𝒞.neighborhood x) := by
  classical
  refine le_antisymm ?_ ?_
  · intro y
    by_cases hy : y ∈ 𝒞.neighborhood x
    · rw [crispFuzzySet_of_mem hy]
      exact unitInterval.le_one _
    · rw [ClassicalCovering.mem_neighborhood_iff] at hy
      push Not at hy
      obtain ⟨C, hC, hxC, hyC⟩ := hy
      have hle : 𝒞.toFuzzyCovering.neighborhood x ≤ crispFuzzySet C :=
        𝒞.toFuzzyCovering.neighborhood_le_of_mem_of_pos
          (ClassicalCovering.mem_toFuzzyCovering_iff.mpr ⟨C, hC, rfl⟩)
          (by rw [crispFuzzySet_of_mem hxC]; exact zero_lt_one)
      calc
        𝒞.toFuzzyCovering.neighborhood x y ≤ crispFuzzySet C y := hle y
        _ = 0 := crispFuzzySet_of_notMem hyC
        _ = crispFuzzySet (𝒞.neighborhood x) y :=
          (crispFuzzySet_of_notMem fun h ↦
            hyC (ClassicalCovering.mem_neighborhood_iff.mp h C hC hxC)).symm
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro _ ⟨C, hC, rfl⟩ hx y
    by_cases hy : y ∈ 𝒞.neighborhood x
    · have hyC : y ∈ C := ClassicalCovering.mem_neighborhood_iff.mp hy C hC (by
        by_contra hnx
        rw [crispFuzzySet_of_notMem hnx] at hx
        exact lt_irrefl 0 hx)
      rw [crispFuzzySet_of_mem hy, crispFuzzySet_of_mem hyC]
    · rw [crispFuzzySet_of_notMem hy]
      exact unitInterval.nonneg _

/-- A map `f : U₁ → U₂` is consistent with respect to a fuzzy binary relation `R` if `R` is
constant on every product `[x]_f × [y]_f` of `f`-fibers. -/
@[expose] def IsFuzzyRelConsistent (f : U₁ → U₂) (R : U₁ → U₁ → unitInterval) : Prop :=
  ∀ x y u v s t : U₁, f x = f u → f x = f s → f y = f v → f y = f t → R u v = R s t

/-- Simplified characterization of `IsFuzzyRelConsistent`. -/
@[simp, grind =] lemma isFuzzyRelConsistent_iff {f : U₁ → U₂} {R : U₁ → U₁ → unitInterval} :
    IsFuzzyRelConsistent f R ↔ ∀ u v s t : U₁, f u = f s → f v = f t → R u v = R s t :=
  ⟨fun h u v s t hus hvt ↦ h u v u v s t rfl hus rfl hvt,
    fun h _ _ u v s t hxu hxs hyv hyt ↦ h u v s t (hxu.symm.trans hxs) (hyv.symm.trans hyt)⟩

/-- The fuzzy neighborhood `Δ_x = ⋂ {𝒞.neighborhood x | 𝒞 ∈ Δ}` induced by a family `Δ` of
fuzzy coverings. -/
@[expose] noncomputable def familyNeighborhood (Δ : Set (FuzzyCovering U)) (x : U) :
    U → unitInterval :=
  sInf ((fun 𝒞 : FuzzyCovering U ↦ 𝒞.neighborhood x) '' Δ)

/-- Definitional unfolding of `familyNeighborhood`. -/
lemma familyNeighborhood_def (Δ : Set (FuzzyCovering U)) (x : U) :
    familyNeighborhood Δ x = sInf ((fun 𝒞 : FuzzyCovering U ↦ 𝒞.neighborhood x) '' Δ) := rfl

/-- Pointwise evaluation of `familyNeighborhood`. -/
@[simp, grind =] lemma familyNeighborhood_apply (Δ : Set (FuzzyCovering U)) (x y : U) :
    familyNeighborhood Δ x y = sInf ((fun 𝒞 : FuzzyCovering U ↦ 𝒞.neighborhood x y) '' Δ) := by
  rw [familyNeighborhood_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨𝒞, h𝒞, rfl⟩
    exact (sInf_le (s := (fun 𝒟 : FuzzyCovering U ↦ 𝒟.neighborhood x) '' Δ) ⟨𝒞, h𝒞, rfl⟩) y
  · rw [sInf_apply]
    refine le_iInf fun A ↦ ?_
    obtain ⟨𝒞, h𝒞, hA⟩ := A.2
    exact sInf_le ⟨𝒞, h𝒞, congrFun hA y⟩

/-- Upper-bound property for `familyNeighborhood`. -/
lemma familyNeighborhood_le_of_mem {Δ : Set (FuzzyCovering U)} {𝒞 : FuzzyCovering U}
    (h𝒞 : 𝒞 ∈ Δ) (x : U) : familyNeighborhood Δ x ≤ 𝒞.neighborhood x :=
  sInf_le ⟨𝒞, h𝒞, rfl⟩

/-- Lower-bound characterization for `familyNeighborhood`. -/
lemma le_familyNeighborhood_iff {Δ : Set (FuzzyCovering U)} {x : U} {A : U → unitInterval} :
    A ≤ familyNeighborhood Δ x ↔ ∀ 𝒞 ∈ Δ, A ≤ 𝒞.neighborhood x := by
  rw [familyNeighborhood_def, le_sInf_iff]
  exact ⟨fun h 𝒞 h𝒞 ↦ h (𝒞.neighborhood x) ⟨𝒞, h𝒞, rfl⟩,
    by rintro h _ ⟨𝒞, h𝒞, rfl⟩; exact h 𝒞 h𝒞⟩

/-- For a finite family `Δ` of finite fuzzy coverings, `familyNeighborhood Δ x x` is strictly
positive. -/
theorem pos_familyNeighborhood_self (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (x : U) : 0 < familyNeighborhood Δ x x := by
  classical
  by_cases hne : Δ.Nonempty
  · let V : Finset unitInterval :=
      (hΔ.image (fun 𝒞 : FuzzyCovering U ↦ 𝒞.neighborhood x x)).toFinset
    have hVne : V.Nonempty := by
      obtain ⟨𝒞₀, h𝒞₀⟩ := hne
      refine ⟨𝒞₀.neighborhood x x, ?_⟩
      simpa only [V, Set.Finite.mem_toFinset, Set.mem_image] using ⟨𝒞₀, h𝒞₀, rfl⟩
    let m := V.min' hVne
    have hm_mem : m ∈ (fun 𝒞 : FuzzyCovering U ↦ 𝒞.neighborhood x x) '' Δ := by
      have hmV := V.min'_mem hVne
      simpa only [V, Set.Finite.mem_toFinset] using hmV
    obtain ⟨𝒞, h𝒞, hEq⟩ := hm_mem
    have hm_pos : 0 < m := hEq ▸ 𝒞.pos_neighborhood_self (hfin 𝒞 h𝒞) x
    have hm_le : m ≤ familyNeighborhood Δ x x := by
      rw [familyNeighborhood_apply]
      refine le_sInf ?_
      rintro v ⟨𝒟, h𝒟, rfl⟩
      exact V.min'_le _ (by simpa only [V, Set.Finite.mem_toFinset] using ⟨𝒟, h𝒟, rfl⟩)
    exact hm_pos.trans_le hm_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [familyNeighborhood_apply, hne, Set.image_empty, sInf_empty]
    exact zero_lt_one

/-- The fuzzy covering `Cov(Δ) = {Δ_x | x ∈ U}` induced by a finite family `Δ` of finite fuzzy
coverings. -/
@[expose] noncomputable def familyInducedCovering (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) : FuzzyCovering U where
  carrier := Set.range (familyNeighborhood Δ)
  nonNull_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, pos_familyNeighborhood_self Δ hΔ hfin x⟩
  cover_pos x := lt_sSup_iff.mpr
    ⟨familyNeighborhood Δ x x, ⟨familyNeighborhood Δ x, ⟨x, rfl⟩, rfl⟩,
      pos_familyNeighborhood_self Δ hΔ hfin x⟩

/-- Carrier characterization of `familyInducedCovering`. -/
@[simp, grind =] lemma familyInducedCovering_carrier (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) :
    (familyInducedCovering Δ hΔ hfin).carrier = Set.range (familyNeighborhood Δ) := rfl

/-- Membership characterization for `familyInducedCovering`. -/
@[simp, grind =] lemma mem_familyInducedCovering_iff {Δ : Set (FuzzyCovering U)} (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) {A : U → unitInterval} :
    A ∈ familyInducedCovering Δ hΔ hfin ↔ ∃ x : U, familyNeighborhood Δ x = A := Iff.rfl

/-- On a finite universe, `familyInducedCovering` has a finite carrier. -/
lemma familyInducedCovering_finite [Finite U] (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) :
    (familyInducedCovering Δ hΔ hfin).carrier.Finite :=
  Set.finite_range _

end FamilyCoverings

section ApproximationOperators

variable {U : Type*}

/-- Lower approximation `X̲_𝒞 = ⋃ {C ∈ 𝒞 | C ≤ X}` of a fuzzy set `X` with respect to a fuzzy
covering `𝒞`. -/
@[expose] noncomputable def lowerApprox (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    U → unitInterval :=
  sSup {C : U → unitInterval | C ∈ 𝒞.carrier ∧ C ≤ X}

/-- Definitional unfolding of `lowerApprox`. -/
lemma lowerApprox_def (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞 X = sSup {C : U → unitInterval | C ∈ 𝒞.carrier ∧ C ≤ X} := rfl

/-- Pointwise evaluation of `lowerApprox`. -/
@[simp, grind =] lemma lowerApprox_apply (𝒞 : FuzzyCovering U) (X : U → unitInterval) (x : U) :
    lowerApprox 𝒞 X x = sSup ((fun C : U → unitInterval ↦ C x) ''
      {C : U → unitInterval | C ∈ 𝒞.carrier ∧ C ≤ X}) := by
  rw [lowerApprox_def]
  refine le_antisymm ?_ ?_
  · rw [sSup_apply]
    refine iSup_le fun C ↦ ?_
    exact le_sSup ⟨C.1, C.2, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨C, ⟨hC, hCX⟩, rfl⟩
    exact (le_sSup (s := {C : U → unitInterval | C ∈ 𝒞.carrier ∧ C ≤ X}) ⟨hC, hCX⟩) x

/-- Every `C ∈ 𝒞` with `C ≤ X` is bounded above by `lowerApprox 𝒞 X`. -/
lemma le_lowerApprox_of_mem_of_le {𝒞 : FuzzyCovering U} {X C : U → unitInterval}
    (hC : C ∈ 𝒞) (hCX : C ≤ X) : C ≤ lowerApprox 𝒞 X :=
  le_sSup ⟨hC, hCX⟩

/-- Universal-property characterization of upper bounds for `lowerApprox 𝒞 X`. -/
lemma lowerApprox_le_iff {𝒞 : FuzzyCovering U} {X Y : U → unitInterval} :
    lowerApprox 𝒞 X ≤ Y ↔ ∀ C ∈ 𝒞, C ≤ X → C ≤ Y := by
  rw [lowerApprox_def, sSup_le_iff]
  exact ⟨fun h C hC hCX ↦ h C ⟨hC, hCX⟩, fun h C ⟨hC, hCX⟩ ↦ h C hC hCX⟩

/-- The lower approximation is always contained in `X`. -/
theorem lowerApprox_le (𝒞 : FuzzyCovering U) (X : U → unitInterval) : lowerApprox 𝒞 X ≤ X :=
  lowerApprox_le_iff.mpr fun _ _ hCX ↦ hCX

/-- Upper approximation `X̄_𝒞 = (⋃ {C_x | X(x) > 0 ∧ X̲_𝒞(x) = 0}) ∪ X̲_𝒞` of a fuzzy set `X`
with respect to a fuzzy covering `𝒞`. -/
@[expose] noncomputable def upperApprox (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    U → unitInterval :=
  sSup {A : U → unitInterval | ∃ x : U, 0 < X x ∧ lowerApprox 𝒞 X x = 0 ∧ A = 𝒞.neighborhood x} ⊔
    lowerApprox 𝒞 X

/-- Definitional unfolding of `upperApprox`. -/
lemma upperApprox_def (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    upperApprox 𝒞 X =
      sSup {A : U → unitInterval | ∃ x : U, 0 < X x ∧ lowerApprox 𝒞 X x = 0 ∧
        A = 𝒞.neighborhood x} ⊔ lowerApprox 𝒞 X := rfl

/-- Pointwise evaluation of `upperApprox`. -/
@[simp, grind =] lemma upperApprox_apply (𝒞 : FuzzyCovering U) (X : U → unitInterval) (y : U) :
    upperApprox 𝒞 X y = max (sSup ((fun A : U → unitInterval ↦ A y) ''
      {A : U → unitInterval | ∃ x : U, 0 < X x ∧ lowerApprox 𝒞 X x = 0 ∧
        A = 𝒞.neighborhood x})) (lowerApprox 𝒞 X y) := by
  rw [upperApprox_def, Pi.sup_apply]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [sSup_apply]
    exact iSup_le fun A ↦ le_sSup ⟨A.1, A.2, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨A, hA, rfl⟩
    exact (le_sSup (s := {A : U → unitInterval |
      ∃ x : U, 0 < X x ∧ lowerApprox 𝒞 X x = 0 ∧ A = 𝒞.neighborhood x}) hA) y

/-- The lower approximation is always contained in the upper approximation. -/
theorem lowerApprox_le_upperApprox (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞 X ≤ upperApprox 𝒞 X :=
  le_sup_right

/-- If `0 < X x` and `lowerApprox 𝒞 X x = 0`, then `𝒞.neighborhood x ≤ upperApprox 𝒞 X`. -/
lemma neighborhood_le_upperApprox (𝒞 : FuzzyCovering U) (X : U → unitInterval) {x : U}
    (hx : 0 < X x) (hlx : lowerApprox 𝒞 X x = 0) : 𝒞.neighborhood x ≤ upperApprox 𝒞 X :=
  le_trans (le_sSup (s := {A : U → unitInterval |
    ∃ y : U, 0 < X y ∧ lowerApprox 𝒞 X y = 0 ∧ A = 𝒞.neighborhood y}) ⟨x, hx, hlx, rfl⟩)
    le_sup_left

/-- Upper-bound characterization for `upperApprox 𝒞 X`. -/
lemma upperApprox_le_iff {𝒞 : FuzzyCovering U} {X Y : U → unitInterval} :
    upperApprox 𝒞 X ≤ Y ↔
      (∀ x : U, 0 < X x → lowerApprox 𝒞 X x = 0 → 𝒞.neighborhood x ≤ Y) ∧
        lowerApprox 𝒞 X ≤ Y := by
  rw [upperApprox_def, sup_le_iff, sSup_le_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx hlx ↦ h1 _ ⟨x, hx, hlx, rfl⟩, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  rintro A ⟨x, hx, hlx, rfl⟩
  exact h1 x hx hlx

/-- A fuzzy set `X` is a union of elements of `𝒞` if `∃ S ⊆ 𝒞.carrier, X = sSup S`. -/
@[expose] def IsUnionOfCovering (𝒞 : FuzzyCovering U) (X : U → unitInterval) : Prop :=
  ∃ S ⊆ 𝒞.carrier, X = sSup S

/-- Definitional unfolding of `IsUnionOfCovering`. -/
@[simp, grind =] lemma isUnionOfCovering_iff {𝒞 : FuzzyCovering U} {X : U → unitInterval} :
    IsUnionOfCovering 𝒞 X ↔ ∃ S ⊆ 𝒞.carrier, X = sSup S := Iff.rfl

/-- The family `FC(X)` of all fuzzy subcoverings of `X` in `𝒞`. -/
@[expose] def fuzzySubcoverings (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    Set (Set (U → unitInterval)) :=
  {S : Set (U → unitInterval) | S ⊆ 𝒞.carrier ∧ X ≤ sSup S}

/-- Membership characterization for `fuzzySubcoverings`. -/
@[simp, grind =] lemma mem_fuzzySubcoverings_iff {𝒞 : FuzzyCovering U} {X : U → unitInterval}
    {S : Set (U → unitInterval)} : S ∈ fuzzySubcoverings 𝒞 X ↔ S ⊆ 𝒞.carrier ∧ X ≤ sSup S :=
  Iff.rfl

end ApproximationOperators

section ReducibilityAndIntersectionality

variable {U : Type*}

/-- An element `C ∈ 𝒞` is reducible if `C` is the union of some subcollection of
`𝒞.carrier \ {C}`. -/
@[expose] def IsReducibleElem (𝒞 : FuzzyCovering U) (C : U → unitInterval) : Prop :=
  C ∈ 𝒞 ∧ ∃ S ⊆ 𝒞.carrier \ {C}, C = sSup S

/-- Definitional unfolding of `IsReducibleElem`. -/
@[simp, grind =] lemma isReducibleElem_iff {𝒞 : FuzzyCovering U} {C : U → unitInterval} :
    IsReducibleElem 𝒞 C ↔ C ∈ 𝒞 ∧ ∃ S ⊆ 𝒞.carrier \ {C}, C = sSup S := Iff.rfl

/-- An element `C ∈ 𝒞` is irreducible if it is not reducible. -/
@[expose] def IsIrreducibleElem (𝒞 : FuzzyCovering U) (C : U → unitInterval) : Prop :=
  C ∈ 𝒞 ∧ ¬ IsReducibleElem 𝒞 C

/-- Definitional unfolding of `IsIrreducibleElem`. -/
@[simp, grind =] lemma isIrreducibleElem_iff {𝒞 : FuzzyCovering U} {C : U → unitInterval} :
    IsIrreducibleElem 𝒞 C ↔ C ∈ 𝒞 ∧ ¬ IsReducibleElem 𝒞 C := Iff.rfl

/-- A fuzzy covering `𝒞` is irreducible if every element of `𝒞` is irreducible. -/
@[expose] def IsIrreducibleCovering (𝒞 : FuzzyCovering U) : Prop :=
  ∀ C ∈ 𝒞, IsIrreducibleElem 𝒞 C

/-- Definitional unfolding of `IsIrreducibleCovering`. -/
@[simp, grind =] lemma isIrreducibleCovering_iff {𝒞 : FuzzyCovering U} :
    IsIrreducibleCovering 𝒞 ↔ ∀ C ∈ 𝒞, IsIrreducibleElem 𝒞 C := Iff.rfl

/-- The set `RED(𝒞)` of all irreducible elements of `𝒞`. -/
@[expose] def irreducibleSet (𝒞 : FuzzyCovering U) : Set (U → unitInterval) :=
  {C : U → unitInterval | IsIrreducibleElem 𝒞 C}

/-- Membership characterization for `irreducibleSet`. -/
@[simp, grind =] lemma mem_irreducibleSet_iff {𝒞 : FuzzyCovering U} {C : U → unitInterval} :
    C ∈ irreducibleSet 𝒞 ↔ IsIrreducibleElem 𝒞 C := Iff.rfl

/-- An element `C ∈ 𝒞` is intersectional if `C` is the intersection of some nonempty subcollection
of `𝒞.carrier \ {C}`. -/
@[expose] def IsIntersectionalElem (𝒞 : FuzzyCovering U) (C : U → unitInterval) : Prop :=
  C ∈ 𝒞 ∧ ∃ S ⊆ 𝒞.carrier \ {C}, S.Nonempty ∧ C = sInf S

/-- Definitional unfolding of `IsIntersectionalElem`. -/
@[simp, grind =] lemma isIntersectionalElem_iff {𝒞 : FuzzyCovering U} {C : U → unitInterval} :
    IsIntersectionalElem 𝒞 C ↔ C ∈ 𝒞 ∧ ∃ S ⊆ 𝒞.carrier \ {C}, S.Nonempty ∧ C = sInf S := Iff.rfl

/-- An element `C ∈ 𝒞` is non-intersectional if it is not intersectional. -/
@[expose] def IsNonIntersectionalElem (𝒞 : FuzzyCovering U) (C : U → unitInterval) : Prop :=
  C ∈ 𝒞 ∧ ¬ IsIntersectionalElem 𝒞 C

/-- Definitional unfolding of `IsNonIntersectionalElem`. -/
@[simp, grind =] lemma isNonIntersectionalElem_iff {𝒞 : FuzzyCovering U} {C : U → unitInterval} :
    IsNonIntersectionalElem 𝒞 C ↔ C ∈ 𝒞 ∧ ¬ IsIntersectionalElem 𝒞 C := Iff.rfl

/-- The set `IS(𝒞)` of all non-intersectional elements of `𝒞`. -/
@[expose] def nonIntersectionalSet (𝒞 : FuzzyCovering U) : Set (U → unitInterval) :=
  {C : U → unitInterval | IsNonIntersectionalElem 𝒞 C}

/-- Membership characterization for `nonIntersectionalSet`. -/
@[simp, grind =] lemma mem_nonIntersectionalSet_iff {𝒞 : FuzzyCovering U} {C : U → unitInterval} :
    C ∈ nonIntersectionalSet 𝒞 ↔ IsNonIntersectionalElem 𝒞 C := Iff.rfl

end ReducibilityAndIntersectionality

section CoveringOperationsAndRoughness

variable {U : Type*}

/-- Union `𝒞₁ ∪ 𝒞₂` of two fuzzy coverings. -/
@[expose] def coveringUnion (𝒞₁ 𝒞₂ : FuzzyCovering U) : FuzzyCovering U where
  carrier := 𝒞₁.carrier ∪ 𝒞₂.carrier
  nonNull_mem := by
    rintro C (hC | hC)
    · exact 𝒞₁.nonNull_mem C hC
    · exact 𝒞₂.nonNull_mem C hC
  cover_pos x := by
    obtain ⟨C, hC, hx⟩ := 𝒞₁.exists_pos x
    exact lt_sSup_iff.mpr ⟨C x, ⟨C, Or.inl hC, rfl⟩, hx⟩

/-- Carrier of `coveringUnion`. -/
@[simp, grind =] lemma coveringUnion_carrier (𝒞₁ 𝒞₂ : FuzzyCovering U) :
    (coveringUnion 𝒞₁ 𝒞₂).carrier = 𝒞₁.carrier ∪ 𝒞₂.carrier := rfl

/-- Membership characterization for `coveringUnion`. -/
@[simp, grind =] lemma mem_coveringUnion_iff {𝒞₁ 𝒞₂ : FuzzyCovering U} {C : U → unitInterval} :
    C ∈ coveringUnion 𝒞₁ 𝒞₂ ↔ C ∈ 𝒞₁ ∨ C ∈ 𝒞₂ := Iff.rfl

/-- Finiteness of `coveringUnion` for finite coverings. -/
lemma coveringUnion_finite {𝒞₁ 𝒞₂ : FuzzyCovering U} (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) : (coveringUnion 𝒞₁ 𝒞₂).carrier.Finite :=
  h₁.union h₂

/-- Intersection `𝒞₁ ∩ 𝒞₂ = {C_{1x} ⊓ C_{2x} | x ∈ U}` of two finite fuzzy coverings. -/
@[expose] noncomputable def coveringInter (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) : FuzzyCovering U where
  carrier := Set.range fun x : U ↦ 𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x
  nonNull_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, lt_min (𝒞₁.pos_neighborhood_self h₁ x) (𝒞₂.pos_neighborhood_self h₂ x)⟩
  cover_pos x := lt_sSup_iff.mpr
    ⟨(𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x) x,
      ⟨𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x, ⟨x, rfl⟩, rfl⟩,
      lt_min (𝒞₁.pos_neighborhood_self h₁ x) (𝒞₂.pos_neighborhood_self h₂ x)⟩

/-- Carrier of `coveringInter`. -/
@[simp, grind =] lemma coveringInter_carrier (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) :
    (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).carrier =
      Set.range (fun x : U ↦ 𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x) := rfl

/-- Membership characterization for `coveringInter`. -/
@[simp, grind =] lemma mem_coveringInter_iff {𝒞₁ 𝒞₂ : FuzzyCovering U} (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) {A : U → unitInterval} :
    A ∈ coveringInter 𝒞₁ 𝒞₂ h₁ h₂ ↔ ∃ x : U, 𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x = A :=
  Iff.rfl

/-- Finiteness of `coveringInter` on a finite universe. -/
lemma coveringInter_finite [Finite U] (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) : (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).carrier.Finite :=
  Set.finite_range _

/-- Coarsening preorder `𝒞₁ ≤ 𝒞₂` on fuzzy coverings: `∀ C ∈ 𝒞₁, ∃ C' ∈ 𝒞₂, C ≤ C'`. -/
@[expose] def coveringCoarser (𝒞₁ 𝒞₂ : FuzzyCovering U) : Prop :=
  ∀ C ∈ 𝒞₁, ∃ C' ∈ 𝒞₂, C ≤ C'

/-- Definitional unfolding of `coveringCoarser`. -/
@[simp, grind =] lemma coveringCoarser_iff {𝒞₁ 𝒞₂ : FuzzyCovering U} :
    coveringCoarser 𝒞₁ 𝒞₂ ↔ ∀ C ∈ 𝒞₁, ∃ C' ∈ 𝒞₂, C ≤ C' := Iff.rfl

/-- Fuzzy cardinality `|X| = ∑ x, (X x : ℝ)` of a fuzzy set on a finite universe. -/
@[expose] def fuzzyCard [Fintype U] (X : U → unitInterval) : ℝ :=
  ∑ x : U, (X x : ℝ)

/-- Definitional unfolding of `fuzzyCard`. -/
lemma fuzzyCard_def [Fintype U] (X : U → unitInterval) :
    fuzzyCard X = ∑ x : U, (X x : ℝ) := rfl

/-- Non-negativity of `fuzzyCard`. -/
lemma fuzzyCard_nonneg [Fintype U] (X : U → unitInterval) : 0 ≤ fuzzyCard X :=
  Finset.sum_nonneg fun x _ ↦ (X x).2.1

/-- Monotonicity of `fuzzyCard`. -/
lemma fuzzyCard_mono [Fintype U] {X Y : U → unitInterval} (hXY : X ≤ Y) :
    fuzzyCard X ≤ fuzzyCard Y :=
  Finset.sum_le_sum fun x _ ↦ hXY x

/-- Roughness measure `μ_𝒞(X) = 1 - |X̲_𝒞| / |X̄_𝒞|`. -/
@[expose] noncomputable def roughnessMeasure [Fintype U] (𝒞 : FuzzyCovering U)
    (X : U → unitInterval) : ℝ :=
  1 - fuzzyCard (lowerApprox 𝒞 X) / fuzzyCard (upperApprox 𝒞 X)

/-- Definitional unfolding of `roughnessMeasure`. -/
lemma roughnessMeasure_def [Fintype U] (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    roughnessMeasure 𝒞 X = 1 - fuzzyCard (lowerApprox 𝒞 X) / fuzzyCard (upperApprox 𝒞 X) := rfl

/-- Strict `α`-level cut `{x ∈ U | α < X̲_𝒞(x)}` of the lower approximation. -/
@[expose] noncomputable def lowerAlphaCut (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (α : unitInterval) : Set U :=
  {x : U | α < lowerApprox 𝒞 X x}

/-- Strict `β`-level cut `{x ∈ U | β < X̄_𝒞(x)}` of the upper approximation. -/
@[expose] noncomputable def upperBetaCut (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (β : unitInterval) : Set U :=
  {x : U | β < upperApprox 𝒞 X x}

/-- `αβ`-roughness measure `μ^{αβ}_𝒞(X) = 1 - |X̲^α_𝒞| / |X̄^β_𝒞|`. -/
@[expose] noncomputable def alphaBetaRoughness [Fintype U] (𝒞 : FuzzyCovering U)
    (X : U → unitInterval) (α β : unitInterval) : ℝ :=
  by classical
    exact 1 - ((Finset.univ.filter fun x : U ↦ α < lowerApprox 𝒞 X x).card : ℝ) /
      ((Finset.univ.filter fun x : U ↦ β < upperApprox 𝒞 X x).card : ℝ)

/-- Definitional unfolding of `alphaBetaRoughness`. -/
lemma alphaBetaRoughness_def [Fintype U] (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (α β : unitInterval) :
    alphaBetaRoughness 𝒞 X α β =
      1 - ((Finset.univ.filter fun x : U ↦ α < lowerApprox 𝒞 X x).card : ℝ) /
        ((Finset.univ.filter fun x : U ↦ β < upperApprox 𝒞 X x).card : ℝ) := by
  classical rfl

end CoveringOperationsAndRoughness

section ConsistentMapsAndHomomorphisms

variable {U U₁ U₂ : Type*}

/-- A map `f : U₁ → U₂` is consistent with respect to a fuzzy covering `𝒞` of `U₁` if every
`C ∈ 𝒞` is constant on every fiber of `f`. -/
@[expose] def IsConsistent (f : U₁ → U₂) (𝒞 : FuzzyCovering U₁) : Prop :=
  ∀ x y : U₁, f x = f y → ∀ C ∈ 𝒞, C x = C y

/-- Definitional unfolding of `IsConsistent`. -/
@[simp, grind =] lemma isConsistent_iff {f : U₁ → U₂} {𝒞 : FuzzyCovering U₁} :
    IsConsistent f 𝒞 ↔ ∀ x y : U₁, f x = f y → ∀ C ∈ 𝒞, C x = C y := Iff.rfl

/-- Zadeh's pushforward `f̂(C)(y) = sSup (C '' (f ⁻¹' {y}))` (evaluates to `0` when `f ⁻¹' {y}` is
empty). -/
@[expose] noncomputable def fuzzyPushforward (f : U₁ → U₂) (C : U₁ → unitInterval) :
    U₂ → unitInterval :=
  fun y ↦ sSup (C '' (f ⁻¹' {y}))

/-- Definitional unfolding of `fuzzyPushforward`. -/
lemma fuzzyPushforward_def (f : U₁ → U₂) (C : U₁ → unitInterval) :
    fuzzyPushforward f C = fun y ↦ sSup (C '' (f ⁻¹' {y})) := rfl

/-- Pointwise evaluation of `fuzzyPushforward`. -/
@[simp, grind =] lemma fuzzyPushforward_apply (f : U₁ → U₂) (C : U₁ → unitInterval) (y : U₂) :
    fuzzyPushforward f C y = sSup (C '' (f ⁻¹' {y})) := rfl

/-- Pullback `f⁻¹(T)(x) = T(f(x))` of a fuzzy set along `f : U₁ → U₂`. -/
@[expose] def fuzzyPullback (f : U₁ → U₂) (T : U₂ → unitInterval) : U₁ → unitInterval :=
  fun x ↦ T (f x)

/-- Definitional unfolding of `fuzzyPullback`. -/
lemma fuzzyPullback_def (f : U₁ → U₂) (T : U₂ → unitInterval) :
    fuzzyPullback f T = fun x ↦ T (f x) := rfl

/-- Pointwise evaluation of `fuzzyPullback`. -/
@[simp, grind =] lemma fuzzyPullback_apply (f : U₁ → U₂) (T : U₂ → unitInterval) (x : U₁) :
    fuzzyPullback f T x = T (f x) := rfl

/-- Forward image `f(𝒞)` of a fuzzy covering `𝒞` along a surjection `f : U₁ → U₂`. -/
@[expose] noncomputable def coveringPushforward (f : U₁ → U₂) (hf : Function.Surjective f)
    (𝒞 : FuzzyCovering U₁) : FuzzyCovering U₂ where
  carrier := fuzzyPushforward f '' 𝒞.carrier
  nonNull_mem := by
    rintro _ ⟨C, hC, rfl⟩
    obtain ⟨x, hx⟩ := 𝒞.isNonNull_of_mem hC
    refine ⟨f x, hx.trans_le (le_sSup ⟨x, rfl, rfl⟩)⟩
  cover_pos y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨C, hC, hx⟩ := 𝒞.exists_pos x
    exact lt_sSup_iff.mpr ⟨fuzzyPushforward f C (f x), ⟨fuzzyPushforward f C, ⟨C, hC, rfl⟩, rfl⟩,
      hx.trans_le (le_sSup ⟨x, rfl, rfl⟩)⟩

/-- Carrier characterization of `coveringPushforward`. -/
@[simp, grind =] lemma coveringPushforward_carrier (f : U₁ → U₂) (hf : Function.Surjective f)
    (𝒞 : FuzzyCovering U₁) :
    (coveringPushforward f hf 𝒞).carrier = fuzzyPushforward f '' 𝒞.carrier := rfl

/-- Membership characterization for `coveringPushforward`. -/
@[simp, grind =] lemma mem_coveringPushforward_iff {f : U₁ → U₂} (hf : Function.Surjective f)
    {𝒞 : FuzzyCovering U₁} {T : U₂ → unitInterval} :
    T ∈ coveringPushforward f hf 𝒞 ↔ ∃ C ∈ 𝒞, fuzzyPushforward f C = T := Iff.rfl

/-- Finiteness of `coveringPushforward` for finite coverings. -/
lemma coveringPushforward_finite (f : U₁ → U₂) (hf : Function.Surjective f)
    {𝒞 : FuzzyCovering U₁} (hfin : 𝒞.carrier.Finite) :
    (coveringPushforward f hf 𝒞).carrier.Finite :=
  hfin.image _

/-- Inverse image `f⁻¹(𝒞)` of a fuzzy covering `𝒞` on `U₂` along a surjection `f : U₁ → U₂`. -/
@[expose] def coveringPullback (f : U₁ → U₂) (hf : Function.Surjective f)
    (𝒞 : FuzzyCovering U₂) : FuzzyCovering U₁ where
  carrier := fuzzyPullback f '' 𝒞.carrier
  nonNull_mem := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨y, hy⟩ := 𝒞.isNonNull_of_mem hT
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy⟩
  cover_pos x := by
    obtain ⟨T, hT, hx⟩ := 𝒞.exists_pos (f x)
    exact lt_sSup_iff.mpr ⟨fuzzyPullback f T x, ⟨fuzzyPullback f T, ⟨T, hT, rfl⟩, rfl⟩, hx⟩

/-- Carrier characterization of `coveringPullback`. -/
@[simp, grind =] lemma coveringPullback_carrier (f : U₁ → U₂) (hf : Function.Surjective f)
    (𝒞 : FuzzyCovering U₂) :
    (coveringPullback f hf 𝒞).carrier = fuzzyPullback f '' 𝒞.carrier := rfl

/-- Membership characterization for `coveringPullback`. -/
@[simp, grind =] lemma mem_coveringPullback_iff {f : U₁ → U₂} (hf : Function.Surjective f)
    {𝒞 : FuzzyCovering U₂} {C : U₁ → unitInterval} :
    C ∈ coveringPullback f hf 𝒞 ↔ ∃ T ∈ 𝒞, fuzzyPullback f T = C := Iff.rfl

/-- Set-level pullback `f⁻¹(S)` of a set of fuzzy sets when surjectivity is not assumed. -/
@[expose] def coveringPullbackSet (f : U₁ → U₂) (S : Set (U₂ → unitInterval)) :
    Set (U₁ → unitInterval) :=
  fuzzyPullback f '' S

/-- Membership characterization for `coveringPullbackSet`. -/
@[simp, grind =] lemma mem_coveringPullbackSet_iff {f : U₁ → U₂}
    {S : Set (U₂ → unitInterval)} {C : U₁ → unitInterval} :
    C ∈ coveringPullbackSet f S ↔ ∃ T ∈ S, fuzzyPullback f T = C := Iff.rfl

/-- Set-level pushforward `f(S)` of a set of fuzzy sets when surjectivity is not assumed. -/
@[expose] noncomputable def coveringPushforwardSet (f : U₁ → U₂) (S : Set (U₁ → unitInterval)) :
    Set (U₂ → unitInterval) :=
  fuzzyPushforward f '' S

/-- Membership characterization for `coveringPushforwardSet`. -/
@[simp, grind =] lemma mem_coveringPushforwardSet_iff {f : U₁ → U₂}
    {S : Set (U₁ → unitInterval)} {T : U₂ → unitInterval} :
    T ∈ coveringPushforwardSet f S ↔ ∃ C ∈ S, fuzzyPushforward f C = T := Iff.rfl

/-- Induced family `f(Δ)` of fuzzy coverings along a surjection `f : U₁ → U₂`. -/
@[expose] noncomputable def systemPushforward (f : U₁ → U₂) (hf : Function.Surjective f)
    (Δ : Set (FuzzyCovering U₁)) : Set (FuzzyCovering U₂) :=
  coveringPushforward f hf '' Δ

/-- Membership characterization for `systemPushforward`. -/
@[simp, grind =] lemma mem_systemPushforward_iff {f : U₁ → U₂} (hf : Function.Surjective f)
    {Δ : Set (FuzzyCovering U₁)} {𝒟 : FuzzyCovering U₂} :
    𝒟 ∈ systemPushforward f hf Δ ↔ ∃ 𝒞 ∈ Δ, coveringPushforward f hf 𝒞 = 𝒟 := Iff.rfl

/-- A map `f : U₁ → U₂` is a homomorphism from `(U₁, Δ)` to `(U₂, f(Δ))` if it is surjective and
consistent with respect to every `𝒞 ∈ Δ`. -/
@[expose] def IsHomomorphism (f : U₁ → U₂) (Δ : Set (FuzzyCovering U₁)) : Prop :=
  Function.Surjective f ∧ ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞

/-- Definitional unfolding of `IsHomomorphism`. -/
@[simp, grind =] lemma isHomomorphism_iff {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)} :
    IsHomomorphism f Δ ↔ Function.Surjective f ∧ ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞 := Iff.rfl

/-- A covering `𝒞 ∈ Δ` is superfluous in `Δ` if `Cov(Δ \ {𝒞}) = Cov(Δ)`. -/
@[expose] noncomputable def IsSuperfluous (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (𝒞 : FuzzyCovering U) : Prop :=
  𝒞 ∈ Δ ∧
    familyInducedCovering (Δ \ {𝒞}) (hΔ.sdiff) (fun 𝒟 h𝒟 ↦ hfin 𝒟 h𝒟.1) =
      familyInducedCovering Δ hΔ hfin

/-- Definitional unfolding of `IsSuperfluous`. -/
@[simp] lemma isSuperfluous_iff {Δ : Set (FuzzyCovering U)} {hΔ : Δ.Finite}
    {hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite} {𝒞 : FuzzyCovering U} :
    IsSuperfluous Δ hΔ hfin 𝒞 ↔
      𝒞 ∈ Δ ∧
        familyInducedCovering (Δ \ {𝒞}) (hΔ.sdiff) (fun 𝒟 h𝒟 ↦ hfin 𝒟 h𝒟.1) =
          familyInducedCovering Δ hΔ hfin := Iff.rfl

/-- A covering `𝒞 ∈ Δ` is indispensable in `Δ` if it is not superfluous. -/
@[expose] noncomputable def IsIndispensable (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (𝒞 : FuzzyCovering U) : Prop :=
  𝒞 ∈ Δ ∧ ¬ IsSuperfluous Δ hΔ hfin 𝒞

/-- Definitional unfolding of `IsIndispensable`. -/
@[simp] lemma isIndispensable_iff {Δ : Set (FuzzyCovering U)} {hΔ : Δ.Finite}
    {hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite} {𝒞 : FuzzyCovering U} :
    IsIndispensable Δ hΔ hfin 𝒞 ↔ 𝒞 ∈ Δ ∧ ¬ IsSuperfluous Δ hΔ hfin 𝒞 := Iff.rfl

/-- The core `Core(Δ)` of all indispensable coverings in `Δ`. -/
@[expose] noncomputable def systemCore (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) : Set (FuzzyCovering U) :=
  {𝒞 : FuzzyCovering U | IsIndispensable Δ hΔ hfin 𝒞}

/-- Membership characterization for `systemCore`. -/
@[simp] lemma mem_systemCore_iff {Δ : Set (FuzzyCovering U)} {hΔ : Δ.Finite}
    {hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite} {𝒞 : FuzzyCovering U} :
    𝒞 ∈ systemCore Δ hΔ hfin ↔ IsIndispensable Δ hΔ hfin 𝒞 := Iff.rfl

/-- A subset `P ⊆ Δ` is a reduct of `Δ` if `Cov(P) = Cov(Δ)` and removing any `𝒞 ∈ P` strictly
changes the induced covering. -/
@[expose] noncomputable def IsReduct (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (P : Set (FuzzyCovering U)) : Prop :=
  ∃ hP : P ⊆ Δ,
    familyInducedCovering P (hΔ.subset hP) (fun 𝒟 h𝒟 ↦ hfin 𝒟 (hP h𝒟)) =
      familyInducedCovering Δ hΔ hfin ∧
    ∀ 𝒞 ∈ P,
      familyInducedCovering (P \ {𝒞}) (hΔ.subset hP).sdiff
        (fun 𝒟 h𝒟 ↦ hfin 𝒟 (hP h𝒟.1)) ≠
      familyInducedCovering Δ hΔ hfin

/-- Definitional unfolding of `IsReduct`. -/
@[simp] lemma isReduct_iff {Δ : Set (FuzzyCovering U)} {hΔ : Δ.Finite}
    {hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite} {P : Set (FuzzyCovering U)} :
    IsReduct Δ hΔ hfin P ↔
      ∃ hP : P ⊆ Δ,
        familyInducedCovering P (hΔ.subset hP) (fun 𝒟 h𝒟 ↦ hfin 𝒟 (hP h𝒟)) =
          familyInducedCovering Δ hΔ hfin ∧
        ∀ 𝒞 ∈ P,
          familyInducedCovering (P \ {𝒞}) (hΔ.subset hP).sdiff
            (fun 𝒟 h𝒟 ↦ hfin 𝒟 (hP h𝒟.1)) ≠
          familyInducedCovering Δ hΔ hfin := Iff.rfl

/-- Equivalence relation `R_𝒞 = {(x, y) | C_x = C_y}` induced by a single fuzzy covering `𝒞`. -/
@[expose] def coveringSetoid (𝒞 : FuzzyCovering U) : Setoid U where
  r x y := 𝒞.neighborhood x = 𝒞.neighborhood y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence characterization for `coveringSetoid`. -/
@[simp] lemma coveringSetoid_rel_iff {𝒞 : FuzzyCovering U} {x y : U} :
    (coveringSetoid 𝒞).r x y ↔ 𝒞.neighborhood x = 𝒞.neighborhood y := Iff.rfl

/-- Equivalence relation `R_Δ = ⋂_{𝒞 ∈ Δ} R_𝒞` induced by a family `Δ` of fuzzy coverings. -/
@[expose] def systemSetoid (Δ : Set (FuzzyCovering U)) : Setoid U where
  r x y := ∀ 𝒞 ∈ Δ, 𝒞.neighborhood x = 𝒞.neighborhood y
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h 𝒞 h𝒞 ↦ (h 𝒞 h𝒞).symm,
    fun h₁ h₂ 𝒞 h𝒞 ↦ (h₁ 𝒞 h𝒞).trans (h₂ 𝒞 h𝒞)⟩

/-- Equivalence characterization for `systemSetoid`. -/
@[simp] lemma systemSetoid_rel_iff {Δ : Set (FuzzyCovering U)} {x y : U} :
    (systemSetoid Δ).r x y ↔ ∀ 𝒞 ∈ Δ, 𝒞.neighborhood x = 𝒞.neighborhood y := Iff.rfl

end ConsistentMapsAndHomomorphisms

end Papers.arxiv_1204_0072

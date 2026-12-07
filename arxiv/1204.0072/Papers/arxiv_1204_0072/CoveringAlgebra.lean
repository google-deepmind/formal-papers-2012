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

public import Papers.arxiv_1204_0072.Approximations
public import Papers.arxiv_1204_0072.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Fuzzy Covering Operations, Lattice/Topology Discrepancies, and Roughness Measures

This module formalizes the second part of Section 3.4 (`main.tex`,
lines 1489–1753) of `arXiv:1204.0072v2` (*Generalized fuzzy rough sets based on fuzzy coverings*
by Guangming Lang, Qingguo Li, and Lankun Guo):

1. **Union and intersection of fuzzy coverings**:
   - Proposition 3.48 (`lowerApprox_le_coveringUnion_left`, `lowerApprox_le_coveringUnion_right`)
     and Example 3.49 (`unionConverse_not_le` showing failure of the converse and non-monotonicity
     of upper approximations).
   - Classical-covering compatibility remark (`ClassicalCovering.toFuzzyCovering_neighborhood`,
     `coveringInter_toFuzzyCovering`), pointwise neighborhood of union
     (`coveringUnion_neighborhood`), Proposition 3.52 (`coveringInter_eq_inducedCovering_union`),
     pointwise neighborhood of intersection (`coveringInter_neighborhood`), and Example 3.51
     (`interUpperApprox_not_le`).
2. **Coarsening preorder, algebraic laws, and formalization notes**:
   - Example 3.54 (`coarser_exBaseCovering`) and Proposition 3.55 parts `(1)`–`(8)`
     (`coveringUnion_idem`, `coveringInter_coarser_self`, `coveringUnion_comm`,
     `coveringInter_comm`, `coveringUnion_assoc`, `coveringInter_assoc`,
     `coveringUnion_inter_coarser`, `coveringInter_union_coarser`).
   - Proposition 3.56 discrepancy (`prop3_56_counterexample` on `Fin 2` refuting idempotence of
     `coveringInter`, both absorption laws, and antisymmetry of `coveringCoarser`), the repaired
     algebraic structure (`prop3_56_repaired`, `topFuzzyCovering`, `inducedCoveringSemilattice`),
     and Example 3.57 (`exSeqCovering`, `iInf_exSeqCovering_neighborhood_eq_bot`).
   - Proposition 3.58 discrepancy (`prop3_58_counterexample` on `Fin 2` refuting both set-theoretic
     and Chang fuzzy topological interpretations).
3. **Roughness measures**:
   - Definitions 3.59–3.60 (`roughnessMeasure_bounds`, `roughnessMeasure_bounds_of_isNonNull`,
     `lowerAlphaCut_subset_upperBetaCut`, `alphaBetaRoughness_bounds`) with explicit division
     guards, and Example 3.61 (`roughness_exBaseCovering`).

## Source correspondence

- `main.tex:1506–1542` (Proposition 3.48, Example 3.49)
- `main.tex:1544–1604` (Definition 3.50, crisp compatibility, Example 3.51, Proposition 3.52)
- `main.tex:1606–1658` (Definition 3.53, Example 3.54, Proposition 3.55(1)–(8))
- `main.tex:1660–1695` (Proposition 3.56 discrepancy, Example 3.57, Proposition 3.58 discrepancy)
- `main.tex:1700–1752` (Definitions 3.59–3.60, Example 3.61)

## Formalization notes

- **Prose typo in Definition 3.53 (`main.tex:1615`)**: prose writes `C*(x) \le C(x)` reversing
  `C \subseteq C*` from `main.tex:1609`; Example 3.54 and Proposition 3.55 use `C \le C*`.
- **Arithmetic typo in Example 3.51 (`main.tex:1586`)**: `lowerApprox` of `X` under `𝒞₁` at `x₃`
  is printed as `0.4` rather than `0.5` (from `C₂₁(x₃) = 0.5`); the non-inclusion conclusions of
  Example 3.51 remain valid.
- **Proposition 3.56 (`main.tex:1660–1668`)**: `(C(U), ∩, ∪)` is not a lattice (`coveringInter` is
  not idempotent, absorption fails, and `coveringCoarser` is only a preorder, not antisymmetric).
- **Proposition 3.58 (`main.tex:1689–1695`)**: `(U, C(U) ∪ {∅})` is ill-typed as a topology on `U`
  and fails the topology axioms under both set-theoretic and Chang fuzzy-topological readings.
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section ConcreteHelpers

private noncomputable def ui (q : ℝ) (h0 : 0 ≤ q := by norm_num)
    (h1 : q ≤ 1 := by norm_num) : unitInterval :=
  ⟨q, h0, h1⟩

private lemma fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin4_le {f g : Fin 4 → unitInterval}
    (h0 : (f 0 : ℝ) ≤ g 0) (h1 : (f 1 : ℝ) ≤ g 1)
    (h2 : (f 2 : ℝ) ≤ g 2) (h3 : (f 3 : ℝ) ≤ g 3) : f ≤ g := by
  intro i
  rcases fin4_eq i with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma upperApprox_eq_lowerApprox_of_pos {U : Type*} {𝒞 : FuzzyCovering U}
    {X : U → unitInterval} (hpos : ∀ x : U, 0 < X x → 0 < lowerApprox 𝒞 X x) :
    upperApprox 𝒞 X = lowerApprox 𝒞 X := by
  refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, le_rfl⟩)
    (lowerApprox_le_upperApprox 𝒞 X)
  exact False.elim ((hpos x hx).ne' hlx)

/-- First base fuzzy set `(0.2, 0.4, 0.5, 0)` on `Fin 4`. -/
noncomputable def exBaseC1 : Fin 4 → unitInterval
  | 0 => ui 0.2
  | 1 => ui 0.4
  | 2 => ui 0.5
  | 3 => 0

/-- Second base fuzzy set `(0.1, 0.1, 0.2, 0)` on `Fin 4`. -/
noncomputable def exBaseC2 : Fin 4 → unitInterval
  | 0 => ui 0.1
  | 1 => ui 0.1
  | 2 => ui 0.2
  | 3 => 0

/-- Third base fuzzy set `(0.1, 0, 0.4, 0.5)` on `Fin 4`. -/
noncomputable def exBaseC3 : Fin 4 → unitInterval
  | 0 => ui 0.1
  | 1 => 0
  | 2 => ui 0.4
  | 3 => ui 0.5

/-- Base three-element fuzzy covering `{exBaseC1, exBaseC2, exBaseC3}` of `Fin 4`. -/
noncomputable def exBaseCovering : FuzzyCovering (Fin 4) where
  carrier := {exBaseC1, exBaseC2, exBaseC3}
  nonNull_mem := by
    rintro C (rfl | rfl | rfl)
    · exact ⟨0, by change (0 : ℝ) < 0.2; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.1; norm_num⟩
  cover_pos x := by
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact lt_sSup_iff.mpr ⟨exBaseC1 0, ⟨exBaseC1, Or.inl rfl, rfl⟩,
        by change (0 : ℝ) < 0.2; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exBaseC1 1, ⟨exBaseC1, Or.inl rfl, rfl⟩,
        by change (0 : ℝ) < 0.4; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exBaseC1 2, ⟨exBaseC1, Or.inl rfl, rfl⟩,
        by change (0 : ℝ) < 0.5; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exBaseC3 3, ⟨exBaseC3, Or.inr (Or.inr rfl), rfl⟩,
        by change (0 : ℝ) < 0.5; norm_num⟩

/-- Finiteness of `exBaseCovering.carrier`. -/
lemma exBaseCovering_finite : exBaseCovering.carrier.Finite :=
  Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))

/-- Test fuzzy set `(0.2, 0.5, 0.6, 0.1)` on `Fin 4`. -/
noncomputable def exTargetSet : Fin 4 → unitInterval
  | 0 => ui 0.2
  | 1 => ui 0.5
  | 2 => ui 0.6
  | 3 => ui 0.1

private lemma exBaseC1_mem : exBaseC1 ∈ exBaseCovering := Or.inl rfl
private lemma exBaseC2_mem : exBaseC2 ∈ exBaseCovering := Or.inr (Or.inl rfl)
private lemma exBaseC3_mem : exBaseC3 ∈ exBaseCovering := Or.inr (Or.inr rfl)

private noncomputable def exBaseNbhd0 : Fin 4 → unitInterval
  | 0 => ui 0.1
  | 1 => 0
  | 2 => ui 0.2
  | 3 => 0

private lemma exBaseCovering_nbhd_0 : exBaseCovering.neighborhood 0 = exBaseNbhd0 := by
  refine le_antisymm ?_ ?_
  · have h1 := exBaseCovering.neighborhood_le_of_mem_of_pos (x := 0) exBaseC1_mem
      (by change (0 : ℝ) < 0.2; norm_num)
    have h2 := exBaseCovering.neighborhood_le_of_mem_of_pos (x := 0) exBaseC2_mem
      (by change (0 : ℝ) < 0.1; norm_num)
    have h3 := exBaseCovering.neighborhood_le_of_mem_of_pos (x := 0) exBaseC3_mem
      (by change (0 : ℝ) < 0.1; norm_num)
    exact fin4_le (h2 0) (h3 1) (h2 2) (h1 3)
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro C (rfl | rfl | rfl) _
    · exact fin4_le (by norm_num [exBaseNbhd0, exBaseC1, ui])
        (by norm_num [exBaseNbhd0, exBaseC1, ui])
        (by norm_num [exBaseNbhd0, exBaseC1, ui]) (le_refl _)
    · exact fin4_le (le_refl _) (by norm_num [exBaseNbhd0, exBaseC2, ui]) (le_refl _) (le_refl _)
    · exact fin4_le (le_refl _) (le_refl _) (by norm_num [exBaseNbhd0, exBaseC3, ui])
        (by norm_num [exBaseNbhd0, exBaseC3, ui])

private lemma exBaseCovering_nbhd_1 : exBaseCovering.neighborhood 1 = exBaseC2 := by
  refine le_antisymm ?_ ?_
  · exact exBaseCovering.neighborhood_le_of_mem_of_pos (x := 1) exBaseC2_mem
      (by change (0 : ℝ) < 0.1; norm_num)
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro C (rfl | rfl | rfl) hC
    · exact fin4_le (by norm_num [exBaseC2, exBaseC1, ui]) (by norm_num [exBaseC2, exBaseC1, ui])
        (by norm_num [exBaseC2, exBaseC1, ui]) (le_refl _)
    · exact le_rfl
    · exact False.elim (lt_irrefl (0 : unitInterval) hC)

private lemma exBaseCovering_nbhd_2 : exBaseCovering.neighborhood 2 = exBaseNbhd0 := by
  refine le_antisymm ?_ ?_
  · have h1 := exBaseCovering.neighborhood_le_of_mem_of_pos (x := 2) exBaseC1_mem
      (by change (0 : ℝ) < 0.5; norm_num)
    have h2 := exBaseCovering.neighborhood_le_of_mem_of_pos (x := 2) exBaseC2_mem
      (by change (0 : ℝ) < 0.2; norm_num)
    have h3 := exBaseCovering.neighborhood_le_of_mem_of_pos (x := 2) exBaseC3_mem
      (by change (0 : ℝ) < 0.4; norm_num)
    exact fin4_le (h2 0) (h3 1) (h2 2) (h1 3)
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro C (rfl | rfl | rfl) _
    · exact fin4_le (by norm_num [exBaseNbhd0, exBaseC1, ui])
        (by norm_num [exBaseNbhd0, exBaseC1, ui])
        (by norm_num [exBaseNbhd0, exBaseC1, ui]) (le_refl _)
    · exact fin4_le (le_refl _) (by norm_num [exBaseNbhd0, exBaseC2, ui]) (le_refl _) (le_refl _)
    · exact fin4_le (le_refl _) (le_refl _) (by norm_num [exBaseNbhd0, exBaseC3, ui])
        (by norm_num [exBaseNbhd0, exBaseC3, ui])

private lemma exBaseCovering_nbhd_3 : exBaseCovering.neighborhood 3 = exBaseC3 := by
  refine le_antisymm ?_ ?_
  · exact exBaseCovering.neighborhood_le_of_mem_of_pos (x := 3) exBaseC3_mem
      (by change (0 : ℝ) < 0.5; norm_num)
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro C (rfl | rfl | rfl) hC
    · exact False.elim (lt_irrefl (0 : unitInterval) hC)
    · exact False.elim (lt_irrefl (0 : unitInterval) hC)
    · exact le_rfl

end ConcreteHelpers

/-!
### Union and Intersection of Fuzzy Coverings (`main.tex:1493–1604`)

Formalizes Proposition 3.48, crisp-covering compatibility, pointwise neighborhoods of unions and
intersections, Proposition 3.52, Example 3.49, and Example 3.51.
-/

section UnionAndIntersection

variable {U : Type*}

/-- The lower approximation with respect to `𝒞₁` is contained in that of `𝒞₁ ∪ 𝒞₂`. -/
theorem lowerApprox_le_coveringUnion_left (𝒞₁ 𝒞₂ : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞₁ X ≤ lowerApprox (coveringUnion 𝒞₁ 𝒞₂) X :=
  lowerApprox_le_iff.mpr fun _ hC hCX ↦
    le_lowerApprox_of_mem_of_le (mem_coveringUnion_iff.mpr (Or.inl hC)) hCX

/-- The lower approximation with respect to `𝒞₂` is contained in that of `𝒞₁ ∪ 𝒞₂`. -/
theorem lowerApprox_le_coveringUnion_right (𝒞₁ 𝒞₂ : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞₂ X ≤ lowerApprox (coveringUnion 𝒞₁ 𝒞₂) X :=
  lowerApprox_le_iff.mpr fun _ hC hCX ↦
    le_lowerApprox_of_mem_of_le (mem_coveringUnion_iff.mpr (Or.inr hC)) hCX

/-- For finite classical coverings, `coveringInter` on `toFuzzyCovering` coincides with the
embedded classical neighborhood-intersection covering `Cov({𝒞₁, 𝒞₂})`. -/
theorem coveringInter_toFuzzyCovering (𝒞₁ 𝒞₂ : ClassicalCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) :
    have h₁' : 𝒞₁.toFuzzyCovering.carrier.Finite := h₁.image _
    have h₂' : 𝒞₂.toFuzzyCovering.carrier.Finite := h₂.image _
    coveringInter 𝒞₁.toFuzzyCovering 𝒞₂.toFuzzyCovering h₁' h₂' =
        (classicalFamilyInducedCovering {𝒞₁, 𝒞₂}).toFuzzyCovering ∧
      (coveringInter 𝒞₁.toFuzzyCovering 𝒞₂.toFuzzyCovering h₁' h₂').carrier =
        Set.range fun x : U ↦ crispFuzzySet (𝒞₁.neighborhood x ∩ 𝒞₂.neighborhood x) := by
  intro h₁' h₂'
  have hcar : (coveringInter 𝒞₁.toFuzzyCovering 𝒞₂.toFuzzyCovering h₁' h₂').carrier =
      Set.range fun x : U ↦ crispFuzzySet (𝒞₁.neighborhood x ∩ 𝒞₂.neighborhood x) := by
    rw [coveringInter_carrier]
    congr 1
    funext x
    rw [ClassicalCovering.toFuzzyCovering_neighborhood 𝒞₁ x,
      ClassicalCovering.toFuzzyCovering_neighborhood 𝒞₂ x, crispFuzzySet_inter]
  refine ⟨?_, hcar⟩
  refine FuzzyCovering.ext ?_
  rw [hcar]
  ext A
  rw [FuzzyCovering.mem_carrier_iff, ClassicalCovering.mem_toFuzzyCovering_iff]
  simp only [Set.mem_range, mem_classicalFamilyInducedCovering_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨𝒞₁.neighborhood x ∩ 𝒞₂.neighborhood x, ⟨x, ?_⟩, rfl⟩
    ext y
    simp only [mem_classicalFamilyNeighborhood_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_inter_iff]
  · rintro ⟨S, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    congr 1
    ext y
    simp only [mem_classicalFamilyNeighborhood_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_inter_iff]

/-- The pointwise neighborhood of `coveringUnion 𝒞₁ 𝒞₂` at `x` is the meet
`𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x`. -/
theorem coveringUnion_neighborhood (𝒞₁ 𝒞₂ : FuzzyCovering U) (x : U) :
    (coveringUnion 𝒞₁ 𝒞₂).neighborhood x = 𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x := by
  rw [FuzzyCovering.neighborhood_def, FuzzyCovering.neighborhood_def,
    FuzzyCovering.neighborhood_def]
  have hset : {C : U → unitInterval | C ∈ (coveringUnion 𝒞₁ 𝒞₂).carrier ∧ 0 < C x} =
      {C : U → unitInterval | C ∈ 𝒞₁.carrier ∧ 0 < C x} ∪
        {C : U → unitInterval | C ∈ 𝒞₂.carrier ∧ 0 < C x} := by
    ext C
    simp only [Set.mem_ofPred_eq, coveringUnion_carrier, Set.mem_union]
    exact ⟨fun ⟨hC, hCx⟩ ↦ hC.elim (fun h ↦ Or.inl ⟨h, hCx⟩) (fun h ↦ Or.inr ⟨h, hCx⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
  rw [hset, sInf_union]

/-- The intersection `coveringInter 𝒞₁ 𝒞₂ h₁ h₂` coincides with the induced covering
`(coveringUnion 𝒞₁ 𝒞₂).inducedCovering (coveringUnion_finite h₁ h₂)`. -/
theorem coveringInter_eq_inducedCovering_union (𝒞₁ 𝒞₂ : FuzzyCovering U)
    (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite) :
    coveringInter 𝒞₁ 𝒞₂ h₁ h₂ =
      (coveringUnion 𝒞₁ 𝒞₂).inducedCovering (coveringUnion_finite h₁ h₂) := by
  ext A
  simp only [FuzzyCovering.mem_carrier_iff, mem_coveringInter_iff,
    FuzzyCovering.mem_inducedCovering_iff, coveringUnion_neighborhood]

/-- The pointwise neighborhood of `coveringInter 𝒞₁ 𝒞₂ h₁ h₂` at `x` equals
`𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x` without requiring finiteness of `U`. -/
theorem coveringInter_neighborhood (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) (x : U) :
    (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).neighborhood x = 𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x := by
  refine le_antisymm ?_ ?_
  · exact (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).neighborhood_le_of_mem_of_pos
      ((mem_coveringInter_iff h₁ h₂).mpr ⟨x, rfl⟩)
      (lt_min (𝒞₁.pos_neighborhood_self h₁ x) (𝒞₂.pos_neighborhood_self h₂ x))
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro _ ⟨y, rfl⟩ hy
    simp only [Pi.inf_apply, lt_inf_iff] at hy
    exact inf_le_inf (neighborhood_le_of_pos 𝒞₁ hy.1)
      (neighborhood_le_of_pos 𝒞₂ hy.2)

private lemma lowerApprox_exBaseCovering_target :
    lowerApprox exBaseCovering exTargetSet = exBaseC1 := by
  refine le_antisymm ?_ ?_
  · refine lowerApprox_le_iff.mpr ?_
    rintro C (rfl | rfl | rfl) hCX
    · exact le_rfl
    · exact fin4_le (by norm_num [exBaseC2, exBaseC1, ui]) (by norm_num [exBaseC2, exBaseC1, ui])
        (by norm_num [exBaseC2, exBaseC1, ui]) (le_refl _)
    · exfalso; have h3 : (0.5 : ℝ) ≤ 0.1 := hCX 3; norm_num at h3
  · refine le_lowerApprox_of_mem_of_le exBaseC1_mem ?_
    exact fin4_le (le_refl _) (by norm_num [exBaseC1, exTargetSet, ui])
      (by norm_num [exBaseC1, exTargetSet, ui]) (by norm_num [exBaseC1, exTargetSet, ui])

private lemma lowerApprox_exInduced_target :
    lowerApprox (exBaseCovering.inducedCovering exBaseCovering_finite) exTargetSet = exBaseC2 := by
  refine le_antisymm ?_ ?_
  · refine lowerApprox_le_iff.mpr ?_
    rintro _ ⟨x, rfl⟩ hCX
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · rw [exBaseCovering_nbhd_0]
      exact fin4_le (le_refl _) (by norm_num [exBaseNbhd0, exBaseC2, ui]) (le_refl _) (le_refl _)
    · rw [exBaseCovering_nbhd_1]
    · rw [exBaseCovering_nbhd_2]
      exact fin4_le (le_refl _) (by norm_num [exBaseNbhd0, exBaseC2, ui]) (le_refl _) (le_refl _)
    · exfalso; rw [exBaseCovering_nbhd_3] at hCX; have h3 : (0.5 : ℝ) ≤ 0.1 := hCX 3; norm_num at h3
  · refine le_lowerApprox_of_mem_of_le
      ((exBaseCovering.mem_inducedCovering_iff exBaseCovering_finite).mpr
        ⟨1, exBaseCovering_nbhd_1⟩) ?_
    exact fin4_le (by norm_num [exBaseC2, exTargetSet, ui])
      (by norm_num [exBaseC2, exTargetSet, ui])
      (by norm_num [exBaseC2, exTargetSet, ui]) (by norm_num [exBaseC2, exTargetSet, ui])

private lemma upperApprox_exBaseCovering_target :
    upperApprox exBaseCovering exTargetSet = exBaseC1 ⊔ exBaseC3 := by
  refine le_antisymm ?_ ?_
  · refine upperApprox_le_iff.mpr ⟨?_, ?_⟩
    · intro x _ hlx
      rw [lowerApprox_exBaseCovering_target] at hlx
      rcases fin4_eq x with rfl | rfl | rfl | rfl
      · exfalso; have h : (0.2 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
      · exfalso; have h : (0.4 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
      · exfalso; have h : (0.5 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
      · rw [exBaseCovering_nbhd_3]; exact le_sup_right
    · rw [lowerApprox_exBaseCovering_target]; exact le_sup_left
  · refine sup_le ?_ ?_
    · rw [← lowerApprox_exBaseCovering_target]; exact lowerApprox_le_upperApprox _ _
    · rw [← exBaseCovering_nbhd_3]
      refine neighborhood_le_upperApprox exBaseCovering exTargetSet
        (by change (0 : ℝ) < 0.1; norm_num) ?_
      rw [lowerApprox_exBaseCovering_target]; rfl

private lemma upperApprox_exInduced_target :
    upperApprox (exBaseCovering.inducedCovering exBaseCovering_finite) exTargetSet =
      exBaseC2 ⊔ exBaseC3 := by
  let 𝒞₂ := exBaseCovering.inducedCovering exBaseCovering_finite
  refine le_antisymm ?_ ?_
  · refine upperApprox_le_iff.mpr ⟨?_, ?_⟩
    · intro x _ hlx
      rw [lowerApprox_exInduced_target] at hlx
      rcases fin4_eq x with rfl | rfl | rfl | rfl
      · exfalso; have h : (0.1 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
      · exfalso; have h : (0.1 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
      · exfalso; have h : (0.2 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
      · rw [inducedCovering_neighborhood _ _ 3, exBaseCovering_nbhd_3]; exact le_sup_right
    · rw [lowerApprox_exInduced_target]; exact le_sup_left
  · refine sup_le ?_ ?_
    · rw [← lowerApprox_exInduced_target]; exact lowerApprox_le_upperApprox _ _
    · rw [← exBaseCovering_nbhd_3,
        ← inducedCovering_neighborhood exBaseCovering exBaseCovering_finite 3]
      refine neighborhood_le_upperApprox 𝒞₂ exTargetSet (by change (0 : ℝ) < 0.1; norm_num) ?_
      rw [lowerApprox_exInduced_target]; rfl

/-- Concrete separation witness on `Fin 4` showing that `lowerApprox (𝒞₁ ∪ 𝒞₂) X` need not be
contained in `lowerApprox 𝒞₂ X` and `upperApprox (𝒞₁ ∪ 𝒞₂) X` need not be contained in
`upperApprox 𝒞₂ X`. -/
theorem unionConverse_not_le :
    let 𝒞₁ := exBaseCovering
    let 𝒞₂ := exBaseCovering.inducedCovering exBaseCovering_finite
    lowerApprox (coveringUnion 𝒞₁ 𝒞₂) exTargetSet = exBaseC1 ∧
      upperApprox (coveringUnion 𝒞₁ 𝒞₂) exTargetSet = exBaseC1 ⊔ exBaseC3 ∧
      ¬ lowerApprox (coveringUnion 𝒞₁ 𝒞₂) exTargetSet ≤ lowerApprox 𝒞₂ exTargetSet ∧
      ¬ upperApprox (coveringUnion 𝒞₁ 𝒞₂) exTargetSet ≤ upperApprox 𝒞₂ exTargetSet := by
  dsimp only
  let 𝒞₁ := exBaseCovering
  let 𝒞₂ := exBaseCovering.inducedCovering exBaseCovering_finite
  have hlow : lowerApprox (coveringUnion 𝒞₁ 𝒞₂) exTargetSet = exBaseC1 := by
    refine le_antisymm ?_ ?_
    · refine lowerApprox_le_iff.mpr ?_
      rintro C (hC | hC) hCX
      · exact (lowerApprox_exBaseCovering_target ▸ le_lowerApprox_of_mem_of_le hC hCX)
      · exact (lowerApprox_exInduced_target ▸ le_lowerApprox_of_mem_of_le hC hCX).trans
          (fin4_le (by norm_num [exBaseC2, exBaseC1, ui])
            (by norm_num [exBaseC2, exBaseC1, ui])
            (by norm_num [exBaseC2, exBaseC1, ui]) (le_refl _))
    · rw [← lowerApprox_exBaseCovering_target]
      exact lowerApprox_le_coveringUnion_left 𝒞₁ 𝒞₂ exTargetSet
  have hnb3 : (coveringUnion 𝒞₁ 𝒞₂).neighborhood 3 = exBaseC3 := by
    rw [coveringUnion_neighborhood, inducedCovering_neighborhood _ _ 3,
      exBaseCovering_nbhd_3, inf_idem]
  have hupp : upperApprox (coveringUnion 𝒞₁ 𝒞₂) exTargetSet = exBaseC1 ⊔ exBaseC3 := by
    refine le_antisymm ?_ ?_
    · refine upperApprox_le_iff.mpr ⟨?_, ?_⟩
      · intro x _ hlx
        rw [hlow] at hlx
        rcases fin4_eq x with rfl | rfl | rfl | rfl
        · exfalso; have h : (0.2 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
        · exfalso; have h : (0.4 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
        · exfalso; have h : (0.5 : ℝ) = 0 := Subtype.ext_iff.mp hlx; norm_num at h
        · rw [hnb3]; exact le_sup_right
      · rw [hlow]; exact le_sup_left
    · refine sup_le ?_ ?_
      · rw [← hlow]; exact lowerApprox_le_upperApprox _ _
      · rw [← hnb3]
        refine neighborhood_le_upperApprox (coveringUnion 𝒞₁ 𝒞₂) exTargetSet
          (by change (0 : ℝ) < 0.1; norm_num) ?_
        rw [hlow]; rfl
  refine ⟨hlow, hupp, ?_, ?_⟩
  · intro hle
    have h0 := hle 0
    rw [hlow, lowerApprox_exInduced_target] at h0
    have h0' : (0.2 : ℝ) ≤ 0.1 := h0
    norm_num at h0'
  · intro hle
    have h0 := hle 0
    rw [hupp, upperApprox_exInduced_target] at h0
    have h0' : (exBaseC1 0 : ℝ) ≤ max (exBaseC2 0 : ℝ) (exBaseC3 0 : ℝ) :=
      le_trans (le_max_left (exBaseC1 0 : ℝ) (exBaseC3 0 : ℝ)) h0
    rcases le_max_iff.mp h0' with h' | h' <;> norm_num [exBaseC1, exBaseC2, exBaseC3, ui] at h'

/-- Singleton fuzzy set `(0.2, 0.1, 0.4, 0.5)` on `Fin 4`. -/
noncomputable def exSingletonVec : Fin 4 → unitInterval
  | 0 => ui 0.2
  | 1 => ui 0.1
  | 2 => ui 0.4
  | 3 => ui 0.5

/-- Singleton fuzzy covering `{exSingletonVec}` on `Fin 4`. -/
noncomputable def exSingletonCovering : FuzzyCovering (Fin 4) where
  carrier := {exSingletonVec}
  nonNull_mem := by rintro _ rfl; exact ⟨0, by change (0 : ℝ) < 0.2; norm_num⟩
  cover_pos x := by
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact lt_sSup_iff.mpr ⟨exSingletonVec 0, ⟨exSingletonVec, rfl, rfl⟩,
        by change (0 : ℝ) < 0.2; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exSingletonVec 1, ⟨exSingletonVec, rfl, rfl⟩,
        by change (0 : ℝ) < 0.1; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exSingletonVec 2, ⟨exSingletonVec, rfl, rfl⟩,
        by change (0 : ℝ) < 0.4; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exSingletonVec 3, ⟨exSingletonVec, rfl, rfl⟩,
        by change (0 : ℝ) < 0.5; norm_num⟩

/-- Finiteness of `exSingletonCovering.carrier`. -/
lemma exSingletonCovering_finite : exSingletonCovering.carrier.Finite :=
  Set.finite_singleton _

/-- Test fuzzy set `(0.2, 0.4, 0.5, 0.5)` on `Fin 4`. -/
noncomputable def exUpperTarget : Fin 4 → unitInterval
  | 0 => ui 0.2
  | 1 => ui 0.4
  | 2 => ui 0.5
  | 3 => ui 0.5

/-- Expected lower approximation `(0.1, 0.1, 0.4, 0.5)` of `exUpperTarget` under the intersection
of `exBaseCovering` and `exSingletonCovering`. -/
noncomputable def exInterLower : Fin 4 → unitInterval
  | 0 => ui 0.1
  | 1 => ui 0.1
  | 2 => ui 0.4
  | 3 => ui 0.5

private lemma exSingletonCovering_nbhd (x : Fin 4) :
    exSingletonCovering.neighborhood x = exSingletonVec := by
  refine le_antisymm ?_ ?_
  · refine exSingletonCovering.neighborhood_le_of_mem_of_pos rfl ?_
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
      norm_num [exSingletonVec, ui]
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro _ rfl _; exact le_rfl

/-- Separation witness on `Fin 4` showing that neither `upperApprox 𝒞₁ X` nor
`upperApprox 𝒞₂ X` need be contained in `upperApprox (𝒞₁ ∩ 𝒞₂) X`, together with the exact
lower approximation values. -/
theorem interUpperApprox_not_le :
    let 𝒞₁ := exBaseCovering
    let 𝒞₂ := exSingletonCovering
    let 𝒞 := coveringInter 𝒞₁ 𝒞₂ exBaseCovering_finite exSingletonCovering_finite
    lowerApprox 𝒞₁ exUpperTarget = exUpperTarget ∧
      lowerApprox 𝒞₂ exUpperTarget = exSingletonVec ∧
      lowerApprox 𝒞 exUpperTarget = exInterLower ∧
      ¬ upperApprox 𝒞₁ exUpperTarget ≤ upperApprox 𝒞 exUpperTarget ∧
      ¬ upperApprox 𝒞₂ exUpperTarget ≤ upperApprox 𝒞 exUpperTarget := by
  dsimp only
  let 𝒞₁ := exBaseCovering
  let 𝒞₂ := exSingletonCovering
  let 𝒞 := coveringInter 𝒞₁ 𝒞₂ exBaseCovering_finite exSingletonCovering_finite
  have h1 : lowerApprox 𝒞₁ exUpperTarget = exUpperTarget := by
    refine le_antisymm (lowerApprox_le _ _) ?_
    have hc13 : exUpperTarget = exBaseC1 ⊔ exBaseC3 := by
      ext i
      rcases fin4_eq i with rfl | rfl | rfl | rfl
      · change (0.2 : ℝ) = max (0.2 : ℝ) 0.1; norm_num
      · change (0.4 : ℝ) = max (0.4 : ℝ) 0; norm_num
      · change (0.5 : ℝ) = max (0.5 : ℝ) 0.4; norm_num
      · change (0.5 : ℝ) = max (0 : ℝ) 0.5; norm_num
    rw [hc13]
    exact sup_le
      (le_lowerApprox_of_mem_of_le exBaseC1_mem le_sup_left)
      (le_lowerApprox_of_mem_of_le exBaseC3_mem le_sup_right)
  have h2 : lowerApprox 𝒞₂ exUpperTarget = exSingletonVec := by
    refine le_antisymm (lowerApprox_le_iff.mpr fun _ h _ ↦ h ▸ le_rfl) ?_
    refine le_lowerApprox_of_mem_of_le rfl ?_
    exact fin4_le (le_refl _) (by norm_num [exSingletonVec, exUpperTarget, ui])
      (by norm_num [exSingletonVec, exUpperTarget, ui]) (le_refl _)
  have h12 : lowerApprox 𝒞 exUpperTarget = exInterLower := by
    refine le_antisymm ?_ ?_
    · refine lowerApprox_le_iff.mpr ?_
      rintro _ ⟨x, rfl⟩ _
      dsimp only [𝒞₂]
      rw [exSingletonCovering_nbhd x]
      rcases fin4_eq x with rfl | rfl | rfl | rfl
      · rw [exBaseCovering_nbhd_0]
        exact fin4_le (inf_le_of_left_le (le_refl _))
          (inf_le_of_left_le (by norm_num [exBaseNbhd0, exInterLower, ui]))
          (inf_le_of_left_le (by norm_num [exBaseNbhd0, exInterLower, ui]))
          (inf_le_of_left_le (by norm_num [exBaseNbhd0, exInterLower, ui]))
      · rw [exBaseCovering_nbhd_1]
        exact fin4_le (inf_le_of_left_le (le_refl _)) (inf_le_of_left_le (le_refl _))
          (inf_le_of_left_le (by norm_num [exBaseC2, exInterLower, ui]))
          (inf_le_of_left_le (by norm_num [exBaseC2, exInterLower, ui]))
      · rw [exBaseCovering_nbhd_2]
        exact fin4_le (inf_le_of_left_le (le_refl _))
          (inf_le_of_left_le (by norm_num [exBaseNbhd0, exInterLower, ui]))
          (inf_le_of_left_le (by norm_num [exBaseNbhd0, exInterLower, ui]))
          (inf_le_of_left_le (by norm_num [exBaseNbhd0, exInterLower, ui]))
      · rw [exBaseCovering_nbhd_3]
        exact fin4_le (inf_le_of_left_le (le_refl _))
          (inf_le_of_left_le (by norm_num [exBaseC3, exInterLower, ui]))
          (inf_le_of_right_le (le_refl _)) (inf_le_of_right_le (le_refl _))
    · have hjoin : exInterLower =
          (𝒞₁.neighborhood 1 ⊓ 𝒞₂.neighborhood 1) ⊔ (𝒞₁.neighborhood 3 ⊓ 𝒞₂.neighborhood 3) := by
        dsimp only [𝒞₁, 𝒞₂]
        rw [exBaseCovering_nbhd_1, exBaseCovering_nbhd_3, exSingletonCovering_nbhd 1,
          exSingletonCovering_nbhd 3]
        ext i
        rcases fin4_eq i with rfl | rfl | rfl | rfl
        · change (0.1 : ℝ) = max (min (0.1 : ℝ) 0.2) (min (0.1 : ℝ) 0.2); norm_num
        · change (0.1 : ℝ) = max (min (0.1 : ℝ) 0.1) (min (0 : ℝ) 0.1); norm_num
        · change (0.4 : ℝ) = max (min (0.2 : ℝ) 0.4) (min (0.4 : ℝ) 0.4); norm_num
        · change (0.5 : ℝ) = max (min (0 : ℝ) 0.5) (min (0.5 : ℝ) 0.5); norm_num
      rw [hjoin]
      refine sup_le ?_ ?_
      · refine le_lowerApprox_of_mem_of_le ((mem_coveringInter_iff _ _).mpr ⟨1, rfl⟩) ?_
        rw [exBaseCovering_nbhd_1, exSingletonCovering_nbhd 1]
        exact fin4_le (inf_le_of_left_le (by norm_num [exBaseC2, exUpperTarget, ui]))
          (inf_le_of_left_le (by norm_num [exBaseC2, exUpperTarget, ui]))
          (inf_le_of_left_le (by norm_num [exBaseC2, exUpperTarget, ui]))
          (inf_le_of_left_le (by norm_num [exBaseC2, exUpperTarget, ui]))
      · refine le_lowerApprox_of_mem_of_le ((mem_coveringInter_iff _ _).mpr ⟨3, rfl⟩) ?_
        rw [exBaseCovering_nbhd_3, exSingletonCovering_nbhd 3]
        exact fin4_le (inf_le_of_left_le (by norm_num [exBaseC3, exUpperTarget, ui]))
          (inf_le_of_left_le (by norm_num [exBaseC3, exUpperTarget, ui]))
          (inf_le_of_left_le (by norm_num [exBaseC3, exUpperTarget, ui]))
          (inf_le_of_left_le (le_refl _))
  have hu1 : upperApprox 𝒞₁ exUpperTarget = exUpperTarget := by
    rw [upperApprox_eq_lowerApprox_of_pos, h1]
    intro x _; rw [h1]
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
      norm_num [exUpperTarget, ui]
  have hu2 : upperApprox 𝒞₂ exUpperTarget = exSingletonVec := by
    rw [upperApprox_eq_lowerApprox_of_pos, h2]
    intro x _; rw [h2]
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
      norm_num [exSingletonVec, ui]
  have hu12 : upperApprox 𝒞 exUpperTarget = exInterLower := by
    rw [upperApprox_eq_lowerApprox_of_pos, h12]
    intro x _; rw [h12]
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;> change (0 : ℝ) < _ <;>
      norm_num [exInterLower, ui]
  refine ⟨h1, h2, h12, ?_, ?_⟩
  · intro hle; have h0 := hle 0; rw [hu1, hu12] at h0
    have h0' : (0.2 : ℝ) ≤ 0.1 := h0; norm_num at h0'
  · intro hle; have h0 := hle 0; rw [hu2, hu12] at h0
    have h0' : (0.2 : ℝ) ≤ 0.1 := h0; norm_num at h0'

end UnionAndIntersection

/-!
### Coarsening Preorder, Algebraic Laws, and Lattice/Topology Discrepancies (`main.tex:1606–1695`)

Formalizes Example 3.54, Proposition 3.55 parts `(1)`–`(8)`, the Proposition 3.56 discrepancy and
repaired preorder/induced-covering semilattice structure (including `{⊤}`), Example 3.57, and the
Proposition 3.58 discrepancy.
-/

section CoarseningAndLatticeErrata

variable {U : Type*}

/-- Coarsening witness vector `(0.3, 0, 0.6, 0.5)` on `Fin 4`. -/
noncomputable def exCoarse41 : Fin 4 → unitInterval
  | 0 => ui 0.3
  | 1 => 0
  | 2 => ui 0.6
  | 3 => ui 0.5

/-- Coarser two-element fuzzy covering `{exBaseC1, exCoarse41}` of `Fin 4`. -/
noncomputable def exCoarseCovering : FuzzyCovering (Fin 4) where
  carrier := {exBaseC1, exCoarse41}
  nonNull_mem := by
    rintro C (rfl | rfl)
    · exact ⟨0, by change (0 : ℝ) < 0.2; norm_num⟩
    · exact ⟨0, by change (0 : ℝ) < 0.3; norm_num⟩
  cover_pos x := by
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact lt_sSup_iff.mpr ⟨exBaseC1 0, ⟨exBaseC1, Or.inl rfl, rfl⟩,
        by change (0 : ℝ) < 0.2; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exBaseC1 1, ⟨exBaseC1, Or.inl rfl, rfl⟩,
        by change (0 : ℝ) < 0.4; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exBaseC1 2, ⟨exBaseC1, Or.inl rfl, rfl⟩,
        by change (0 : ℝ) < 0.5; norm_num⟩
    · exact lt_sSup_iff.mpr ⟨exCoarse41 3, ⟨exCoarse41, Or.inr rfl, rfl⟩,
        by change (0 : ℝ) < 0.5; norm_num⟩

/-- Concrete coarsening example on `Fin 4`: `{exBaseC1, exCoarse41}` is coarser than
`exBaseCovering`. -/
theorem coarser_exBaseCovering : coveringCoarser exBaseCovering exCoarseCovering := by
  rintro C (rfl | rfl | rfl)
  · exact ⟨exBaseC1, Or.inl rfl, le_rfl⟩
  · exact ⟨exBaseC1, Or.inl rfl, fin4_le (by norm_num [exBaseC2, exBaseC1, ui])
      (by norm_num [exBaseC2, exBaseC1, ui]) (by norm_num [exBaseC2, exBaseC1, ui]) (le_refl _)⟩
  · exact ⟨exCoarse41, Or.inr rfl, fin4_le (by norm_num [exBaseC3, exCoarse41, ui]) (le_refl _)
      (by norm_num [exBaseC3, exCoarse41, ui]) (le_refl _)⟩

/-- Idempotence of covering union: `coveringUnion 𝒞₁ 𝒞₁ = 𝒞₁`. -/
theorem coveringUnion_idem (𝒞₁ : FuzzyCovering U) : coveringUnion 𝒞₁ 𝒞₁ = 𝒞₁ :=
  FuzzyCovering.ext (Set.union_self 𝒞₁.carrier)

/-- Every self-intersection `coveringInter 𝒞₁ 𝒞₁ h₁ h₁` refines `𝒞₁`. -/
theorem coveringInter_coarser_self (𝒞₁ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite) :
    coveringCoarser (coveringInter 𝒞₁ 𝒞₁ h₁ h₁) 𝒞₁ := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨C, hC, hx⟩ := 𝒞₁.exists_pos x
  exact ⟨C, hC, inf_le_left.trans (𝒞₁.neighborhood_le_of_mem_of_pos hC hx)⟩

/-- Commutativity of covering union: `coveringUnion 𝒞₁ 𝒞₂ = coveringUnion 𝒞₂ 𝒞₁`. -/
theorem coveringUnion_comm (𝒞₁ 𝒞₂ : FuzzyCovering U) :
    coveringUnion 𝒞₁ 𝒞₂ = coveringUnion 𝒞₂ 𝒞₁ :=
  FuzzyCovering.ext (Set.union_comm 𝒞₁.carrier 𝒞₂.carrier)

/-- Commutativity of covering intersection:
`coveringInter 𝒞₁ 𝒞₂ h₁ h₂ = coveringInter 𝒞₂ 𝒞₁ h₂ h₁`. -/
theorem coveringInter_comm (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) :
    coveringInter 𝒞₁ 𝒞₂ h₁ h₂ = coveringInter 𝒞₂ 𝒞₁ h₂ h₁ := by
  refine FuzzyCovering.ext ?_
  rw [coveringInter_carrier, coveringInter_carrier]
  congr 1
  funext x
  exact inf_comm _ _

/-- Associativity of covering union. -/
theorem coveringUnion_assoc (𝒞₁ 𝒞₂ 𝒞₃ : FuzzyCovering U) :
    coveringUnion (coveringUnion 𝒞₁ 𝒞₂) 𝒞₃ = coveringUnion 𝒞₁ (coveringUnion 𝒞₂ 𝒞₃) :=
  FuzzyCovering.ext (Set.union_assoc 𝒞₁.carrier 𝒞₂.carrier 𝒞₃.carrier)

/-- Associativity of covering intersection on an arbitrary universe `U` given finiteness of the
intermediate intersections. -/
theorem coveringInter_assoc (𝒞₁ 𝒞₂ 𝒞₃ : FuzzyCovering U)
    (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite) (h₃ : 𝒞₃.carrier.Finite)
    (h₁₂ : (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).carrier.Finite)
    (h₂₃ : (coveringInter 𝒞₂ 𝒞₃ h₂ h₃).carrier.Finite) :
    coveringInter (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) 𝒞₃ h₁₂ h₃ =
      coveringInter 𝒞₁ (coveringInter 𝒞₂ 𝒞₃ h₂ h₃) h₁ h₂₃ := by
  refine FuzzyCovering.ext ?_
  rw [coveringInter_carrier, coveringInter_carrier]
  congr 1
  funext x
  rw [coveringInter_neighborhood 𝒞₁ 𝒞₂ h₁ h₂ x, coveringInter_neighborhood 𝒞₂ 𝒞₃ h₂ h₃ x,
    inf_assoc]

/-- Associativity of covering intersection on a finite universe `U`. -/
theorem coveringInter_assoc_finite [Finite U] (𝒞₁ 𝒞₂ 𝒞₃ : FuzzyCovering U)
    (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite) (h₃ : 𝒞₃.carrier.Finite) :
    coveringInter (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) 𝒞₃ (coveringInter_finite 𝒞₁ 𝒞₂ h₁ h₂) h₃ =
      coveringInter 𝒞₁ (coveringInter 𝒞₂ 𝒞₃ h₂ h₃) h₁ (coveringInter_finite 𝒞₂ 𝒞₃ h₂ h₃) :=
  coveringInter_assoc 𝒞₁ 𝒞₂ 𝒞₃ h₁ h₂ h₃ (coveringInter_finite 𝒞₁ 𝒞₂ h₁ h₂)
    (coveringInter_finite 𝒞₂ 𝒞₃ h₂ h₃)

/-- Left refinement bound: `coveringInter 𝒞₁ 𝒞₂ h₁ h₂` is finer than `𝒞₁`. -/
theorem coveringInter_coarser_left (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) :
    coveringCoarser (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) 𝒞₁ := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨C, hC, hx⟩ := 𝒞₁.exists_pos x
  exact ⟨C, hC, inf_le_left.trans (𝒞₁.neighborhood_le_of_mem_of_pos hC hx)⟩

/-- Right refinement bound: `coveringInter 𝒞₁ 𝒞₂ h₁ h₂` is finer than `𝒞₂`. -/
theorem coveringInter_coarser_right (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) :
    coveringCoarser (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) 𝒞₂ := by
  rw [coveringInter_comm 𝒞₁ 𝒞₂ h₁ h₂]
  exact coveringInter_coarser_left 𝒞₂ 𝒞₁ h₂ h₁

/-- One-sided absorption inequality: `𝒞₁ ∪ (𝒞₁ ∩ 𝒞₂)` refines `𝒞₁`. -/
theorem coveringUnion_inter_coarser (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) :
    coveringCoarser (coveringUnion 𝒞₁ (coveringInter 𝒞₁ 𝒞₂ h₁ h₂)) 𝒞₁ := by
  rintro C (hC | hC)
  · exact ⟨C, hC, le_rfl⟩
  · exact coveringInter_coarser_left 𝒞₁ 𝒞₂ h₁ h₂ C hC

/-- One-sided absorption inequality: `𝒞₁ ∩ (𝒞₁ ∪ 𝒞₂)` refines `𝒞₁`. -/
theorem coveringInter_union_coarser (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) :
    coveringCoarser (coveringInter 𝒞₁ (coveringUnion 𝒞₁ 𝒞₂) h₁ (coveringUnion_finite h₁ h₂)) 𝒞₁ :=
  coveringInter_coarser_left 𝒞₁ (coveringUnion 𝒞₁ 𝒞₂) h₁ (coveringUnion_finite h₁ h₂)

private def b0 : Fin 2 → unitInterval
  | 0 => 1
  | 1 => 0

private def b1 : Fin 2 → unitInterval
  | 0 => 0
  | 1 => 1

private def exCovAll : FuzzyCovering (Fin 2) where
  carrier := {b0, b1, ⊤}
  nonNull_mem := by
    rintro C (rfl | rfl | rfl)
    · exact ⟨0, zero_lt_one⟩
    · exact ⟨1, zero_lt_one⟩
    · exact ⟨0, zero_lt_one⟩
  cover_pos x := by
    rcases fin2_eq x with rfl | rfl
    · exact lt_sSup_iff.mpr ⟨b0 0, ⟨b0, Or.inl rfl, rfl⟩, zero_lt_one⟩
    · exact lt_sSup_iff.mpr ⟨b1 1, ⟨b1, Or.inr (Or.inl rfl), rfl⟩, zero_lt_one⟩

private def exCovTop : FuzzyCovering (Fin 2) where
  carrier := {⊤}
  nonNull_mem := by rintro _ rfl; exact ⟨0, zero_lt_one⟩
  cover_pos _ := lt_sSup_iff.mpr ⟨(1 : unitInterval), ⟨⊤, rfl, rfl⟩, zero_lt_one⟩

private def exCovPair : FuzzyCovering (Fin 2) where
  carrier := {b0, ⊤}
  nonNull_mem := by rintro C (rfl | rfl) <;> exact ⟨0, zero_lt_one⟩
  cover_pos x := by
    rcases fin2_eq x with rfl | rfl
    · exact lt_sSup_iff.mpr ⟨b0 0, ⟨b0, Or.inl rfl, rfl⟩, zero_lt_one⟩
    · exact lt_sSup_iff.mpr ⟨(⊤ : Fin 2 → unitInterval) 1, ⟨⊤, Or.inr rfl, rfl⟩, zero_lt_one⟩

private lemma exCovAll_nbhd_0 : exCovAll.neighborhood 0 = b0 := by
  refine le_antisymm ?_ ?_
  · exact exCovAll.neighborhood_le_of_mem_of_pos
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl)) zero_lt_one
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro C hC hC0
    rw [← FuzzyCovering.mem_carrier_iff] at hC
    rcases hC with rfl | rfl | rfl
    · exact le_rfl
    · exact False.elim (lt_irrefl (0 : unitInterval) hC0)
    · exact le_top

private lemma exCovAll_nbhd_1 : exCovAll.neighborhood 1 = b1 := by
  refine le_antisymm ?_ ?_
  · exact exCovAll.neighborhood_le_of_mem_of_pos
      (FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inl rfl))) zero_lt_one
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro C hC hC1
    rw [← FuzzyCovering.mem_carrier_iff] at hC
    rcases hC with rfl | rfl | rfl
    · exact False.elim (lt_irrefl (0 : unitInterval) hC1)
    · exact le_rfl
    · exact le_top

private lemma exCovTop_nbhd (x : Fin 2) : exCovTop.neighborhood x = ⊤ := by
  refine le_antisymm ?_ ?_
  · exact exCovTop.neighborhood_le_of_mem_of_pos
      (FuzzyCovering.mem_carrier_iff.mp rfl) zero_lt_one
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro _ rfl _; exact le_rfl

private lemma exCovPair_nbhd_0 : exCovPair.neighborhood 0 = b0 := by
  refine le_antisymm ?_ ?_
  · exact exCovPair.neighborhood_le_of_mem_of_pos
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl)) zero_lt_one
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro C hC _
    rw [← FuzzyCovering.mem_carrier_iff] at hC
    rcases hC with rfl | rfl
    · exact le_rfl
    · exact le_top

/-- Refutation of the lattice claim on `Fin 2`: `coveringInter` fails idempotence, both
absorption laws fail, and `coveringCoarser` fails antisymmetry. -/
theorem prop3_56_counterexample :
    (∃ 𝒞 : FuzzyCovering (Fin 2), ∃ h : 𝒞.carrier.Finite, coveringInter 𝒞 𝒞 h h ≠ 𝒞) ∧
      (∃ 𝒞₁ 𝒞₂ : FuzzyCovering (Fin 2), ∃ h₁ h₂,
        coveringUnion 𝒞₁ (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) ≠ 𝒞₁ ∧
        coveringInter 𝒞₁ (coveringUnion 𝒞₁ 𝒞₂) h₁ (coveringUnion_finite h₁ h₂) ≠ 𝒞₁) ∧
      (∃ 𝒞₁ 𝒞₂ : FuzzyCovering (Fin 2), 𝒞₁.carrier.Finite ∧ 𝒞₂.carrier.Finite ∧
        coveringCoarser 𝒞₁ 𝒞₂ ∧ coveringCoarser 𝒞₂ 𝒞₁ ∧ 𝒞₁ ≠ 𝒞₂) := by
  have hallFin : exCovAll.carrier.Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  have htopFin : exCovTop.carrier.Finite := Set.finite_singleton _
  have hpairFin : exCovPair.carrier.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  refine ⟨⟨exCovAll, hallFin, ?_⟩, ⟨exCovTop, exCovPair, htopFin, hpairFin, ?_, ?_⟩,
      ⟨exCovTop, exCovPair, htopFin, hpairFin, ?_, ?_, ?_⟩⟩
  · intro heq
    have hmem : (⊤ : Fin 2 → unitInterval) ∈ coveringInter exCovAll exCovAll hallFin hallFin := by
      rw [heq]; exact FuzzyCovering.mem_carrier_iff.mp (Or.inr (Or.inr rfl))
    obtain ⟨x, hx⟩ := (mem_coveringInter_iff hallFin hallFin).mp hmem
    rcases fin2_eq x with rfl | rfl
    · rw [exCovAll_nbhd_0, inf_idem] at hx
      exact zero_ne_one (congrFun hx 1)
    · rw [exCovAll_nbhd_1, inf_idem] at hx
      exact zero_ne_one (congrFun hx 0)
  · intro heq
    have hmem :
        b0 ∈ coveringUnion exCovTop (coveringInter exCovTop exCovPair htopFin hpairFin) := by
      refine mem_coveringUnion_iff.mpr
        (Or.inr ((mem_coveringInter_iff htopFin hpairFin).mpr ⟨0, ?_⟩))
      rw [exCovTop_nbhd 0, exCovPair_nbhd_0, top_inf_eq]
    rw [heq] at hmem
    exact zero_ne_one (congrFun hmem 1)
  · intro heq
    have hmem : b0 ∈ coveringInter exCovTop (coveringUnion exCovTop exCovPair)
        htopFin (coveringUnion_finite htopFin hpairFin) := by
      refine (mem_coveringInter_iff htopFin (coveringUnion_finite htopFin hpairFin)).mpr ⟨0, ?_⟩
      rw [coveringUnion_neighborhood, exCovTop_nbhd 0, exCovPair_nbhd_0, top_inf_eq, top_inf_eq]
    rw [heq] at hmem
    exact zero_ne_one (congrFun hmem 1)
  · rintro C hC
    rw [← FuzzyCovering.mem_carrier_iff] at hC
    rcases hC with rfl
    exact ⟨⊤, FuzzyCovering.mem_carrier_iff.mp (Or.inr rfl), le_rfl⟩
  · rintro C _
    exact ⟨⊤, FuzzyCovering.mem_carrier_iff.mp rfl, le_top⟩
  · intro heq
    have hmem : b0 ∈ exCovTop := by
      rw [heq]; exact FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl)
    exact zero_ne_one (congrFun hmem 1)

/-- Reflexivity of `coveringCoarser`. -/
theorem coveringCoarser_refl (𝒞 : FuzzyCovering U) : coveringCoarser 𝒞 𝒞 :=
  fun C hC ↦ ⟨C, hC, le_rfl⟩

/-- Transitivity of `coveringCoarser`. -/
theorem coveringCoarser_trans {𝒞₁ 𝒞₂ 𝒞₃ : FuzzyCovering U} (h₁₂ : coveringCoarser 𝒞₁ 𝒞₂)
    (h₂₃ : coveringCoarser 𝒞₂ 𝒞₃) : coveringCoarser 𝒞₁ 𝒞₃ := by
  intro C hC
  obtain ⟨C', hC', hCC'⟩ := h₁₂ C hC
  obtain ⟨C'', hC'', hC'C''⟩ := h₂₃ C' hC'
  exact ⟨C'', hC'', hCC'.trans hC'C''⟩

/-- Left inclusion into `coveringUnion` in the coarsening preorder. -/
theorem coveringCoarser_coveringUnion_left (𝒞₁ 𝒞₂ : FuzzyCovering U) :
    coveringCoarser 𝒞₁ (coveringUnion 𝒞₁ 𝒞₂) :=
  fun C hC ↦ ⟨C, mem_coveringUnion_iff.mpr (Or.inl hC), le_rfl⟩

/-- Right inclusion into `coveringUnion` in the coarsening preorder. -/
theorem coveringCoarser_coveringUnion_right (𝒞₁ 𝒞₂ : FuzzyCovering U) :
    coveringCoarser 𝒞₂ (coveringUnion 𝒞₁ 𝒞₂) :=
  fun C hC ↦ ⟨C, mem_coveringUnion_iff.mpr (Or.inr hC), le_rfl⟩

/-- Universal property of `coveringUnion` as a least upper bound for `coveringCoarser`. -/
theorem coveringUnion_coarser_of_coarser {𝒞₁ 𝒞₂ 𝒟 : FuzzyCovering U}
    (h₁ : coveringCoarser 𝒞₁ 𝒟) (h₂ : coveringCoarser 𝒞₂ 𝒟) :
    coveringCoarser (coveringUnion 𝒞₁ 𝒞₂) 𝒟 := by
  rintro C (hC | hC)
  · exact h₁ C hC
  · exact h₂ C hC

/-- The greatest fuzzy covering `{⊤}` on a nonempty universe `U`. -/
def topFuzzyCovering [Nonempty U] : FuzzyCovering U where
  carrier := {(⊤ : U → unitInterval)}
  nonNull_mem := by rintro _ rfl; obtain ⟨x₀⟩ := ‹Nonempty U›; exact ⟨x₀, zero_lt_one⟩
  cover_pos _ := lt_sSup_iff.mpr ⟨(1 : unitInterval), ⟨⊤, rfl, rfl⟩, zero_lt_one⟩

/-- Every fuzzy covering on a nonempty universe is refined by `topFuzzyCovering`. -/
theorem coveringCoarser_topFuzzyCovering [Nonempty U] (𝒞 : FuzzyCovering U) :
    coveringCoarser 𝒞 topFuzzyCovering :=
  fun _ _ ↦ ⟨⊤, rfl, le_top⟩

/-- Taking the induced covering is idempotent whenever both carriers are finite. -/
theorem inducedCovering_idem (𝒞 : FuzzyCovering U) (h : 𝒞.carrier.Finite)
    (h' : (𝒞.inducedCovering h).carrier.Finite) :
    (𝒞.inducedCovering h).inducedCovering h' = 𝒞.inducedCovering h := by
  refine FuzzyCovering.ext ?_
  rw [FuzzyCovering.inducedCovering_carrier, FuzzyCovering.inducedCovering_carrier]
  congr 1; funext x
  exact inducedCovering_neighborhood 𝒞 h x

/-- On any induced covering `𝒞.inducedCovering h = 𝒞`, `coveringInter` is idempotent. -/
theorem coveringInter_idem_of_inducedCovering {𝒞 : FuzzyCovering U} (h : 𝒞.carrier.Finite)
    (hind : 𝒞.inducedCovering h = 𝒞) : coveringInter 𝒞 𝒞 h h = 𝒞 := by
  refine FuzzyCovering.ext ?_
  rw [coveringInter_carrier]
  have hcar : (Set.range fun x : U ↦ 𝒞.neighborhood x ⊓ 𝒞.neighborhood x) =
      (𝒞.inducedCovering h).carrier := by
    rw [FuzzyCovering.inducedCovering_carrier]
    congr 1; funext x; exact inf_idem _
  rw [hcar, hind]

/-- Every finite intersection `coveringInter 𝒞₁ 𝒞₂ h₁ h₂` is itself an induced covering. -/
theorem coveringInter_inducedCovering (𝒞₁ 𝒞₂ : FuzzyCovering U) (h₁ : 𝒞₁.carrier.Finite)
    (h₂ : 𝒞₂.carrier.Finite) (h₁₂ : (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).carrier.Finite) :
    (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).inducedCovering h₁₂ = coveringInter 𝒞₁ 𝒞₂ h₁ h₂ := by
  refine FuzzyCovering.ext ?_
  rw [FuzzyCovering.inducedCovering_carrier, coveringInter_carrier]
  congr 1; funext x
  exact coveringInter_neighborhood 𝒞₁ 𝒞₂ h₁ h₂ x

private lemma coveringInter_congr {𝒞₁ 𝒞₁' 𝒞₂ 𝒞₂' : FuzzyCovering U}
    (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite)
    (h₁' : 𝒞₁'.carrier.Finite) (h₂' : 𝒞₂'.carrier.Finite)
    (h1eq : 𝒞₁ = 𝒞₁') (h2eq : 𝒞₂ = 𝒞₂') :
    coveringInter 𝒞₁ 𝒞₂ h₁ h₂ = coveringInter 𝒞₁' 𝒞₂' h₁' h₂' := by
  subst h1eq; subst h2eq; rfl

/-- Meet-semilattice structure on induced finite fuzzy coverings over a finite universe `U`,
with meet given by `coveringInter`. -/
@[instance_reducible] noncomputable def inducedCoveringSemilattice [Finite U] :
    SemilatticeInf {𝒞 : FuzzyCovering U // ∃ h : 𝒞.carrier.Finite, 𝒞.inducedCovering h = 𝒞} where
  inf a b := ⟨coveringInter a.1 b.1 a.2.1 b.2.1,
    coveringInter_finite a.1 b.1 a.2.1 b.2.1,
    coveringInter_inducedCovering a.1 b.1 a.2.1 b.2.1 _⟩
  le a b := coveringInter a.1 b.1 a.2.1 b.2.1 = a.1
  le_refl a := coveringInter_idem_of_inducedCovering a.2.1 a.2.2
  le_trans a b c hab hbc := by
    calc
      coveringInter a.1 c.1 a.2.1 c.2.1 =
          coveringInter (coveringInter a.1 b.1 a.2.1 b.2.1) c.1
            (coveringInter_finite a.1 b.1 a.2.1 b.2.1) c.2.1 :=
        coveringInter_congr _ _ _ _ hab.symm rfl
      _ = coveringInter a.1 (coveringInter b.1 c.1 b.2.1 c.2.1)
            a.2.1 (coveringInter_finite b.1 c.1 b.2.1 c.2.1) :=
        coveringInter_assoc_finite a.1 b.1 c.1 a.2.1 b.2.1 c.2.1
      _ = coveringInter a.1 b.1 a.2.1 b.2.1 := coveringInter_congr _ _ _ _ rfl hbc
      _ = a.1 := hab
  le_antisymm a b hab hba := Subtype.ext (by
    rw [← hab, coveringInter_comm a.1 b.1 a.2.1 b.2.1, hba])
  inf_le_left a b := by
    change coveringInter (coveringInter a.1 b.1 a.2.1 b.2.1) a.1 _ a.2.1 =
      coveringInter a.1 b.1 a.2.1 b.2.1
    calc
      coveringInter (coveringInter a.1 b.1 a.2.1 b.2.1) a.1
          (coveringInter_finite a.1 b.1 a.2.1 b.2.1) a.2.1 =
          coveringInter a.1 (coveringInter b.1 a.1 b.2.1 a.2.1)
            a.2.1 (coveringInter_finite b.1 a.1 b.2.1 a.2.1) :=
        coveringInter_assoc_finite a.1 b.1 a.1 a.2.1 b.2.1 a.2.1
      _ = coveringInter a.1 (coveringInter a.1 b.1 a.2.1 b.2.1)
            a.2.1 (coveringInter_finite a.1 b.1 a.2.1 b.2.1) :=
        coveringInter_congr _ _ _ _ rfl (coveringInter_comm b.1 a.1 b.2.1 a.2.1)
      _ = coveringInter (coveringInter a.1 a.1 a.2.1 a.2.1) b.1
            (coveringInter_finite a.1 a.1 a.2.1 a.2.1) b.2.1 :=
        (coveringInter_assoc_finite a.1 a.1 b.1 a.2.1 a.2.1 b.2.1).symm
      _ = coveringInter a.1 b.1 a.2.1 b.2.1 :=
        coveringInter_congr _ _ _ _ (coveringInter_idem_of_inducedCovering a.2.1 a.2.2) rfl
  inf_le_right a b := by
    change coveringInter (coveringInter a.1 b.1 a.2.1 b.2.1) b.1 _ b.2.1 =
      coveringInter a.1 b.1 a.2.1 b.2.1
    calc
      coveringInter (coveringInter a.1 b.1 a.2.1 b.2.1) b.1
          (coveringInter_finite a.1 b.1 a.2.1 b.2.1) b.2.1 =
          coveringInter a.1 (coveringInter b.1 b.1 b.2.1 b.2.1)
            a.2.1 (coveringInter_finite b.1 b.1 b.2.1 b.2.1) :=
        coveringInter_assoc_finite a.1 b.1 b.1 a.2.1 b.2.1 b.2.1
      _ = coveringInter a.1 b.1 a.2.1 b.2.1 :=
        coveringInter_congr _ _ _ _ rfl (coveringInter_idem_of_inducedCovering b.2.1 b.2.2)
  le_inf a b c hab hac := by
    change coveringInter a.1 (coveringInter b.1 c.1 b.2.1 c.2.1) a.2.1 _ = a.1
    calc
      coveringInter a.1 (coveringInter b.1 c.1 b.2.1 c.2.1)
          a.2.1 (coveringInter_finite b.1 c.1 b.2.1 c.2.1) =
          coveringInter (coveringInter a.1 b.1 a.2.1 b.2.1) c.1
            (coveringInter_finite a.1 b.1 a.2.1 b.2.1) c.2.1 :=
        (coveringInter_assoc_finite a.1 b.1 c.1 a.2.1 b.2.1 c.2.1).symm
      _ = coveringInter a.1 c.1 a.2.1 c.2.1 := coveringInter_congr _ _ _ _ hab rfl
      _ = a.1 := hac

/-- Repaired algebraic characterization: `coveringCoarser` is a preorder with `coveringUnion` as
LUB, `coveringInter` as a lower bound, and `topFuzzyCovering` as greatest element; moreover, on
induced coverings `coveringInter` is closed, idempotent, commutative, and associative. -/
theorem prop3_56_repaired [Nonempty U] :
    (∀ 𝒞 : FuzzyCovering U, coveringCoarser 𝒞 𝒞) ∧
    (∀ {𝒞₁ 𝒞₂ 𝒞₃ : FuzzyCovering U},
      coveringCoarser 𝒞₁ 𝒞₂ → coveringCoarser 𝒞₂ 𝒞₃ → coveringCoarser 𝒞₁ 𝒞₃) ∧
    (∀ 𝒞₁ 𝒞₂ : FuzzyCovering U,
      coveringCoarser 𝒞₁ (coveringUnion 𝒞₁ 𝒞₂) ∧
      coveringCoarser 𝒞₂ (coveringUnion 𝒞₁ 𝒞₂) ∧
      ∀ 𝒟 : FuzzyCovering U,
        coveringCoarser 𝒞₁ 𝒟 → coveringCoarser 𝒞₂ 𝒟 → coveringCoarser (coveringUnion 𝒞₁ 𝒞₂) 𝒟) ∧
    (∀ {𝒞₁ 𝒞₂ : FuzzyCovering U} (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite),
      coveringCoarser (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) 𝒞₁ ∧
      coveringCoarser (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) 𝒞₂) ∧
    (∀ 𝒞 : FuzzyCovering U, coveringCoarser 𝒞 (topFuzzyCovering (U := U))) ∧
    (∀ {𝒞 : FuzzyCovering U} (h : 𝒞.carrier.Finite),
      𝒞.inducedCovering h = 𝒞 → coveringInter 𝒞 𝒞 h h = 𝒞) ∧
    (∀ {𝒞₁ 𝒞₂ : FuzzyCovering U} (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite)
      (h₁₂ : (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).carrier.Finite),
      (coveringInter 𝒞₁ 𝒞₂ h₁ h₂).inducedCovering h₁₂ = coveringInter 𝒞₁ 𝒞₂ h₁ h₂ ∧
      coveringInter 𝒞₁ 𝒞₂ h₁ h₂ = coveringInter 𝒞₂ 𝒞₁ h₂ h₁) := by
  refine ⟨coveringCoarser_refl, fun h12 h23 ↦ coveringCoarser_trans h12 h23,
    fun 𝒞₁ 𝒞₂ ↦ ⟨coveringCoarser_coveringUnion_left 𝒞₁ 𝒞₂,
      coveringCoarser_coveringUnion_right 𝒞₁ 𝒞₂,
      fun _ h1 h2 ↦ coveringUnion_coarser_of_coarser h1 h2⟩,
    fun h1 h2 ↦ ⟨coveringInter_coarser_left _ _ h1 h2, coveringInter_coarser_right _ _ h1 h2⟩,
    coveringCoarser_topFuzzyCovering,
    fun h hind ↦ coveringInter_idem_of_inducedCovering h hind,
    fun h1 h2 h12 ↦ ⟨coveringInter_inducedCovering _ _ h1 h2 h12,
      coveringInter_comm _ _ h1 h2⟩⟩

private lemma one_div_add_one_nonneg (n : ℕ) : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity

private lemma one_div_add_one_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by positivity)

/-- Sequence of constant fuzzy coverings `{fun _ ↦ 1 / (n + 1)}` on `Fin 3`. -/
noncomputable def exSeqCovering (n : ℕ) : FuzzyCovering (Fin 3) where
  carrier := {fun _ : Fin 3 ↦
    ⟨1 / ((n : ℝ) + 1), one_div_add_one_nonneg n, one_div_add_one_le_one n⟩}
  nonNull_mem := by
    rintro _ rfl
    exact ⟨0, by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity⟩
  cover_pos _ := lt_sSup_iff.mpr
    ⟨⟨1 / ((n : ℝ) + 1), one_div_add_one_nonneg n, one_div_add_one_le_one n⟩,
      ⟨_, rfl, rfl⟩, by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity⟩

private lemma exSeqCovering_neighborhood (n : ℕ) (x : Fin 3) :
    (exSeqCovering n).neighborhood x = fun _ : Fin 3 ↦
      ⟨1 / ((n : ℝ) + 1), one_div_add_one_nonneg n, one_div_add_one_le_one n⟩ := by
  refine le_antisymm ?_ ?_
  · exact (exSeqCovering n).neighborhood_le_of_mem_of_pos
      (FuzzyCovering.mem_carrier_iff.mp rfl)
      (by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity)
  · refine FuzzyCovering.le_neighborhood_iff.mpr ?_
    rintro _ rfl _; exact le_rfl

/-- The countable pointwise infimum of neighborhoods of `exSeqCovering n` vanishes everywhere,
so its range `{⊥}` fails to be a fuzzy covering of `Fin 3`. -/
theorem iInf_exSeqCovering_neighborhood_eq_bot :
    (∀ x : Fin 3, (⨅ n : ℕ, (exSeqCovering n).neighborhood x) = ⊥) ∧
      Set.range (fun x : Fin 3 ↦ ⨅ n : ℕ, (exSeqCovering n).neighborhood x) =
        {(⊥ : Fin 3 → unitInterval)} ∧
      ¬ ∃ 𝒞 : FuzzyCovering (Fin 3),
        𝒞.carrier = Set.range (fun x : Fin 3 ↦ ⨅ n : ℕ, (exSeqCovering n).neighborhood x) := by
  have hi : ∀ x : Fin 3, (⨅ n : ℕ, (exSeqCovering n).neighborhood x) = ⊥ := by
    intro x
    ext y
    refine le_antisymm ?_ (unitInterval.nonneg _)
    by_contra hlt
    rw [not_le] at hlt
    have hpos : (0 : ℝ) < ((⨅ n : ℕ, (exSeqCovering n).neighborhood x) y : ℝ) := hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hle : ((⨅ m : ℕ, (exSeqCovering m).neighborhood x) y : ℝ) ≤
        ((exSeqCovering n).neighborhood x y : ℝ) :=
      (iInf_le (fun m : ℕ ↦ (exSeqCovering m).neighborhood x) n) y
    rw [exSeqCovering_neighborhood n x] at hle
    exact (hle.trans_lt hn).false
  have hrange : Set.range (fun x : Fin 3 ↦ ⨅ n : ℕ, (exSeqCovering n).neighborhood x) =
      {(⊥ : Fin 3 → unitInterval)} := by
    ext A
    simp only [hi, Set.mem_range, Set.mem_singleton_iff, exists_const, eq_comm]
  refine ⟨hi, hrange, ?_⟩
  rintro ⟨𝒞, h𝒞⟩
  have hbot : (⊥ : Fin 3 → unitInterval) ∈ 𝒞 := by
    rw [← FuzzyCovering.mem_carrier_iff, h𝒞, hrange]; rfl
  obtain ⟨y, hy⟩ := 𝒞.isNonNull_of_mem hbot
  exact lt_irrefl (0 : unitInterval) hy

/-- Refutation on `Fin 2` under both the set-theoretic reading (`C(U) ∪ {∅}` as a collection of
subsets of `U → [0, 1]`) and Chang fuzzy-topological readings. -/
theorem prop3_58_counterexample :
    let coveringSetFamily : Set (Set (Fin 2 → unitInterval)) :=
      {S : Set (Fin 2 → unitInterval) | S = ∅ ∨ ∃ 𝒞 : FuzzyCovering (Fin 2), 𝒞.carrier = S}
    let allCoveringElems : Set (Fin 2 → unitInterval) :=
      ⋃ 𝒞 : FuzzyCovering (Fin 2), 𝒞.carrier
    (Set.univ ∉ coveringSetFamily) ∧
      (∃ S₁ ∈ coveringSetFamily, ∃ S₂ ∈ coveringSetFamily, S₁ ∩ S₂ ∉ coveringSetFamily) ∧
      ((⊥ : Fin 2 → unitInterval) ∉ allCoveringElems) ∧
      (∃ A ∈ allCoveringElems, ∃ B ∈ allCoveringElems, A ⊓ B ∉ allCoveringElems) ∧
      (∃ 𝒞 : FuzzyCovering (Fin 2), (⊤ : Fin 2 → unitInterval) ∉ 𝒞.carrier ∪ {⊥} ∧
        ∃ A ∈ 𝒞.carrier ∪ {⊥}, ∃ B ∈ 𝒞.carrier ∪ {⊥}, A ⊔ B ∉ 𝒞.carrier ∪ {⊥}) := by
  dsimp only
  let 𝒞₀ : FuzzyCovering (Fin 2) := {
    carrier := {b0, b1}
    nonNull_mem := by
      rintro C (rfl | rfl)
      · exact ⟨0, zero_lt_one⟩
      · exact ⟨1, zero_lt_one⟩
    cover_pos := fun x ↦ by
      rcases fin2_eq x with rfl | rfl
      · exact lt_sSup_iff.mpr ⟨b0 0, ⟨b0, Or.inl rfl, rfl⟩, zero_lt_one⟩
      · exact lt_sSup_iff.mpr ⟨b1 1, ⟨b1, Or.inr rfl, rfl⟩, zero_lt_one⟩
  }
  have hbot_not_all : (⊥ : Fin 2 → unitInterval) ∉ ⋃ 𝒞 : FuzzyCovering (Fin 2), 𝒞.carrier := by
    simp only [Set.mem_iUnion]
    rintro ⟨𝒞, h𝒞⟩
    obtain ⟨y, hy⟩ := 𝒞.isNonNull_of_mem h𝒞
    exact lt_irrefl (0 : unitInterval) hy
  refine ⟨?_, ?_, hbot_not_all, ?_, ?_⟩
  · rintro (huniv | ⟨𝒞, h𝒞⟩)
    · exact Set.univ_nonempty.ne_empty huniv
    · have hbot : (⊥ : Fin 2 → unitInterval) ∈ 𝒞 := by
        rw [← FuzzyCovering.mem_carrier_iff, h𝒞]; exact Set.mem_univ _
      obtain ⟨y, hy⟩ := 𝒞.isNonNull_of_mem hbot
      exact lt_irrefl (0 : unitInterval) hy
  · refine ⟨𝒞₀.carrier, Or.inr ⟨𝒞₀, rfl⟩, exCovPair.carrier, Or.inr ⟨exCovPair, rfl⟩, ?_⟩
    have hinter : 𝒞₀.carrier ∩ exCovPair.carrier = {b0} := by
      ext C
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, 𝒞₀, exCovPair]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact False.elim (zero_ne_one (congrFun (h1.symm.trans h2) 1))
        · exact False.elim (zero_ne_one (congrFun (h1.symm.trans h2) 0))
        · exact False.elim (zero_ne_one (congrFun (h1.symm.trans h2) 0))
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [hinter]
    rintro (hemp | ⟨𝒞, h𝒞⟩)
    · exact (Set.singleton_ne_empty b0) hemp
    · obtain ⟨C, hC, hC1⟩ := 𝒞.exists_pos 1
      rw [← FuzzyCovering.mem_carrier_iff, h𝒞, Set.mem_singleton_iff] at hC
      subst hC
      exact lt_irrefl (0 : unitInterval) hC1
  · refine ⟨b0, Set.mem_iUnion.mpr ⟨𝒞₀, Or.inl rfl⟩,
      b1, Set.mem_iUnion.mpr ⟨𝒞₀, Or.inr rfl⟩, ?_⟩
    have hinf : b0 ⊓ b1 = (⊥ : Fin 2 → unitInterval) := by
      ext i
      rcases fin2_eq i with rfl | rfl
      · change min (1 : ℝ) 0 = 0; norm_num
      · change min (0 : ℝ) 1 = 0; norm_num
    rw [hinf]; exact hbot_not_all
  · refine ⟨𝒞₀, ?_, b0, Or.inl (Or.inl rfl), b1, Or.inl (Or.inr rfl), ?_⟩
    · rintro ((h0 | h1) | hbot)
      · exact zero_ne_one (congrFun h0.symm 1)
      · exact zero_ne_one (congrFun h1.symm 0)
      · exact zero_ne_one (congrFun hbot.symm 0)
    · have hsup : b0 ⊔ b1 = (⊤ : Fin 2 → unitInterval) := by
        ext i
        rcases fin2_eq i with rfl | rfl
        · change max (1 : ℝ) 0 = 1; norm_num
        · change max (0 : ℝ) 1 = 1; norm_num
      rw [hsup]
      rintro ((h0 | h1) | hbot)
      · exact zero_ne_one (congrFun h0.symm 1)
      · exact zero_ne_one (congrFun h1.symm 0)
      · exact zero_ne_one (congrFun hbot.symm 0)

end CoarseningAndLatticeErrata

/-!
### Roughness Measures (`main.tex:1700–1752`)

Formalizes Definitions 3.59–3.60 (with explicit division guards and automatic upper-approximation
positivity on finite non-null sets) and Example 3.61.
-/

section RoughnessMeasures

variable {U : Type*}

/-- Any non-null fuzzy set on a finite universe has strictly positive fuzzy cardinality. -/
lemma pos_fuzzyCard_of_isNonNull [Fintype U] {X : U → unitInterval} (hX : IsNonNullFuzzySet X) :
    0 < fuzzyCard X := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hx₀' : (0 : ℝ) < (X x₀ : ℝ) := hx₀
  exact hx₀'.trans_le (Finset.single_le_sum (fun x _ ↦ (X x).2.1) (Finset.mem_univ x₀))

/-- For a finite fuzzy covering `𝒞`, the upper approximation of any non-null fuzzy set `X` is
non-null. -/
theorem isNonNull_upperApprox (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    {X : U → unitInterval} (hX : IsNonNullFuzzySet X) :
    IsNonNullFuzzySet (upperApprox 𝒞 X) := by
  obtain ⟨x, hx⟩ := hX
  rcases (unitInterval.nonneg (lowerApprox 𝒞 X x)).eq_or_lt with hl0 | hlpos
  · refine ⟨x, (𝒞.pos_neighborhood_self hfin x).trans_le ?_⟩
    exact (neighborhood_le_upperApprox 𝒞 X hx (Subtype.ext hl0.symm)) x
  · exact ⟨x, hlpos.trans_le (lowerApprox_le_upperApprox 𝒞 X x)⟩

/-- For a finite fuzzy covering `𝒞` and non-null fuzzy set `X` on a finite universe,
`fuzzyCard (upperApprox 𝒞 X)` is strictly positive. -/
theorem pos_fuzzyCard_upperApprox [Fintype U] (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    {X : U → unitInterval} (hX : IsNonNullFuzzySet X) :
    0 < fuzzyCard (upperApprox 𝒞 X) :=
  pos_fuzzyCard_of_isNonNull (isNonNull_upperApprox 𝒞 hfin hX)

/-- Unit-interval bounds `0 ≤ roughnessMeasure 𝒞 X ≤ 1` under the explicit guard
`0 < fuzzyCard (upperApprox 𝒞 X)`. -/
theorem roughnessMeasure_bounds [Fintype U] (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (hpos : 0 < fuzzyCard (upperApprox 𝒞 X)) :
    0 ≤ roughnessMeasure 𝒞 X ∧ roughnessMeasure 𝒞 X ≤ 1 := by
  rw [roughnessMeasure_def]
  have hle : fuzzyCard (lowerApprox 𝒞 X) ≤ fuzzyCard (upperApprox 𝒞 X) :=
    fuzzyCard_mono (lowerApprox_le_upperApprox 𝒞 X)
  have hdiv_nonneg : 0 ≤ fuzzyCard (lowerApprox 𝒞 X) / fuzzyCard (upperApprox 𝒞 X) :=
    div_nonneg (fuzzyCard_nonneg _) hpos.le
  have hdiv_le : fuzzyCard (lowerApprox 𝒞 X) / fuzzyCard (upperApprox 𝒞 X) ≤ 1 :=
    (div_le_one hpos).mpr hle
  exact ⟨sub_nonneg.mpr hdiv_le, sub_le_self 1 hdiv_nonneg⟩

/-- Unit-interval bounds `0 ≤ roughnessMeasure 𝒞 X ≤ 1` whenever `𝒞.carrier.Finite` and
`IsNonNullFuzzySet X`. -/
theorem roughnessMeasure_bounds_of_isNonNull [Fintype U] (𝒞 : FuzzyCovering U)
    (hfin : 𝒞.carrier.Finite) {X : U → unitInterval} (hX : IsNonNullFuzzySet X) :
    0 ≤ roughnessMeasure 𝒞 X ∧ roughnessMeasure 𝒞 X ≤ 1 :=
  roughnessMeasure_bounds 𝒞 X (pos_fuzzyCard_upperApprox 𝒞 hfin hX)

/-- Membership characterization for `lowerAlphaCut`. -/
@[simp] lemma mem_lowerAlphaCut_iff {𝒞 : FuzzyCovering U} {X : U → unitInterval}
    {α : unitInterval} {x : U} :
    x ∈ lowerAlphaCut 𝒞 X α ↔ α < lowerApprox 𝒞 X x := Iff.rfl

/-- Membership characterization for `upperBetaCut`. -/
@[simp] lemma mem_upperBetaCut_iff {𝒞 : FuzzyCovering U} {X : U → unitInterval}
    {β : unitInterval} {x : U} :
    x ∈ upperBetaCut 𝒞 X β ↔ β < upperApprox 𝒞 X x := Iff.rfl

/-- Whenever `β ≤ α`, the strict `α`-cut of the lower approximation is contained in the strict
`β`-cut of the upper approximation. -/
theorem lowerAlphaCut_subset_upperBetaCut (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    {α β : unitInterval} (hβα : β ≤ α) :
    lowerAlphaCut 𝒞 X α ⊆ upperBetaCut 𝒞 X β :=
  fun _ hx ↦ hβα.trans_lt (hx.trans_le (lowerApprox_le_upperApprox 𝒞 X _))

/-- Unit-interval bounds `0 ≤ alphaBetaRoughness 𝒞 X α β ≤ 1` whenever `β ≤ α` and
`(upperBetaCut 𝒞 X β).Nonempty`. -/
theorem alphaBetaRoughness_bounds [Fintype U] (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    {α β : unitInterval} (hβα : β ≤ α) (hne : (upperBetaCut 𝒞 X β).Nonempty) :
    0 ≤ alphaBetaRoughness 𝒞 X α β ∧ alphaBetaRoughness 𝒞 X α β ≤ 1 := by
  classical
  rw [alphaBetaRoughness_def]
  let Sα := Finset.univ.filter fun x : U ↦ α < lowerApprox 𝒞 X x
  let Sβ := Finset.univ.filter fun x : U ↦ β < upperApprox 𝒞 X x
  have hsub : Sα ⊆ Sβ := by
    intro x hx
    simp only [Sα, Sβ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lowerAlphaCut_subset_upperBetaCut 𝒞 X hβα hx
  have hSβne : Sβ.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  have hpos : (0 : ℝ) < (Sβ.card : ℝ) := Nat.cast_pos.mpr hSβne.card_pos
  have hcard : (Sα.card : ℝ) ≤ (Sβ.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hdiv_nonneg : 0 ≤ (Sα.card : ℝ) / (Sβ.card : ℝ) := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hdiv_le : (Sα.card : ℝ) / (Sβ.card : ℝ) ≤ 1 := (div_le_one hpos).mpr hcard
  exact ⟨sub_nonneg.mpr hdiv_le, sub_le_self 1 hdiv_nonneg⟩

/-- Concrete roughness computation on `Fin 4`:
`roughnessMeasure exBaseCovering exTargetSet = 5 / 16` and
`alphaBetaRoughness exBaseCovering exTargetSet 0.4 0.2 = 2 / 3`. -/
theorem roughness_exBaseCovering :
    roughnessMeasure exBaseCovering exTargetSet = 5 / 16 ∧
      lowerAlphaCut exBaseCovering exTargetSet ⟨0.4, by norm_num, by norm_num⟩ = {2} ∧
      upperBetaCut exBaseCovering exTargetSet ⟨0.2, by norm_num, by norm_num⟩ = {1, 2, 3} ∧
      alphaBetaRoughness exBaseCovering exTargetSet
        ⟨0.4, by norm_num, by norm_num⟩ ⟨0.2, by norm_num, by norm_num⟩ = 2 / 3 := by
  have hcardLow : fuzzyCard (lowerApprox exBaseCovering exTargetSet) = 1.1 := by
    rw [lowerApprox_exBaseCovering_target, fuzzyCard_def, Fin.sum_univ_four]
    norm_num [exBaseC1, ui]
  have hcardUpp : fuzzyCard (upperApprox exBaseCovering exTargetSet) = 1.6 := by
    rw [upperApprox_exBaseCovering_target, fuzzyCard_def, Fin.sum_univ_four]
    change max (0.2 : ℝ) 0.1 + max (0.4 : ℝ) 0 + max (0.5 : ℝ) 0.4 + max (0 : ℝ) 0.5 = 1.6
    norm_num
  have hmu : roughnessMeasure exBaseCovering exTargetSet = 5 / 16 := by
    rw [roughnessMeasure_def, hcardLow, hcardUpp]; norm_num
  have hcutA : lowerAlphaCut exBaseCovering exTargetSet ⟨0.4, by norm_num, by norm_num⟩ = {2} := by
    ext x
    rw [mem_lowerAlphaCut_iff, lowerApprox_exBaseCovering_target, Set.mem_singleton_iff]
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ False.elim (by have h' : (0.4 : ℝ) < 0.2 := h; norm_num at h'),
        fun h ↦ by contradiction⟩
    · exact ⟨fun h ↦ False.elim (by have h' : (0.4 : ℝ) < 0.4 := h; norm_num at h'),
        fun h ↦ by contradiction⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by change (0.4 : ℝ) < 0.5; norm_num⟩
    · exact ⟨fun h ↦ False.elim (by have h' : (0.4 : ℝ) < 0 := h; norm_num at h'),
        fun h ↦ by contradiction⟩
  have hcutB :
      upperBetaCut exBaseCovering exTargetSet ⟨0.2, by norm_num, by norm_num⟩ = {1, 2, 3} := by
    ext x
    rw [mem_upperBetaCut_iff, upperApprox_exBaseCovering_target, Set.mem_insert_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ False.elim (by
        have h' : (0.2 : ℝ) < max (0.2 : ℝ) 0.1 := h; norm_num at h'),
        fun h ↦ by rcases h with h | h | h <;> contradiction⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by
        change (0.2 : ℝ) < max (0.4 : ℝ) 0; norm_num⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by
        change (0.2 : ℝ) < max (0.5 : ℝ) 0.4; norm_num⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ by
        change (0.2 : ℝ) < max (0 : ℝ) 0.5; norm_num⟩
  have halphaBeta : alphaBetaRoughness exBaseCovering exTargetSet
      ⟨0.4, by norm_num, by norm_num⟩ ⟨0.2, by norm_num, by norm_num⟩ = 2 / 3 := by
    classical
    rw [alphaBetaRoughness_def]
    have hfA : (Finset.univ.filter fun x : Fin 4 ↦
        (⟨0.4, by norm_num, by norm_num⟩ : unitInterval) <
          lowerApprox exBaseCovering exTargetSet x) = {2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hmem := Set.ext_iff.mp hcutA x
      rw [mem_lowerAlphaCut_iff, Set.mem_singleton_iff] at hmem
      exact hmem
    have hfB : (Finset.univ.filter fun x : Fin 4 ↦
        (⟨0.2, by norm_num, by norm_num⟩ : unitInterval) <
          upperApprox exBaseCovering exTargetSet x) = {1, 2, 3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hmem := Set.ext_iff.mp hcutB x
      rw [mem_upperBetaCut_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at hmem
      exact hmem
    rw [hfA, hfB]
    norm_num
  exact ⟨hmu, hcutA, hcutB, halphaBeta⟩

end RoughnessMeasures

end Papers.arxiv_1204_0072

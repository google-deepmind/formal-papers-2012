module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangming Lang, Qingguo Li, Lankun Guo,
   "Generalized fuzzy rough sets based on fuzzy coverings", arXiv:1204.0072 (v1),
   https://arxiv.org/abs/1204.0072. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1204_0072.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Fuzzy Covering Neighborhoods, Approximations, and Fuzzy Subcoverings

This module formalizes Sections 3.1 and 3.2 of `arXiv:1204.0072v1` (*Generalized fuzzy rough
sets based on fuzzy coverings*, by Guangming Lang, Qingguo Li, and Lankun Guo;
`main.tex`), establishing the properties of neighborhood operators,
lower and upper fuzzy covering approximations, and fuzzy subcoverings:

1. **Neighborhood properties (Section 3.1)**: monotonicity and symmetry conditions for single- and
   family-covering neighborhoods (`neighborhood_le_of_pos`, `neighborhood_eq_of_pos`,
   `familyNeighborhood_le_of_pos`, `familyNeighborhood_eq_of_pos`), together with minimality and
   self-reproduction of neighborhoods inside `inducedCovering` and `familyInducedCovering`.
2. **Basic approximation properties (Proposition 3.9, Proposition 3.10, Example 3.11)**: all
   eight positive properties of `lowerApprox` and `upperApprox` (note that Proposition 3.9(3),
   `lowerApprox_le` and `lowerApprox_le_upperApprox`, is already proven in
   `Papers/arxiv_1204_0072/Basic.lean`) and explicit finite counterexamples for all eight failed
   general identities.
3. **Definability and covering comparisons (Propositions 3.12, 3.14; Theorems 3.16, 3.18, 3.19;
   Examples 3.13, 3.15, 3.17)**: characterization of `lowerApprox 𝒞 X = X` via
   `IsUnionOfCovering`, failure of converses, intersection-union decomposition under meet
   distributivity, non-comparability with `inducedCovering`, neighborhood lower bound for
   `upperApprox`, dominance of `lowerApprox` over `upperApprox`, and generation of `lowerApprox`
   by covering members.
4. **Fuzzy subcoverings (Section 3.2: Theorem 3.21, Example 3.22, Proposition 3.23)**: upper-bound
   inclusion `upperApprox 𝒞 X ≤ sInf {sSup S | S ∈ fuzzySubcoverings 𝒞 X}`, sharpness on `Fin 4`,
   and invariance under deleting `𝒞.carrier` when `2 ≤ (fuzzySubcoverings 𝒞 X).ncard`.

## Main declarations

- `Papers.arxiv_1204_0072.neighborhood_le_of_pos`,
  `Papers.arxiv_1204_0072.neighborhood_eq_of_pos`,
  `Papers.arxiv_1204_0072.familyNeighborhood_le_of_pos`,
  `Papers.arxiv_1204_0072.familyNeighborhood_eq_of_pos`
- `Papers.arxiv_1204_0072.lowerApprox_bot`, `Papers.arxiv_1204_0072.upperApprox_bot`,
  `Papers.arxiv_1204_0072.upperApprox_sup_le`, `Papers.arxiv_1204_0072.lowerApprox_mono`,
  `Papers.arxiv_1204_0072.upperApprox_mono`, `Papers.arxiv_1204_0072.lowerApprox_mem`,
  `Papers.arxiv_1204_0072.upperApprox_mem`, `Papers.arxiv_1204_0072.lowerApprox_lowerApprox`,
  `Papers.arxiv_1204_0072.upperApprox_upperApprox`,
  `Papers.arxiv_1204_0072.upperApprox_lowerApprox`
- `Papers.arxiv_1204_0072.lowerApprox_eq_iff_isUnionOfCovering`,
  `Papers.arxiv_1204_0072.inter_union_of_lowerApprox_inf`,
  `Papers.arxiv_1204_0072.iSup_neighborhood_le_upperApprox`,
  `Papers.arxiv_1204_0072.upperApprox_eq_of_lowerApprox_eq`,
  `Papers.arxiv_1204_0072.lowerApprox_eq_iff_lowerApprox_mem_eq`
- `Papers.arxiv_1204_0072.upperApprox_le_sInf_subcoverings`,
  `Papers.arxiv_1204_0072.sInf_subcoverings_sdiff_self`

## Source correspondence

Propositions 3.2, 3.3, 3.9, 3.10, 3.12, 3.14, 3.23; Theorems 3.16, 3.18, 3.19, 3.21; and Examples
3.11, 3.13, 3.15, 3.17, and 3.22 of `main.tex` (`arXiv:1204.0072v1`).
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section NeighborhoodProperties

variable {U : Type*}

/-- If `0 < 𝒞.neighborhood x y`, then `𝒞.neighborhood y ≤ 𝒞.neighborhood x`. -/
theorem neighborhood_le_of_pos (𝒞 : FuzzyCovering U) {x y : U} (hxy : 0 < 𝒞.neighborhood x y) :
    𝒞.neighborhood y ≤ 𝒞.neighborhood x :=
  FuzzyCovering.le_neighborhood_iff.mpr fun _ hC hx ↦
    𝒞.neighborhood_le_of_mem_of_pos hC (hxy.trans_le (𝒞.neighborhood_le_of_mem_of_pos hC hx y))

/-- If `0 < 𝒞.neighborhood x y` and `0 < 𝒞.neighborhood y x`, then
`𝒞.neighborhood y = 𝒞.neighborhood x`. -/
theorem neighborhood_eq_of_pos (𝒞 : FuzzyCovering U) {x y : U}
    (hxy : 0 < 𝒞.neighborhood x y) (hyx : 0 < 𝒞.neighborhood y x) :
    𝒞.neighborhood y = 𝒞.neighborhood x :=
  le_antisymm (neighborhood_le_of_pos 𝒞 hxy) (neighborhood_le_of_pos 𝒞 hyx)

/-- Minimality of `𝒞.neighborhood x` among members of `𝒞.inducedCovering` positive at `x`. -/
theorem neighborhood_le_of_mem_inducedCovering_of_pos (𝒞 : FuzzyCovering U)
    (hfin : 𝒞.carrier.Finite) {x : U} {A : U → unitInterval}
    (hA : A ∈ 𝒞.inducedCovering hfin) (hx : 0 < A x) : 𝒞.neighborhood x ≤ A := by
  obtain ⟨y, rfl⟩ := (FuzzyCovering.mem_inducedCovering_iff 𝒞 hfin).mp hA
  exact neighborhood_le_of_pos 𝒞 hx

/-- The neighborhood of `x` in the induced fuzzy covering `𝒞.inducedCovering hfin` agrees with
`𝒞.neighborhood x`. -/
theorem inducedCovering_neighborhood (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) (x : U) :
    (𝒞.inducedCovering hfin).neighborhood x = 𝒞.neighborhood x := by
  refine le_antisymm ?_ ?_
  · exact (𝒞.inducedCovering hfin).neighborhood_le_of_mem_of_pos
      ((FuzzyCovering.mem_inducedCovering_iff 𝒞 hfin).mpr ⟨x, rfl⟩)
      (𝒞.pos_neighborhood_self hfin x)
  · exact FuzzyCovering.le_neighborhood_iff.mpr fun A hA hx ↦
      neighborhood_le_of_mem_inducedCovering_of_pos 𝒞 hfin hA hx

/-- Every element of `𝒞.inducedCovering hfin` is irreducible, so `𝒞.inducedCovering hfin` is an
irreducible fuzzy covering. -/
theorem isIrreducibleCovering_inducedCovering (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    IsIrreducibleCovering (𝒞.inducedCovering hfin) := by
  rw [isIrreducibleCovering_iff]
  rintro A hA
  rw [isIrreducibleElem_iff, isReducibleElem_iff]
  refine ⟨hA, fun ⟨_, S, hS, hAsup⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (FuzzyCovering.mem_inducedCovering_iff 𝒞 hfin).mp hA
  have hx : 0 < (sSup S) x := hAsup ▸ 𝒞.pos_neighborhood_self hfin x
  rw [sSup_apply, lt_iSup_iff] at hx
  obtain ⟨⟨B, hBS⟩, hBx⟩ := hx
  have hBmem := hS hBS
  have hle1 : B ≤ 𝒞.neighborhood x := hAsup ▸ le_sSup hBS
  have hle2 : 𝒞.neighborhood x ≤ B :=
    neighborhood_le_of_mem_inducedCovering_of_pos 𝒞 hfin hBmem.1 hBx
  exact hBmem.2 (le_antisymm hle1 hle2)

/-- Embedding the induced covering of a finite classical covering `𝒞` agrees with taking the
induced fuzzy covering of `𝒞.toFuzzyCovering`. -/
theorem toFuzzyCovering_inducedCovering (𝒞 : ClassicalCovering U) (hfin : 𝒞.carrier.Finite) :
    𝒞.inducedCovering.toFuzzyCovering = 𝒞.toFuzzyCovering.inducedCovering (hfin.image _) := by
  refine FuzzyCovering.ext ?_
  ext A
  rw [FuzzyCovering.mem_carrier_iff, ClassicalCovering.mem_toFuzzyCovering_iff,
    FuzzyCovering.mem_carrier_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨x, rfl⟩ := ClassicalCovering.mem_inducedCovering_iff.mp hS
    exact (FuzzyCovering.mem_inducedCovering_iff _ _).mpr
      ⟨x, ClassicalCovering.toFuzzyCovering_neighborhood 𝒞 x⟩
  · intro hA
    obtain ⟨x, rfl⟩ := (FuzzyCovering.mem_inducedCovering_iff _ _).mp hA
    exact ⟨𝒞.neighborhood x, ClassicalCovering.mem_inducedCovering_iff.mpr ⟨x, rfl⟩,
      (ClassicalCovering.toFuzzyCovering_neighborhood 𝒞 x).symm⟩

/-- If `0 < familyNeighborhood Δ x y`, then `familyNeighborhood Δ y ≤ familyNeighborhood Δ x`. -/
theorem familyNeighborhood_le_of_pos (Δ : Set (FuzzyCovering U)) {x y : U}
    (hxy : 0 < familyNeighborhood Δ x y) :
    familyNeighborhood Δ y ≤ familyNeighborhood Δ x := by
  refine le_familyNeighborhood_iff.mpr fun 𝒞 h𝒞 ↦ ?_
  have h𝒞xy : 0 < 𝒞.neighborhood x y :=
    hxy.trans_le (familyNeighborhood_le_of_mem h𝒞 x y)
  exact (familyNeighborhood_le_of_mem h𝒞 y).trans (neighborhood_le_of_pos 𝒞 h𝒞xy)

/-- If `0 < familyNeighborhood Δ x y` and `0 < familyNeighborhood Δ y x`, then
`familyNeighborhood Δ y = familyNeighborhood Δ x`. -/
theorem familyNeighborhood_eq_of_pos (Δ : Set (FuzzyCovering U)) {x y : U}
    (hxy : 0 < familyNeighborhood Δ x y) (hyx : 0 < familyNeighborhood Δ y x) :
    familyNeighborhood Δ y = familyNeighborhood Δ x :=
  le_antisymm (familyNeighborhood_le_of_pos Δ hxy) (familyNeighborhood_le_of_pos Δ hyx)

/-- Minimality of `familyNeighborhood Δ x` among members of `familyInducedCovering Δ hΔ hfin`
positive at `x`. -/
theorem familyNeighborhood_le_of_mem_familyInducedCovering_of_pos (Δ : Set (FuzzyCovering U))
    (hΔ : Δ.Finite) (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) {x : U} {A : U → unitInterval}
    (hA : A ∈ familyInducedCovering Δ hΔ hfin) (hx : 0 < A x) :
    familyNeighborhood Δ x ≤ A := by
  obtain ⟨y, rfl⟩ := (mem_familyInducedCovering_iff hΔ hfin).mp hA
  exact familyNeighborhood_le_of_pos Δ hx

/-- The neighborhood of `x` in `familyInducedCovering Δ hΔ hfin` equals
`familyNeighborhood Δ x`. -/
theorem familyInducedCovering_neighborhood (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (x : U) :
    (familyInducedCovering Δ hΔ hfin).neighborhood x = familyNeighborhood Δ x := by
  refine le_antisymm ?_ ?_
  · exact (familyInducedCovering Δ hΔ hfin).neighborhood_le_of_mem_of_pos
      ((mem_familyInducedCovering_iff hΔ hfin).mpr ⟨x, rfl⟩)
      (pos_familyNeighborhood_self Δ hΔ hfin x)
  · exact FuzzyCovering.le_neighborhood_iff.mpr fun A hA hx ↦
      familyNeighborhood_le_of_mem_familyInducedCovering_of_pos Δ hΔ hfin hA hx

/-- Every element of `familyInducedCovering Δ hΔ hfin` is irreducible. -/
theorem isIrreducibleCovering_familyInducedCovering (Δ : Set (FuzzyCovering U)) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) :
    IsIrreducibleCovering (familyInducedCovering Δ hΔ hfin) := by
  rw [isIrreducibleCovering_iff]
  rintro A hA
  rw [isIrreducibleElem_iff, isReducibleElem_iff]
  refine ⟨hA, fun ⟨_, S, hS, hAsup⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (mem_familyInducedCovering_iff hΔ hfin).mp hA
  have hx : 0 < (sSup S) x := hAsup ▸ pos_familyNeighborhood_self Δ hΔ hfin x
  rw [sSup_apply, lt_iSup_iff] at hx
  obtain ⟨⟨B, hBS⟩, hBx⟩ := hx
  have hBmem := hS hBS
  have hle1 : B ≤ familyNeighborhood Δ x := hAsup ▸ le_sSup hBS
  have hle2 : familyNeighborhood Δ x ≤ B :=
    familyNeighborhood_le_of_mem_familyInducedCovering_of_pos Δ hΔ hfin hBmem.1 hBx
  exact hBmem.2 (le_antisymm hle1 hle2)

end NeighborhoodProperties

section ApproximationProperties

variable {U : Type*}

/-- Lower approximation of the empty fuzzy set `⊥` is `⊥`. -/
@[simp] theorem lowerApprox_bot (𝒞 : FuzzyCovering U) : lowerApprox 𝒞 ⊥ = ⊥ :=
  le_antisymm (lowerApprox_le 𝒞 ⊥) bot_le

/-- Upper approximation of the empty fuzzy set `⊥` is `⊥`. -/
@[simp] theorem upperApprox_bot (𝒞 : FuzzyCovering U) : upperApprox 𝒞 ⊥ = ⊥ :=
  le_antisymm
    (upperApprox_le_iff.mpr ⟨fun _ hx _ ↦ (lt_irrefl (0 : unitInterval) hx).elim,
      lowerApprox_le 𝒞 ⊥⟩)
    bot_le

/-- Lower approximation of the universal fuzzy set `⊤` is contained in `⊤`. -/
theorem lowerApprox_le_top (𝒞 : FuzzyCovering U) : lowerApprox 𝒞 ⊤ ≤ ⊤ := le_top

/-- Upper approximation of the universal fuzzy set `⊤` is contained in `⊤`. -/
theorem upperApprox_le_top (𝒞 : FuzzyCovering U) : upperApprox 𝒞 ⊤ ≤ ⊤ := le_top

/-- Monotonicity of `lowerApprox`. -/
theorem lowerApprox_mono (𝒞 : FuzzyCovering U) {X Y : U → unitInterval} (hXY : X ≤ Y) :
    lowerApprox 𝒞 X ≤ lowerApprox 𝒞 Y :=
  lowerApprox_le_iff.mpr fun _ hC hCX ↦ le_lowerApprox_of_mem_of_le hC (hCX.trans hXY)

/-- Monotonicity of `upperApprox`. -/
theorem upperApprox_mono (𝒞 : FuzzyCovering U) {X Y : U → unitInterval} (hXY : X ≤ Y) :
    upperApprox 𝒞 X ≤ upperApprox 𝒞 Y := by
  refine upperApprox_le_iff.mpr
    ⟨fun x hx _ ↦ ?_, (lowerApprox_mono 𝒞 hXY).trans (lowerApprox_le_upperApprox 𝒞 Y)⟩
  have hy : 0 < Y x := hx.trans_le (hXY x)
  rcases eq_or_lt_of_le (bot_le : (0 : unitInterval) ≤ lowerApprox 𝒞 Y x) with h0 | hpos
  · exact neighborhood_le_upperApprox 𝒞 Y hy h0.symm
  · rw [lowerApprox_apply, lt_sSup_iff] at hpos
    obtain ⟨v, ⟨C, ⟨hC, hCY⟩, rfl⟩, hv⟩ := hpos
    exact (𝒞.neighborhood_le_of_mem_of_pos hC hv).trans
      ((le_lowerApprox_of_mem_of_le hC hCY).trans (lowerApprox_le_upperApprox 𝒞 Y))

/-- Subadditivity inequality `upperApprox 𝒞 X ⊔ upperApprox 𝒞 Y ≤ upperApprox 𝒞 (X ⊔ Y)`. -/
theorem upperApprox_sup_le (𝒞 : FuzzyCovering U) (X Y : U → unitInterval) :
    upperApprox 𝒞 X ⊔ upperApprox 𝒞 Y ≤ upperApprox 𝒞 (X ⊔ Y) :=
  sup_le (upperApprox_mono 𝒞 le_sup_left) (upperApprox_mono 𝒞 le_sup_right)

/-- Every covering member `C ∈ 𝒞` is fixed by `lowerApprox 𝒞`. -/
theorem lowerApprox_mem (𝒞 : FuzzyCovering U) {C : U → unitInterval} (hC : C ∈ 𝒞) :
    lowerApprox 𝒞 C = C :=
  le_antisymm (lowerApprox_le 𝒞 C) (le_lowerApprox_of_mem_of_le hC le_rfl)

/-- Every covering member `C ∈ 𝒞` is fixed by `upperApprox 𝒞`. -/
theorem upperApprox_mem (𝒞 : FuzzyCovering U) {C : U → unitInterval} (hC : C ∈ 𝒞) :
    upperApprox 𝒞 C = C :=
  le_antisymm
    (upperApprox_le_iff.mpr
      ⟨fun _ hx _ ↦ 𝒞.neighborhood_le_of_mem_of_pos hC hx, lowerApprox_le 𝒞 C⟩)
    ((lowerApprox_mem 𝒞 hC).symm.le.trans (lowerApprox_le_upperApprox 𝒞 C))

/-- Idempotence of `lowerApprox`. -/
@[simp] theorem lowerApprox_lowerApprox (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞 (lowerApprox 𝒞 X) = lowerApprox 𝒞 X :=
  le_antisymm (lowerApprox_le 𝒞 _)
    (lowerApprox_le_iff.mpr fun _ hC hCX ↦
      le_lowerApprox_of_mem_of_le hC (le_lowerApprox_of_mem_of_le hC hCX))

/-- Decreasing inclusion `upperApprox 𝒞 (upperApprox 𝒞 X) ≤ upperApprox 𝒞 X` without assuming
finiteness of `𝒞`. -/
theorem upperApprox_upperApprox_le (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    upperApprox 𝒞 (upperApprox 𝒞 X) ≤ upperApprox 𝒞 X := by
  refine upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, lowerApprox_le 𝒞 _⟩
  rw [upperApprox_apply, lt_max_iff] at hx
  rcases hx with hsup | hlow
  · rw [lt_sSup_iff] at hsup
    obtain ⟨v, ⟨A, ⟨y, hy, hly, rfl⟩, rfl⟩, hv⟩ := hsup
    exact (neighborhood_le_of_pos 𝒞 hv).trans (neighborhood_le_upperApprox 𝒞 X hy hly)
  · have hle : lowerApprox 𝒞 X ≤ lowerApprox 𝒞 (upperApprox 𝒞 X) := by
      rw [← lowerApprox_lowerApprox 𝒞 X]
      exact lowerApprox_mono 𝒞 (lowerApprox_le_upperApprox 𝒞 X)
    exact (lt_irrefl (0 : unitInterval) (hlx ▸ (hlow.trans_le (hle x)))).elim

/-- Idempotence of `upperApprox` for finite fuzzy coverings. -/
@[simp] theorem upperApprox_upperApprox (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    (X : U → unitInterval) : upperApprox 𝒞 (upperApprox 𝒞 X) = upperApprox 𝒞 X := by
  refine le_antisymm (upperApprox_upperApprox_le 𝒞 X) ?_
  refine upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, ?_⟩
  · have hpos : 0 < upperApprox 𝒞 X x :=
      (𝒞.pos_neighborhood_self hfin x).trans_le (neighborhood_le_upperApprox 𝒞 X hx hlx x)
    rcases eq_or_lt_of_le (bot_le : (0 : unitInterval) ≤ lowerApprox 𝒞 (upperApprox 𝒞 X) x) with
      h0 | hlt
    · exact neighborhood_le_upperApprox 𝒞 (upperApprox 𝒞 X) hpos h0.symm
    · rw [lowerApprox_apply, lt_sSup_iff] at hlt
      obtain ⟨v, ⟨C, ⟨hC, hCU⟩, rfl⟩, hv⟩ := hlt
      exact (𝒞.neighborhood_le_of_mem_of_pos hC hv).trans
        ((le_lowerApprox_of_mem_of_le hC hCU).trans (lowerApprox_le_upperApprox 𝒞 _))
  · calc
      lowerApprox 𝒞 X = lowerApprox 𝒞 (lowerApprox 𝒞 X) := (lowerApprox_lowerApprox 𝒞 X).symm
      _ ≤ lowerApprox 𝒞 (upperApprox 𝒞 X) :=
        lowerApprox_mono 𝒞 (lowerApprox_le_upperApprox 𝒞 X)
      _ ≤ upperApprox 𝒞 (upperApprox 𝒞 X) := lowerApprox_le_upperApprox 𝒞 _

/-- Fixed-point identity `upperApprox 𝒞 (lowerApprox 𝒞 X) = lowerApprox 𝒞 X`. -/
@[simp] theorem upperApprox_lowerApprox (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    upperApprox 𝒞 (lowerApprox 𝒞 X) = lowerApprox 𝒞 X :=
  le_antisymm
    (upperApprox_le_iff.mpr
      ⟨fun _ hx hlx ↦ (lt_irrefl (0 : unitInterval) (by
        rw [lowerApprox_lowerApprox] at hlx
        exact hlx ▸ hx)).elim,
      lowerApprox_le 𝒞 _⟩)
    ((lowerApprox_lowerApprox 𝒞 X).symm.le.trans (lowerApprox_le_upperApprox 𝒞 _))

/-- Inclusion `lowerApprox 𝒞 (upperApprox 𝒞 X) ≤ upperApprox 𝒞 X`. -/
theorem lowerApprox_upperApprox_le (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞 (upperApprox 𝒞 X) ≤ upperApprox 𝒞 X :=
  lowerApprox_le 𝒞 (upperApprox 𝒞 X)

section FiniteWitnessHelpers

private lemma abs_le {a b : unitInterval} (hle : a ≤ b) (hlt : (b : ℝ) < (a : ℝ)) : False :=
  hlt.not_ge hle

private lemma abs_pos_eq_zero {a : unitInterval} (hz : a = 0) (hp : (0 : ℝ) < a) : False :=
  hp.ne' (congrArg Subtype.val hz)

private noncomputable def u01 : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
private noncomputable def u02 : unitInterval := ⟨2 / 10, by norm_num, by norm_num⟩
private noncomputable def u03 : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
private noncomputable def u04 : unitInterval := ⟨4 / 10, by norm_num, by norm_num⟩
private noncomputable def u05 : unitInterval := ⟨5 / 10, by norm_num, by norm_num⟩
private noncomputable def u06 : unitInterval := ⟨6 / 10, by norm_num, by norm_num⟩

@[simp] private lemma u01_coe : (u01 : ℝ) = 1 / 10 := rfl
@[simp] private lemma u02_coe : (u02 : ℝ) = 2 / 10 := rfl
@[simp] private lemma u03_coe : (u03 : ℝ) = 3 / 10 := rfl
@[simp] private lemma u04_coe : (u04 : ℝ) = 4 / 10 := rfl
@[simp] private lemma u05_coe : (u05 : ℝ) = 5 / 10 := rfl
@[simp] private lemma u06_coe : (u06 : ℝ) = 6 / 10 := rfl

private lemma u01_pos : (0 : unitInterval) < u01 := by change (0 : ℝ) < 1 / 10; norm_num
private lemma u02_pos : (0 : unitInterval) < u02 := by change (0 : ℝ) < 2 / 10; norm_num
private lemma u03_pos : (0 : unitInterval) < u03 := by change (0 : ℝ) < 3 / 10; norm_num
private lemma u04_pos : (0 : unitInterval) < u04 := by change (0 : ℝ) < 4 / 10; norm_num
private lemma u05_pos : (0 : unitInterval) < u05 := by change (0 : ℝ) < 5 / 10; norm_num

private def fn3 (a b c : unitInterval) : Fin 3 → unitInterval
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] private lemma fn3_0 (a b c : unitInterval) : fn3 a b c 0 = a := rfl
@[simp] private lemma fn3_1 (a b c : unitInterval) : fn3 a b c 1 = b := rfl
@[simp] private lemma fn3_2 (a b c : unitInterval) : fn3 a b c 2 = c := rfl

private def fn4 (a b c d : unitInterval) : Fin 4 → unitInterval
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

@[simp] private lemma fn4_0 (a b c d : unitInterval) : fn4 a b c d 0 = a := rfl
@[simp] private lemma fn4_1 (a b c d : unitInterval) : fn4 a b c d 1 = b := rfl
@[simp] private lemma fn4_2 (a b c d : unitInterval) : fn4 a b c d 2 = c := rfl
@[simp] private lemma fn4_3 (a b c d : unitInterval) : fn4 a b c d 3 = d := rfl

private lemma fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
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

private def ex310C1 : Fin 3 → unitInterval := fn3 1 1 0
private def ex310C2 : Fin 3 → unitInterval := fn3 0 1 1

private def ex310Covering : FuzzyCovering (Fin 3) where
  carrier := {ex310C1, ex310C2}
  nonNull_mem := by
    rintro C (rfl | rfl)
    · exact ⟨0, by simp [ex310C1]⟩
    · exact ⟨2, by simp [ex310C2]⟩
  cover_pos x := by
    fin_cases x
    · exact lt_sSup_iff.mpr ⟨1, ⟨ex310C1, Set.mem_insert _ _, rfl⟩, zero_lt_one⟩
    · exact lt_sSup_iff.mpr ⟨1, ⟨ex310C1, Set.mem_insert _ _, rfl⟩, zero_lt_one⟩
    · exact lt_sSup_iff.mpr ⟨1, ⟨ex310C2, Set.mem_insert_of_mem _ rfl, rfl⟩, zero_lt_one⟩

private lemma mem_ex310Covering_iff {C : Fin 3 → unitInterval} :
    C ∈ ex310Covering ↔ C = ex310C1 ∨ C = ex310C2 := by
  rw [← FuzzyCovering.mem_carrier_iff]; rfl

private lemma ex310_lower_inf : lowerApprox ex310Covering (ex310C1 ⊓ ex310C2) = ⊥ := by
  refine le_antisymm (lowerApprox_le_iff.mpr ?_) bot_le
  rintro C hC hCle
  rcases mem_ex310Covering_iff.mp hC with rfl | rfl
  · have h0 := hCle 0; simp [ex310C1, ex310C2] at h0
  · have h2 := hCle 2; simp [ex310C1, ex310C2] at h2

private lemma ex310_lower_pt0 : lowerApprox ex310Covering (fn3 1 0 0) = ⊥ := by
  refine le_antisymm (lowerApprox_le_iff.mpr ?_) bot_le
  rintro C hC hCle
  rcases mem_ex310Covering_iff.mp hC with rfl | rfl
  · have h1 := hCle 1; simp [ex310C1] at h1
  · have h1 := hCle 1; simp [ex310C2] at h1

private lemma ex310_nhbd_0 : ex310Covering.neighborhood 0 = ex310C1 := by
  refine le_antisymm
    (ex310Covering.neighborhood_le_of_mem_of_pos
      (mem_ex310Covering_iff.mpr (Or.inl rfl)) (by simp [ex310C1]))
    (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  rintro C hC hCx
  rcases mem_ex310Covering_iff.mp hC with rfl | rfl
  · exact le_rfl
  · simp [ex310C2] at hCx

private lemma ex310_nhbd_2 : ex310Covering.neighborhood 2 = ex310C2 := by
  refine le_antisymm
    (ex310Covering.neighborhood_le_of_mem_of_pos
      (mem_ex310Covering_iff.mpr (Or.inr rfl)) (by simp [ex310C2]))
    (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  rintro C hC hCx
  rcases mem_ex310Covering_iff.mp hC with rfl | rfl
  · simp [ex310C1] at hCx
  · exact le_rfl

private lemma ex310_upper_pt0 : upperApprox ex310Covering (fn3 1 0 0) = ex310C1 := by
  refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x hx _ ↦ ?_,
      ex310_lower_pt0.le.trans bot_le⟩) ?_
  · fin_cases x
    · exact ex310_nhbd_0.le
    · simp at hx
    · simp at hx
  · rw [← ex310_nhbd_0]
    exact neighborhood_le_upperApprox ex310Covering (fn3 1 0 0) (by simp)
      (by rw [ex310_lower_pt0]; rfl)

private lemma ex310_lower_compl_C1 : lowerApprox ex310Covering (fuzzyCompl ex310C1) = ⊥ := by
  refine le_antisymm (lowerApprox_le_iff.mpr ?_) bot_le
  rintro C hC hCle
  rcases mem_ex310Covering_iff.mp hC with rfl | rfl
  · have h0 := hCle 0; simp [ex310C1, fuzzyCompl_apply] at h0
  · have h1 := hCle 1; simp [ex310C1, ex310C2, fuzzyCompl_apply] at h1

end FiniteWitnessHelpers

/-- Meet distributivity `lowerApprox 𝒞 (X ⊓ Y) = lowerApprox 𝒞 X ⊓ lowerApprox 𝒞 Y` fails in
general. -/
theorem not_lowerApprox_inf_general :
    ∃ (𝒞 : FuzzyCovering (Fin 3)) (X Y : Fin 3 → unitInterval),
      lowerApprox 𝒞 (X ⊓ Y) ≠ lowerApprox 𝒞 X ⊓ lowerApprox 𝒞 Y := by
  refine ⟨ex310Covering, ex310C1, ex310C2, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  rw [ex310_lower_inf,
    lowerApprox_mem ex310Covering (mem_ex310Covering_iff.mpr (Or.inl rfl)),
    lowerApprox_mem ex310Covering (mem_ex310Covering_iff.mpr (Or.inr rfl))] at h1
  simp only [Pi.bot_apply, Pi.inf_apply, ex310C1, ex310C2, fn3_1, min_self] at h1
  exact zero_ne_one h1

/-- Complement duality `lowerApprox 𝒞 (fuzzyCompl X) = fuzzyCompl (upperApprox 𝒞 X)` fails in
general. -/
theorem not_lowerApprox_fuzzyCompl_general :
    ∃ (𝒞 : FuzzyCovering (Fin 3)) (X : Fin 3 → unitInterval),
      lowerApprox 𝒞 (fuzzyCompl X) ≠ fuzzyCompl (upperApprox 𝒞 X) := by
  refine ⟨ex310Covering, fn3 1 0 0, fun h ↦ ?_⟩
  have hcompl : fuzzyCompl (fn3 1 0 0) = ex310C2 := by
    ext x; fin_cases x <;> simp [fuzzyCompl_apply, ex310C2]
  rw [hcompl, lowerApprox_mem ex310Covering (mem_ex310Covering_iff.mpr (Or.inr rfl)),
    ex310_upper_pt0] at h
  have h1 := congrFun h 1
  simp [ex310C1, ex310C2, fuzzyCompl_apply] at h1

/-- Complement duality `upperApprox 𝒞 (fuzzyCompl X) = fuzzyCompl (lowerApprox 𝒞 X)` fails in
general. -/
theorem not_upperApprox_fuzzyCompl_general :
    ∃ (𝒞 : FuzzyCovering (Fin 3)) (X : Fin 3 → unitInterval),
      upperApprox 𝒞 (fuzzyCompl X) ≠ fuzzyCompl (lowerApprox 𝒞 X) := by
  refine ⟨ex310Covering, fn3 1 0 0, fun h ↦ ?_⟩
  have hcompl : fuzzyCompl (fn3 1 0 0) = ex310C2 := by
    ext x; fin_cases x <;> simp [fuzzyCompl_apply, ex310C2]
  rw [hcompl, upperApprox_mem ex310Covering (mem_ex310Covering_iff.mpr (Or.inr rfl)),
    ex310_lower_pt0, fuzzyCompl_bot] at h
  have h0 := congrFun h 0
  simp only [ex310C2, fn3_0, Pi.top_apply] at h0
  exact zero_ne_one h0

/-- Identity `lowerApprox 𝒞 (fuzzyCompl (lowerApprox 𝒞 X)) = fuzzyCompl (lowerApprox 𝒞 X)` fails
in general. -/
theorem not_lowerApprox_fuzzyCompl_lowerApprox_general :
    ∃ (𝒞 : FuzzyCovering (Fin 3)) (X : Fin 3 → unitInterval),
      lowerApprox 𝒞 (fuzzyCompl (lowerApprox 𝒞 X)) ≠ fuzzyCompl (lowerApprox 𝒞 X) := by
  refine ⟨ex310Covering, ex310C1, fun h ↦ ?_⟩
  rw [lowerApprox_mem ex310Covering (mem_ex310Covering_iff.mpr (Or.inl rfl)),
    ex310_lower_compl_C1] at h
  have h2 : ((⊥ : Fin 3 → unitInterval) 2 : ℝ) = (fuzzyCompl ex310C1 2 : ℝ) :=
    congrArg Subtype.val (congrFun h 2)
  change (0 : ℝ) = 1 - (0 : ℝ) at h2
  norm_num at h2

/-- Identity `upperApprox 𝒞 (fuzzyCompl (upperApprox 𝒞 X)) = fuzzyCompl (upperApprox 𝒞 X)` fails
in general. -/
theorem not_upperApprox_fuzzyCompl_upperApprox_general :
    ∃ (𝒞 : FuzzyCovering (Fin 3)) (X : Fin 3 → unitInterval),
      upperApprox 𝒞 (fuzzyCompl (upperApprox 𝒞 X)) ≠ fuzzyCompl (upperApprox 𝒞 X) := by
  refine ⟨ex310Covering, ex310C1, fun h ↦ ?_⟩
  rw [upperApprox_mem ex310Covering (mem_ex310Covering_iff.mpr (Or.inl rfl))] at h
  have hle : ex310C2 ≤ upperApprox ex310Covering (fuzzyCompl ex310C1) := by
    rw [← ex310_nhbd_2]
    exact neighborhood_le_upperApprox ex310Covering (fuzzyCompl ex310C1)
      (by simp [ex310C1, fuzzyCompl_apply]) (by rw [ex310_lower_compl_C1]; rfl)
  have h1 := (h ▸ hle) 1
  simp [ex310C1, ex310C2, fuzzyCompl_apply] at h1

section Example311Helpers

private noncomputable def ex311C13 : Fin 4 → unitInterval := fn4 u03 0 0 0
private noncomputable def ex311C14 : Fin 4 → unitInterval := fn4 0 0 u05 u05
private noncomputable def ex311C15 : Fin 4 → unitInterval := fn4 u03 0 0 u04
private noncomputable def ex311C16 : Fin 4 → unitInterval := fn4 0 u04 u05 0
private noncomputable def ex311X : Fin 4 → unitInterval := fn4 u04 0 u01 u05
private noncomputable def ex311Y : Fin 4 → unitInterval := fn4 0 u05 u05 0

private noncomputable def ex311Covering : FuzzyCovering (Fin 4) where
  carrier := {ex311C13, ex311C14, ex311C15, ex311C16}
  nonNull_mem := by
    rintro C (rfl | rfl | rfl | rfl)
    · exact ⟨0, u03_pos⟩
    · exact ⟨2, u05_pos⟩
    · exact ⟨0, u03_pos⟩
    · exact ⟨1, u04_pos⟩
  cover_pos x := by
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact lt_sSup_iff.mpr ⟨u03, ⟨ex311C13, Set.mem_insert _ _, rfl⟩, u03_pos⟩
    · exact lt_sSup_iff.mpr ⟨u04, ⟨ex311C16, by simp, rfl⟩, u04_pos⟩
    · exact lt_sSup_iff.mpr ⟨u05, ⟨ex311C14, by simp, rfl⟩, u05_pos⟩
    · exact lt_sSup_iff.mpr ⟨u05, ⟨ex311C14, by simp, rfl⟩, u05_pos⟩

private lemma mem_ex311Covering_iff {C : Fin 4 → unitInterval} :
    C ∈ ex311Covering ↔ C = ex311C13 ∨ C = ex311C14 ∨ C = ex311C15 ∨ C = ex311C16 := by
  rw [← FuzzyCovering.mem_carrier_iff]; rfl

private lemma ex311_lower_top : lowerApprox ex311Covering ⊤ = fn4 u03 u04 u05 u05 := by
  refine le_antisymm (lowerApprox_le_iff.mpr ?_) ?_
  · rintro C hC _
    rcases mem_ex311Covering_iff.mp hC with rfl | rfl | rfl | rfl
    · exact fin4_le (by norm_num [ex311C13]) (by norm_num [ex311C13])
        (by norm_num [ex311C13]) (by norm_num [ex311C13])
    · exact fin4_le (by norm_num [ex311C14]) (by norm_num [ex311C14])
        (by norm_num [ex311C14]) (by norm_num [ex311C14])
    · exact fin4_le (by norm_num [ex311C15]) (by norm_num [ex311C15])
        (by norm_num [ex311C15]) (by norm_num [ex311C15])
    · exact fin4_le (by norm_num [ex311C16]) (by norm_num [ex311C16])
        (by norm_num [ex311C16]) (by norm_num [ex311C16])
  · intro i
    have h13 := le_lowerApprox_of_mem_of_le (mem_ex311Covering_iff.mpr (Or.inl rfl)) le_top i
    have h14 := le_lowerApprox_of_mem_of_le
      (mem_ex311Covering_iff.mpr (Or.inr (Or.inl rfl))) le_top i
    have h16 := le_lowerApprox_of_mem_of_le
      (mem_ex311Covering_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))) le_top i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h13
    · exact h16
    · exact h14
    · exact h14

private lemma ex311_upper_top : upperApprox ex311Covering ⊤ = fn4 u03 u04 u05 u05 := by
  refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x _ hlx ↦ ?_, ex311_lower_top.le⟩)
    (ex311_lower_top ▸ lowerApprox_le_upperApprox ex311Covering ⊤)
  rw [ex311_lower_top] at hlx
  exfalso
  rcases fin4_eq x with rfl | rfl | rfl | rfl
  · exact abs_pos_eq_zero hlx (by norm_num)
  · exact abs_pos_eq_zero hlx (by norm_num)
  · exact abs_pos_eq_zero hlx (by norm_num)
  · exact abs_pos_eq_zero hlx (by norm_num)

private lemma ex311_lower_X : lowerApprox ex311Covering ex311X = fn4 u03 0 0 u04 := by
  refine le_antisymm (lowerApprox_le_iff.mpr ?_) ?_
  · rintro C hC hCX
    rcases mem_ex311Covering_iff.mp hC with rfl | rfl | rfl | rfl
    · exact fin4_le (le_refl _) (by norm_num [ex311C13]) (by norm_num [ex311C13])
        (by norm_num [ex311C13])
    · exact (abs_le (hCX 2) (by norm_num [ex311C14, ex311X])).elim
    · exact fin4_le (le_refl _) (by norm_num [ex311C15]) (by norm_num [ex311C15]) (le_refl _)
    · exact (abs_le (hCX 1) (by norm_num [ex311C16, ex311X])).elim
  · exact le_lowerApprox_of_mem_of_le (mem_ex311Covering_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (fin4_le (by norm_num [ex311C15, ex311X]) (by norm_num [ex311C15, ex311X])
        (by norm_num [ex311C15, ex311X]) (by norm_num [ex311C15, ex311X]))

private lemma ex311_nhbd_2 : ex311Covering.neighborhood 2 = fn4 0 0 u05 0 := by
  refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  · intro i
    have h14 := ex311Covering.neighborhood_le_of_mem_of_pos
      (mem_ex311Covering_iff.mpr (Or.inr (Or.inl rfl))) (x := 2) u05_pos i
    have h16 := ex311Covering.neighborhood_le_of_mem_of_pos
      (mem_ex311Covering_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))) (x := 2) u05_pos i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h14
    · exact h14
    · exact h14
    · exact h16
  · rintro C hC hCx
    rcases mem_ex311Covering_iff.mp hC with rfl | rfl | rfl | rfl
    · simp [ex311C13] at hCx
    · exact fin4_le (by norm_num [ex311C14]) (by norm_num [ex311C14]) (le_refl _)
        (by norm_num [ex311C14])
    · simp [ex311C15] at hCx
    · exact fin4_le (by norm_num [ex311C16]) (by norm_num [ex311C16]) (le_refl _)
        (by norm_num [ex311C16])

private lemma ex311_upper_X : upperApprox ex311Covering ex311X = fn4 u03 0 u05 u04 := by
  refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, ?_⟩) ?_
  · rw [ex311_lower_X] at hlx
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact (abs_pos_eq_zero hlx (by norm_num)).elim
    · simp [ex311X] at hx
    · rw [ex311_nhbd_2]
      exact fin4_le (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    · exact (abs_pos_eq_zero hlx (by norm_num)).elim
  · rw [ex311_lower_X]
    exact fin4_le (le_refl _) (by norm_num) (by norm_num) (le_refl _)
  · intro i
    have hlow := lowerApprox_le_upperApprox ex311Covering ex311X i
    have hnb := neighborhood_le_upperApprox (x := 2) ex311Covering ex311X u01_pos
      (by rw [ex311_lower_X]; rfl) i
    rw [ex311_lower_X] at hlow; rw [ex311_nhbd_2] at hnb
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact hlow
    · exact hlow
    · exact hnb
    · exact hlow

private lemma ex311_upper_Y : upperApprox ex311Covering ex311Y = ex311C16 := by
  have hlow : lowerApprox ex311Covering ex311Y = ex311C16 := by
    refine le_antisymm (lowerApprox_le_iff.mpr ?_)
      (le_lowerApprox_of_mem_of_le (mem_ex311Covering_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (fin4_le (by norm_num [ex311C16, ex311Y]) (by norm_num [ex311C16, ex311Y])
          (le_refl _) (by norm_num [ex311C16, ex311Y])))
    rintro C hC hCY
    rcases mem_ex311Covering_iff.mp hC with rfl | rfl | rfl | rfl
    · exact (abs_le (hCY 0) (by norm_num [ex311C13, ex311Y])).elim
    · exact (abs_le (hCY 3) (by norm_num [ex311C14, ex311Y])).elim
    · exact (abs_le (hCY 0) (by norm_num [ex311C15, ex311Y])).elim
    · exact le_rfl
  refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, hlow.le⟩)
    (hlow ▸ lowerApprox_le_upperApprox ex311Covering ex311Y)
  rw [hlow] at hlx
  rcases fin4_eq x with rfl | rfl | rfl | rfl
  · simp [ex311Y] at hx
  · exact (abs_pos_eq_zero hlx (by norm_num [ex311C16])).elim
  · exact (abs_pos_eq_zero hlx (by norm_num [ex311C16])).elim
  · simp [ex311Y] at hx

end Example311Helpers

/-- `lowerApprox 𝒞 ⊤ = ⊤` fails in general. -/
theorem not_lowerApprox_top_general :
    ∃ 𝒞 : FuzzyCovering (Fin 4), lowerApprox 𝒞 ⊤ ≠ ⊤ := by
  refine ⟨ex311Covering, fun h ↦ ?_⟩
  have h0 : (u03 : ℝ) = 1 := congrArg Subtype.val (congrFun (ex311_lower_top.symm.trans h) 0)
  norm_num at h0

/-- `upperApprox 𝒞 ⊤ = ⊤` fails in general. -/
theorem not_upperApprox_top_general :
    ∃ 𝒞 : FuzzyCovering (Fin 4), upperApprox 𝒞 ⊤ ≠ ⊤ := by
  refine ⟨ex311Covering, fun h ↦ ?_⟩
  have h0 : (u03 : ℝ) = 1 := congrArg Subtype.val (congrFun (ex311_upper_top.symm.trans h) 0)
  norm_num at h0

/-- `upperApprox 𝒞 (X ⊔ Y) ≤ upperApprox 𝒞 X ⊔ upperApprox 𝒞 Y` fails in general. -/
theorem not_upperApprox_sup_le_general :
    ∃ (𝒞 : FuzzyCovering (Fin 4)) (X Y : Fin 4 → unitInterval),
      ¬ upperApprox 𝒞 (X ⊔ Y) ≤ upperApprox 𝒞 X ⊔ upperApprox 𝒞 Y := by
  refine ⟨ex311Covering, ex311X, ex311Y, fun h ↦ ?_⟩
  have h14 : ex311C14 ≤ ex311X ⊔ ex311Y :=
    fin4_le (unitInterval.nonneg _) (unitInterval.nonneg _)
      ((le_rfl : ex311C14 2 ≤ ex311Y 2).trans (le_sup_right : ex311Y 2 ≤ (ex311X ⊔ ex311Y) 2))
      ((le_rfl : ex311C14 3 ≤ ex311X 3).trans (le_sup_left : ex311X 3 ≤ (ex311X ⊔ ex311Y) 3))
  have hlow14 : ex311C14 ≤ upperApprox ex311Covering (ex311X ⊔ ex311Y) :=
    (le_lowerApprox_of_mem_of_le (mem_ex311Covering_iff.mpr (Or.inr (Or.inl rfl))) h14).trans
      (lowerApprox_le_upperApprox ex311Covering (ex311X ⊔ ex311Y))
  have h3 := (hlow14.trans h) 3
  rw [Pi.sup_apply, ex311_upper_X, ex311_upper_Y] at h3
  have h3' : ((ex311C14 3 : unitInterval) : ℝ) ≤
      max ((fn4 u03 0 u05 u04 3 : unitInterval) : ℝ) ((ex311C16 3 : unitInterval) : ℝ) := h3
  norm_num [ex311C14, ex311C16] at h3'

/-- Extensiveness `X ≤ upperApprox 𝒞 X` fails in general. -/
theorem not_le_upperApprox_general :
    ∃ (𝒞 : FuzzyCovering (Fin 4)) (X : Fin 4 → unitInterval), ¬ X ≤ upperApprox 𝒞 X := by
  refine ⟨ex311Covering, ex311X, fun h ↦ ?_⟩
  have h0 := h 0
  rw [ex311_upper_X] at h0
  exact abs_le h0 (by norm_num [ex311X])

/-- If `lowerApprox 𝒞 X = X`, then `upperApprox 𝒞 X = lowerApprox 𝒞 X`. -/
theorem upperApprox_eq_lowerApprox_of_lowerApprox_eq (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (h : lowerApprox 𝒞 X = X) : upperApprox 𝒞 X = lowerApprox 𝒞 X := by
  calc
    upperApprox 𝒞 X = upperApprox 𝒞 (lowerApprox 𝒞 X) := by rw [h]
    _ = lowerApprox 𝒞 X := upperApprox_lowerApprox 𝒞 X

/-- If `lowerApprox 𝒞 X = X`, then `upperApprox 𝒞 X = X`. -/
theorem upperApprox_eq_of_lowerApprox_eq_self (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (h : lowerApprox 𝒞 X = X) : upperApprox 𝒞 X = X :=
  (upperApprox_eq_lowerApprox_of_lowerApprox_eq 𝒞 X h).trans h

/-- `lowerApprox 𝒞 X = X` if and only if `X` is a union of elements of `𝒞`. -/
theorem lowerApprox_eq_iff_isUnionOfCovering (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    lowerApprox 𝒞 X = X ↔ IsUnionOfCovering 𝒞 X := by
  rw [isUnionOfCovering_iff]
  refine ⟨fun h ↦ ⟨{C : U → unitInterval | C ∈ 𝒞.carrier ∧ C ≤ X}, fun _ hC ↦ hC.1, ?_⟩,
    fun ⟨S, hS, hsup⟩ ↦ le_antisymm (lowerApprox_le 𝒞 X) ?_⟩
  · rw [← lowerApprox_def, h]
  · rw [hsup]
    exact sSup_le fun C hC ↦ le_lowerApprox_of_mem_of_le (hS hC) (hsup ▸ le_sSup hC)

/-- If `X` is a union of elements of `𝒞`, then `upperApprox 𝒞 X = X`. -/
theorem upperApprox_eq_of_isUnionOfCovering (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (h : IsUnionOfCovering 𝒞 X) : upperApprox 𝒞 X = X :=
  upperApprox_eq_of_lowerApprox_eq_self 𝒞 X ((lowerApprox_eq_iff_isUnionOfCovering 𝒞 X).mpr h)

section Example313Helpers

private noncomputable def ex313C17 : Fin 4 → unitInterval := fn4 u02 u01 u01 u01
private noncomputable def ex313C18 : Fin 4 → unitInterval := fn4 u01 u02 u01 u01
private noncomputable def ex313C19 : Fin 4 → unitInterval := fn4 u01 u01 u02 u01
private noncomputable def ex313C20 : Fin 4 → unitInterval := fn4 u01 u01 u01 u02
private noncomputable def ex313X : Fin 4 → unitInterval := fn4 u05 u05 u05 u05
private noncomputable def ex313Y : Fin 4 → unitInterval := fn4 u01 u01 u01 u01

private noncomputable def ex313Covering : FuzzyCovering (Fin 4) where
  carrier := {ex313C17, ex313C18, ex313C19, ex313C20}
  nonNull_mem := by
    rintro C (rfl | rfl | rfl | rfl)
    all_goals exact ⟨0, by change (0 : ℝ) < _; norm_num [ex313C17, ex313C18, ex313C19, ex313C20]⟩
  cover_pos x := by
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact lt_sSup_iff.mpr ⟨u02, ⟨ex313C17, Set.mem_insert _ _, rfl⟩, u02_pos⟩
    · exact lt_sSup_iff.mpr ⟨u02, ⟨ex313C18, by simp, rfl⟩, u02_pos⟩
    · exact lt_sSup_iff.mpr ⟨u02, ⟨ex313C19, by simp, rfl⟩, u02_pos⟩
    · exact lt_sSup_iff.mpr ⟨u02, ⟨ex313C20, by simp, rfl⟩, u02_pos⟩

private lemma mem_ex313Covering_iff {C : Fin 4 → unitInterval} :
    C ∈ ex313Covering ↔ C = ex313C17 ∨ C = ex313C18 ∨ C = ex313C19 ∨ C = ex313C20 := by
  rw [← FuzzyCovering.mem_carrier_iff]; rfl

private lemma ex313_nhbd (x : Fin 4) : ex313Covering.neighborhood x = ex313Y := by
  refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  · intro i
    have h17 := ex313Covering.neighborhood_le_of_mem_of_pos (x := x)
      (mem_ex313Covering_iff.mpr (Or.inl rfl))
      (by rcases fin4_eq x with rfl | rfl | rfl | rfl <;> first | exact u01_pos | exact u02_pos) i
    have h18 := ex313Covering.neighborhood_le_of_mem_of_pos (x := x)
      (mem_ex313Covering_iff.mpr (Or.inr (Or.inl rfl)))
      (by rcases fin4_eq x with rfl | rfl | rfl | rfl <;> first | exact u01_pos | exact u02_pos) i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h18
    · exact h17
    · exact h17
    · exact h17
  · rintro C hC _
    rcases mem_ex313Covering_iff.mp hC with rfl | rfl | rfl | rfl <;>
      refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex313Y, ex313C17, ex313C18, ex313C19, ex313C20]

private lemma ex313_lower_X : lowerApprox ex313Covering ex313X = fn4 u02 u02 u02 u02 := by
  refine le_antisymm (lowerApprox_le_iff.mpr ?_) ?_
  · rintro C hC _
    rcases mem_ex313Covering_iff.mp hC with rfl | rfl | rfl | rfl <;>
      refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex313C17, ex313C18, ex313C19, ex313C20]
  · intro i
    have h17 := le_lowerApprox_of_mem_of_le (mem_ex313Covering_iff.mpr (Or.inl rfl))
      (by refine fin4_le (B := ex313X) ?_ ?_ ?_ ?_ <;> norm_num [ex313C17, ex313X]) i
    have h18 := le_lowerApprox_of_mem_of_le (mem_ex313Covering_iff.mpr (Or.inr (Or.inl rfl)))
      (by refine fin4_le (B := ex313X) ?_ ?_ ?_ ?_ <;> norm_num [ex313C18, ex313X]) i
    have h19 := le_lowerApprox_of_mem_of_le
      (mem_ex313Covering_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (by refine fin4_le (B := ex313X) ?_ ?_ ?_ ?_ <;> norm_num [ex313C19, ex313X]) i
    have h20 := le_lowerApprox_of_mem_of_le
      (mem_ex313Covering_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))
      (by refine fin4_le (B := ex313X) ?_ ?_ ?_ ?_ <;> norm_num [ex313C20, ex313X]) i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h17
    · exact h18
    · exact h19
    · exact h20

private lemma ex313_lower_Y : lowerApprox ex313Covering ex313Y = ⊥ := by
  refine le_antisymm (lowerApprox_le_iff.mpr ?_) bot_le
  rintro C hC hCY
  rcases mem_ex313Covering_iff.mp hC with rfl | rfl | rfl | rfl
  · exact (abs_le (hCY 0) (by norm_num [ex313C17, ex313Y])).elim
  · exact (abs_le (hCY 1) (by norm_num [ex313C18, ex313Y])).elim
  · exact (abs_le (hCY 2) (by norm_num [ex313C19, ex313Y])).elim
  · exact (abs_le (hCY 3) (by norm_num [ex313C20, ex313Y])).elim

end Example313Helpers

/-- Equal upper and lower approximations `upperApprox 𝒞 X = lowerApprox 𝒞 X` do not imply
`lowerApprox 𝒞 X = X` in general. -/
theorem not_converse_upperApprox_eq_lowerApprox :
    ∃ (𝒞 : FuzzyCovering (Fin 4)) (X : Fin 4 → unitInterval),
      upperApprox 𝒞 X = lowerApprox 𝒞 X ∧ lowerApprox 𝒞 X ≠ X := by
  refine ⟨ex313Covering, ex313X, le_antisymm ?_ (lowerApprox_le_upperApprox _ _), fun h ↦ ?_⟩
  · refine upperApprox_le_iff.mpr ⟨fun x _ hlx ↦ ?_, le_rfl⟩
    rw [ex313_lower_X] at hlx
    exfalso
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;> exact abs_pos_eq_zero hlx (by norm_num)
  · have h0 : (ex313X 0 : ℝ) = (u02 : ℝ) :=
      congrArg Subtype.val (congrFun (h.symm.trans ex313_lower_X) 0)
    norm_num [ex313X] at h0

/-- Fixed-point property `upperApprox 𝒞 Y = Y` implies neither `lowerApprox 𝒞 Y = Y` nor
`IsUnionOfCovering 𝒞 Y` in general. -/
theorem not_converse_upperApprox_eq_self :
    ∃ (𝒞 : FuzzyCovering (Fin 4)) (Y : Fin 4 → unitInterval),
      upperApprox 𝒞 Y = Y ∧ lowerApprox 𝒞 Y ≠ Y ∧ ¬ IsUnionOfCovering 𝒞 Y := by
  have hneq : lowerApprox ex313Covering ex313Y ≠ ex313Y := fun h ↦
    abs_pos_eq_zero (congrFun (h.symm.trans ex313_lower_Y) 0) u01_pos
  refine ⟨ex313Covering, ex313Y, ?_, hneq, ?_⟩
  · refine le_antisymm (upperApprox_le_iff.mpr ⟨fun x _ _ ↦ (ex313_nhbd x).le,
      ex313_lower_Y.le.trans bot_le⟩) ?_
    conv_lhs => rw [← ex313_nhbd 0]
    exact neighborhood_le_upperApprox (x := 0) ex313Covering ex313Y u01_pos
      (congrFun ex313_lower_Y 0)
  · rwa [← lowerApprox_eq_iff_isUnionOfCovering]

/-- If `lowerApprox 𝒞` distributes over binary meets, then the meet of any two covering members
is `⊥` or a union of elements of `𝒞`. -/
theorem inter_union_of_lowerApprox_inf (𝒞 : FuzzyCovering U)
    (h : ∀ X Y : U → unitInterval, lowerApprox 𝒞 (X ⊓ Y) = lowerApprox 𝒞 X ⊓ lowerApprox 𝒞 Y) :
    ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊓ C₂ = ⊥ ∨ IsUnionOfCovering 𝒞 (C₁ ⊓ C₂) := by
  intro C₁ h₁ C₂ h₂
  refine Or.inr ((lowerApprox_eq_iff_isUnionOfCovering 𝒞 (C₁ ⊓ C₂)).mp ?_)
  rw [h C₁ C₂, lowerApprox_mem 𝒞 h₁, lowerApprox_mem 𝒞 h₂]

section Example315Helpers

private noncomputable def ex315C21 : Fin 4 → unitInterval := fn4 u02 u04 u05 0
private noncomputable def ex315C22 : Fin 4 → unitInterval := fn4 u01 u01 u02 0
private noncomputable def ex315C23 : Fin 4 → unitInterval := fn4 u01 0 u04 u05
private noncomputable def ex315X : Fin 4 → unitInterval := fn4 u02 u05 u06 0

private noncomputable def ex315Covering : FuzzyCovering (Fin 4) where
  carrier := {ex315C21, ex315C22, ex315C23}
  nonNull_mem := by
    rintro C (rfl | rfl | rfl)
    · exact ⟨0, u02_pos⟩
    · exact ⟨0, u01_pos⟩
    · exact ⟨0, u01_pos⟩
  cover_pos x := by
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact lt_sSup_iff.mpr ⟨u02, ⟨ex315C21, Set.mem_insert _ _, rfl⟩, u02_pos⟩
    · exact lt_sSup_iff.mpr ⟨u04, ⟨ex315C21, Set.mem_insert _ _, rfl⟩, u04_pos⟩
    · exact lt_sSup_iff.mpr ⟨u05, ⟨ex315C21, Set.mem_insert _ _, rfl⟩, u05_pos⟩
    · exact lt_sSup_iff.mpr ⟨u05, ⟨ex315C23, by simp, rfl⟩, u05_pos⟩

private lemma ex315Covering_finite : ex315Covering.carrier.Finite :=
  ((Set.finite_singleton ex315C23).insert ex315C22).insert ex315C21

private lemma mem_ex315Covering_iff {C : Fin 4 → unitInterval} :
    C ∈ ex315Covering ↔ C = ex315C21 ∨ C = ex315C22 ∨ C = ex315C23 := by
  rw [← FuzzyCovering.mem_carrier_iff]; rfl

private lemma ex315_nhbd_0 : ex315Covering.neighborhood 0 = fn4 u01 0 u02 0 := by
  refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  · intro i
    have h22 := ex315Covering.neighborhood_le_of_mem_of_pos (x := 0)
      (mem_ex315Covering_iff.mpr (Or.inr (Or.inl rfl))) u01_pos i
    have h23 := ex315Covering.neighborhood_le_of_mem_of_pos (x := 0)
      (mem_ex315Covering_iff.mpr (Or.inr (Or.inr rfl))) u01_pos i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h22
    · exact h23
    · exact h22
    · exact h22
  · rintro C hC _
    rcases mem_ex315Covering_iff.mp hC with rfl | rfl | rfl <;>
      refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex315C21, ex315C22, ex315C23]

private lemma ex315_nhbd_1 : ex315Covering.neighborhood 1 = ex315C22 := by
  refine le_antisymm
    (ex315Covering.neighborhood_le_of_mem_of_pos (x := 1)
      (mem_ex315Covering_iff.mpr (Or.inr (Or.inl rfl))) u01_pos)
    (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  rintro C hC hCx
  rcases mem_ex315Covering_iff.mp hC with rfl | rfl | rfl
  · refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex315C21, ex315C22]
  · exact le_rfl
  · simp [ex315C23] at hCx

private lemma ex315_nhbd_2 : ex315Covering.neighborhood 2 = fn4 u01 0 u02 0 := by
  refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  · intro i
    have h22 := ex315Covering.neighborhood_le_of_mem_of_pos (x := 2)
      (mem_ex315Covering_iff.mpr (Or.inr (Or.inl rfl))) u02_pos i
    have h23 := ex315Covering.neighborhood_le_of_mem_of_pos (x := 2)
      (mem_ex315Covering_iff.mpr (Or.inr (Or.inr rfl))) u04_pos i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h22
    · exact h23
    · exact h22
    · exact h22
  · rintro C hC _
    rcases mem_ex315Covering_iff.mp hC with rfl | rfl | rfl <;>
      refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex315C21, ex315C22, ex315C23]

private lemma ex315_nhbd_3 : ex315Covering.neighborhood 3 = ex315C23 := by
  refine le_antisymm
    (ex315Covering.neighborhood_le_of_mem_of_pos (x := 3)
      (mem_ex315Covering_iff.mpr (Or.inr (Or.inr rfl))) u05_pos)
    (FuzzyCovering.le_neighborhood_iff.mpr ?_)
  rintro C hC hCx
  rcases mem_ex315Covering_iff.mp hC with rfl | rfl | rfl
  · simp [ex315C21] at hCx
  · simp [ex315C22] at hCx
  · exact le_rfl

end Example315Helpers

/-- Neither `lowerApprox 𝒞 X ≤ lowerApprox (𝒞.inducedCovering hfin) X` nor
`upperApprox 𝒞 X = upperApprox (𝒞.inducedCovering hfin) X` holds in general. -/
theorem not_lowerApprox_le_inducedCovering_and_upperApprox_ne :
    ∃ (𝒞 : FuzzyCovering (Fin 4)) (hfin : 𝒞.carrier.Finite) (X : Fin 4 → unitInterval),
      ¬ lowerApprox 𝒞 X ≤ lowerApprox (𝒞.inducedCovering hfin) X ∧
        upperApprox 𝒞 X ≠ upperApprox (𝒞.inducedCovering hfin) X := by
  refine ⟨ex315Covering, ex315Covering_finite, ex315X, ?_⟩
  have h21_low : ex315C21 ≤ lowerApprox ex315Covering ex315X :=
    le_lowerApprox_of_mem_of_le (mem_ex315Covering_iff.mpr (Or.inl rfl))
      (by refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex315C21, ex315X])
  have h_ind_low :
      lowerApprox (ex315Covering.inducedCovering ex315Covering_finite) ex315X ≤ ex315C22 := by
    refine lowerApprox_le_iff.mpr fun A hA hAX ↦ ?_
    obtain ⟨x, rfl⟩ := (FuzzyCovering.mem_inducedCovering_iff _ _).mp hA
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · rw [ex315_nhbd_0]
      refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex315C22]
    · rw [ex315_nhbd_1]
    · rw [ex315_nhbd_2]
      refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [ex315C22]
    · have h3 := hAX 3; rw [ex315_nhbd_3] at h3
      exact (abs_le h3 (by norm_num [ex315C23, ex315X])).elim
  have h_ind_up :
      upperApprox (ex315Covering.inducedCovering ex315Covering_finite) ex315X ≤ ex315C22 := by
    refine upperApprox_le_iff.mpr ⟨fun x hx hlx ↦ ?_, h_ind_low⟩
    exfalso
    have h22_mem : ex315C22 ∈ ex315Covering.inducedCovering ex315Covering_finite :=
      (FuzzyCovering.mem_inducedCovering_iff _ _).mpr ⟨1, ex315_nhbd_1⟩
    have hlow22 := le_lowerApprox_of_mem_of_le h22_mem
      (by refine fin4_le (B := ex315X) ?_ ?_ ?_ ?_ <;> norm_num [ex315C22, ex315X]) x
    rw [hlx] at hlow22
    rcases fin4_eq x with rfl | rfl | rfl | rfl
    · exact (abs_le hlow22 (by norm_num [ex315C22])).elim
    · exact (abs_le hlow22 (by norm_num [ex315C22])).elim
    · exact (abs_le hlow22 (by norm_num [ex315C22])).elim
    · simp [ex315X] at hx
  refine ⟨fun hle ↦ ?_, fun heq ↦ ?_⟩
  · exact abs_le ((h21_low.trans (hle.trans h_ind_low)) 0) (by norm_num [ex315C21, ex315C22])
  · exact abs_le (((h21_low.trans (lowerApprox_le_upperApprox _ _)).trans
      (heq.le.trans h_ind_up)) 0) (by norm_num [ex315C21, ex315C22])

/-- The supremum of neighborhoods of points with positive membership in `X` is contained in
`upperApprox 𝒞 X`. -/
theorem iSup_neighborhood_le_upperApprox (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    sSup {A : U → unitInterval | ∃ x : U, 0 < X x ∧ A = 𝒞.neighborhood x} ≤ upperApprox 𝒞 X := by
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_lt_of_le (bot_le : (0 : unitInterval) ≤ lowerApprox 𝒞 X x) with h0 | hpos
  · exact neighborhood_le_upperApprox 𝒞 X hx h0.symm
  · rw [lowerApprox_apply, lt_sSup_iff] at hpos
    obtain ⟨v, ⟨C, ⟨hC, hCX⟩, rfl⟩, hv⟩ := hpos
    exact (𝒞.neighborhood_le_of_mem_of_pos hC hv).trans
      ((le_lowerApprox_of_mem_of_le hC hCX).trans (lowerApprox_le_upperApprox 𝒞 X))

/-- The reverse inclusion `upperApprox 𝒞 X ≤ sSup {𝒞.neighborhood x | 0 < X x}` fails in
general. -/
theorem not_upperApprox_le_iSup_neighborhood :
    ∃ (𝒞 : FuzzyCovering (Fin 4)) (X : Fin 4 → unitInterval),
      ¬ upperApprox 𝒞 X ≤
        sSup {A : Fin 4 → unitInterval | ∃ x : Fin 4, 0 < X x ∧ A = 𝒞.neighborhood x} := by
  let X : Fin 4 → unitInterval := fn4 u02 u02 u02 u02
  refine ⟨ex313Covering, X, fun h ↦ ?_⟩
  have h17_le : ex313C17 ≤ X := by refine fin4_le ?_ ?_ ?_ ?_ <;> norm_num [X, ex313C17]
  have hsup_le :
      sSup {A : Fin 4 → unitInterval |
        ∃ x : Fin 4, 0 < X x ∧ A = ex313Covering.neighborhood x} ≤ ex313Y :=
    sSup_le fun _ ⟨x, _, hx⟩ ↦ hx ▸ (ex313_nhbd x).le
  exact abs_le (((le_lowerApprox_of_mem_of_le (mem_ex313Covering_iff.mpr (Or.inl rfl))
    h17_le).trans (lowerApprox_le_upperApprox _ _)).trans (h.trans hsup_le) 0)
    (by norm_num [ex313C17, ex313Y])

/-- Equal lower approximation operators force equal point neighborhoods. -/
theorem neighborhood_eq_of_lowerApprox_eq (𝒞₁ 𝒞₂ : FuzzyCovering U)
    (h : ∀ X : U → unitInterval, lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X) (x : U) :
    𝒞₁.neighborhood x = 𝒞₂.neighborhood x := by
  have hle : ∀ (𝒜 ℬ : FuzzyCovering U),
      (∀ X : U → unitInterval, lowerApprox 𝒜 X = lowerApprox ℬ X) →
      ℬ.neighborhood x ≤ 𝒜.neighborhood x := by
    intro 𝒜 ℬ hab
    refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC hx ↦ ?_
    have hpos : 0 < lowerApprox ℬ C x := by
      rw [← hab C, lowerApprox_mem 𝒜 hC]
      exact hx
    rw [lowerApprox_apply, lt_sSup_iff] at hpos
    obtain ⟨v, ⟨C', ⟨hC', hCC'⟩, rfl⟩, hv⟩ := hpos
    exact (ℬ.neighborhood_le_of_mem_of_pos hC' hv).trans hCC'
  exact le_antisymm (hle 𝒞₂ 𝒞₁ fun X ↦ (h X).symm) (hle 𝒞₁ 𝒞₂ h)

/-- If two fuzzy coverings agree on all lower approximations, then they agree on all upper
approximations. -/
theorem upperApprox_eq_of_lowerApprox_eq (𝒞₁ 𝒞₂ : FuzzyCovering U)
    (h : ∀ X : U → unitInterval, lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X)
    (X : U → unitInterval) : upperApprox 𝒞₁ X = upperApprox 𝒞₂ X := by
  have hnb := neighborhood_eq_of_lowerApprox_eq 𝒞₁ 𝒞₂ h
  rw [upperApprox_def, upperApprox_def, h X]
  simp_rw [hnb]

/-- Two fuzzy coverings induce the same lower approximation operator if and only if they agree on
lower approximations of every member of `𝒞₁.carrier ∪ 𝒞₂.carrier`. -/
theorem lowerApprox_eq_iff_lowerApprox_mem_eq (𝒞₁ 𝒞₂ : FuzzyCovering U) :
    (∀ C ∈ 𝒞₁.carrier ∪ 𝒞₂.carrier, lowerApprox 𝒞₁ C = lowerApprox 𝒞₂ C) ↔
      ∀ X : U → unitInterval, lowerApprox 𝒞₁ X = lowerApprox 𝒞₂ X := by
  refine ⟨fun h X ↦ ?_, fun h C _ ↦ h C⟩
  have hle : ∀ (𝒜 ℬ : FuzzyCovering U),
      (∀ C ∈ 𝒜.carrier, lowerApprox 𝒜 C = lowerApprox ℬ C) →
      lowerApprox 𝒜 X ≤ lowerApprox ℬ X := by
    intro 𝒜 ℬ hab
    refine lowerApprox_le_iff.mpr fun C hC hCX ↦ ?_
    calc
      C = lowerApprox 𝒜 C := (lowerApprox_mem 𝒜 hC).symm
      _ = lowerApprox ℬ C := hab C hC
      _ ≤ lowerApprox ℬ X := lowerApprox_mono ℬ hCX
  exact le_antisymm
    (hle 𝒞₁ 𝒞₂ fun C hC ↦ h C (Or.inl hC))
    (hle 𝒞₂ 𝒞₁ fun C hC ↦ (h C (Or.inr hC)).symm)

end ApproximationProperties

section FuzzySubcoverings

variable {U : Type*}

/-- The upper approximation `upperApprox 𝒞 X` is bounded above by the intersection of the unions
of all fuzzy subcoverings of `X`. -/
theorem upperApprox_le_sInf_subcoverings (𝒞 : FuzzyCovering U) (X : U → unitInterval) :
    upperApprox 𝒞 X ≤
      sInf {U' : U → unitInterval | ∃ S ∈ fuzzySubcoverings 𝒞 X, U' = sSup S} := by
  refine le_sInf ?_
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨hSC, hXS⟩ := (mem_fuzzySubcoverings_iff).mp hS
  refine upperApprox_le_iff.mpr ⟨fun x hx _ ↦ ?_, (lowerApprox_le 𝒞 X).trans hXS⟩
  have hspos : 0 < (sSup S) x := hx.trans_le (hXS x)
  rw [sSup_apply, lt_iSup_iff] at hspos
  obtain ⟨⟨C, hCS⟩, hCx⟩ := hspos
  exact (𝒞.neighborhood_le_of_mem_of_pos (hSC hCS) hCx).trans (le_sSup hCS)

/-- The infimum of unions over fuzzy subcoverings of `X` need not be contained in
`upperApprox 𝒞 X` in general. -/
theorem not_sInf_subcoverings_le_upperApprox :
    ∃ (𝒞 : FuzzyCovering (Fin 4)) (X : Fin 4 → unitInterval),
      ¬ sInf {U' : Fin 4 → unitInterval | ∃ S ∈ fuzzySubcoverings 𝒞 X, U' = sSup S} ≤
        upperApprox 𝒞 X := by
  let c24 : Fin 4 → unitInterval := fn4 u02 u01 u02 u01
  let c25 : Fin 4 → unitInterval := fn4 u01 u02 u01 u02
  let c26 : Fin 4 → unitInterval := fn4 u01 u01 u02 u01
  let 𝒞 : FuzzyCovering (Fin 4) := {
    carrier := {c24, c25, c26}
    nonNull_mem := by
      rintro C (rfl | rfl | rfl)
      · exact ⟨0, u02_pos⟩
      · exact ⟨0, u01_pos⟩
      · exact ⟨0, u01_pos⟩
    cover_pos := fun x ↦ by
      rcases fin4_eq x with rfl | rfl | rfl | rfl
      · exact lt_sSup_iff.mpr ⟨u02, ⟨c24, Or.inl rfl, rfl⟩, u02_pos⟩
      · exact lt_sSup_iff.mpr ⟨u02, ⟨c25, Or.inr (Or.inl rfl), rfl⟩, u02_pos⟩
      · exact lt_sSup_iff.mpr ⟨u02, ⟨c24, Or.inl rfl, rfl⟩, u02_pos⟩
      · exact lt_sSup_iff.mpr ⟨u02, ⟨c25, Or.inr (Or.inl rfl), rfl⟩, u02_pos⟩
  }
  let X : Fin 4 → unitInterval := fn4 u01 0 u02 0
  refine ⟨𝒞, X, fun h ↦ ?_⟩
  have hX_le : X ≤
      sInf {U' : Fin 4 → unitInterval | ∃ S ∈ fuzzySubcoverings 𝒞 X, U' = sSup S} :=
    le_sInf fun _ ⟨S, hS, hU⟩ ↦ hU ▸ ((mem_fuzzySubcoverings_iff).mp hS).2
  have hlow_bot : lowerApprox 𝒞 X = ⊥ := by
    refine le_antisymm (lowerApprox_le_iff.mpr ?_) bot_le
    rintro C hC hCX
    have hmem : C = c24 ∨ C = c25 ∨ C = c26 := by
      rw [← FuzzyCovering.mem_carrier_iff] at hC; exact hC
    rcases hmem with rfl | rfl | rfl
    · exact (abs_le (hCX 1) (by norm_num [c24, X])).elim
    · exact (abs_le (hCX 1) (by norm_num [c25, X])).elim
    · exact (abs_le (hCX 1) (by norm_num [c26, X])).elim
  have hup_le : upperApprox 𝒞 X ≤ fn4 u01 u01 u01 u01 := by
    refine upperApprox_le_iff.mpr ⟨fun x _ _ ↦ ?_, hlow_bot ▸ bot_le⟩
    have h24 : 𝒞.neighborhood x ≤ c24 := 𝒞.neighborhood_le_of_mem_of_pos (x := x)
      (by rw [← FuzzyCovering.mem_carrier_iff]; exact Or.inl rfl)
      (by rcases fin4_eq x with rfl | rfl | rfl | rfl <;> first | exact u01_pos | exact u02_pos)
    have h25 : 𝒞.neighborhood x ≤ c25 := 𝒞.neighborhood_le_of_mem_of_pos (x := x)
      (by rw [← FuzzyCovering.mem_carrier_iff]; exact Or.inr (Or.inl rfl))
      (by rcases fin4_eq x with rfl | rfl | rfl | rfl <;> first | exact u01_pos | exact u02_pos)
    intro i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact h25 0
    · exact h24 1
    · exact h25 2
    · exact h24 3
  exact abs_le (((hX_le.trans h).trans hup_le) 2) (by norm_num [X])

/-- Removing `𝒞.carrier` from `fuzzySubcoverings 𝒞 X` preserves the infimum of unions whenever at
least one proper fuzzy subcovering `S ≠ 𝒞.carrier` exists. -/
theorem sInf_subcoverings_sdiff_self_of_exists_ne (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (h : ∃ S ∈ fuzzySubcoverings 𝒞 X, S ≠ 𝒞.carrier) :
    sInf {U' : U → unitInterval | ∃ S ∈ fuzzySubcoverings 𝒞 X, U' = sSup S} =
      sInf {U' : U → unitInterval |
        ∃ S ∈ fuzzySubcoverings 𝒞 X \ {𝒞.carrier}, U' = sSup S} := by
  refine le_antisymm ?_ (le_sInf ?_)
  · exact sInf_le_sInf fun U' ⟨S, hS, hU'⟩ ↦ ⟨S, hS.1, hU'⟩
  · rintro U' ⟨T, hT, rfl⟩
    by_cases hTc : T = 𝒞.carrier
    · obtain ⟨S, hS, hSne⟩ := h
      have hSC : S ⊆ 𝒞.carrier := ((mem_fuzzySubcoverings_iff).mp hS).1
      refine le_trans (sInf_le ⟨S, ⟨hS, hSne⟩, rfl⟩) ?_
      rw [hTc]
      exact sSup_le_sSup hSC
    · exact sInf_le ⟨T, ⟨hT, hTc⟩, rfl⟩

/-- Removing `𝒞.carrier` from `fuzzySubcoverings 𝒞 X` preserves the infimum of unions whenever
`2 ≤ (fuzzySubcoverings 𝒞 X).ncard`. -/
theorem sInf_subcoverings_sdiff_self (𝒞 : FuzzyCovering U) (X : U → unitInterval)
    (hcard : 2 ≤ (fuzzySubcoverings 𝒞 X).ncard) :
    sInf {U' : U → unitInterval | ∃ S ∈ fuzzySubcoverings 𝒞 X, U' = sSup S} =
      sInf {U' : U → unitInterval |
        ∃ S ∈ fuzzySubcoverings 𝒞 X \ {𝒞.carrier}, U' = sSup S} :=
  sInf_subcoverings_sdiff_self_of_exists_ne 𝒞 X
    (Set.exists_ne_of_one_lt_ncard (Nat.lt_of_lt_of_le (by decide) hcard) 𝒞.carrier)

end FuzzySubcoverings

end Papers.arxiv_1204_0072

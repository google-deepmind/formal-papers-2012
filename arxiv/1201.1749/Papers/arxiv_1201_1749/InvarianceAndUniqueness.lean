module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1749.SymbolLocalization
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Homogeneous and Shift-Invariant Operators and Symbol Uniqueness

Formalization of the first part of Section 4 (`\label{sec:local-invar}`, lines 645–679) of
Vladimir V. Kisil, *Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`):
homogeneous operators (commuting with dilations `ρ(t, 1)`), shift-invariant operators (commuting
with translations `ρ(1, g)`), invariance and constancy of their Simonenko symbols, and the two
uniqueness lemmas characterizing equality `A = B` from symbol vanishing at the identity or at any
point `(t, g) ∈ Ḡ`.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.IsHomogeneous`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.IsShiftInvariant`:
  dilation-commuting and left-translation-commuting operator predicates on `B(Lᵖ(G))`, with
  algebra closure laws, Hilbert adjoint stability (`p = 2`), `doubleOpRep` equivalences, and
  joint characterization `IsHomogeneous A ∧ IsShiftInvariant A ↔ ∀ h, Commute A (ρ h)`.
* `simonenkoSymbol_of_isHomogeneous`, `simonenkoSymbol_of_isShiftInvariant`,
  `simonenkoSymbol_const_of_isHomogeneous_isShiftInvariant`:
  subgroup invariance and constancy of the Simonenko symbol (lines 652–658).
* `homogeneous_eq_iff_simonenkoSymbol`:
  equivalence of `LocallyEquivAtSymbol F_e hFe A B 1` (`lim_{t → 0⁺} ‖S_{A - B}(t, 1)‖_ess = 0`),
  `∃ t, S_A(t, 1) = S_B(t, 1)`, and `A = B` for homogeneous operators when `[Nontrivial G]`,
  `p ≠ ∞`, and `F_e ∈ 𝓝 1` (lines 661–669), plus `homogeneous_eq_of_locallyEquivAt` and sharpness
  counterexamples for `F_e = ∅` (`not_homogeneous_eq_of_simonenkoSymbol_eq_empty`) and trivial
  `G = Multiplicative (Fin 0 → ℝ)` (`not_homogeneous_eq_of_locallyEquivAtSymbol_trivial`).
* `homogeneous_shiftInvariant_eq_iff_simonenkoSymbol`:
  equivalence of `∃ g, LocallyEquivAtSymbol F_e hFe A B g`, `∃ h, S_A(h) = S_B(h)`, and `A = B`
  for homogeneous shift-invariant operators when `[Nontrivial G]`, `p ≠ ∞`, and `F_e ∈ 𝓝 1`
  (lines 671–679).

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:local-invar}`):
  homogeneous and shift-invariant operator definitions (lines 645–651), symbol invariance
  corollaries (lines 652–658), first uniqueness lemma (lines 661–669), and second uniqueness
  lemma (lines 671–679).

## Formalization notes

In lines 661–679, the converse implications `A ~^1 B → A = B` and `S_A(t, 1) = S_B(t, 1) → A = B`
require `[Nontrivial G]` (`0 < homDim G`, excluding 0-dimensional groups such as
`G = Multiplicative (Fin 0 → ℝ)` where `Lp ℂ 2 μG ≃ ℂ` has every operator compact, witnessed by
`not_homogeneous_eq_of_locallyEquivAtSymbol_trivial`), `p ≠ ∞` (excluding `L^∞`, where
truncations `P_{t • F_e} f` need not converge in norm to `f`), and `F_e ∈ 𝓝 1` (excluding
measure-zero fiducial sets such as `F_e = ∅`, witnessed by
`not_homogeneous_eq_of_simonenkoSymbol_eq_empty`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### 1. Homogeneous and shift-invariant operators on `Lᵖ(G)` (lines 645–651) -/

section DefinitionsAndAlgebra

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- A bounded linear operator `A : B(Lᵖ(G))` is *homogeneous* if it commutes with all dilation
operators `ρ(t, 1)` (`t ∈ ℝ₊`) from Eq. `\label{eq:Gbar-represent}` (lines 646–648). -/
def IsHomogeneous (A : LpG →L[𝕜] LpG) : Prop :=
  ∀ t : PosReal,
    Commute A ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨t, 1⟩).toContinuousLinearEquiv
      |>.toContinuousLinearMap)

theorem isHomogeneous_def (A : LpG →L[𝕜] LpG) :
    IsHomogeneous A =
      ∀ t : PosReal,
        Commute A ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨t, 1⟩).toContinuousLinearEquiv
          |>.toContinuousLinearMap) := rfl

@[simp, grind =]
theorem isHomogeneous_iff (A : LpG →L[𝕜] LpG) :
    IsHomogeneous A ↔
      ∀ t : PosReal,
        Commute A ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨t, 1⟩).toContinuousLinearEquiv
          |>.toContinuousLinearMap) := Iff.rfl

/-- A bounded linear operator `A : B(Lᵖ(G))` is *shift-invariant* if it commutes with all left
translation operators `ρ(1, g)` (`g ∈ G`) from Eq. `\label{eq:Gbar-represent}` (lines 648–650). -/
def IsShiftInvariant (A : LpG →L[𝕜] LpG) : Prop :=
  ∀ g : G,
    Commute A ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨1, g⟩).toContinuousLinearEquiv
      |>.toContinuousLinearMap)

theorem isShiftInvariant_def (A : LpG →L[𝕜] LpG) :
    IsShiftInvariant A =
      ∀ g : G,
        Commute A ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨1, g⟩).toContinuousLinearEquiv
          |>.toContinuousLinearMap) := rfl

@[simp, grind =]
theorem isShiftInvariant_iff (A : LpG →L[𝕜] LpG) :
    IsShiftInvariant A ↔
      ∀ g : G,
        Commute A ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨1, g⟩).toContinuousLinearEquiv
          |>.toContinuousLinearMap) := Iff.rfl

theorem isHomogeneous_zero : IsHomogeneous (0 : LpG →L[𝕜] LpG) := fun _ ↦ Commute.zero_left _
theorem isHomogeneous_one : IsHomogeneous (1 : LpG →L[𝕜] LpG) := fun _ ↦ Commute.one_left _

theorem isHomogeneous_add {A B : LpG →L[𝕜] LpG}
    (hA : IsHomogeneous A) (hB : IsHomogeneous B) : IsHomogeneous (A + B) :=
  fun t ↦ (hA t).add_left (hB t)

theorem isHomogeneous_sub {A B : LpG →L[𝕜] LpG}
    (hA : IsHomogeneous A) (hB : IsHomogeneous B) : IsHomogeneous (A - B) :=
  fun t ↦ (hA t).sub_left (hB t)

theorem isHomogeneous_neg {A : LpG →L[𝕜] LpG} (hA : IsHomogeneous A) :
    IsHomogeneous (-A) :=
  fun t ↦ (hA t).neg_left

theorem isHomogeneous_smul (c : 𝕜) {A : LpG →L[𝕜] LpG} (hA : IsHomogeneous A) :
    IsHomogeneous (c • A) :=
  fun t ↦ by
    rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    exact congrArg (c • ·) ((hA t).eq)

theorem isHomogeneous_comp {A B : LpG →L[𝕜] LpG}
    (hA : IsHomogeneous A) (hB : IsHomogeneous B) : IsHomogeneous (A.comp B) := by
  intro t
  change Commute (A * B) _
  exact (hA t).mul_left (hB t)

theorem isShiftInvariant_zero : IsShiftInvariant (0 : LpG →L[𝕜] LpG) := fun _ ↦ Commute.zero_left _
theorem isShiftInvariant_one : IsShiftInvariant (1 : LpG →L[𝕜] LpG) := fun _ ↦ Commute.one_left _

theorem isShiftInvariant_add {A B : LpG →L[𝕜] LpG}
    (hA : IsShiftInvariant A) (hB : IsShiftInvariant B) : IsShiftInvariant (A + B) :=
  fun g ↦ (hA g).add_left (hB g)

theorem isShiftInvariant_sub {A B : LpG →L[𝕜] LpG}
    (hA : IsShiftInvariant A) (hB : IsShiftInvariant B) : IsShiftInvariant (A - B) :=
  fun g ↦ (hA g).sub_left (hB g)

theorem isShiftInvariant_neg {A : LpG →L[𝕜] LpG} (hA : IsShiftInvariant A) :
    IsShiftInvariant (-A) :=
  fun g ↦ (hA g).neg_left

theorem isShiftInvariant_smul (c : 𝕜) {A : LpG →L[𝕜] LpG} (hA : IsShiftInvariant A) :
    IsShiftInvariant (c • A) :=
  fun g ↦ by
    rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    exact congrArg (c • ·) ((hA g).eq)

theorem isShiftInvariant_comp {A B : LpG →L[𝕜] LpG}
    (hA : IsShiftInvariant A) (hB : IsShiftInvariant B) : IsShiftInvariant (A.comp B) := by
  intro g
  change Commute (A * B) _
  exact (hA g).mul_left (hB g)

/-- An operator commutes with `ρ(h)` if and only if it is fixed by the diagonal double action
`doubleOpRep h h`. -/
theorem commute_semidirectLpRep_iff_doubleOpRep (h : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    Commute A ((semidirectLpRep (𝕜 := 𝕜) h).toContinuousLinearEquiv.toContinuousLinearMap) ↔
      doubleOpRep h h A = A := by
  constructor
  · intro hcomm
    ext1 f
    rw [doubleOpRep_apply]
    have hf := DFunLike.congr_fun hcomm (semidirectLpRep (𝕜 := 𝕜) h⁻¹ f)
    change A (semidirectLpRep (𝕜 := 𝕜) h (semidirectLpRep (𝕜 := 𝕜) h⁻¹ f)) =
      semidirectLpRep (𝕜 := 𝕜) h (A (semidirectLpRep (𝕜 := 𝕜) h⁻¹ f)) at hf
    rw [← hf, semidirectLpRep_inv, LinearIsometryEquiv.apply_symm_apply]
  · intro hfix
    ext1 f
    change A (semidirectLpRep (𝕜 := 𝕜) h f) = semidirectLpRep (𝕜 := 𝕜) h (A f)
    have hf := DFunLike.congr_fun hfix (semidirectLpRep (𝕜 := 𝕜) h f)
    rw [doubleOpRep_apply, semidirectLpRep_inv, LinearIsometryEquiv.symm_apply_apply] at hf
    exact hf.symm

theorem isHomogeneous_iff_doubleOpRep (A : LpG →L[𝕜] LpG) :
    IsHomogeneous A ↔ ∀ t : PosReal, doubleOpRep ⟨t, 1⟩ ⟨t, 1⟩ A = A := by
  exact forall_congr' fun t ↦ commute_semidirectLpRep_iff_doubleOpRep ⟨t, 1⟩ A

theorem isShiftInvariant_iff_doubleOpRep (A : LpG →L[𝕜] LpG) :
    IsShiftInvariant A ↔ ∀ g : G, doubleOpRep ⟨1, g⟩ ⟨1, g⟩ A = A := by
  exact forall_congr' fun g ↦ commute_semidirectLpRep_iff_doubleOpRep ⟨1, g⟩ A

/-- An operator `A` is both homogeneous and shift-invariant if and only if it commutes with the
full representation `ρ(h)` for every `h ∈ Ḡ`. -/
theorem isHomogeneous_and_isShiftInvariant_iff_forall_commute (A : LpG →L[𝕜] LpG) :
    IsHomogeneous A ∧ IsShiftInvariant A ↔
      ∀ h : HomogeneousSemidirect G,
        Commute A ((semidirectLpRep (𝕜 := 𝕜) h).toContinuousLinearEquiv.toContinuousLinearMap) := by
  constructor
  · rintro ⟨hhom, hshift⟩ h
    let h₁ : HomogeneousSemidirect G := ⟨h.fst, 1⟩
    let h₂ : HomogeneousSemidirect G := ⟨1, HomogeneousGroup.dilation h.fst.val⁻¹ h.snd⟩
    have hsplit : h = h₁ * h₂ := by
      ext
      · simp [h₁, h₂]
      · simp [h₁, h₂, HomogeneousGroup.dilation_dilation_inv h.fst.pos]
    rw [hsplit]
    have hrep :
        (semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p)
          (h₁ * h₂)).toContinuousLinearEquiv.toContinuousLinearMap =
        ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p)
          h₁).toContinuousLinearEquiv.toContinuousLinearMap) *
        ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p)
          h₂).toContinuousLinearEquiv.toContinuousLinearMap) := by
      ext1 f
      exact semidirectLpRep_mul_apply (𝕜 := 𝕜) (E := E) (p := p) h₁ h₂ f
    rw [hrep]
    exact (hhom h.fst).mul_right (hshift _)
  · intro hall
    exact ⟨fun t ↦ hall ⟨t, 1⟩, fun g ↦ hall ⟨1, g⟩⟩

end DefinitionsAndAlgebra

section HilbertAdjoint

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

local notation "LpG2" => Lp E 2 (HomogeneousGroup.haarMeasure G)

private lemma adjoint_semidirectLpRep (h : HomogeneousSemidirect G) :
    ContinuousLinearMap.adjoint
      (semidirectLpRep (𝕜 := 𝕜) (E := E) (p := 2) h).toContinuousLinearEquiv.toContinuousLinearMap =
    (semidirectLpRep (𝕜 := 𝕜) (E := E) (p := 2)
      h⁻¹).toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine ext_inner_left 𝕜 fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change @inner 𝕜 LpG2 _ (semidirectLpRep (𝕜 := 𝕜) h g) f =
    @inner 𝕜 LpG2 _ g (semidirectLpRep (𝕜 := 𝕜) h⁻¹ f)
  rw [semidirectLpRep_inv]
  have h1 := (semidirectLpRep (𝕜 := 𝕜) h).symm.inner_map_map (semidirectLpRep (𝕜 := 𝕜) h g) f
  rw [LinearIsometryEquiv.symm_apply_apply] at h1
  exact h1.symm

/-- On `L²(G; E)`, the Hilbert adjoint of a homogeneous operator is homogeneous. -/
theorem isHomogeneous_adjoint {A : LpG2 →L[𝕜] LpG2} (hA : IsHomogeneous A) :
    IsHomogeneous (ContinuousLinearMap.adjoint A) := by
  dsimp only [IsHomogeneous]
  intro t
  have hinv : (⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ = ⟨t⁻¹, 1⟩ := by
    ext <;> simp [HomogeneousGroup.dilation_apply_one]
  have hcomm := congr_arg ContinuousLinearMap.adjoint (hA t⁻¹)
  change ContinuousLinearMap.adjoint (A.comp
      (semidirectLpRep (𝕜 := 𝕜) (E := E) (p := 2)
        ⟨t⁻¹, 1⟩).toContinuousLinearEquiv.toContinuousLinearMap) =
    ContinuousLinearMap.adjoint ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := 2)
      ⟨t⁻¹, 1⟩).toContinuousLinearEquiv.toContinuousLinearMap.comp A) at hcomm
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_semidirectLpRep, ← hinv, inv_inv] at hcomm
  exact hcomm.symm

/-- On `L²(G; E)`, the Hilbert adjoint of a shift-invariant operator is shift-invariant. -/
theorem isShiftInvariant_adjoint {A : LpG2 →L[𝕜] LpG2} (hA : IsShiftInvariant A) :
    IsShiftInvariant (ContinuousLinearMap.adjoint A) := by
  dsimp only [IsShiftInvariant]
  intro g
  have hinv : (⟨1, g⟩ : HomogeneousSemidirect G)⁻¹ = ⟨1, g⁻¹⟩ := by
    ext <;> simp [HomogeneousGroup.dilation_one]
  have hcomm := congr_arg ContinuousLinearMap.adjoint (hA g⁻¹)
  change ContinuousLinearMap.adjoint (A.comp
      (semidirectLpRep (𝕜 := 𝕜) (E := E) (p := 2)
        ⟨1, g⁻¹⟩).toContinuousLinearEquiv.toContinuousLinearMap) =
    ContinuousLinearMap.adjoint ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := 2)
      ⟨1, g⁻¹⟩).toContinuousLinearEquiv.toContinuousLinearMap.comp A) at hcomm
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_semidirectLpRep, ← hinv, inv_inv] at hcomm
  exact hcomm.symm

end HilbertAdjoint

/-! ### 2. Symbol invariance and constancy corollaries (lines 652–658) -/

section SymbolInvariance

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- Corollary (lines 653–657): the Simonenko symbol of a homogeneous operator is left-invariant
under the dilation subgroup `ℝ₊ ⊂ Ḡ`. -/
theorem simonenkoSymbol_of_isHomogeneous {F_e : Set G} (hFe : MeasurableSet F_e)
    {A : LpG →L[𝕜] LpG} (hA : IsHomogeneous A) (t₀ : PosReal) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe A (⟨t₀, 1⟩ * h) = simonenkoSymbol F_e hFe A h := by
  let k : HomogeneousSemidirect G := ⟨t₀, 1⟩
  have hfix : doubleOpRep k k A = A := (isHomogeneous_iff_doubleOpRep A).mp hA t₀
  calc simonenkoSymbol F_e hFe A (k * h)
    _ = simonenkoSymbol F_e hFe (doubleOpRep k k A) (k * h) := by rw [hfix]
    _ = simonenkoSymbol F_e hFe A (k⁻¹ * (k * h)) :=
        congrFun (simonenkoSymbol_intertwine F_e hFe A k) (k * h)
    _ = simonenkoSymbol F_e hFe A h := by rw [inv_mul_cancel_left]

theorem simonenkoSymbol_apply_dilation_one_of_isHomogeneous {F_e : Set G} (hFe : MeasurableSet F_e)
    {A : LpG →L[𝕜] LpG} (hA : IsHomogeneous A) (t : PosReal) :
    simonenkoSymbol F_e hFe A ⟨t, 1⟩ = simonenkoSymbol F_e hFe A 1 := by
  have h1 : (⟨t, 1⟩ : HomogeneousSemidirect G) = (⟨t, 1⟩ : HomogeneousSemidirect G) * 1 :=
    (mul_one (⟨t, 1⟩ : HomogeneousSemidirect G)).symm
  rw [h1, simonenkoSymbol_of_isHomogeneous hFe hA t 1]

/-- Corollary (lines 653–657): the Simonenko symbol of a shift-invariant operator is
left-invariant under the translation subgroup `G ⊂ Ḡ`. -/
theorem simonenkoSymbol_of_isShiftInvariant {F_e : Set G} (hFe : MeasurableSet F_e)
    {A : LpG →L[𝕜] LpG} (hA : IsShiftInvariant A) (g₀ : G) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe A (⟨1, g₀⟩ * h) = simonenkoSymbol F_e hFe A h := by
  let k : HomogeneousSemidirect G := ⟨1, g₀⟩
  have hfix : doubleOpRep k k A = A := (isShiftInvariant_iff_doubleOpRep A).mp hA g₀
  calc simonenkoSymbol F_e hFe A (k * h)
    _ = simonenkoSymbol F_e hFe (doubleOpRep k k A) (k * h) := by rw [hfix]
    _ = simonenkoSymbol F_e hFe A (k⁻¹ * (k * h)) :=
        congrFun (simonenkoSymbol_intertwine F_e hFe A k) (k * h)
    _ = simonenkoSymbol F_e hFe A h := by rw [inv_mul_cancel_left]

theorem simonenkoSymbol_apply_one_shift_of_isShiftInvariant {F_e : Set G} (hFe : MeasurableSet F_e)
    {A : LpG →L[𝕜] LpG} (hA : IsShiftInvariant A) (g : G) :
    simonenkoSymbol F_e hFe A ⟨1, g⟩ = simonenkoSymbol F_e hFe A 1 := by
  have h1 : (⟨1, g⟩ : HomogeneousSemidirect G) = (⟨1, g⟩ : HomogeneousSemidirect G) * 1 :=
    (mul_one (⟨1, g⟩ : HomogeneousSemidirect G)).symm
  rw [h1, simonenkoSymbol_of_isShiftInvariant hFe hA g 1]

/-- Corollary (line 658): a homogeneous shift-invariant operator has constant Simonenko symbol
across all of `Ḡ`. -/
theorem simonenkoSymbol_const_of_isHomogeneous_isShiftInvariant {F_e : Set G}
    (hFe : MeasurableSet F_e) {A : LpG →L[𝕜] LpG}
    (hhom : IsHomogeneous A) (hshift : IsShiftInvariant A) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe A h = simonenkoSymbol F_e hFe A 1 := by
  have hsplit : h = (⟨1, h.snd⟩ : HomogeneousSemidirect G) * ⟨h.fst, 1⟩ := by
    ext
    · simp
    · simp
  rw [hsplit, simonenkoSymbol_of_isShiftInvariant hFe hshift h.snd ⟨h.fst, 1⟩,
    simonenkoSymbol_apply_dilation_one_of_isHomogeneous hFe hhom h.fst]

end SymbolInvariance

/-! ### 3. Uniqueness lemmas for homogeneous and shift-invariant operators (lines 661–679) -/

section UniquenessLemmas

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

private lemma tendsto_indicatorProjLp_dilation_one (hp : p ≠ ∞)
    {F_e : Set G} (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e) (f : LpG) :
    Tendsto
      (fun n : ℕ ↦
        indicatorProjLp μG p 𝕜
          ((⟨⟨(n : ℝ) + 1, by positivity⟩, 1⟩ : HomogeneousSemidirect G) • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set _ hFe) f)
      atTop (𝓝 f) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨r, hr_pos, hr_sub⟩ := HomogeneousGroup.exists_homBall_subset_nhds hF_nhds
  let F_n : ℕ → Set G := fun n ↦
    (⟨⟨(n : ℝ) + 1, by positivity⟩, 1⟩ : HomogeneousSemidirect G) • F_e
  have hFn_meas : ∀ n : ℕ, MeasurableSet (F_n n) := fun n ↦
    HomogeneousSemidirect.measurableSet_smul_set _ hFe
  have hcov : ∀ x : G, ∃ N : ℕ, ∀ n ≥ N, x ∈ F_n n := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (HomogeneousGroup.homNorm x / r)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : HomogeneousGroup.homNorm x / r < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_add_right_of_le hn)
    have hnorm : HomogeneousGroup.homNorm (HomogeneousGroup.dilation ((n : ℝ) + 1)⁻¹ x) < r := by
      rw [HomogeneousGroup.homNorm_dilation (inv_nonneg.mpr hn_pos.le)]
      have hmul : HomogeneousGroup.homNorm x < ((n : ℝ) + 1) * r := (div_lt_iff₀ hr_pos).mp hlt
      calc ((n : ℝ) + 1)⁻¹ * HomogeneousGroup.homNorm x
        _ < ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * r) :=
            mul_lt_mul_of_pos_left hmul (inv_pos.mpr hn_pos)
        _ = r := inv_mul_cancel_left₀ hn_pos.ne' r
    have hmem_ball : HomogeneousGroup.dilation ((n : ℝ) + 1)⁻¹ x ∈
        HomogeneousGroup.homBall (1 : G) r := by
      rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_def, inv_one, one_mul]
      exact hnorm
    refine ⟨HomogeneousGroup.dilation ((n : ℝ) + 1)⁻¹ x, hr_sub hmem_ball, ?_⟩
    change (1 : G) * HomogeneousGroup.dilation ((n : ℝ) + 1)
      (HomogeneousGroup.dilation ((n : ℝ) + 1)⁻¹ x) = x
    rw [one_mul, HomogeneousGroup.dilation_dilation_inv hn_pos]
  let g_n : ℕ → G → ℝ := fun n x ↦ ‖(F_n n).indicator (f : G → E) x - (f : G → E) x‖ ^ p.toReal
  have hgn_meas : ∀ n : ℕ, AEStronglyMeasurable (g_n n) μG := fun n ↦
    (((Lp.aestronglyMeasurable f).indicator (hFn_meas n)).sub
      (Lp.aestronglyMeasurable f)).norm.aemeasurable.pow_const p.toReal |>.aestronglyMeasurable
  let bound : G → ℝ := fun x ↦ (2 * ‖(f : G → E) x‖) ^ p.toReal
  have hbound_int : Integrable bound μG := by
    have h1 : Integrable (fun x ↦ ‖(f : G → E) x‖ ^ p.toReal) μG :=
      (Lp.memLp f).integrable_norm_rpow (zero_lt_one.trans_le Fact.out).ne' hp
    have heq : bound = fun x ↦ (2 : ℝ) ^ p.toReal * ‖(f : G → E) x‖ ^ p.toReal := by
      ext x; exact Real.mul_rpow zero_le_two (norm_nonneg _)
    rw [heq]
    exact h1.const_mul _
  have hgn_le : ∀ n : ℕ, ∀ᵐ x ∂μG, ‖g_n n x‖ ≤ bound x := by
    intro n
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
    calc ‖(F_n n).indicator (f : G → E) x - (f : G → E) x‖
      _ ≤ ‖(F_n n).indicator (f : G → E) x‖ + ‖(f : G → E) x‖ := norm_sub_le _ _
      _ ≤ ‖(f : G → E) x‖ + ‖(f : G → E) x‖ :=
          add_le_add_left (norm_indicator_le_norm_self (f : G → E) x) _
      _ = 2 * ‖(f : G → E) x‖ := by ring
  have hgn_lim : ∀ᵐ x ∂μG, Tendsto (fun n : ℕ ↦ g_n n x) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    obtain ⟨N, hN⟩ := hcov x
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    simp [g_n, Set.indicator_of_mem (hN n hn), Real.zero_rpow hp_pos.ne']
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x, g_n n x ∂μG) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence bound hgn_meas hbound_int hgn_le hgn_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : (fun n : ℕ ↦
      ‖indicatorProjLp μG p 𝕜 (F_n n) (hFn_meas n) f - f‖) =
      fun n : ℕ ↦ (∫ x, g_n n x ∂μG) ^ (1 / p.toReal) := by
    ext n
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hp
        (Lp.aestronglyMeasurable _), ← ENNReal.toReal_rpow]
    congr 1
    have hdiff_ae : (⇑(indicatorProjLp μG p 𝕜 (F_n n) (hFn_meas n) f - f)) =ᵐ[μG]
        fun x ↦ (F_n n).indicator (f : G → E) x - (f : G → E) x := by
      filter_upwards [Lp.coeFn_sub (indicatorProjLp μG p 𝕜 (F_n n) (hFn_meas n) f) f,
        coeFn_indicatorProjLp (𝕜 := 𝕜) (hFn_meas n) f] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have hnonneg : 0 ≤ᵐ[μG] g_n n :=
      Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg (hgn_meas n)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hdiff_ae] with x hx
    rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [hnorm_eq]
  have hrpow0 : (0 : ℝ) ^ (1 / p.toReal) = 0 := Real.zero_rpow (one_div_ne_zero hp_pos.ne')
  rw [← hrpow0]
  exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hint_lim

private lemma haarMeasure_singleton_one_eq_zero [Nontrivial G] : μG ({(1 : G)}) = 0 := by
  have hQ : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hlim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (((((n : ℝ) + 1)⁻¹ : ℝ) ^ HomogeneousGroup.homDim G)) *
        HomogeneousGroup.unitBallVol G)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ) ^ HomogeneousGroup.homDim G)
        atTop (𝓝 0) := by
      have hc := ((continuous_id.rpow_const (fun _ ↦ Or.inr hQ.le)).tendsto 0).comp hinv
      simpa only [Function.comp_def, id_eq, Real.zero_rpow hQ.ne'] using hc
    have h0 : (0 : ℝ≥0∞) = ENNReal.ofReal 0 * HomogeneousGroup.unitBallVol G := by simp
    rw [h0]
    exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp hpow)
      (Or.inr HomogeneousGroup.unitBallVol_ne_top)
  have hle : ∀ n : ℕ, μG ({(1 : G)}) ≤
      ENNReal.ofReal (((((n : ℝ) + 1)⁻¹ : ℝ) ^ HomogeneousGroup.homDim G)) *
        HomogeneousGroup.unitBallVol G := fun n ↦ by
    have hr : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [← HomogeneousGroup.haarMeasure_homBall (G := G) 1 hr]
    exact measure_mono (Set.singleton_subset_iff.mpr (HomogeneousGroup.mem_homBall_self 1 hr))
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle) (by simp)

private lemma norm_compl_homBall_indicatorProjLp_tendsto_zero (hp : p ≠ ∞)
    (v : LpG) :
    Tendsto
      (fun r : ℝ ↦
        ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) r)ᶜ
          (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl v‖)
      atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let g_r : ℝ → G → ℝ := fun r x ↦
    ‖(HomogeneousGroup.homBall (1 : G) r)ᶜ.indicator (v : G → E) x‖ ^ p.toReal
  have hgr_meas : ∀ r : ℝ, AEStronglyMeasurable (g_r r) μG := fun r ↦
    ((Lp.aestronglyMeasurable v).indicator
      (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl).norm.aemeasurable.pow_const
        p.toReal |>.aestronglyMeasurable
  let bound : G → ℝ := fun x ↦ ‖(v : G → E) x‖ ^ p.toReal
  have hbound_int : Integrable bound μG :=
    (Lp.memLp v).integrable_norm_rpow (zero_lt_one.trans_le Fact.out).ne' hp
  have hgr_le : ∀ r : ℝ, ∀ᵐ x ∂μG, ‖g_r r x‖ ≤ bound x := fun r ↦
    .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_indicator_le_norm_self _ _) hp_pos.le
  have hgr_lim : ∀ᵐ x ∂μG, Tendsto (fun r : ℝ ↦ g_r r x) atTop (𝓝 0) :=
    .of_forall fun x ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := HomogeneousGroup.homNorm x + 1)
        fun r hr ↦ ?_
      have hx_mem : x ∈ HomogeneousGroup.homBall (1 : G) r := by
        rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left]
        linarith
      simp [g_r, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx_mem),
        Real.zero_rpow hp_pos.ne']
  have hint_lim : Tendsto (fun r : ℝ ↦ ∫ x, g_r r x ∂μG) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound (.of_forall hgr_meas)
      (.of_forall hgr_le) hbound_int hgr_lim
  have hnorm_eq : (fun r : ℝ ↦
      ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) r)ᶜ
        (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl v‖) =
      fun r : ℝ ↦ (∫ x, g_r r x ∂μG) ^ (1 / p.toReal) := by
    ext r
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hp
        (Lp.aestronglyMeasurable _), ← ENNReal.toReal_rpow]
    congr 1
    have hnonneg : 0 ≤ᵐ[μG] g_r r :=
      .of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg (hgr_meas r)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_indicatorProjLp (𝕜 := 𝕜)
      (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl v] with x hx
    rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [hnorm_eq]
  have hrpow0 : (0 : ℝ) ^ (1 / p.toReal) = 0 := Real.zero_rpow (one_div_ne_zero hp_pos.ne')
  rw [← hrpow0]
  exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hint_lim

private lemma norm_homBall_indicatorProjLp_tendsto_zero [Nontrivial G] (hp : p ≠ ∞) (y : LpG) :
    Tendsto
      (fun δ : ℝ ↦
        ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) δ)
          (HomogeneousGroup.measurableSet_homBall (1 : G) δ) y‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let g_d : ℝ → G → ℝ := fun δ x ↦
    ‖(HomogeneousGroup.homBall (1 : G) δ).indicator (y : G → E) x‖ ^ p.toReal
  have hgd_meas : ∀ δ : ℝ, AEStronglyMeasurable (g_d δ) μG := fun δ ↦
    ((Lp.aestronglyMeasurable y).indicator
      (HomogeneousGroup.measurableSet_homBall (1 : G) δ)).norm.aemeasurable.pow_const
        p.toReal |>.aestronglyMeasurable
  let bound : G → ℝ := fun x ↦ ‖(y : G → E) x‖ ^ p.toReal
  have hbound_int : Integrable bound μG :=
    (Lp.memLp y).integrable_norm_rpow (zero_lt_one.trans_le Fact.out).ne' hp
  have hgd_le : ∀ δ : ℝ, ∀ᵐ x ∂μG, ‖g_d δ x‖ ≤ bound x := fun δ ↦
    .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_indicator_le_norm_self _ _) hp_pos.le
  have hne_one : ∀ᵐ x ∂μG, x ≠ (1 : G) :=
    ae_iff.mpr (by simpa using haarMeasure_singleton_one_eq_zero (G := G))
  have hgd_lim : ∀ᵐ x ∂μG, Tendsto (fun δ : ℝ ↦ g_d δ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [hne_one] with x hx1
    have hnorm_pos : 0 < HomogeneousGroup.homNorm x :=
      (HomogeneousGroup.homNorm_nonneg x).lt_of_ne'
        (fun h0 ↦ hx1 (HomogeneousGroup.homNorm_eq_zero_iff.mp h0))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hnorm_pos] with δ hδ
    have hx_not : x ∉ HomogeneousGroup.homBall (1 : G) δ := by
      rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left]
      exact not_lt.mpr hδ.2.le
    simp [g_d, Set.indicator_of_notMem hx_not, Real.zero_rpow hp_pos.ne']
  have hint_lim : Tendsto (fun δ : ℝ ↦ ∫ x, g_d δ x ∂μG) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound (.of_forall hgd_meas)
      (.of_forall hgd_le) hbound_int hgd_lim
  have hnorm_eq : (fun δ : ℝ ↦
      ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) δ)
        (HomogeneousGroup.measurableSet_homBall (1 : G) δ) y‖) =
      fun δ : ℝ ↦ (∫ x, g_d δ x ∂μG) ^ (1 / p.toReal) := by
    ext δ
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hp
        (Lp.aestronglyMeasurable _), ← ENNReal.toReal_rpow]
    congr 1
    have hnonneg : 0 ≤ᵐ[μG] g_d δ :=
      .of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg (hgd_meas δ)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_indicatorProjLp (𝕜 := 𝕜)
      (HomogeneousGroup.measurableSet_homBall (1 : G) δ) y] with x hx
    rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [hnorm_eq]
  have hrpow0 : (0 : ℝ) ^ (1 / p.toReal) = 0 := Real.zero_rpow (one_div_ne_zero hp_pos.ne')
  have hcont : ContinuousAt (fun z : ℝ ↦ z ^ (1 / p.toReal)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
  have hcomp := hcont.tendsto.comp hint_lim
  simpa only [Function.comp_def, hrpow0] using hcomp

private lemma smul_homBall_one (t : PosReal) (r : ℝ) (_hr : 0 < r) :
    ((⟨t, 1⟩ : HomogeneousSemidirect G) • HomogeneousGroup.homBall (1 : G) r) =
      HomogeneousGroup.homBall (1 : G) (t.val * r) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
  simp only [inv_one, one_mul, HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left,
    HomogeneousGroup.homNorm_dilation (inv_pos.mpr t.pos).le, inv_mul_lt_iff₀ t.pos]

private lemma semidirectLpRep_dilation_one_norm_homBall_compl (t : PosReal) (r : ℝ)
    (v : LpG) :
    ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) r)ᶜ
        (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl
        (semidirectLpRep (𝕜 := 𝕜) ⟨t, 1⟩ v)‖ =
      ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (r / t.val))ᶜ
        (HomogeneousGroup.measurableSet_homBall (1 : G) (r / t.val)).compl v‖ := by
  let U : LpG ≃ₗᵢ[𝕜] LpG := semidirectLpRep (𝕜 := 𝕜) ⟨t, 1⟩
  have hset : ((⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ •
      (HomogeneousGroup.homBall (1 : G) r)ᶜ) =
      (HomogeneousGroup.homBall (1 : G) (r / t.val))ᶜ := by
    ext x
    have hinv : (⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ = ⟨t⁻¹, 1⟩ := by
      ext <;> simp [HomogeneousGroup.dilation_apply_one]
    rw [hinv, Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
    have hinv_inv : (t⁻¹ : PosReal).val⁻¹ = t.val := by simp
    rw [inv_one, one_mul]
    change HomogeneousGroup.dilation (t⁻¹ : PosReal).val⁻¹ x ∈ _ ↔ _
    rw [hinv_inv]
    simp only [Set.mem_compl_iff, HomogeneousGroup.mem_homBall_iff,
      HomogeneousGroup.homDist_one_left, HomogeneousGroup.homNorm_dilation t.pos.le,
      not_lt]
    exact (div_le_iff₀' t.pos).symm
  have hcomm := DFunLike.congr_fun
    (indicatorProjLp_comp_semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨t, 1⟩
      (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl) v
  have hcomm' : indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) r)ᶜ
      (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl (U v) =
      U (indicatorProjLp μG p 𝕜 ((⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ •
        (HomogeneousGroup.homBall (1 : G) r)ᶜ)
        (HomogeneousSemidirect.measurableSet_smul_set _
          (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl) v) := hcomm
  change ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) r)ᶜ
      (HomogeneousGroup.measurableSet_homBall (1 : G) r).compl (U v)‖ = _
  rw [hcomm', U.norm_map,
    indicatorProjLp_congr hset _
      (HomogeneousGroup.measurableSet_homBall (1 : G) (r / t.val)).compl]

private lemma eq_zero_of_isCompactOperator_proj_homBall [Nontrivial G] (hp : p ≠ ∞)
    {K : LpG →L[𝕜] LpG} (hK : IsHomogeneous K) {r : ℝ} (hr : 0 < r)
    (hB_cpt : IsCompactOperator
      ((indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) r)
          (HomogeneousGroup.measurableSet_homBall (1 : G) r)).comp
        (K.comp (indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) r)
          (HomogeneousGroup.measurableSet_homBall (1 : G) r))))) :
    K = 0 := by
  let B : Set G := HomogeneousGroup.homBall (1 : G) r
  have hB : MeasurableSet B := HomogeneousGroup.measurableSet_homBall (1 : G) r
  let P_B : LpG →L[𝕜] LpG := indicatorProjLp μG p 𝕜 B hB
  let T : LpG →L[𝕜] LpG := P_B.comp (K.comp P_B)
  have hK_PB : ∀ v : LpG, K (P_B v) = 0 := by
    intro v
    let vB : LpG := P_B v
    have hvB_proj : P_B vB = vB := by
      rw [← ContinuousLinearMap.comp_apply, indicatorProjLp_comp_self]
    let t : ℕ → PosReal := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
    let u : ℕ → LpG := fun n ↦ semidirectLpRep (𝕜 := 𝕜) ⟨t n, 1⟩ vB
    have hu_norm : ∀ n : ℕ, ‖u n‖ = ‖vB‖ := fun n ↦ norm_semidirectLpRep ⟨t n, 1⟩ vB
    have hu_proj : ∀ n : ℕ, P_B (u n) = u n := fun n ↦ by
      have hcomm := DFunLike.congr_fun
        (semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) ⟨t n, 1⟩ hB) vB
      have hsub : ((⟨t n, 1⟩ : HomogeneousSemidirect G) • B) ⊆ B := by
        rw [smul_homBall_one (t n) r hr]
        intro x hx
        rw [HomogeneousGroup.mem_homBall_iff] at hx ⊢
        have htn_le : (t n).val ≤ 1 := by
          dsimp only [t]; exact inv_le_one_of_one_le₀ (by linarith)
        exact hx.trans_le (mul_le_of_le_one_left hr.le htn_le)
      let P_smul : LpG →L[𝕜] LpG := indicatorProjLp μG p 𝕜
        ((⟨t n, 1⟩ : HomogeneousSemidirect G) • B)
        (HomogeneousSemidirect.measurableSet_smul_set ⟨t n, 1⟩ hB)
      have hcomp : P_B.comp P_smul = P_smul := indicatorProjLp_comp_of_subset_right hsub _ hB
      let U : LpG ≃ₗᵢ[𝕜] LpG := semidirectLpRep (𝕜 := 𝕜) ⟨t n, 1⟩
      have hcomm' : U (P_B vB) = P_smul (U vB) := hcomm
      have hu_eq : u n = U (P_B vB) := by simp only [u, U, hvB_proj]
      rw [hu_eq, hcomm', ← ContinuousLinearMap.comp_apply, hcomp, ← hcomm']
    have hT_eq : ∀ n : ℕ, T (u n) = P_B (semidirectLpRep (𝕜 := 𝕜) ⟨t n, 1⟩ (K vB)) := by
      intro n
      dsimp only [T]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hu_proj n]
      have hcomm := DFunLike.congr_fun (hK (t n)).eq vB
      change K (semidirectLpRep (𝕜 := 𝕜) ⟨t n, 1⟩ vB) =
        semidirectLpRep (𝕜 := 𝕜) ⟨t n, 1⟩ (K vB) at hcomm
      rw [hcomm]
    have hcomp_cl : IsCompact (closure (T '' Metric.closedBall 0 ‖vB‖)) :=
      hB_cpt.isCompact_closure_image_closedBall ‖vB‖
    have hmem_cl : ∀ n : ℕ, T (u n) ∈ closure (T '' Metric.closedBall 0 ‖vB‖) := fun n ↦
      subset_closure ⟨u n, by rw [Metric.mem_closedBall, dist_zero_right, hu_norm n], rfl⟩
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hcomp_cl.tendsto_subseq hmem_cl
    have hy_zero_compl : ∀ δ : ℝ, 0 < δ →
        indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) δ)ᶜ
          (HomogeneousGroup.measurableSet_homBall (1 : G) δ).compl y = 0 := by
      intro δ hδ
      let P_c : LpG →L[𝕜] LpG :=
        indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) δ)ᶜ
          (HomogeneousGroup.measurableSet_homBall (1 : G) δ).compl
      have hlim_Pc : Tendsto (fun n : ℕ ↦ P_c (T (u (φ n)))) atTop (𝓝 (P_c y)) :=
        P_c.continuous.continuousAt.tendsto.comp hφ_lim
      have hbound_Pc : ∀ n : ℕ,
          ‖P_c (T (u (φ n)))‖ ≤
            ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (δ / (t (φ n)).val))ᶜ
              (HomogeneousGroup.measurableSet_homBall (1 : G) (δ / (t (φ n)).val)).compl
              (K vB)‖ := fun n ↦ by
        rw [hT_eq (φ n)]
        have hcomm_proj : P_c.comp P_B = P_B.comp P_c := indicatorProjLp_comm _ _
        have hcomp : P_c (P_B (semidirectLpRep (𝕜 := 𝕜) ⟨t (φ n), 1⟩ (K vB))) =
            P_B (P_c (semidirectLpRep (𝕜 := 𝕜) ⟨t (φ n), 1⟩ (K vB))) :=
          DFunLike.congr_fun hcomm_proj _
        rw [hcomp]
        calc ‖P_B (P_c (semidirectLpRep (𝕜 := 𝕜) ⟨t (φ n), 1⟩ (K vB)))‖
          _ ≤ ‖P_c (semidirectLpRep (𝕜 := 𝕜) ⟨t (φ n), 1⟩ (K vB))‖ :=
              norm_indicatorProjLp_le _ _
          _ = _ := semidirectLpRep_dilation_one_norm_homBall_compl (t (φ n)) δ (K vB)
      have hrad_top : Tendsto (fun n : ℕ ↦ δ / (t (φ n)).val) atTop atTop := by
        have hmul : (fun n : ℕ ↦ δ / (t (φ n)).val) =
            fun n ↦ δ * (((φ n : ℕ) : ℝ) + 1) := by
          ext n; dsimp only [t]; rw [div_inv_eq_mul]
        rw [hmul]
        exact tendsto_const_nhds.pos_mul_atTop hδ
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hlim_rhs : Tendsto (fun n : ℕ ↦
          ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (δ / (t (φ n)).val))ᶜ
            (HomogeneousGroup.measurableSet_homBall (1 : G) (δ / (t (φ n)).val)).compl
            (K vB)‖) atTop (𝓝 0) :=
        (norm_compl_homBall_indicatorProjLp_tendsto_zero hp (K vB)).comp hrad_top
      have hnorm0 : Tendsto (fun n : ℕ ↦ ‖P_c (T (u (φ n)))‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ norm_nonneg _) hbound_Pc hlim_rhs
      have hPc_norm : ‖P_c y‖ = 0 :=
        tendsto_nhds_unique hlim_Pc.norm hnorm0
      exact norm_eq_zero.mp hPc_norm
    have hy_eq_ball : ∀ δ : ℝ, 0 < δ →
        indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) δ)
          (HomogeneousGroup.measurableSet_homBall (1 : G) δ) y = y := fun δ hδ ↦ by
      have hadd := DFunLike.congr_fun
        (indicatorProjLp_add_compl (E := E) (μ := μG) (p := p) (𝕜 := 𝕜)
          (HomogeneousGroup.measurableSet_homBall (1 : G) δ)) y
      rw [add_apply, one_apply_eq_self, hy_zero_compl δ hδ, add_zero] at hadd
      exact hadd
    have hy_zero : y = 0 := by
      have hlim_y : Tendsto (fun δ : ℝ ↦
          ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) δ)
            (HomogeneousGroup.measurableSet_homBall (1 : G) δ) y‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖y‖) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        rw [hy_eq_ball δ hδ]
      have h0 : ‖y‖ = 0 :=
        tendsto_nhds_unique hlim_y (norm_homBall_indicatorProjLp_tendsto_zero hp y)
      exact norm_eq_zero.mp h0
    have hT_lim0 : Tendsto (fun n : ℕ ↦ ‖T (u (φ n))‖) atTop (𝓝 0) := by
      simpa [hy_zero] using hφ_lim.norm
    have hT_norm_eq : ∀ n : ℕ, ‖T (u (φ n))‖ =
        ‖indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (r / (t (φ n)).val))
          (HomogeneousGroup.measurableSet_homBall (1 : G) (r / (t (φ n)).val)) (K vB)‖ := by
      intro n
      rw [hT_eq (φ n)]
      let U : LpG ≃ₗᵢ[𝕜] LpG := semidirectLpRep (𝕜 := 𝕜) ⟨t (φ n), 1⟩
      have hset : ((⟨t (φ n), 1⟩ : HomogeneousSemidirect G)⁻¹ • B) =
          HomogeneousGroup.homBall (1 : G) (r / (t (φ n)).val) := by
        ext x
        have hinv : (⟨t (φ n), 1⟩ : HomogeneousSemidirect G)⁻¹ = ⟨(t (φ n))⁻¹, 1⟩ := by
          ext <;> simp [HomogeneousGroup.dilation_apply_one]
        rw [hinv, Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
        have hinv_inv : ((t (φ n))⁻¹ : PosReal).val⁻¹ = (t (φ n)).val := by simp
        rw [inv_one, one_mul]
        change HomogeneousGroup.dilation ((t (φ n))⁻¹ : PosReal).val⁻¹ x ∈ B ↔ _
        rw [hinv_inv]
        simp only [B, HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left,
          HomogeneousGroup.homNorm_dilation (t (φ n)).pos.le, lt_div_iff₀ (t (φ n)).pos]
        rw [mul_comm]
      have hcomm := DFunLike.congr_fun
        (indicatorProjLp_comp_semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) ⟨t (φ n), 1⟩ hB)
        (K vB)
      have hcomm' : indicatorProjLp μG p 𝕜 B hB (U (K vB)) =
          U (indicatorProjLp μG p 𝕜 ((⟨t (φ n), 1⟩ : HomogeneousSemidirect G)⁻¹ • B)
            (HomogeneousSemidirect.measurableSet_smul_set _ hB) (K vB)) := hcomm
      rw [hcomm', U.norm_map,
        indicatorProjLp_congr hset _
          (HomogeneousGroup.measurableSet_homBall (1 : G) (r / (t (φ n)).val))]
    have hKvB_lim : Tendsto (fun n : ℕ ↦ ‖T (u (φ n))‖) atTop (𝓝 ‖K vB‖) := by
      have hsplit_norm : ∀ R : ℝ,
          indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) R)
            (HomogeneousGroup.measurableSet_homBall (1 : G) R) (K vB) =
            K vB - indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) R)ᶜ
              (HomogeneousGroup.measurableSet_homBall (1 : G) R).compl (K vB) := fun R ↦ by
        have hadd := DFunLike.congr_fun
          (indicatorProjLp_add_compl (E := E) (μ := μG) (p := p) (𝕜 := 𝕜)
            (HomogeneousGroup.measurableSet_homBall (1 : G) R)) (K vB)
        rw [add_apply, one_apply_eq_self] at hadd
        exact eq_sub_of_add_eq hadd
      have hrad_top : Tendsto (fun n : ℕ ↦ r / (t (φ n)).val) atTop atTop := by
        have hmul : (fun n : ℕ ↦ r / (t (φ n)).val) =
            fun n ↦ r * (((φ n : ℕ) : ℝ) + 1) := by
          ext n; dsimp only [t]; rw [div_inv_eq_mul]
        rw [hmul]
        exact tendsto_const_nhds.pos_mul_atTop hr
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hcompl0 : Tendsto (fun n : ℕ ↦
          indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (r / (t (φ n)).val))ᶜ
            (HomogeneousGroup.measurableSet_homBall (1 : G) (r / (t (φ n)).val)).compl (K vB))
          atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          ((norm_compl_homBall_indicatorProjLp_tendsto_zero hp (K vB)).comp hrad_top)
      have hball_lim : Tendsto (fun n : ℕ ↦
          indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (r / (t (φ n)).val))
            (HomogeneousGroup.measurableSet_homBall (1 : G) (r / (t (φ n)).val)) (K vB))
          atTop (𝓝 (K vB)) := by
        have heq : (fun n : ℕ ↦
            indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (r / (t (φ n)).val))
              (HomogeneousGroup.measurableSet_homBall (1 : G) (r / (t (φ n)).val)) (K vB)) =
            fun n ↦ K vB -
              indicatorProjLp μG p 𝕜 (HomogeneousGroup.homBall (1 : G) (r / (t (φ n)).val))ᶜ
                (HomogeneousGroup.measurableSet_homBall (1 : G) (r / (t (φ n)).val)).compl
                (K vB) := funext fun n ↦ hsplit_norm _
        rw [heq]
        simpa only [sub_zero] using (tendsto_const_nhds (x := K vB)).sub hcompl0
      simp_rw [hT_norm_eq]
      exact hball_lim.norm
    exact norm_eq_zero.mp (tendsto_nhds_unique hKvB_lim hT_lim0)
  ext1 f
  have hB_nhds : B ∈ 𝓝 (1 : G) := (HomogeneousGroup.isOpen_homBall 1 r).mem_nhds
    (HomogeneousGroup.mem_homBall_self 1 hr)
  let P_n : ℕ → LpG →L[𝕜] LpG := fun n ↦
    indicatorProjLp μG p 𝕜
      ((⟨⟨(n : ℝ) + 1, by positivity⟩, 1⟩ : HomogeneousSemidirect G) • B)
      (HomogeneousSemidirect.measurableSet_smul_set _ hB)
  have hPn_f : Tendsto (fun n : ℕ ↦ P_n n f) atTop (𝓝 f) :=
    tendsto_indicatorProjLp_dilation_one hp hB_nhds hB f
  have hKPn_f : Tendsto (fun n : ℕ ↦ K (P_n n f)) atTop (𝓝 (K f)) :=
    K.continuous.continuousAt.tendsto.comp hPn_f
  have hK_Pn_zero : ∀ n : ℕ, K (P_n n f) = 0 := fun n ↦ by
    let h_n : HomogeneousSemidirect G := ⟨⟨(n : ℝ) + 1, by positivity⟩, 1⟩
    let U_n : LpG ≃ₗᵢ[𝕜] LpG := semidirectLpRep (𝕜 := 𝕜) h_n
    have hP_eq : P_n n f = U_n (P_B (U_n.symm f)) := by
      have hcomm := DFunLike.congr_fun
        (semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) h_n hB)
        (U_n.symm f)
      change U_n (P_B (U_n.symm f)) = P_n n (U_n (U_n.symm f)) at hcomm
      rw [U_n.apply_symm_apply] at hcomm
      exact hcomm.symm
    have hK_comm := DFunLike.congr_fun (hK h_n.fst).eq (P_B (U_n.symm f))
    change K (U_n (P_B (U_n.symm f))) = U_n (K (P_B (U_n.symm f))) at hK_comm
    rw [hP_eq, hK_comm, hK_PB, map_zero]
  have hlim0 : Tendsto (fun n : ℕ ↦ K (P_n n f)) atTop (𝓝 0) := by
    simp_rw [hK_Pn_zero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hKPn_f hlim0

private lemma isCompactOperator_proj_of_locallyEquivAtSymbol [CompleteSpace E]
    {F_e : Set G} (hFe : MeasurableSet F_e) {K : LpG →L[𝕜] LpG}
    (hK : IsHomogeneous K) (hloc : LocallyEquivAtSymbol F_e hFe K 0 1) :
    IsCompactOperator
      ((indicatorProjLp μG p 𝕜 F_e hFe).comp (K.comp (indicatorProjLp μG p 𝕜 F_e hFe))) := by
  have hconst : ∀ t : PosReal,
      (simonenkoSymbol F_e hFe K ⟨t, 1⟩).essentialNorm =
        (simonenkoSymbol F_e hFe K 1).essentialNorm := fun t ↦ by
    rw [simonenkoSymbol_apply_dilation_one_of_isHomogeneous hFe hK t]
  have hlim : Tendsto (fun _ : ℝ ↦ (simonenkoSymbol F_e hFe K 1).essentialNorm)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hloc' : Tendsto
        (fun t : ℝ ↦ if ht : 0 < t then (simonenkoSymbol F_e hFe K ⟨⟨t, ht⟩, 1⟩).essentialNorm
          else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [locallyEquivAtSymbol_def] at hloc
      simpa only [sub_zero] using hloc
    refine hloc'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, hconst ⟨t, ht⟩]
  have hess0 : (simonenkoSymbol F_e hFe K 1).essentialNorm = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hcpt1 : IsCompactOperator (simonenkoSymbol F_e hFe K 1) :=
    ContinuousLinearMap.essentialNorm_eq_zero_iff.mp hess0
  have hsym_eq : simonenkoSymbol F_e hFe K 1 =
      (indicatorProjLp μG p 𝕜 F_e hFe).comp (K.comp (indicatorProjLp μG p 𝕜 F_e hFe)) := by
    ext1 f
    simp [simonenkoSymbol_def, simonenkoPresymbol_def]
  rwa [← hsym_eq]

/-- Essential-norm rigidity for homogeneous operators (`\S~II.2`, lines 661–669): on any
nontrivial homogeneous group `G` and for `1 ≤ p < ∞`, if `K` is homogeneous and `A ~^1 0` in the
neighborhood sense `LocallyEquivAt K 0 1` (assuming `[CompleteSpace E]`), then `K = 0`. -/
theorem homogeneous_eq_of_locallyEquivAt [Nontrivial G] [CompleteSpace E] (hp : p ≠ ∞)
    {A B : LpG →L[𝕜] LpG} (hA : IsHomogeneous A) (hB : IsHomogeneous B)
    (hloc : LocallyEquivAt A B 1) : A = B := by
  have hK : IsHomogeneous (A - B) := isHomogeneous_sub hA hB
  rw [← sub_eq_zero]
  obtain ⟨u, hu_nhds, hu_meas, hRu, _⟩ := hloc 1 zero_lt_one
  obtain ⟨r, hr_pos, hr_sub⟩ := HomogeneousGroup.exists_homBall_subset_nhds hu_nhds
  let B₀ : Set G := HomogeneousGroup.homBall (1 : G) r
  have hB₀ : MeasurableSet B₀ := HomogeneousGroup.measurableSet_homBall (1 : G) r
  have hess_lt : ∀ ε > 0, ((indicatorProjLp μG p 𝕜 B₀ hB₀).comp
      ((A - B).comp (indicatorProjLp μG p 𝕜 B₀ hB₀))).essentialNorm < ε := fun ε hε ↦ by
    obtain ⟨v, hv_nhds, hv_meas, hRv, _⟩ := hloc ε hε
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := HomogeneousGroup.exists_homBall_subset_nhds hv_nhds
    let t : PosReal := ⟨r / δ, div_pos hr_pos hδ_pos⟩
    let Bδ : Set G := HomogeneousGroup.homBall (1 : G) δ
    have hBδ : MeasurableSet Bδ := HomogeneousGroup.measurableSet_homBall (1 : G) δ
    have hsmul : ((⟨t, 1⟩ : HomogeneousSemidirect G) • Bδ) = B₀ := by
      rw [smul_homBall_one t δ hδ_pos]
      congr 1; dsimp only [t]; exact div_mul_cancel₀ r hδ_pos.ne'
    let Pδ : LpG →L[𝕜] LpG := indicatorProjLp μG p 𝕜 Bδ hBδ
    let P₀ : LpG →L[𝕜] LpG := indicatorProjLp μG p 𝕜 B₀ hB₀
    have hconj : P₀.comp ((A - B).comp P₀) =
        doubleOpRep ⟨t, 1⟩ ⟨t, 1⟩ (Pδ.comp ((A - B).comp Pδ)) := by
      ext1 f
      simp only [ContinuousLinearMap.comp_apply, doubleOpRep_apply]
      let U : LpG ≃ₗᵢ[𝕜] LpG := semidirectLpRep (𝕜 := 𝕜) ⟨t, 1⟩
      have hcomm1 : U (Pδ (U.symm (P₀ f))) = P₀ (U (U.symm (P₀ f))) := by
        have h1 := DFunLike.congr_fun
          (semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) ⟨t, 1⟩ hBδ)
          (U.symm (P₀ f))
        rw [indicatorProjLp_congr hsmul _ hB₀] at h1
        exact h1
      have hPδ_symm : Pδ (U.symm (P₀ f)) = U.symm (P₀ f) := by
        rw [U.apply_symm_apply, ← ContinuousLinearMap.comp_apply,
          indicatorProjLp_comp_self] at hcomm1
        exact (U.symm_apply_apply _).symm.trans (congrArg U.symm hcomm1)
      have hK_comm : (A - B) (U (U.symm (P₀ f))) = U ((A - B) (U.symm (P₀ f))) :=
        DFunLike.congr_fun (hK t).eq (U.symm (P₀ f))
      rw [U.apply_symm_apply] at hK_comm
      have hcomm2 : U (Pδ ((A - B) (U.symm (P₀ f)))) = P₀ (U ((A - B) (U.symm (P₀ f)))) := by
        have h1 := DFunLike.congr_fun
          (semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) ⟨t, 1⟩ hBδ)
          ((A - B) (U.symm (P₀ f)))
        rw [indicatorProjLp_congr hsmul _ hB₀] at h1
        exact h1
      change P₀ ((A - B) (P₀ f)) = U (Pδ ((A - B) (Pδ (semidirectLpRep (𝕜 := 𝕜) ⟨t, 1⟩⁻¹ f))))
      have hinv_eq : semidirectLpRep (𝕜 := 𝕜) ⟨t, 1⟩⁻¹ f = U.symm f := by rw [semidirectLpRep_inv]
      have hPδ_f : Pδ (U.symm f) = U.symm (P₀ f) := by
        have h1 := DFunLike.congr_fun
          (semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) ⟨t, 1⟩ hBδ)
          (U.symm f)
        have h1' : U (Pδ (U.symm f)) = P₀ (U (U.symm f)) := by
          rw [indicatorProjLp_congr hsmul _ hB₀] at h1
          exact h1
        rw [U.apply_symm_apply] at h1'
        exact (U.symm_apply_apply _).symm.trans (congrArg U.symm h1')
      rw [hinv_eq, hPδ_f, hcomm2, ← hK_comm]
    rw [hconj, essentialNorm_doubleOpRep]
    calc (Pδ.comp ((A - B).comp Pδ)).essentialNorm
      _ ≤ ‖Pδ‖ * ((A - B).comp Pδ).essentialNorm :=
          ContinuousLinearMap.essentialNorm_comp_le_left _ _
      _ ≤ 1 * ((A - B).comp Pδ).essentialNorm :=
          mul_le_mul_of_nonneg_right (opNorm_indicatorProjLp_le hBδ)
            (ContinuousLinearMap.essentialNorm_nonneg _)
      _ = ((A - B).comp Pδ).essentialNorm := one_mul _
      _ ≤ ((A - B).comp (indicatorProjLp μG p 𝕜 v hv_meas)).essentialNorm :=
          essentialNorm_comp_indicatorProjLp_mono (A - B) hδ_sub hBδ hv_meas
      _ < ε := hRv
  have hess0 : ((indicatorProjLp μG p 𝕜 B₀ hB₀).comp
      ((A - B).comp (indicatorProjLp μG p 𝕜 B₀ hB₀))).essentialNorm = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (hess_lt ε hε).le.trans (by linarith))
      (ContinuousLinearMap.essentialNorm_nonneg _)
  exact eq_zero_of_isCompactOperator_proj_homBall hp hK hr_pos
    (ContinuousLinearMap.essentialNorm_eq_zero_iff.mp hess0)

/-- Section 4 Lemma 1 (lines 661–669): for two homogeneous operators `A, B : B(Lᵖ(G))` on a
nontrivial homogeneous group `G` (`[Nontrivial G]`, `[CompleteSpace E]`, `1 ≤ p < ∞`) with `F_e`
a measurable neighborhood of `1 ∈ G`, the following are equivalent:
1. `LocallyEquivAtSymbol F_e hFe A B 1` (`lim_{t → 0⁺} ‖S_{A - B}(t, 1)‖_ess = 0`),
2. `S_A(t, 1) = S_B(t, 1)` for some `t ∈ ℝ₊`,
3. `A = B`.
Furthermore, if `F_e` is compact then these are also equivalent to `LocallyEquivAt A B 1`
(see `homogeneous_eq_of_locallyEquivAt` and `locallyEquivAtSymbol_iff_locallyEquivAt`). -/
theorem homogeneous_eq_iff_simonenkoSymbol [Nontrivial G] [CompleteSpace E] (hp : p ≠ ∞)
    {F_e : Set G} (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG} (hA : IsHomogeneous A) (hB : IsHomogeneous B) :
    List.TFAE
      [ LocallyEquivAtSymbol F_e hFe A B 1,
        ∃ t : PosReal, simonenkoSymbol F_e hFe A ⟨t, 1⟩ = simonenkoSymbol F_e hFe B ⟨t, 1⟩,
        A = B ] := by
  have hK : IsHomogeneous (A - B) := isHomogeneous_sub hA hB
  tfae_have 1 → 3 := by
    intro hloc
    have hK_loc : LocallyEquivAtSymbol F_e hFe (A - B) 0 1 := by
      rw [locallyEquivAtSymbol_def] at hloc ⊢
      simpa only [sub_zero] using hloc
    have hcpt_Fe : IsCompactOperator ((indicatorProjLp μG p 𝕜 F_e hFe).comp
        ((A - B).comp (indicatorProjLp μG p 𝕜 F_e hFe))) :=
      isCompactOperator_proj_of_locallyEquivAtSymbol hFe hK hK_loc
    obtain ⟨r, hr_pos, hr_sub⟩ := HomogeneousGroup.exists_homBall_subset_nhds hF_nhds
    let B₀ : Set G := HomogeneousGroup.homBall (1 : G) r
    have hB₀ : MeasurableSet B₀ := HomogeneousGroup.measurableSet_homBall (1 : G) r
    have hcpt_B₀ : IsCompactOperator ((indicatorProjLp μG p 𝕜 B₀ hB₀).comp
        ((A - B).comp (indicatorProjLp μG p 𝕜 B₀ hB₀))) := by
      have heq : (indicatorProjLp μG p 𝕜 B₀ hB₀).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 B₀ hB₀)) =
          (indicatorProjLp μG p 𝕜 B₀ hB₀).comp
            (((indicatorProjLp μG p 𝕜 F_e hFe).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 F_e hFe))).comp
              (indicatorProjLp μG p 𝕜 B₀ hB₀)) := by
        calc (indicatorProjLp μG p 𝕜 B₀ hB₀).comp
                ((A - B).comp (indicatorProjLp μG p 𝕜 B₀ hB₀))
          _ = (indicatorProjLp μG p 𝕜 B₀ hB₀).comp
                ((A - B).comp ((indicatorProjLp μG p 𝕜 F_e hFe).comp
                  (indicatorProjLp μG p 𝕜 B₀ hB₀))) := by
              rw [indicatorProjLp_comp_of_subset_right hr_sub hB₀ hFe]
          _ = ((indicatorProjLp μG p 𝕜 B₀ hB₀).comp (indicatorProjLp μG p 𝕜 F_e hFe)).comp
                ((A - B).comp ((indicatorProjLp μG p 𝕜 F_e hFe).comp
                  (indicatorProjLp μG p 𝕜 B₀ hB₀))) := by
              rw [indicatorProjLp_comp_of_subset hr_sub hB₀ hFe]
          _ = _ := by
              simp only [ContinuousLinearMap.comp_assoc]
      rw [heq]
      have h1 : IsCompactOperator (((indicatorProjLp μG p 𝕜 F_e hFe).comp
          ((A - B).comp (indicatorProjLp μG p 𝕜 F_e hFe))).comp
          (indicatorProjLp μG p 𝕜 B₀ hB₀)) := by
        convert hcpt_Fe.comp_clm (indicatorProjLp μG p 𝕜 B₀ hB₀); rfl
      convert h1.clm_comp (indicatorProjLp μG p 𝕜 B₀ hB₀); rfl
    exact sub_eq_zero.mp (eq_zero_of_isCompactOperator_proj_homBall hp hK hr_pos hcpt_B₀)
  tfae_have 3 → 2 := by
    rintro rfl
    exact ⟨1, rfl⟩
  tfae_have 2 → 1 := by
    rintro ⟨t, ht_eq⟩
    have hsym0 : simonenkoSymbol F_e hFe (A - B) 1 = 0 := by
      rw [← simonenkoSymbol_apply_dilation_one_of_isHomogeneous hFe hK t,
        simonenkoSymbol_sub, ht_eq, sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [dite_eq_left hs, simonenkoSymbol_apply_dilation_one_of_isHomogeneous hFe hK ⟨s, hs⟩,
      hsym0, ContinuousLinearMap.essentialNorm_zero]
  tfae_finish

/-- Variant of Section 4 Lemma 1 including direct local equivalence `LocallyEquivAt A B 1`
in the equivalence list. -/
theorem homogeneous_eq_tfae_locallyEquivAt [Nontrivial G] [CompleteSpace E] (hp : p ≠ ∞)
    {F_e : Set G} (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG} (hA : IsHomogeneous A) (hB : IsHomogeneous B) :
    List.TFAE
      [ LocallyEquivAt A B 1,
        LocallyEquivAtSymbol F_e hFe A B 1,
        ∃ t : PosReal, simonenkoSymbol F_e hFe A ⟨t, 1⟩ = simonenkoSymbol F_e hFe B ⟨t, 1⟩,
        A = B ] := by
  have h1 := homogeneous_eq_iff_simonenkoSymbol hp hF_nhds hFe hA hB
  tfae_have 1 → 4 := homogeneous_eq_of_locallyEquivAt hp hA hB
  tfae_have 4 → 1 := by
    rintro rfl
    intro ε hε
    exact ⟨Set.univ, univ_mem, MeasurableSet.univ,
      by simp [sub_self, hε], by simp [sub_self, hε]⟩
  tfae_have 2 ↔ 3 := h1.out 1 2
  tfae_have 3 ↔ 4 := h1.out 2 3
  tfae_finish

/-- Section 4 Lemma 2 (lines 671–679): for two homogeneous shift-invariant operators
`A, B : B(Lᵖ(G))` on a nontrivial homogeneous group `G` (`[Nontrivial G]`, `[CompleteSpace E]`,
`1 ≤ p < ∞`) with `F_e` a measurable neighborhood of `1 ∈ G`, the following are equivalent:
1. `∃ g : G, LocallyEquivAtSymbol F_e hFe A B g`,
2. `S_A(h) = S_B(h)` for some `h ∈ Ḡ`,
3. `A = B`. -/
theorem homogeneous_shiftInvariant_eq_iff_simonenkoSymbol [Nontrivial G] [CompleteSpace E]
    (hp : p ≠ ∞) {F_e : Set G} (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG}
    (hAhom : IsHomogeneous A) (hAshift : IsShiftInvariant A)
    (hBhom : IsHomogeneous B) (hBshift : IsShiftInvariant B) :
    List.TFAE
      [ ∃ g : G, LocallyEquivAtSymbol F_e hFe A B g,
        ∃ h : HomogeneousSemidirect G,
          simonenkoSymbol F_e hFe A h = simonenkoSymbol F_e hFe B h,
        A = B ] := by
  have hKhom : IsHomogeneous (A - B) := isHomogeneous_sub hAhom hBhom
  have hKshift : IsShiftInvariant (A - B) := isShiftInvariant_sub hAshift hBshift
  have hL1 := homogeneous_eq_iff_simonenkoSymbol hp hF_nhds hFe hAhom hBhom
  have h13 : LocallyEquivAtSymbol F_e hFe A B 1 → A = B := (hL1.out 1 3).mp
  have h23 : (∃ t : PosReal,
      simonenkoSymbol F_e hFe A ⟨t, 1⟩ = simonenkoSymbol F_e hFe B ⟨t, 1⟩) → A = B :=
    (hL1.out 2 3).mp
  tfae_have 1 → 3 := by
    rintro ⟨g, hg⟩
    refine h13 (hg.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht,
      simonenkoSymbol_const_of_isHomogeneous_isShiftInvariant hFe hKhom hKshift ⟨⟨t, ht⟩, g⟩,
      simonenkoSymbol_const_of_isHomogeneous_isShiftInvariant hFe hKhom hKshift ⟨⟨t, ht⟩, 1⟩]
  tfae_have 2 → 3 := by
    rintro ⟨h, hh⟩
    refine h23 ⟨1, ?_⟩
    have h11 : (⟨1, 1⟩ : HomogeneousSemidirect G) = 1 := rfl
    rw [h11, ← sub_eq_zero, ← simonenkoSymbol_sub]
    conv_lhs =>
      rw [← simonenkoSymbol_const_of_isHomogeneous_isShiftInvariant hFe hKhom hKshift h]
    rw [simonenkoSymbol_sub, hh, sub_self]
  tfae_have 3 → 1 := by
    rintro rfl
    exact ⟨1, locallyEquivAtSymbol_refl F_e hFe A 1⟩
  tfae_have 3 → 2 := by
    rintro rfl
    exact ⟨1, rfl⟩
  tfae_finish

/-- Variant of Section 4 Lemma 2 including direct local equivalence `∃ g : G, LocallyEquivAt A B g`
in the equivalence list. -/
theorem homogeneous_shiftInvariant_eq_tfae_locallyEquivAt [Nontrivial G] [CompleteSpace E]
    (hp : p ≠ ∞) {F_e : Set G} (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG}
    (hAhom : IsHomogeneous A) (hAshift : IsShiftInvariant A)
    (hBhom : IsHomogeneous B) (hBshift : IsShiftInvariant B) :
    List.TFAE
      [ ∃ g : G, LocallyEquivAt A B g,
        ∃ g : G, LocallyEquivAtSymbol F_e hFe A B g,
        ∃ h : HomogeneousSemidirect G,
          simonenkoSymbol F_e hFe A h = simonenkoSymbol F_e hFe B h,
        A = B ] := by
  have h2 := homogeneous_shiftInvariant_eq_iff_simonenkoSymbol hp hF_nhds hFe
    hAhom hAshift hBhom hBshift
  have hKshift : IsShiftInvariant (A - B) := isShiftInvariant_sub hAshift hBshift
  tfae_have 1 → 4 := by
    rintro ⟨g, hg⟩
    refine homogeneous_eq_of_locallyEquivAt hp hAhom hBhom fun ε hε ↦ ?_
    obtain ⟨u, hu_nhds, hu, hR, hL⟩ := hg ε hε
    let k : HomogeneousSemidirect G := ⟨1, g⁻¹⟩
    have hk1 : k • g = (1 : G) := by
      change g⁻¹ * HomogeneousGroup.dilation (1 : ℝ) g = 1
      simp
    have hv_nhds : k • u ∈ 𝓝 (1 : G) := hk1 ▸ HomogeneousSemidirect.smul_set_mem_nhds k hu_nhds
    have hv : MeasurableSet (k • u) := HomogeneousSemidirect.measurableSet_smul_set k hu
    have hKfix : doubleOpRep k k (A - B) = A - B :=
      (isShiftInvariant_iff_doubleOpRep (A - B)).mp hKshift g⁻¹
    have hPv : indicatorProjLp μG p 𝕜 (k • u) hv =
        doubleOpRep k k (indicatorProjLp μG p 𝕜 u hu) :=
      (doubleOpRep_diag_indicatorProjLp (E := E) (p := p) (𝕜 := 𝕜) k u hu).symm
    have hcomp_R : (A - B).comp (indicatorProjLp μG p 𝕜 (k • u) hv) =
        doubleOpRep k k ((A - B).comp (indicatorProjLp μG p 𝕜 u hu)) := by
      calc (A - B).comp (indicatorProjLp μG p 𝕜 (k • u) hv)
        _ = (doubleOpRep k k (A - B)).comp (doubleOpRep k k (indicatorProjLp μG p 𝕜 u hu)) := by
            rw [hKfix, hPv]
        _ = doubleOpRep k k ((A - B).comp (indicatorProjLp μG p 𝕜 u hu)) := by
            ext1 f
            simp only [ContinuousLinearMap.comp_apply, doubleOpRep_apply, semidirectLpRep_inv,
              LinearIsometryEquiv.symm_apply_apply]
    have hcomp_L : (indicatorProjLp μG p 𝕜 (k • u) hv).comp (A - B) =
        doubleOpRep k k ((indicatorProjLp μG p 𝕜 u hu).comp (A - B)) := by
      calc (indicatorProjLp μG p 𝕜 (k • u) hv).comp (A - B)
        _ = (doubleOpRep k k (indicatorProjLp μG p 𝕜 u hu)).comp (doubleOpRep k k (A - B)) := by
            rw [hKfix, hPv]
        _ = doubleOpRep k k ((indicatorProjLp μG p 𝕜 u hu).comp (A - B)) := by
            ext1 f
            simp only [ContinuousLinearMap.comp_apply, doubleOpRep_apply, semidirectLpRep_inv,
              LinearIsometryEquiv.symm_apply_apply]
    refine ⟨k • u, hv_nhds, hv, ?_, ?_⟩
    · rwa [hcomp_R, essentialNorm_doubleOpRep]
    · rwa [hcomp_L, essentialNorm_doubleOpRep]
  tfae_have 4 → 1 := by
    rintro rfl
    refine ⟨1, fun ε hε ↦ ⟨Set.univ, univ_mem, MeasurableSet.univ,
      by simp [sub_self, hε], by simp [sub_self, hε]⟩⟩
  tfae_have 2 ↔ 3 := h2.out 1 2
  tfae_have 3 ↔ 4 := h2.out 2 3
  tfae_finish

end UniquenessLemmas

/-! ### 4. Sharpness counterexamples (`F_e = ∅` and trivial `G`) -/

section Sharpness

/-- Sharpness of `F_e ∈ 𝓝 1` in Section 4 Lemma 1: for `F_e = ∅`, the homogeneous operators `1`
and `0` on `L²(ℝ)` have identical symbols `0` everywhere, yet `1 ≠ 0`. -/
theorem not_homogeneous_eq_of_simonenkoSymbol_eq_empty :
    let G := Multiplicative (Fin 1 → ℝ)
    let μG := HomogeneousGroup.haarMeasure G
    ∃ (A B : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG),
      IsHomogeneous A ∧ IsHomogeneous B ∧
      (∀ h : HomogeneousSemidirect G,
        simonenkoSymbol (∅ : Set G) MeasurableSet.empty A h =
          simonenkoSymbol (∅ : Set G) MeasurableSet.empty B h) ∧
      A ≠ B := by
  intro G μG
  refine ⟨1, 0, isHomogeneous_one, isHomogeneous_zero, fun h ↦ ?_, ?_⟩
  · ext1 f
    simp [simonenkoSymbol_def, simonenkoPresymbol_def, indicatorProjLp_empty]
  · intro h10
    have hBallOpen : IsOpen (HomogeneousGroup.homBall (1 : G) 1) :=
      HomogeneousGroup.isOpen_homBall 1 1
    have hBallMeas : MeasurableSet (HomogeneousGroup.homBall (1 : G) 1) :=
      hBallOpen.measurableSet
    have hBallFin : μG (HomogeneousGroup.homBall (1 : G) 1) < ∞ := by
      refine lt_of_le_of_lt (measure_mono ?_)
        (HomogeneousGroup.isCompact_closedHomBall (G := G) 1).measure_lt_top
      intro x hx
      rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_def, inv_one, one_mul] at hx
      exact hx.le
    let u : Lp ℂ 2 μG := indicatorConstLp 2 hBallMeas hBallFin.ne (1 : ℂ)
    have hu_norm : ‖u‖ ≠ 0 := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      have hpos : 0 < μG (HomogeneousGroup.homBall (1 : G) 1) :=
        hBallOpen.measure_pos μG ⟨1,
          HomogeneousGroup.mem_homBall_iff.mpr
            (by rw [HomogeneousGroup.homDist_self (1 : G)]; exact zero_lt_one)⟩
      have hreal : μG.real (HomogeneousGroup.homBall (1 : G) 1) ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hBallFin.ne⟩
      simp [hreal]
    have hu0 : u = 0 := by
      have := DFunLike.congr_fun h10 u
      simpa using this
    exact hu_norm (by rw [hu0, norm_zero])

/-- Sharpness of `[Nontrivial G]` in Section 4 Lemmas 1–2: on the `0`-dimensional homogeneous
group `G = Multiplicative (Fin 0 → ℝ)`, `Lp ℂ 2 μG` is finite-dimensional (`dim = 1`), so every
bounded operator is compact; hence `1` and `0` are homogeneous, shift-invariant, and locally
equivalent (`LocallyEquivAt` and `LocallyEquivAtSymbol` on `F_e = Set.univ`), yet `1 ≠ 0`. -/
theorem not_homogeneous_eq_of_locallyEquivAtSymbol_trivial :
    let G := Multiplicative (Fin 0 → ℝ)
    let μG := HomogeneousGroup.haarMeasure G
    ∃ (A B : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG),
      IsHomogeneous A ∧ IsShiftInvariant A ∧
      IsHomogeneous B ∧ IsShiftInvariant B ∧
      LocallyEquivAt A B 1 ∧
      LocallyEquivAtSymbol (Set.univ : Set G) MeasurableSet.univ A B 1 ∧
      A ≠ B := by
  intro G μG
  have hsub_G : Subsingleton G := ⟨fun a b ↦ by
    apply Multiplicative.toAdd.injective; ext i; exact Fin.elim0 i⟩
  have hsub_ae : ∀ f g : Lp ℂ 2 μG, f (1 : G) = g (1 : G) → f = g := fun f g hfg ↦ by
    refine Lp.ext (.of_forall fun x ↦ ?_)
    rw [Subsingleton.elim x (1 : G), hfg]
  have hfd : FiniteDimensional ℂ (Lp ℂ 2 μG) := by
    let φ : Lp ℂ 2 μG →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f 1
        map_add' := fun f g ↦ by
          obtain ⟨x, hx⟩ := ((Lp.coeFn_add f g).mono fun _ h ↦ h).exists
          have hx1 : x = 1 := Subsingleton.elim x 1
          subst hx1; exact hx
        map_smul' := fun c f ↦ by
          obtain ⟨x, hx⟩ := ((Lp.coeFn_smul c f).mono fun _ h ↦ h).exists
          have hx1 : x = 1 := Subsingleton.elim x 1
          subst hx1; exact hx }
    exact Module.Finite.of_injective φ fun f g hfg ↦ hsub_ae f g hfg
  have hcpt1 : IsCompactOperator (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) := by
    have hid : IsCompactOperator (_root_.id : Lp ℂ 2 μG → Lp ℂ 2 μG) :=
      isCompactOperator_id_iff_finiteDimensional.mpr hfd
    exact hid
  have hloc1 : LocallyEquivAt (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) 0 1 := by
    intro ε hε
    refine ⟨Set.univ, univ_mem, MeasurableSet.univ, ?_, ?_⟩
    · rw [sub_zero, indicatorProjLp_univ, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator (by convert hcpt1)]
      exact hε
    · rw [sub_zero, indicatorProjLp_univ, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator (by convert hcpt1)]
      exact hε
  have hsym1 : LocallyEquivAtSymbol (Set.univ : Set G) MeasurableSet.univ
      (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) 0 1 := by
    have hcomp : IsCompact (Set.univ : Set G) := isCompact_univ
    exact (locallyEquivAtSymbol_iff_locallyEquivAt hcomp univ_mem MeasurableSet.univ
      isLocalType_one isLocalType_zero 1).mpr hloc1
  refine ⟨1, 0, isHomogeneous_one, isShiftInvariant_one,
    isHomogeneous_zero, isShiftInvariant_zero, hloc1, hsym1, ?_⟩
  intro h10
  have hmeas : μG (Set.univ : Set G) < ∞ := isCompact_univ.measure_lt_top
  let u : Lp ℂ 2 μG := indicatorConstLp 2 MeasurableSet.univ hmeas.ne (1 : ℂ)
  have hu_norm : ‖u‖ ≠ 0 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    have hpos : 0 < μG (Set.univ : Set G) := isOpen_univ.measure_pos μG ⟨1, trivial⟩
    have hreal : μG.real (Set.univ : Set G) ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hmeas.ne⟩
    simp [hreal]
  have hu0 : u = 0 := by
    have := DFunLike.congr_fun h10 u
    simpa using this
  exact hu_norm (by rw [hu0, norm_zero])

end Sharpness

end Papers.arxiv_1201_1749.HomogeneousLocalization

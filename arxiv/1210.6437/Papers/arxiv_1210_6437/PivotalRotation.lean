/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import Papers.arxiv_1210_6437.RigidDualTensor

/-!
# Cups, caps, partial traces and rotations in a pivotal category

A rigid category provides the right cup `η_ X Xᘁ : 𝟙 ⟶ X ⊗ Xᘁ` and the left cap
`ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙`. A pivotal structure provides the other two, and with them the partial
traces of a morphism and the rotations of a morphism with three legs. Diagrams are read from
bottom to top.

## Main definitions

* `leftCup`, `rightCap`: the cup `𝟙 ⟶ Xᘁ ⊗ X` and cap `X ⊗ Xᘁ ⟶ 𝟙` of a pivotal category.
* `partialTraceLeft`, `partialTraceRight`: the partial traces of a morphism.
* `pullLeftDown`, `pullRightDown`: bend an output strand down to an input.
* `pivLeftAdj`, `rightAdj`: the morphism `Z ⟶ Yᘁ` corresponding to a pairing `Y ⊗ Z ⟶ 𝟙` or
  `Z ⊗ Y ⟶ 𝟙`.
* `rotateClockwise`, `rotateCounterclockwise`: the rotations of a morphism `A ⊗ X ⟶ B` or
  `X ⊗ A ⟶ B` by one leg.

## Main results

* `leftCup_dinatural`, `rightCap_dinatural`: the cup and cap are dinatural.
* `pivotalFunctor_map_rightCap`, `pivotalFunctor_map_leftCup`,
  `pivotalFunctor_map_partialTraceLeft`, `pivotalFunctor_map_partialTraceRight`,
  `pivotalFunctor_map_pivLeftAdj`, `functor_map_rightAdj`: pivotal functors commute with these
  operations, up to the monoidal structure maps and the dual comparison of the functor.
* `partialTraceLeft_congr`, `partialTraceRight_congr`, `pivLeftAdj_congr`, `rightAdj_congr`:
  transport along isomorphisms of the objects.
* `functor_map_rightDualTensorIso_inv`: a monoidal functor commutes with
  `rightDualTensorIso`.

## Relation to Mathlib

`pullLeftDown`, `pullRightDown`, `pivLeftAdj` and `rightAdj` are the two directions of Mathlib's
`tensorLeftHomEquiv` and `tensorRightHomEquiv`, for the pairing of `X` with `Xᘁ` or for
`TauCeti.pivotalExactPairing X`, composed with a unitor where the target is the unit; see
`pullLeftDown_eq_tensorLeftHomEquiv_symm`, `pullRightDown_eq_tensorRightHomEquiv_symm`,
`pivLeftAdj_eq_tensorLeftHomEquiv` and `rightAdj_eq_tensorRightHomEquiv`. They are kept as named
composites because the relations of the spider category are stated with them.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace Papers.arxiv_1210_6437

/-! ### Cups, caps and rotations -/

section Rotations

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The left cup `𝟙 ⟶ Xᘁ ⊗ X` of a pivotal category, the coevaluation of
`pivotalExactPairing X`. -/
@[expose]
def leftCup (X : C) : 𝟙_ C ⟶ Xᘁ ⊗ X :=
  @ExactPairing.coevaluation _ _ _ Xᘁ X (pivotalExactPairing X)

/-- The right cap `X ⊗ Xᘁ ⟶ 𝟙` of a pivotal category, the evaluation of
`pivotalExactPairing X`. -/
@[expose]
def rightCap (X : C) : X ⊗ Xᘁ ⟶ 𝟙_ C :=
  @ExactPairing.evaluation _ _ _ Xᘁ X (pivotalExactPairing X)

/-- The left partial trace of `f : A ⊗ X ⟶ A ⊗ Y`, closing the strand `A` by a loop on the
left. -/
@[expose]
def partialTraceLeft {A X Y : C} (f : A ⊗ X ⟶ A ⊗ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ leftCup A ▷ X ≫ (α_ Aᘁ A X).hom ≫ Aᘁ ◁ f ≫ (α_ Aᘁ A Y).inv ≫
    ε_ A Aᘁ ▷ Y ≫ (λ_ Y).hom

/-- The right partial trace of `f : X ⊗ A ⟶ Y ⊗ A`, closing the strand `A` by a loop on the
right. -/
@[expose]
def partialTraceRight {A X Y : C} (f : X ⊗ A ⟶ Y ⊗ A) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ f ▷ Aᘁ ≫ (α_ Y A Aᘁ).hom ≫
    Y ◁ rightCap A ≫ (ρ_ Y).hom

/-- Pull the leftmost output strand `X` of `f : A ⟶ X ⊗ B` down to a leftmost input `Xᘁ` with
a left cap. -/
@[expose]
def pullLeftDown {A B X : C} (f : A ⟶ X ⊗ B) : Xᘁ ⊗ A ⟶ B :=
  Xᘁ ◁ f ≫ (α_ Xᘁ X B).inv ≫ ε_ X Xᘁ ▷ B ≫ (λ_ B).hom

omit [PivotalCategory C] in
/-- `pullLeftDown` is the inverse of Mathlib's `tensorLeftHomEquiv` for the pairing of `X` with
`Xᘁ`. -/
theorem pullLeftDown_eq_tensorLeftHomEquiv_symm {A B X : C} (f : A ⟶ X ⊗ B) :
    pullLeftDown f = (tensorLeftHomEquiv A X Xᘁ B).symm f :=
  rfl

/-- Pull the rightmost output strand `X` of `f : A ⟶ B ⊗ X` down to a rightmost input `Xᘁ`
with a right cap. -/
@[expose]
def pullRightDown {A B X : C} (f : A ⟶ B ⊗ X) : A ⊗ Xᘁ ⟶ B :=
  f ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫ B ◁ rightCap X ≫ (ρ_ B).hom

/-- `pullRightDown` is the inverse of Mathlib's `tensorRightHomEquiv` for the pairing
`pivotalExactPairing X` of `Xᘁ` with `X`. -/
theorem pullRightDown_eq_tensorRightHomEquiv_symm {A B X : C} (f : A ⟶ B ⊗ X) :
    pullRightDown f =
      (@tensorRightHomEquiv C _ _ A Xᘁ X B (pivotalExactPairing X)).symm f :=
  rfl

/-- Rotate the morphism `f : A ⊗ X ⟶ B` clockwise by one leg: the input `A` is pulled up on the
left with a left cup and the output `B` is pulled down on the right with a right cap. -/
@[expose]
def rotateClockwise {A X B : C} (f : A ⊗ X ⟶ B) : X ⊗ Bᘁ ⟶ Aᘁ :=
  (λ_ (X ⊗ Bᘁ)).inv ≫ leftCup A ▷ (X ⊗ Bᘁ) ≫ (α_ Aᘁ A (X ⊗ Bᘁ)).hom ≫
    Aᘁ ◁ ((α_ A X Bᘁ).inv ≫ f ▷ Bᘁ ≫ rightCap B) ≫ (ρ_ Aᘁ).hom

/-- Rotate the morphism `f : X ⊗ A ⟶ B` counterclockwise by one leg: the input `A` is pulled up
on the right with a right cup and the output `B` is pulled down on the left with a left cap. -/
@[expose]
def rotateCounterclockwise {A X B : C} (f : X ⊗ A ⟶ B) : Bᘁ ⊗ X ⟶ Aᘁ :=
  (ρ_ (Bᘁ ⊗ X)).inv ≫ (Bᘁ ⊗ X) ◁ η_ A Aᘁ ≫ (α_ (Bᘁ ⊗ X) A Aᘁ).inv ≫
    ((α_ Bᘁ X A).hom ≫ Bᘁ ◁ f ≫ ε_ B Bᘁ) ▷ Aᘁ ≫ (λ_ Aᘁ).hom

/-- The left partial trace of a composite `f ≫ g` applies `f` and then pulls the left output
strand of `g` down onto the cup. -/
theorem partialTraceLeft_comp {A X Y B : C} (f : A ⊗ X ⟶ B) (g : B ⟶ A ⊗ Y) :
    partialTraceLeft (f ≫ g) =
      (λ_ X).inv ≫ leftCup A ▷ X ≫ (α_ Aᘁ A X).hom ≫ Aᘁ ◁ f ≫ pullLeftDown g := by
  simp only [partialTraceLeft, pullLeftDown, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The right partial trace of a composite `f ≫ g` applies `f` and then pulls the right output
strand of `g` down onto the cup. -/
theorem partialTraceRight_comp {A X Y B : C} (f : X ⊗ A ⟶ B) (g : B ⟶ Y ⊗ A) :
    partialTraceRight (f ≫ g) =
      (ρ_ X).inv ≫ X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ f ▷ Aᘁ ≫ pullRightDown g := by
  simp only [partialTraceRight, pullRightDown, MonoidalCategory.comp_whiskerRight, Category.assoc]

end Rotations

/-! ### Dinaturality of the cup and cap -/

/-- The pivotal cup `leftCup` is dinatural. -/
theorem leftCup_dinatural {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Y' : C} (g : Y' ⟶ Y) :
    leftCup Y' ≫ (Y'ᘁ ◁ g) = leftCup Y ≫ (gᘁ ▷ Y) := by
  exact (pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight g).symm

/-- The pivotal cap `rightCap` is dinatural. -/
theorem rightCap_dinatural {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Y' : C} (g : Y ⟶ Y') :
    (Y ◁ gᘁ) ≫ rightCap Y = (g ▷ Y'ᘁ) ≫ rightCap Y' := by
  simpa only [rightCap, pivotalExactPairing_evaluation] using
    whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight g

/-! ### Pivotal functors -/

/-- A pivotal functor preserves the right cap, up to the dual comparison. -/
@[reassoc]
theorem pivotalFunctor_map_rightCap {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (Y : C) :
    μ F Y Yᘁ ≫ F.map (rightCap Y) ≫ η F =
      (F.obj Y ◁ (F.mapRightDualIso Y).hom) ≫
        rightCap (F.obj Y) := by
  rw [rightCap, rightCap, pivotalExactPairing_evaluation, pivotalExactPairing_evaluation,
    F.map_comp, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Yᘁ,
    Functor.IsPivotal.map_pivotalIsoApp_hom, MonoidalCategory.comp_whiskerRight_assoc,
    MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc ((F.mapRightDualIso Yᘁ).inv),
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc]

/-- Image of `(pivotalIsoApp Y).inv` under a pivotal functor. -/
theorem pivotalFunctor_map_pivotalIsoApp_inv {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (Y : C) :
    F.map (pivotalIsoApp Y).inv =
      (F.mapRightDualIso Yᘁ).hom ≫ ((F.mapRightDualIso Y).inv)ᘁ ≫
        (pivotalIsoApp (F.obj Y)).inv := by
  apply (cancel_epi (F.map (pivotalIsoApp Y).hom)).mp
  rw [← F.map_comp, Iso.hom_inv_id, F.map_id, Functor.IsPivotal.map_pivotalIsoApp_hom]
  have hrm : ((F.mapRightDualIso Y).hom)ᘁ ≫ ((F.mapRightDualIso Y).inv)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hrm, Iso.hom_inv_id]

/-- A pivotal functor preserves the left cup, up to the dual comparison. -/
@[reassoc]
theorem pivotalFunctor_map_leftCup {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (Y : C) :
    ε F ≫ F.map (leftCup Y) ≫ δ F Yᘁ Y =
      leftCup (F.obj Y) ≫
        ((F.mapRightDualIso Y).inv ▷ F.obj Y) := by
  rw [leftCup, leftCup, pivotalExactPairing_coevaluation, pivotalExactPairing_coevaluation,
    F.map_comp,
    Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right,
    ← Functor.coevaluation_whiskerLeft_mapRightDualIso_inv_assoc (F := F) Yᘁ,
    pivotalFunctor_map_pivotalIsoApp_inv,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange, Category.assoc]

/-- A pivotal functor preserves `partialTraceLeft`. -/
theorem pivotalFunctor_map_partialTraceLeft {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (Y X : C) (f : Y ⊗ X ⟶ Y ⊗ X) :
    F.map (partialTraceLeft f) =
      partialTraceLeft (μ F Y X ≫ F.map f ≫ δ F Y X) := by
  have hcup := congrArg (· ▷ F.obj X) (pivotalFunctor_map_leftCup F Y)
  have hcap := congrArg (· ▷ F.obj X)
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Y)
  simp only [MonoidalCategory.comp_whiskerRight] at hcup hcap
  simp only [partialTraceLeft, F.map_comp, map_whiskerLeft, map_whiskerRight, map_associator,
    map_associator_inv, map_leftUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp]
  -- Slide the dual comparison from the cup around the loop to the cap, where it cancels.
  rw [reassoc_of% hcup, ← reassoc_of% hcap, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- A pivotal functor preserves `partialTraceRight`. -/
theorem pivotalFunctor_map_partialTraceRight {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (X Y : C) (f : X ⊗ Y ⟶ X ⊗ Y) :
    F.map (partialTraceRight f) =
      partialTraceRight (μ F X Y ≫ F.map f ≫ δ F X Y) := by
  have hcup := congrArg (F.obj X ◁ ·)
    (Functor.coevaluation_whiskerLeft_mapRightDualIso_inv (F := F) Y)
  have hcap := congrArg (F.obj X ◁ ·) (pivotalFunctor_map_rightCap F Y)
  simp only [MonoidalCategory.whiskerLeft_comp] at hcup hcap
  simp only [partialTraceRight, F.map_comp, map_whiskerLeft, map_whiskerRight, map_associator,
    map_associator_inv, map_rightUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc,
    MonoidalCategory.comp_whiskerRight]
  -- Slide the dual comparison from the cup around the loop to the cap, where it cancels.
  rw [← reassoc_of% hcup, reassoc_of% hcap, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A monoidal functor commutes with `(rightDualTensorIso X₁ X₂).inv`, up to its dual
comparisons. -/
@[reassoc]
theorem functor_map_rightDualTensorIso_inv {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    (F : C ⥤ D) [F.Monoidal] (X₁ X₂ : C) :
    μ F X₂ᘁ X₁ᘁ ≫ F.map (rightDualTensorIso X₁ X₂).inv ≫ (F.mapRightDualIso (X₁ ⊗ X₂)).hom =
      ((F.mapRightDualIso X₂).hom ⊗ₘ (F.mapRightDualIso X₁).hom) ≫
        (rightDualTensorIso (F.obj X₁) (F.obj X₂)).inv ≫ (δ F X₁ X₂)ᘁ := by
  rw [mapRightDualIso_tensor, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
    μ_δ_assoc]

/-! ### Morphisms into a dual from pairings -/

/-- The morphism `Z ⟶ Yᘁ` corresponding to a pairing `g : Y ⊗ Z ⟶ 𝟙_ C` under the left cup. -/
@[expose]
def pivLeftAdj {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] (Y Z : C) (g : Y ⊗ Z ⟶ 𝟙_ C) : Z ⟶ Yᘁ :=
  (λ_ Z).inv ≫
  (leftCup Y ▷ Z) ≫
  (α_ Yᘁ Y Z).hom ≫
  (Yᘁ ◁ g) ≫
  (ρ_ Yᘁ).hom

/-- The morphism `Z ⟶ Yᘁ` corresponding to a pairing `g : Z ⊗ Y ⟶ 𝟙_ C` under the
coevaluation. -/
@[expose]
def rightAdj {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (Z Y : C) (g : Z ⊗ Y ⟶ 𝟙_ C) : Z ⟶ Yᘁ :=
  (ρ_ Z).inv ≫ (Z ◁ η_ Y Yᘁ) ≫ (α_ Z Y Yᘁ).inv ≫ (g ▷ Yᘁ) ≫ (λ_ Yᘁ).hom

/-- `pivLeftAdj` is Mathlib's `tensorLeftHomEquiv` for the pairing `pivotalExactPairing Y` of `Yᘁ`
with `Y`, followed by a right unitor. -/
theorem pivLeftAdj_eq_tensorLeftHomEquiv {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (Y Z : C) (g : Y ⊗ Z ⟶ 𝟙_ C) :
    pivLeftAdj Y Z g =
      @tensorLeftHomEquiv C _ _ Z Yᘁ Y (𝟙_ C) (pivotalExactPairing Y) g ≫ (ρ_ Yᘁ).hom := by
  simp only [pivLeftAdj, tensorLeftHomEquiv, leftCup, Equiv.coe_fn_mk, Category.assoc]

/-- `rightAdj` is Mathlib's `tensorRightHomEquiv` for the pairing of `Y` with `Yᘁ`, followed by a
left unitor. -/
theorem rightAdj_eq_tensorRightHomEquiv {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (Z Y : C) (g : Z ⊗ Y ⟶ 𝟙_ C) :
    rightAdj Z Y g = tensorRightHomEquiv Z Y Yᘁ (𝟙_ C) g ≫ (λ_ Yᘁ).hom := by
  simp only [rightAdj, tensorRightHomEquiv, Equiv.coe_fn_mk, Category.assoc]

/-- The pairing `g : Y ⊗ Z ⟶ 𝟙` is recovered from `pivLeftAdj Y Z g` by the right cap. -/
theorem whiskerLeft_pivLeftAdj_comp_rightCap {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (Y Z : C) (g : Y ⊗ Z ⟶ 𝟙_ C) :
    (Y ◁ pivLeftAdj Y Z g) ≫
      rightCap Y = g := by
  apply (@tensorLeftHomEquiv C _ _ Z Yᘁ Y (𝟙_ C) (pivotalExactPairing Y)).injective
  refine (@tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ Z Y
    (@HasLeftDual.mk C _ _ Y Yᘁ (pivotalExactPairing Y)) (pivLeftAdj Y Z g)).trans ?_
  rw [pivLeftAdj_eq_tensorLeftHomEquiv, Category.assoc]
  exact (congrArg _ (Iso.hom_inv_id (ρ_ Yᘁ))).trans (Category.comp_id _)

/-- Morphisms `Z ⟶ Yᘁ` are equal if they induce the same pairing `Y ⊗ Z ⟶ 𝟙` through the right
cap. -/
theorem pivLeftAdj_ext {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Z : C} {f₁ f₂ : Z ⟶ Yᘁ}
    (h : (Y ◁ f₁) ≫ rightCap Y =
      (Y ◁ f₂) ≫ rightCap Y) : f₁ = f₂ := by
  exact @ExactPairing.leftDualHom_ext C _ _ Yᘁ Y Z (pivotalExactPairing Y) f₁ f₂ h

/-- A pivotal functor preserves `pivLeftAdj`, up to the dual comparison. -/
theorem pivotalFunctor_map_pivLeftAdj {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (Y Z : C) (g : Y ⊗ Z ⟶ 𝟙_ C) :
    F.map (pivLeftAdj Y Z g) ≫ (F.mapRightDualIso Y).hom =
      pivLeftAdj (F.obj Y) (F.obj Z) (μ F Y Z ≫ F.map g ≫ η F) := by
  apply pivLeftAdj_ext
  rw [whiskerLeft_pivLeftAdj_comp_rightCap, MonoidalCategory.whiskerLeft_comp_assoc,
    ← pivotalFunctor_map_rightCap, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← F.map_comp_assoc, whiskerLeft_pivLeftAdj_comp_rightCap]

/-- The pairing `g : Z ⊗ Y ⟶ 𝟙` is recovered from `rightAdj Z Y g` by the evaluation. -/
theorem rightAdj_whiskerRight_comp_evaluation {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (Z Y : C) (g : Z ⊗ Y ⟶ 𝟙_ C) :
    (rightAdj Z Y g ▷ Y) ≫ ε_ Y Yᘁ = g := by
  apply (tensorRightHomEquiv Z Y Yᘁ (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, rightAdj_eq_tensorRightHomEquiv,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A monoidal functor preserves `rightAdj`, up to the dual comparison. -/
theorem functor_map_rightAdj {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    (F : C ⥤ D) [F.Monoidal] (Z Y : C) (g : Z ⊗ Y ⟶ 𝟙_ C) :
    F.map (rightAdj Z Y g) ≫ (F.mapRightDualIso Y).hom =
      rightAdj (F.obj Z) (F.obj Y) (μ F Z Y ≫ F.map g ≫ η F) := by
  apply ExactPairing.rightHom_ext (X := F.obj Y) (Y := (F.obj Y)ᘁ)
  rw [rightAdj_whiskerRight_comp_evaluation, MonoidalCategory.comp_whiskerRight_assoc,
    Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc,
    rightAdj_whiskerRight_comp_evaluation]

/-- `rightAdj` transports along isomorphisms of both objects. -/
theorem rightAdj_congr {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {Z Z' Y Y' : C} (eZ : Z ≅ Z') (eY : Y ≅ Y') (g : Z ⊗ Y ⟶ 𝟙_ C) :
    eZ.inv ≫ rightAdj Z Y g ≫ (eY.inv)ᘁ =
      rightAdj Z' Y' ((eZ.inv ⊗ₘ eY.inv) ≫ g) := by
  apply ExactPairing.rightHom_ext (X := Y') (Y := Y'ᘁ)
  rw [rightAdj_whiskerRight_comp_evaluation]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have hev : ((eY.inv)ᘁ ▷ Y') ≫ ε_ Y' Y'ᘁ = (Yᘁ ◁ eY.inv) ≫ ε_ Y Yᘁ :=
    rightAdjointMate_comp_evaluation eY.inv
  rw [hev, ← whisker_exchange_assoc, rightAdj_whiskerRight_comp_evaluation,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-! ### Transport along isomorphisms -/

/-- `pivLeftAdj` transports along isomorphisms of both objects. -/
theorem pivLeftAdj_congr {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Y' Z Z' : C} (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (g : Y ⊗ Z ⟶ 𝟙_ _) :
    eZ.inv ≫ pivLeftAdj Y Z g ≫ (eY.inv)ᘁ =
      pivLeftAdj Y' Z' ((eY.inv ⊗ₘ eZ.inv) ≫ g) := by
  unfold pivLeftAdj
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, ← rightUnitor_naturality,
    whisker_exchange_assoc (leftCup Y) eZ.inv,
    whisker_exchange_assoc ((eY.inv)ᘁ) g,
    ← associator_naturality_left_assoc,
    whisker_exchange_assoc ((eY.inv)ᘁ ▷ Y) eZ.inv,
    ← MonoidalCategory.comp_whiskerRight_assoc (leftCup Y),
    ← leftCup_dinatural eY.inv,
    MonoidalCategory.comp_whiskerRight_assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.tensorHom_def]

/-- `partialTraceLeft` transports along isomorphisms of both objects. -/
theorem partialTraceLeft_congr {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Y' X X' : C} (eY : Y ≅ Y') (eX : X ≅ X')
    (f : Y ⊗ X ⟶ Y ⊗ X) :
    eX.inv ≫ partialTraceLeft f ≫ eX.hom =
      partialTraceLeft ((eY.inv ⊗ₘ eX.inv) ≫ f ≫ (eY.hom ⊗ₘ eX.hom)) := by
  unfold partialTraceLeft
  have hcoev := leftCup_dinatural eY.inv
  have hev : ((eY.hom)ᘁ ▷ Y) ≫ ε_ Y Yᘁ = (Y'ᘁ ◁ eY.hom) ≫ ε_ Y' Y'ᘁ :=
    rightAdjointMate_comp_evaluation eY.hom
  have hmate : (eY.inv)ᘁ ≫ (eY.hom)ᘁ = 𝟙 Yᘁ := by
    rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, ← leftUnitor_naturality]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  calc (𝟙_ _ ◁ eX.inv) ≫ (leftCup Y ▷ X) ≫ (α_ Yᘁ Y X).hom ≫ (Yᘁ ◁ f) ≫
        (α_ Yᘁ Y X).inv ≫ (ε_ Y Yᘁ ▷ X) ≫ (𝟙_ _ ◁ eX.hom)
      = (leftCup Y ▷ X') ≫ (((eY.inv)ᘁ ≫ (eY.hom)ᘁ) ▷ Y ▷ X') ≫
        ((Yᘁ ⊗ Y) ◁ eX.inv) ≫ (α_ Yᘁ Y X).hom ≫ (Yᘁ ◁ f) ≫ (α_ Yᘁ Y X).inv ≫
        ((Yᘁ ⊗ Y) ◁ eX.hom) ≫ (ε_ Y Yᘁ ▷ X') := by
          rw [hmate, MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight,
            Category.id_comp, whisker_exchange_assoc, ← whisker_exchange]
    _ = (leftCup Y' ▷ X') ≫ (α_ Y'ᘁ Y' X').hom ≫
        (Y'ᘁ ◁ ((eY.inv ⊗ₘ eX.inv) ≫ f ≫ (eY.hom ⊗ₘ eX.hom))) ≫
        (α_ Y'ᘁ Y' X').inv ≫ (ε_ Y' Y'ᘁ ▷ X') := by
          rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc (leftCup Y),
            ← hcoev, MonoidalCategory.comp_whiskerRight_assoc,
            associator_naturality_right_assoc, associator_naturality_left_assoc,
            associator_naturality_middle_assoc, ← whisker_exchange_assoc]
          rw [← associator_inv_naturality_right_assoc,
            ← whisker_exchange_assoc ((eY.hom)ᘁ) f,
            ← whisker_exchange_assoc ((eY.hom)ᘁ) (Y ◁ eX.hom),
            associator_inv_naturality_left_assoc]
          have hlast : (((eY.hom)ᘁ ▷ Y) ▷ X') ≫ (ε_ Y Yᘁ ▷ X') =
              ((Y'ᘁ ◁ eY.hom) ▷ X') ≫ (ε_ Y' Y'ᘁ ▷ X') := by
            rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, hev]
          rw [hlast, ← associator_inv_naturality_middle_assoc]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
            MonoidalCategory.tensorHom_def]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc Y'ᘁ (Y ◁ eX.hom), whisker_exchange,
            MonoidalCategory.whiskerLeft_comp_assoc]

/-- `partialTraceRight` transports along isomorphisms of both objects. -/
theorem partialTraceRight_congr {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y')
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    eX.inv ≫ partialTraceRight f ≫ eX.hom =
      partialTraceRight ((eX.inv ⊗ₘ eY.inv) ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) := by
  unfold partialTraceRight
  have hcoev : η_ Y' Y'ᘁ ≫ (eY.inv ▷ Y'ᘁ) = η_ Y Yᘁ ≫ (Y ◁ (eY.inv)ᘁ) :=
    (coevaluation_comp_rightAdjointMate eY.inv).symm
  have hev := rightCap_dinatural eY.hom
  have hmate : (eY.inv)ᘁ ≫ (eY.hom)ᘁ = 𝟙 Yᘁ := by
    rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← rightUnitor_naturality]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  calc (eX.inv ▷ 𝟙_ _) ≫ (X ◁ η_ Y Yᘁ) ≫ (α_ X Y Yᘁ).inv ≫ (f ▷ Yᘁ) ≫ (α_ X Y Yᘁ).hom ≫
        (X ◁ rightCap Y) ≫ (eX.hom ▷ 𝟙_ _)
      = (X' ◁ η_ Y Yᘁ) ≫ (eX.inv ▷ (Y ⊗ Yᘁ)) ≫ (X ◁ (Y ◁ ((eY.inv)ᘁ ≫ (eY.hom)ᘁ))) ≫
        (α_ X Y Yᘁ).inv ≫ (f ▷ Yᘁ) ≫ (α_ X Y Yᘁ).hom ≫ (eX.hom ▷ (Y ⊗ Yᘁ)) ≫
        (X' ◁ rightCap Y) := by
          rw [hmate, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, ← whisker_exchange_assoc, whisker_exchange]
    _ = (X' ◁ η_ Y' Y'ᘁ) ≫ (α_ X' Y' Y'ᘁ).inv ≫
        (((eX.inv ⊗ₘ eY.inv) ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) ▷ Y'ᘁ) ≫
        (α_ X' Y' Y'ᘁ).hom ≫ (X' ◁ rightCap Y') := by
          rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp_assoc,
            ← whisker_exchange_assoc (eX.inv),
            ← MonoidalCategory.whiskerLeft_comp_assoc X' (η_ Y Yᘁ),
            ← hcoev, MonoidalCategory.whiskerLeft_comp_assoc,
            associator_inv_naturality_right_assoc, associator_inv_naturality_left_assoc,
            associator_inv_naturality_middle_assoc, whisker_exchange_assoc]
          rw [← associator_naturality_left_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc]
          have hlast : (X' ◁ (Y ◁ (eY.hom)ᘁ)) ≫ (X' ◁ rightCap Y) =
              (X' ◁ (eY.hom ▷ Y'ᘁ)) ≫ (X' ◁ rightCap Y') := by
            rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hev]
          rw [hlast, ← associator_naturality_middle_assoc]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
            MonoidalCategory.tensorHom_def]
          rw [← MonoidalCategory.comp_whiskerRight_assoc (X' ◁ eY.inv), whisker_exchange,
            MonoidalCategory.comp_whiskerRight_assoc]

end Papers.arxiv_1210_6437

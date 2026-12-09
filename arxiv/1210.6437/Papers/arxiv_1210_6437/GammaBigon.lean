/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaRelations2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pivotal Partial Traces and Antiparallel Bigon Relations (2.5) under $\Gamma_n^{\mathrm{free}}$

Continues `GammaRelations2.lean` by proving:
1. Pivotal-functor compatibility with `pivotalExactPairing.evaluation`,
   `pivotalExactPairing.coevaluation`, `leftPartialTrace`, `rightPartialTrace`,
   `rightDualTensorIso`, `pivLeftAdj`, and `rightAdj`;
2. Antiparallel bigon relations (2.5) (`gammaFree_bigon2_left`, `gammaFree_bigon2_right`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section PivotalPartialTrace

/-! ### 1. Pivotal functor helpers, partial traces, and `rightDualTensorIso` -/

/-- A pivotal functor preserves the evaluation of `pivotalExactPairing`. -/
@[reassoc]
theorem pivotalFunctor_map_pivotalEval {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (Y : C) :
    μ F Y Yᘁ ≫ F.map (@ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) ≫ η F =
      (F.obj Y ◁ (F.mapRightDualIso Y).hom) ≫
        @ExactPairing.evaluation _ _ _ (F.obj Y)ᘁ (F.obj Y) (pivotalExactPairing (F.obj Y)) := by
  rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation, F.map_comp, Category.assoc,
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

/-- A pivotal functor preserves the coevaluation of `pivotalExactPairing`. -/
@[reassoc]
theorem pivotalFunctor_map_pivotalCoeval {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (Y : C) :
    ε F ≫ F.map (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) ≫ δ F Yᘁ Y =
      @ExactPairing.coevaluation _ _ _ (F.obj Y)ᘁ (F.obj Y) (pivotalExactPairing (F.obj Y)) ≫
        ((F.mapRightDualIso Y).inv ▷ F.obj Y) := by
  rw [pivotalExactPairing_coevaluation, pivotalExactPairing_coevaluation, F.map_comp,
    Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right,
    ← Functor.coevaluation_whiskerLeft_mapRightDualIso_inv_assoc (F := F) Yᘁ,
    pivotalFunctor_map_pivotalIsoApp_inv,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange, Category.assoc]

/-- Left partial trace of `f : Y ⊗ X ⟶ Y ⊗ X` in a pivotal category. -/
def leftPartialTrace {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] (Y X : C) (f : Y ⊗ X ⟶ Y ⊗ X) : X ⟶ X :=
  (λ_ X).inv ≫
  (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ X) ≫
  (α_ Yᘁ Y X).hom ≫
  (Yᘁ ◁ f) ≫
  (α_ Yᘁ Y X).inv ≫
  (ε_ Y Yᘁ ▷ X) ≫
  (λ_ X).hom

/-- Right partial trace of `f : X ⊗ Y ⟶ X ⊗ Y` in a pivotal category. -/
def rightPartialTrace {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] (X Y : C) (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  (ρ_ X).inv ≫
  (X ◁ η_ Y Yᘁ) ≫
  (α_ X Y Yᘁ).inv ≫
  (f ▷ Yᘁ) ≫
  (α_ X Y Yᘁ).hom ≫
  (X ◁ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) ≫
  (ρ_ X).hom

/-- A pivotal functor preserves `leftPartialTrace`. -/
theorem pivotalFunctor_map_leftPartialTrace {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (Y X : C) (f : Y ⊗ X ⟶ Y ⊗ X) :
    F.map (leftPartialTrace Y X f) =
      leftPartialTrace (F.obj Y) (F.obj X) (μ F Y X ≫ F.map f ≫ δ F Y X) := by
  unfold leftPartialTrace
  simp only [F.map_comp]
  -- Move `λ_.inv` and `λ_.hom` across `F`
  have hlam_inv : F.map (λ_ X).inv ≫ δ F (𝟙_ C) X =
      (λ_ (F.obj X)).inv ≫ (ε F ▷ F.obj X) := by
    apply (cancel_mono ((η F ▷ F.obj X) ≫ (λ_ (F.obj X)).hom)).mp
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      ε_η, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    have hlu := Functor.OplaxMonoidal.left_unitality F X
    rw [← reassoc_of% hlu, Iso.inv_hom_id]
  have hlam_hom : μ F (𝟙_ C) X ≫ F.map (λ_ X).hom =
      (η F ▷ F.obj X) ≫ (λ_ (F.obj X)).hom := by
    have hlu := Functor.LaxMonoidal.left_unitality F X
    have h := congrArg ((η F ▷ F.obj X) ≫ ·) hlu
    simp only [← MonoidalCategory.comp_whiskerRight_assoc, η_ε,
      MonoidalCategory.id_whiskerRight, Category.id_comp] at h
    exact h.symm
  have hα_hom : δ F (Yᘁ ⊗ Y) X ≫ (δ F Yᘁ Y ▷ F.obj X) ≫ (α_ (F.obj Yᘁ) (F.obj Y) (F.obj X)).hom =
      F.map (α_ Yᘁ Y X).hom ≫ δ F Yᘁ (Y ⊗ X) ≫ (F.obj Yᘁ ◁ δ F Y X) :=
    Functor.OplaxMonoidal.associativity F Yᘁ Y X
  have hα_inv : (F.obj Yᘁ ◁ μ F Y X) ≫ μ F Yᘁ (Y ⊗ X) ≫ F.map (α_ Yᘁ Y X).inv =
      (α_ (F.obj Yᘁ) (F.obj Y) (F.obj X)).inv ≫ (μ F Yᘁ Y ▷ F.obj X) ≫ μ F (Yᘁ ⊗ Y) X := by
    have ha := Functor.LaxMonoidal.associativity F Yᘁ Y X
    have h := congrArg (· ≫ F.map (α_ Yᘁ Y X).inv) ha.symm
    simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id] at h
    have h' := congrArg ((α_ (F.obj Yᘁ) (F.obj Y) (F.obj X)).inv ≫ ·) h
    simp only [Iso.inv_hom_id_assoc] at h'
    exact h'
  -- Insert `δ_μ` and push through
  calc F.map (λ_ X).inv ≫
        F.map (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ X) ≫
        F.map (α_ Yᘁ Y X).hom ≫ F.map (Yᘁ ◁ f) ≫ F.map (α_ Yᘁ Y X).inv ≫
        F.map (ε_ Y Yᘁ ▷ X) ≫ F.map (λ_ X).hom
      = (F.map (λ_ X).inv ≫ δ F (𝟙_ C) X) ≫
        (F.map (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) ▷ F.obj X) ≫
        (δ F Yᘁ Y ▷ F.obj X) ≫ (α_ (F.obj Yᘁ) (F.obj Y) (F.obj X)).hom ≫
        (F.obj Yᘁ ◁ (μ F Y X ≫ F.map f ≫ δ F Y X)) ≫
        (α_ (F.obj Yᘁ) (F.obj Y) (F.obj X)).inv ≫
        (μ F Yᘁ Y ▷ F.obj X) ≫ (F.map (ε_ Y Yᘁ) ▷ F.obj X) ≫
        (μ F (𝟙_ C) X ≫ F.map (λ_ X).hom) := by
          symm
          simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
          rw [Functor.OplaxMonoidal.δ_natural_left_assoc, reassoc_of% hα_hom,
            ← MonoidalCategory.whiskerLeft_comp_assoc, δ_μ F Y X, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, Functor.OplaxMonoidal.δ_natural_right_assoc]
          rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← reassoc_of% hα_inv,
            ← MonoidalCategory.whiskerLeft_comp_assoc, δ_μ F Y X, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, reassoc_of% (δ_μ F Yᘁ (Y ⊗ X))]
    _ = (λ_ (F.obj X)).inv ≫
        (@ExactPairing.coevaluation _ _ _ (F.obj Y)ᘁ (F.obj Y)
            (pivotalExactPairing (F.obj Y)) ▷ F.obj X) ≫
        ((F.mapRightDualIso Y).inv ▷ F.obj Y ▷ F.obj X) ≫
        (α_ (F.obj Yᘁ) (F.obj Y) (F.obj X)).hom ≫
        (F.obj Yᘁ ◁ (μ F Y X ≫ F.map f ≫ δ F Y X)) ≫
        (α_ (F.obj Yᘁ) (F.obj Y) (F.obj X)).inv ≫
        ((F.mapRightDualIso Y).hom ▷ F.obj Y ▷ F.obj X) ≫
        (ε_ (F.obj Y) (F.obj Y)ᘁ ▷ F.obj X) ≫ (λ_ (F.obj X)).hom := by
          rw [hlam_inv, hlam_hom]
          simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
          rw [pivotalFunctor_map_pivotalCoeval,
            ← Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Y]
    _ = (λ_ (F.obj X)).inv ≫
        (@ExactPairing.coevaluation _ _ _ (F.obj Y)ᘁ (F.obj Y)
            (pivotalExactPairing (F.obj Y)) ▷ F.obj X) ≫
        (α_ (F.obj Y)ᘁ (F.obj Y) (F.obj X)).hom ≫
        ((F.obj Y)ᘁ ◁ (μ F Y X ≫ F.map f ≫ δ F Y X)) ≫
        (α_ (F.obj Y)ᘁ (F.obj Y) (F.obj X)).inv ≫
        (ε_ (F.obj Y) (F.obj Y)ᘁ ▷ F.obj X) ≫ (λ_ (F.obj X)).hom := by
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight,
            Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- A pivotal functor preserves `rightPartialTrace`. -/
theorem pivotalFunctor_map_rightPartialTrace {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (X Y : C) (f : X ⊗ Y ⟶ X ⊗ Y) :
    F.map (rightPartialTrace X Y f) =
      rightPartialTrace (F.obj X) (F.obj Y) (μ F X Y ≫ F.map f ≫ δ F X Y) := by
  unfold rightPartialTrace
  simp only [F.map_comp]
  have hρ_inv : F.map (ρ_ X).inv ≫ δ F X (𝟙_ C) =
      (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ ε F) := by
    apply (cancel_mono ((F.obj X ◁ η F) ≫ (ρ_ (F.obj X)).hom)).mp
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ε_η, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    have hru := Functor.OplaxMonoidal.right_unitality F X
    rw [← reassoc_of% hru, Iso.inv_hom_id]
  have hρ_hom : μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom =
      (F.obj X ◁ η F) ≫ (ρ_ (F.obj X)).hom := by
    have hru := Functor.LaxMonoidal.right_unitality F X
    have h := congrArg ((F.obj X ◁ η F) ≫ ·) hru
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, η_ε,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    exact h.symm
  have hα_inv : δ F X (Y ⊗ Yᘁ) ≫ (F.obj X ◁ δ F Y Yᘁ) ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Yᘁ)).inv =
      F.map (α_ X Y Yᘁ).inv ≫ δ F (X ⊗ Y) Yᘁ ≫ (δ F X Y ▷ F.obj Yᘁ) := by
    have ha := Functor.OplaxMonoidal.associativity F X Y Yᘁ
    have h := congrArg (F.map (α_ X Y Yᘁ).inv ≫ · ≫ (α_ (F.obj X) (F.obj Y) (F.obj Yᘁ)).inv) ha
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← F.map_comp_assoc,
      Iso.inv_hom_id, F.map_id, Category.id_comp] at h
    exact h.symm
  have hα_hom : (μ F X Y ▷ F.obj Yᘁ) ≫ μ F (X ⊗ Y) Yᘁ ≫ F.map (α_ X Y Yᘁ).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Yᘁ)).hom ≫ (F.obj X ◁ μ F Y Yᘁ) ≫ μ F X (Y ⊗ Yᘁ) :=
    Functor.LaxMonoidal.associativity F X Y Yᘁ
  calc F.map (ρ_ X).inv ≫ F.map (X ◁ η_ Y Yᘁ) ≫ F.map (α_ X Y Yᘁ).inv ≫ F.map (f ▷ Yᘁ) ≫
        F.map (α_ X Y Yᘁ).hom ≫
        F.map (X ◁ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) ≫ F.map (ρ_ X).hom
      = (F.map (ρ_ X).inv ≫ δ F X (𝟙_ C)) ≫
        (F.obj X ◁ F.map (η_ Y Yᘁ)) ≫ (F.obj X ◁ δ F Y Yᘁ) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Yᘁ)).inv ≫
        ((μ F X Y ≫ F.map f ≫ δ F X Y) ▷ F.obj Yᘁ) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Yᘁ)).hom ≫
        (F.obj X ◁ μ F Y Yᘁ) ≫
        (F.obj X ◁ F.map (@ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y))) ≫
        (μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom) := by
          symm
          simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
          rw [Functor.OplaxMonoidal.δ_natural_right_assoc, reassoc_of% hα_inv,
            ← MonoidalCategory.comp_whiskerRight_assoc, δ_μ F X Y,
            MonoidalCategory.id_whiskerRight, Category.id_comp,
            Functor.OplaxMonoidal.δ_natural_left_assoc]
          rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← reassoc_of% hα_hom,
            ← MonoidalCategory.comp_whiskerRight_assoc, δ_μ F X Y,
            MonoidalCategory.id_whiskerRight, Category.id_comp,
            reassoc_of% (δ_μ F (X ⊗ Y) Yᘁ)]
    _ = (ρ_ (F.obj X)).inv ≫
        (F.obj X ◁ η_ (F.obj Y) (F.obj Y)ᘁ) ≫
        (F.obj X ◁ (F.obj Y ◁ (F.mapRightDualIso Y).inv)) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Yᘁ)).inv ≫
        ((μ F X Y ≫ F.map f ≫ δ F X Y) ▷ F.obj Yᘁ) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Yᘁ)).hom ≫
        (F.obj X ◁ (F.obj Y ◁ (F.mapRightDualIso Y).hom)) ≫
        (F.obj X ◁ @ExactPairing.evaluation _ _ _ (F.obj Y)ᘁ (F.obj Y)
          (pivotalExactPairing (F.obj Y))) ≫ (ρ_ (F.obj X)).hom := by
          rw [hρ_inv, hρ_hom]
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
          rw [← Functor.coevaluation_whiskerLeft_mapRightDualIso_inv (F := F) Y,
            pivotalFunctor_map_pivotalEval]
    _ = (ρ_ (F.obj X)).inv ≫
        (F.obj X ◁ η_ (F.obj Y) (F.obj Y)ᘁ) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Y)ᘁ).inv ≫
        ((μ F X Y ≫ F.map f ≫ δ F X Y) ▷ (F.obj Y)ᘁ) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Y)ᘁ).hom ≫
        (F.obj X ◁ @ExactPairing.evaluation _ _ _ (F.obj Y)ᘁ (F.obj Y)
          (pivotalExactPairing (F.obj Y))) ≫ (ρ_ (F.obj X)).hom := by
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
            Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- `leftPartialTrace` is invariant under object isomorphisms `eY : Y ≅ Y'` and `eX : X ≅ X'`. -/
theorem leftPartialTrace_congr {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Y' X X' : C} (eY : Y ≅ Y') (eX : X ≅ X') (f : Y ⊗ X ⟶ Y ⊗ X) :
    eX.inv ≫ leftPartialTrace Y X f ≫ eX.hom =
      leftPartialTrace Y' X' ((eY.inv ⊗ₘ eX.inv) ≫ f ≫ (eY.hom ⊗ₘ eX.hom)) := by
  unfold leftPartialTrace
  have hcoev : @ExactPairing.coevaluation _ _ _ Y'ᘁ Y' (pivotalExactPairing Y') ≫
      (Y'ᘁ ◁ eY.inv) =
      @ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ≫
        ((eY.inv)ᘁ ▷ Y) := by
    rw [pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight]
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
  -- Slide `eX.inv` and `eX.hom` inward and insert `eY.inv` / `eY.hom` via `hcoev` and `hev`
  calc (𝟙_ C ◁ eX.inv) ≫
        (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ X) ≫
        (α_ Yᘁ Y X).hom ≫ (Yᘁ ◁ f) ≫ (α_ Yᘁ Y X).inv ≫ (ε_ Y Yᘁ ▷ X) ≫
        (𝟙_ C ◁ eX.hom)
      = (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ X') ≫
        (((eY.inv)ᘁ ≫ (eY.hom)ᘁ) ▷ Y ▷ X') ≫
        ((Yᘁ ⊗ Y) ◁ eX.inv) ≫ (α_ Yᘁ Y X).hom ≫ (Yᘁ ◁ f) ≫ (α_ Yᘁ Y X).inv ≫
        ((Yᘁ ⊗ Y) ◁ eX.hom) ≫ (ε_ Y Yᘁ ▷ X') := by
          rw [hmate, MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight,
            Category.id_comp, whisker_exchange_assoc, ← whisker_exchange]
    _ = (@ExactPairing.coevaluation _ _ _ Y'ᘁ Y' (pivotalExactPairing Y') ▷ X') ≫
        (α_ Y'ᘁ Y' X').hom ≫
        (Y'ᘁ ◁ ((eY.inv ⊗ₘ eX.inv) ≫ f ≫ (eY.hom ⊗ₘ eX.hom))) ≫
        (α_ Y'ᘁ Y' X').inv ≫ (ε_ Y' Y'ᘁ ▷ X') := by
          rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc
              (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)),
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

/-- `rightPartialTrace` is invariant under object isomorphisms `eX : X ≅ X'` and `eY : Y ≅ Y'`. -/
theorem rightPartialTrace_congr {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (f : X ⊗ Y ⟶ X ⊗ Y) :
    eX.inv ≫ rightPartialTrace X Y f ≫ eX.hom =
      rightPartialTrace X' Y' ((eX.inv ⊗ₘ eY.inv) ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) := by
  unfold rightPartialTrace
  have hcoev : η_ Y' Y'ᘁ ≫ (eY.inv ▷ Y'ᘁ) = η_ Y Yᘁ ≫ (Y ◁ (eY.inv)ᘁ) :=
    (coevaluation_comp_rightAdjointMate eY.inv).symm
  have hev : (Y ◁ (eY.hom)ᘁ) ≫
      @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) =
      (eY.hom ▷ Y'ᘁ) ≫
      @ExactPairing.evaluation _ _ _ Y'ᘁ Y' (pivotalExactPairing Y') := by
    rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation]
    rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation]
    have hnat : (pivotalIsoApp Y).hom ≫ ((eY.hom)ᘁ)ᘁ = eY.hom ≫ (pivotalIsoApp Y').hom :=
      (pivotalIsoApp_hom_naturality eY.hom).symm
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hnat, MonoidalCategory.comp_whiskerRight_assoc]
  have hmate : (eY.inv)ᘁ ≫ (eY.hom)ᘁ = 𝟙 Yᘁ := by
    rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← rightUnitor_naturality]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  calc (eX.inv ▷ 𝟙_ C) ≫ (X ◁ η_ Y Yᘁ) ≫ (α_ X Y Yᘁ).inv ≫ (f ▷ Yᘁ) ≫ (α_ X Y Yᘁ).hom ≫
        (X ◁ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) ≫ (eX.hom ▷ 𝟙_ C)
      = (X' ◁ η_ Y Yᘁ) ≫ (eX.inv ▷ (Y ⊗ Yᘁ)) ≫
        (X ◁ (Y ◁ ((eY.inv)ᘁ ≫ (eY.hom)ᘁ))) ≫
        (α_ X Y Yᘁ).inv ≫ (f ▷ Yᘁ) ≫ (α_ X Y Yᘁ).hom ≫
        (eX.hom ▷ (Y ⊗ Yᘁ)) ≫
        (X' ◁ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) := by
          rw [hmate, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, ← whisker_exchange_assoc, whisker_exchange]
    _ = (X' ◁ η_ Y' Y'ᘁ) ≫ (α_ X' Y' Y'ᘁ).inv ≫
        (((eX.inv ⊗ₘ eY.inv) ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) ▷ Y'ᘁ) ≫
        (α_ X' Y' Y'ᘁ).hom ≫
        (X' ◁ @ExactPairing.evaluation _ _ _ Y'ᘁ Y' (pivotalExactPairing Y')) := by
          rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp_assoc,
            ← whisker_exchange_assoc (eX.inv),
            ← MonoidalCategory.whiskerLeft_comp_assoc X' (η_ Y Yᘁ),
            ← hcoev, MonoidalCategory.whiskerLeft_comp_assoc,
            associator_inv_naturality_right_assoc, associator_inv_naturality_left_assoc,
            associator_inv_naturality_middle_assoc, whisker_exchange_assoc]
          rw [← associator_naturality_left_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc]
          have hlast : (X' ◁ (Y ◁ (eY.hom)ᘁ)) ≫
              (X' ◁ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) =
              (X' ◁ (eY.hom ▷ Y'ᘁ)) ≫
              (X' ◁ @ExactPairing.evaluation _ _ _ Y'ᘁ Y' (pivotalExactPairing Y')) := by
            rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hev]
          rw [hlast, ← associator_naturality_middle_assoc]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
            MonoidalCategory.tensorHom_def]
          rw [← MonoidalCategory.comp_whiskerRight_assoc (X' ◁ eY.inv), whisker_exchange,
            MonoidalCategory.comp_whiskerRight_assoc]

/-- Action of a strong monoidal functor on `(rightDualTensorIso X₁ X₂).inv`. -/
@[reassoc]
theorem functor_map_rightDualTensorIso_inv {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    (F : C ⥤ D) [F.Monoidal] (X₁ X₂ : C) :
    μ F X₂ᘁ X₁ᘁ ≫ F.map (rightDualTensorIso X₁ X₂).inv ≫ (F.mapRightDualIso (X₁ ⊗ X₂)).hom =
      ((F.mapRightDualIso X₂).hom ⊗ₘ (F.mapRightDualIso X₁).hom) ≫
        (rightDualTensorIso (F.obj X₁) (F.obj X₂)).inv ≫ (δ F X₁ X₂)ᘁ := by
  apply ExactPairing.rightHom_ext (X := F.obj (X₁ ⊗ X₂)) (Y := (F.obj (X₁ ⊗ X₂))ᘁ)
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc]
  have hL : (rightDualTensorIso X₁ X₂).inv ▷ (X₁ ⊗ X₂) ≫ ε_ (X₁ ⊗ X₂) (X₁ ⊗ X₂)ᘁ =
      @ExactPairing.evaluation C _ _ (X₁ ⊗ X₂) (X₂ᘁ ⊗ X₁ᘁ) ExactPairing.tensor :=
    ExactPairing.rightDualIso_inv_whiskerRight_evaluation _ _
  have hR : (rightDualTensorIso (F.obj X₁) (F.obj X₂)).inv ▷ (F.obj X₁ ⊗ F.obj X₂) ≫
      ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj X₁ ⊗ F.obj X₂)ᘁ =
      @ExactPairing.evaluation D _ _ (F.obj X₁ ⊗ F.obj X₂) ((F.obj X₂)ᘁ ⊗ (F.obj X₁)ᘁ)
        ExactPairing.tensor :=
    ExactPairing.rightDualIso_inv_whiskerRight_evaluation _ _
  rw [hL, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, hR]
  have hteC : @ExactPairing.evaluation C _ _ (X₁ ⊗ X₂) (X₂ᘁ ⊗ X₁ᘁ) ExactPairing.tensor =
      (α_ X₂ᘁ X₁ᘁ (X₁ ⊗ X₂)).hom ≫
        (X₂ᘁ ◁ ((α_ X₁ᘁ X₁ X₂).inv ≫ (ε_ X₁ X₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom)) ≫ ε_ X₂ X₂ᘁ := by
    rw [ExactPairing.tensor_evaluation]; simp [monoidalComp, Category.assoc]
  have hteD : @ExactPairing.evaluation D _ _ (F.obj X₁ ⊗ F.obj X₂) ((F.obj X₂)ᘁ ⊗ (F.obj X₁)ᘁ)
        ExactPairing.tensor =
      (α_ (F.obj X₂)ᘁ (F.obj X₁)ᘁ (F.obj X₁ ⊗ F.obj X₂)).hom ≫
        ((F.obj X₂)ᘁ ◁ ((α_ (F.obj X₁)ᘁ (F.obj X₁) (F.obj X₂)).inv ≫
          (ε_ (F.obj X₁) (F.obj X₁)ᘁ ▷ F.obj X₂) ≫ (λ_ (F.obj X₂)).hom)) ≫
        ε_ (F.obj X₂) (F.obj X₂)ᘁ := by
    rw [ExactPairing.tensor_evaluation]; simp [monoidalComp, Category.assoc]
  rw [hteC, hteD]
  simp only [F.map_comp, Category.assoc]
  rw [Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) X₂]
  have hmid :
      μ F X₁ᘁ (X₁ ⊗ X₂) ≫ F.map ((α_ X₁ᘁ X₁ X₂).inv ≫ (ε_ X₁ X₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom) =
      (F.obj X₁ᘁ ◁ δ F X₁ X₂) ≫ (α_ (F.obj X₁ᘁ) (F.obj X₁) (F.obj X₂)).inv ≫
        (((F.mapRightDualIso X₁).hom ▷ F.obj X₁ ≫ ε_ (F.obj X₁) (F.obj X₁)ᘁ) ▷ F.obj X₂) ≫
        (λ_ (F.obj X₂)).hom := by
    simp only [F.map_comp]
    rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation,
      MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.comp_whiskerRight_assoc]
    have hlam : (η F ▷ F.obj X₂) ≫ (λ_ (F.obj X₂)).hom = μ F (𝟙_ C) X₂ ≫ F.map (λ_ X₂).hom := by
      have hlu := Functor.LaxMonoidal.left_unitality F X₂
      have h := congrArg ((η F ▷ F.obj X₂) ≫ ·) hlu
      simp only [← MonoidalCategory.comp_whiskerRight_assoc, η_ε,
        MonoidalCategory.id_whiskerRight, Category.id_comp] at h
      exact h
    rw [hlam, Functor.LaxMonoidal.μ_natural_left_assoc]
    have ha : (F.obj X₁ᘁ ◁ δ F X₁ X₂) ≫ (α_ (F.obj X₁ᘁ) (F.obj X₁) (F.obj X₂)).inv ≫
        (μ F X₁ᘁ X₁ ▷ F.obj X₂) ≫ μ F (X₁ᘁ ⊗ X₁) X₂ =
        μ F X₁ᘁ (X₁ ⊗ X₂) ≫ F.map (α_ X₁ᘁ X₁ X₂).inv := by
      have h := Functor.LaxMonoidal.associativity F X₁ᘁ X₁ X₂
      have h1 := congrArg ((α_ (F.obj X₁ᘁ) (F.obj X₁) (F.obj X₂)).inv ≫ · ≫
        F.map (α_ X₁ᘁ X₁ X₂).inv) h.symm
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id,
        F.map_id, Category.comp_id] at h1
      have h2 := congrArg ((F.obj X₁ᘁ ◁ δ F X₁ X₂) ≫ ·) h1
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, δ_μ F X₁ X₂,
        MonoidalCategory.whiskerLeft_id, Category.id_comp] at h2
      exact h2.symm
    rw [reassoc_of% ha]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hmid, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc]
  -- Move `(F.mapRightDualIso X₂).hom` all the way to the front on the LHS
  rw [whisker_exchange_assoc (F.mapRightDualIso X₂).hom,
    whisker_exchange_assoc (F.mapRightDualIso X₂).hom,
    whisker_exchange_assoc (F.mapRightDualIso X₂).hom,
    whisker_exchange_assoc (F.mapRightDualIso X₂).hom,
    ← associator_naturality_left_assoc, whisker_exchange_assoc]
  congr 1
  -- Move `(F.mapRightDualIso X₁).hom` to the front on the LHS
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj X₂)ᘁ (α_ _ _ _).inv,
    ← associator_inv_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, whisker_exchange_assoc]

/-- Pivotal left-adjunct `Z ⟶ Yᘁ` of a pairing `g : Y ⊗ Z ⟶ 𝟙_ C`. -/
@[expose]
def pivLeftAdj {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] (Y Z : C) (g : Y ⊗ Z ⟶ 𝟙_ C) : Z ⟶ Yᘁ :=
  (λ_ Z).inv ≫
  (@ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ Z) ≫
  (α_ Yᘁ Y Z).hom ≫
  (Yᘁ ◁ g) ≫
  (ρ_ Yᘁ).hom

/-- Right-adjunct `Z ⟶ Yᘁ` of a pairing `g : Z ⊗ Y ⟶ 𝟙_ C`. -/
@[expose]
def rightAdj {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (Z Y : C) (g : Z ⊗ Y ⟶ 𝟙_ C) : Z ⟶ Yᘁ :=
  (ρ_ Z).inv ≫ (Z ◁ η_ Y Yᘁ) ≫ (α_ Z Y Yᘁ).inv ≫ (g ▷ Yᘁ) ≫ (λ_ Yᘁ).hom

theorem whiskerLeft_pivLeftAdj_comp_pivotalEval {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (Y Z : C) (g : Y ⊗ Z ⟶ 𝟙_ C) :
    (Y ◁ pivLeftAdj Y Z g) ≫
      @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) = g := by
  unfold pivLeftAdj
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- Standard triangle + pentagon + zigzag identity of `pivotalExactPairing Y`
  have hz := @ExactPairing.coevaluation_evaluation C _ _ Yᘁ Y (pivotalExactPairing Y)
  calc (Y ◁ (λ_ Z).inv) ≫ (Y ◁ (@ExactPairing.coevaluation _ _ _ Yᘁ Y
        (pivotalExactPairing Y) ▷ Z)) ≫ (Y ◁ (α_ Yᘁ Y Z).hom) ≫
        (Y ◁ (Yᘁ ◁ g)) ≫ (Y ◁ (ρ_ Yᘁ).hom) ≫
        @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)
      = ((ρ_ Y).inv ▷ Z) ≫
        ((Y ◁ @ExactPairing.coevaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) ▷ Z) ≫
        ((α_ Y Yᘁ Y).inv ▷ Z) ≫
        ((@ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ Y) ▷ Z) ≫
        ((λ_ Y).hom ▷ Z) ≫ g := by
          -- Both sides equal `g` after sliding `g` out to the right via associator/unitor coherence
          have hslide : (Y ◁ (Yᘁ ◁ g)) ≫ (Y ◁ (ρ_ Yᘁ).hom) ≫
              @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) =
              (α_ Y Yᘁ (Y ⊗ Z)).inv ≫ ((Y ⊗ Yᘁ) ◁ g) ≫
              (@ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ 𝟙_ C) ≫
              (ρ_ (𝟙_ C)).hom := by
            have hrt : Y ◁ (ρ_ Yᘁ).hom = (α_ Y Yᘁ (𝟙_ C)).inv ≫ (ρ_ (Y ⊗ Yᘁ)).hom := by
              rw [Iso.eq_inv_comp, ← rightUnitor_tensor_hom]
            rw [reassoc_of% hrt, associator_inv_naturality_right_assoc]
            congr 2
            exact (rightUnitor_naturality _).symm
          rw [hslide, whisker_exchange_assoc]
          have htri : (Y ◁ (λ_ Z).inv) = ((ρ_ Y).inv ▷ Z) ≫ (α_ Y (𝟙_ C) Z).hom := by
            rw [← triangle_assoc_comp_right_inv]
          rw [htri]
          simp only [Category.assoc]
          rw [← associator_naturality_middle_assoc]
          -- Use pentagon on `Y, Yᘁ, Y, Z`
          have hp' : (α_ Y (Yᘁ ⊗ Y) Z).hom ≫ (Y ◁ (α_ Yᘁ Y Z).hom) ≫
              (α_ Y Yᘁ (Y ⊗ Z)).inv =
              ((α_ Y Yᘁ Y).inv ▷ Z) ≫ (α_ (Y ⊗ Yᘁ) Y Z).hom := by
            rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
            have h := pentagon Y Yᘁ Y Z
            have h1 := congrArg (((α_ Y Yᘁ Y).inv ▷ Z) ≫ ·) h
            simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
              MonoidalCategory.id_whiskerRight, Category.id_comp] at h1
            exact h1
          rw [reassoc_of% hp', ← associator_naturality_left_assoc]
          have hlast : (α_ (𝟙_ C) Y Z).hom ≫ (𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom =
              ((λ_ Y).hom ▷ Z) ≫ g := by
            have hu : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by rw [unitors_equal]
            rw [hu, leftUnitor_naturality, leftUnitor_tensor_hom_assoc, Iso.hom_inv_id_assoc]
          rw [hlast]
    _ = g := by
          rw [← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc]
          have hzz : ((((ρ_ Y).inv ≫ Y ◁ @ExactPairing.coevaluation _ _ _ Yᘁ Y
              (pivotalExactPairing Y)) ≫ (α_ Y Yᘁ Y).inv) ≫
              @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) ▷ Y) ≫ (λ_ Y).hom =
              𝟙 Y := by
            simp only [Category.assoc, reassoc_of% hz, Iso.inv_hom_id, Category.comp_id]
          rw [hzz, MonoidalCategory.id_whiskerRight, Category.id_comp]

theorem pivLeftAdj_ext {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Z : C} {f₁ f₂ : Z ⟶ Yᘁ}
    (h : (Y ◁ f₁) ≫ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) =
      (Y ◁ f₂) ≫ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) : f₁ = f₂ := by
  have h1 : ∀ f : Z ⟶ Yᘁ, pivLeftAdj Y Z ((Y ◁ f) ≫
      @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y)) = f := fun f ↦ by
    unfold pivLeftAdj
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc]
    have hz := @ExactPairing.evaluation_coevaluation C _ _ Yᘁ Y (pivotalExactPairing Y)
    rw [reassoc_of% hz, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h1 f₁, ← h1 f₂, h]

theorem pivotalFunctor_map_pivLeftAdj {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    [PivotalCategory C] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (Y Z : C) (g : Y ⊗ Z ⟶ 𝟙_ C) :
    F.map (pivLeftAdj Y Z g) ≫ (F.mapRightDualIso Y).hom =
      pivLeftAdj (F.obj Y) (F.obj Z) (μ F Y Z ≫ F.map g ≫ η F) := by
  apply pivLeftAdj_ext
  rw [whiskerLeft_pivLeftAdj_comp_pivotalEval, MonoidalCategory.whiskerLeft_comp_assoc,
    ← pivotalFunctor_map_pivotalEval, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← F.map_comp_assoc, whiskerLeft_pivLeftAdj_comp_pivotalEval]

theorem pivLeftAdj_congr {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategory C] {Y Y' Z Z' : C} (eY : Y ≅ Y') (eZ : Z ≅ Z') (g : Y ⊗ Z ⟶ 𝟙_ C) :
    eZ.inv ≫ pivLeftAdj Y Z g ≫ (eY.inv)ᘁ =
      pivLeftAdj Y' Z' ((eY.inv ⊗ₘ eZ.inv) ≫ g) := by
  apply pivLeftAdj_ext
  rw [whiskerLeft_pivLeftAdj_comp_pivotalEval]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hev : (Y' ◁ (eY.inv)ᘁ) ≫ @ExactPairing.evaluation _ _ _ Y'ᘁ Y' (pivotalExactPairing Y') =
      (eY.inv ▷ Yᘁ) ≫ @ExactPairing.evaluation _ _ _ Yᘁ Y (pivotalExactPairing Y) := by
    rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation,
      whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation]
    have hnat : (pivotalIsoApp Y').hom ≫ ((eY.inv)ᘁ)ᘁ = eY.inv ≫ (pivotalIsoApp Y).hom :=
      (pivotalIsoApp_hom_naturality eY.inv).symm
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hnat, MonoidalCategory.comp_whiskerRight_assoc]
  rw [hev, whisker_exchange_assoc, whiskerLeft_pivLeftAdj_comp_pivotalEval,
    MonoidalCategory.tensorHom_def', Category.assoc]

theorem rightAdj_whiskerRight_comp_eval {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (Z Y : C) (g : Z ⊗ Y ⟶ 𝟙_ C) :
    (rightAdj Z Y g ▷ Y) ≫ ε_ Y Yᘁ = g := by
  unfold rightAdj
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have hslide : (g ▷ Yᘁ ▷ Y) ≫ ((λ_ Yᘁ).hom ▷ Y) ≫ ε_ Y Yᘁ =
      (α_ (Z ⊗ Y) Yᘁ Y).hom ≫ (g ▷ (Yᘁ ⊗ Y)) ≫
      (𝟙_ C ◁ ε_ Y Yᘁ) ≫ (λ_ (𝟙_ C)).hom := by
    have hlt : (λ_ Yᘁ).hom ▷ Y = (α_ (𝟙_ C) Yᘁ Y).hom ≫ (λ_ (Yᘁ ⊗ Y)).hom := by
      rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hlt, associator_naturality_left_assoc]
    congr 2
    exact (leftUnitor_naturality (ε_ Y Yᘁ)).symm
  rw [hslide]
  have htri : (ρ_ Z).inv ▷ Y = (Z ◁ (λ_ Y).inv) ≫ (α_ Z (𝟙_ C) Y).inv := by
    rw [Iso.eq_comp_inv]; exact triangle_assoc_comp_right_inv Z Y
  rw [htri]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_middle_assoc]
  have hp : (α_ Z (Y ⊗ Yᘁ) Y).inv ≫ ((α_ Z Y Yᘁ).inv ▷ Y) ≫ (α_ (Z ⊗ Y) Yᘁ Y).hom =
      (Z ◁ (α_ Y Yᘁ Y).hom) ≫ (α_ Z Y (Yᘁ ⊗ Y)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    have h := pentagon Z Y Yᘁ Y
    rw [← Category.assoc] at h
    have h1 := congrArg (((α_ Z Y Yᘁ).inv ▷ Y) ≫ ·) h
    simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp] at h1
    simpa only [Category.assoc] using h1.symm
  rw [reassoc_of% hp, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  have hlast : (α_ Z Y (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (Z ◁ (ρ_ Y).hom) ≫ g := by
    have hu : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := by rw [unitors_equal]
    rw [hu, rightUnitor_naturality, rightUnitor_tensor_hom_assoc, Iso.inv_hom_id_assoc]
  rw [hlast, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hzz : ((((λ_ Y).inv ≫ η_ Y Yᘁ ▷ Y) ≫ (α_ Y Yᘁ Y).hom) ≫ Y ◁ ε_ Y Yᘁ) ≫ (ρ_ Y).hom =
      𝟙 Y := by
    simp only [Category.assoc, reassoc_of% (ExactPairing.evaluation_coevaluation Y Yᘁ),
      Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [hzz, MonoidalCategory.whiskerLeft_id, Category.id_comp]

theorem functor_map_rightAdj {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    (F : C ⥤ D) [F.Monoidal] (Z Y : C) (g : Z ⊗ Y ⟶ 𝟙_ C) :
    F.map (rightAdj Z Y g) ≫ (F.mapRightDualIso Y).hom =
      rightAdj (F.obj Z) (F.obj Y) (μ F Z Y ≫ F.map g ≫ η F) := by
  apply ExactPairing.rightHom_ext (X := F.obj Y) (Y := (F.obj Y)ᘁ)
  rw [rightAdj_whiskerRight_comp_eval, MonoidalCategory.comp_whiskerRight_assoc,
    Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc,
    rightAdj_whiskerRight_comp_eval]

theorem rightAdj_congr {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {Z Z' Y Y' : C} (eZ : Z ≅ Z') (eY : Y ≅ Y') (g : Z ⊗ Y ⟶ 𝟙_ C) :
    eZ.inv ≫ rightAdj Z Y g ≫ (eY.inv)ᘁ =
      rightAdj Z' Y' ((eZ.inv ⊗ₘ eY.inv) ≫ g) := by
  apply ExactPairing.rightHom_ext (X := Y') (Y := Y'ᘁ)
  rw [rightAdj_whiskerRight_comp_eval]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have hev : ((eY.inv)ᘁ ▷ Y') ≫ ε_ Y' Y'ᘁ = (Yᘁ ◁ eY.inv) ≫ ε_ Y Yᘁ :=
    rightAdjointMate_comp_evaluation eY.inv
  rw [hev, ← whisker_exchange_assoc, rightAdj_whiskerRight_comp_eval,
    MonoidalCategory.tensorHom_def, Category.assoc]

end PivotalPartialTrace

section AntiparallelBigons

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-! ### 2. Antiparallel bigon relations (2.5) (`eq:bigon2`) and mirror -/

private theorem invCount_compl_decomp {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T) :
    invCount T (univ \ T) = invCount T S + invCount T ((univ \ S) \ T) := by
  have hun : univ \ T = S ∪ ((univ \ S) \ T) := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    by_cases hxS : x ∈ S
    · exact ⟨fun _ ↦ Or.inl hxS, fun _ hT ↦ Finset.disjoint_left.mp hST hxS hT⟩
    · simp [hxS]
  have hd : Disjoint S ((univ \ S) \ T) :=
    disjoint_sdiff_self_right.mono_right sdiff_subset
  rw [hun, invCount_union_right hd]

/-- Pivotal coevaluation on `FiniteHopfModuleCat K (UqSl K q n)` using `pivotalUnit`. -/
@[expose]
def pivCoevFHM (hq : q - q⁻¹ ≠ 0) (n : ℕ) (Y : FiniteHopfModuleCat K (UqSl K q n)) :
    𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) ⟶ Yᘁ ⊗ Y :=
  let piv := FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
    (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) Y
  η_ Yᘁ Yᘁᘁ ≫ (Yᘁ ◁ piv.inv)

/-- Pivotal evaluation on `FiniteHopfModuleCat K (UqSl K q n)` using `pivotalUnit`. -/
@[expose]
def pivEvalFHM (hq : q - q⁻¹ ≠ 0) (n : ℕ) (Y : FiniteHopfModuleCat K (UqSl K q n)) :
    Y ⊗ Yᘁ ⟶ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) :=
  let piv := FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
    (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) Y
  (piv.hom ▷ Yᘁ) ≫ ε_ Yᘁ Yᘁᘁ

/-- Pivotal left-adjunct on `FiniteHopfModuleCat K (UqSl K q n)`. -/
@[expose]
def pivLeftAdjFHM (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (Y Z : FiniteHopfModuleCat K (UqSl K q n)) (g : Y ⊗ Z ⟶ 𝟙_ _) : Z ⟶ Yᘁ :=
  (λ_ Z).inv ≫ (pivCoevFHM hq n Y ▷ Z) ≫ (α_ Yᘁ Y Z).hom ≫ (Yᘁ ◁ g) ≫ (ρ_ Yᘁ).hom

/-- Left partial trace on `FiniteHopfModuleCat K (UqSl K q n)`. -/
def leftPartialTraceFHM (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (Y X : FiniteHopfModuleCat K (UqSl K q n)) (f : Y ⊗ X ⟶ Y ⊗ X) : X ⟶ X :=
  (λ_ X).inv ≫ (pivCoevFHM hq n Y ▷ X) ≫ (α_ Yᘁ Y X).hom ≫ (Yᘁ ◁ f) ≫
    (α_ Yᘁ Y X).inv ≫ (ε_ Y Yᘁ ▷ X) ≫ (λ_ X).hom

/-- Right partial trace on `FiniteHopfModuleCat K (UqSl K q n)`. -/
def rightPartialTraceFHM (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (X Y : FiniteHopfModuleCat K (UqSl K q n)) (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  (ρ_ X).inv ≫ (X ◁ η_ Y Yᘁ) ≫ (α_ X Y Yᘁ).inv ≫ (f ▷ Yᘁ) ≫
    (α_ X Y Yᘁ).hom ≫ (X ◁ pivEvalFHM hq n Y) ≫ (ρ_ X).hom

theorem pivCoevFHM_dinatural (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    {Y Y' : FiniteHopfModuleCat K (UqSl K q n)} (g : Y' ⟶ Y) :
    pivCoevFHM hq n Y' ≫ (Y'ᘁ ◁ g) = pivCoevFHM hq n Y ≫ (gᘁ ▷ Y) := by
  unfold pivCoevFHM
  have hnat : (FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
        (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) Y').inv ≫ g =
      gᘁᘁ ≫ (FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
        (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact FiniteHopfModuleCat.unitEvalIso_hom_naturality _ _ g
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hnat, MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc, ← whisker_exchange,
    ← Category.assoc]

theorem pivEvalFHM_dinatural (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    {Y Y' : FiniteHopfModuleCat K (UqSl K q n)} (g : Y ⟶ Y') :
    (Y ◁ gᘁ) ≫ pivEvalFHM hq n Y = (g ▷ Y'ᘁ) ≫ pivEvalFHM hq n Y' := by
  unfold pivEvalFHM
  have hnat : (FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
        (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) Y).hom ≫ gᘁᘁ =
      g ≫ (FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
        (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) Y').hom :=
    (FiniteHopfModuleCat.unitEvalIso_hom_naturality _ _ g).symm
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation,
    ← MonoidalCategory.comp_whiskerRight_assoc, hnat, MonoidalCategory.comp_whiskerRight_assoc]

theorem repSLn_pivotalIsoApp (hq : q - q⁻¹ ≠ 0) (n : ℕ) (X : RepSLn hq n) :
    pivotalIsoApp X = (repSLnPivotalNatIso (hq := hq) (n := n)).app X :=
  letI : NatTrans.IsMonoidal (repSLnPivotalNatIso (hq := hq) (n := n)).hom :=
    repSLnPivotalNatIso_isMonoidal
  pivotalIsoApp_pivotalCategoryOfRightRigid (repSLnPivotalNatIso (hq := hq) (n := n)) X

theorem leftPartialTrace_repSLn_hom (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (Y X : RepSLn hq n) (f : Y ⊗ X ⟶ Y ⊗ X) :
    (leftPartialTrace Y X f).hom = leftPartialTraceFHM hq n Y.obj X.obj f.hom := by
  unfold leftPartialTrace leftPartialTraceFHM pivCoevFHM
  rw [pivotalExactPairing_coevaluation, repSLn_pivotalIsoApp]
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rfl

theorem rightPartialTrace_repSLn_hom (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (X Y : RepSLn hq n) (f : X ⊗ Y ⟶ X ⊗ Y) :
    (rightPartialTrace X Y f).hom = rightPartialTraceFHM hq n X.obj Y.obj f.hom := by
  unfold rightPartialTrace rightPartialTraceFHM pivEvalFHM
  rw [pivotalExactPairing_evaluation, repSLn_pivotalIsoApp]
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rfl

theorem pivEval_repSLn_hom (hq : q - q⁻¹ ≠ 0) (n : ℕ) (Y : RepSLn hq n) :
    (@ExactPairing.evaluation (RepSLn hq n) _ _ Yᘁ Y (pivotalExactPairing Y)).hom =
      pivEvalFHM hq n Y.obj := by
  rw [pivotalExactPairing_evaluation, repSLn_pivotalIsoApp]
  rfl

theorem pivLeftAdj_repSLn_hom (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (Y Z : RepSLn hq n) (g : Y ⊗ Z ⟶ 𝟙_ _) :
    (pivLeftAdj Y Z g).hom = pivLeftAdjFHM hq n Y.obj Z.obj g.hom := by
  unfold pivLeftAdj pivLeftAdjFHM pivCoevFHM
  rw [pivotalExactPairing_coevaluation, repSLn_pivotalIsoApp]
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rfl

theorem pivLeftAdjFHM_congr (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    {Y Y' Z Z' : FiniteHopfModuleCat K (UqSl K q n)} (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (g : Y ⊗ Z ⟶ 𝟙_ _) :
    eZ.inv ≫ pivLeftAdjFHM hq n Y Z g ≫ (eY.inv)ᘁ =
      pivLeftAdjFHM hq n Y' Z' ((eY.inv ⊗ₘ eZ.inv) ≫ g) := by
  unfold pivLeftAdjFHM
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, ← rightUnitor_naturality,
    whisker_exchange_assoc (pivCoevFHM hq n Y) eZ.inv,
    whisker_exchange_assoc ((eY.inv)ᘁ) g,
    ← associator_naturality_left_assoc,
    whisker_exchange_assoc ((eY.inv)ᘁ ▷ Y) eZ.inv,
    ← MonoidalCategory.comp_whiskerRight_assoc (pivCoevFHM hq n Y),
    ← pivCoevFHM_dinatural hq n eY.inv,
    MonoidalCategory.comp_whiskerRight_assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.tensorHom_def]

theorem leftPartialTraceFHM_congr (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    {Y Y' X X' : FiniteHopfModuleCat K (UqSl K q n)} (eY : Y ≅ Y') (eX : X ≅ X')
    (f : Y ⊗ X ⟶ Y ⊗ X) :
    eX.inv ≫ leftPartialTraceFHM hq n Y X f ≫ eX.hom =
      leftPartialTraceFHM hq n Y' X' ((eY.inv ⊗ₘ eX.inv) ≫ f ≫ (eY.hom ⊗ₘ eX.hom)) := by
  unfold leftPartialTraceFHM
  have hcoev := pivCoevFHM_dinatural hq n eY.inv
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
  calc (𝟙_ _ ◁ eX.inv) ≫ (pivCoevFHM hq n Y ▷ X) ≫ (α_ Yᘁ Y X).hom ≫ (Yᘁ ◁ f) ≫
        (α_ Yᘁ Y X).inv ≫ (ε_ Y Yᘁ ▷ X) ≫ (𝟙_ _ ◁ eX.hom)
      = (pivCoevFHM hq n Y ▷ X') ≫ (((eY.inv)ᘁ ≫ (eY.hom)ᘁ) ▷ Y ▷ X') ≫
        ((Yᘁ ⊗ Y) ◁ eX.inv) ≫ (α_ Yᘁ Y X).hom ≫ (Yᘁ ◁ f) ≫ (α_ Yᘁ Y X).inv ≫
        ((Yᘁ ⊗ Y) ◁ eX.hom) ≫ (ε_ Y Yᘁ ▷ X') := by
          rw [hmate, MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight,
            Category.id_comp, whisker_exchange_assoc, ← whisker_exchange]
    _ = (pivCoevFHM hq n Y' ▷ X') ≫ (α_ Y'ᘁ Y' X').hom ≫
        (Y'ᘁ ◁ ((eY.inv ⊗ₘ eX.inv) ≫ f ≫ (eY.hom ⊗ₘ eX.hom))) ≫
        (α_ Y'ᘁ Y' X').inv ≫ (ε_ Y' Y'ᘁ ▷ X') := by
          rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc (pivCoevFHM hq n Y),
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

theorem rightPartialTraceFHM_congr (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    {X X' Y Y' : FiniteHopfModuleCat K (UqSl K q n)} (eX : X ≅ X') (eY : Y ≅ Y')
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    eX.inv ≫ rightPartialTraceFHM hq n X Y f ≫ eX.hom =
      rightPartialTraceFHM hq n X' Y' ((eX.inv ⊗ₘ eY.inv) ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) := by
  unfold rightPartialTraceFHM
  have hcoev : η_ Y' Y'ᘁ ≫ (eY.inv ▷ Y'ᘁ) = η_ Y Yᘁ ≫ (Y ◁ (eY.inv)ᘁ) :=
    (coevaluation_comp_rightAdjointMate eY.inv).symm
  have hev := pivEvalFHM_dinatural hq n eY.hom
  have hmate : (eY.inv)ᘁ ≫ (eY.hom)ᘁ = 𝟙 Yᘁ := by
    rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← rightUnitor_naturality]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  calc (eX.inv ▷ 𝟙_ _) ≫ (X ◁ η_ Y Yᘁ) ≫ (α_ X Y Yᘁ).inv ≫ (f ▷ Yᘁ) ≫ (α_ X Y Yᘁ).hom ≫
        (X ◁ pivEvalFHM hq n Y) ≫ (eX.hom ▷ 𝟙_ _)
      = (X' ◁ η_ Y Yᘁ) ≫ (eX.inv ▷ (Y ⊗ Yᘁ)) ≫ (X ◁ (Y ◁ ((eY.inv)ᘁ ≫ (eY.hom)ᘁ))) ≫
        (α_ X Y Yᘁ).inv ≫ (f ▷ Yᘁ) ≫ (α_ X Y Yᘁ).hom ≫ (eX.hom ▷ (Y ⊗ Yᘁ)) ≫
        (X' ◁ pivEvalFHM hq n Y) := by
          rw [hmate, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, ← whisker_exchange_assoc, whisker_exchange]
    _ = (X' ◁ η_ Y' Y'ᘁ) ≫ (α_ X' Y' Y'ᘁ).inv ≫
        (((eX.inv ⊗ₘ eY.inv) ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) ▷ Y'ᘁ) ≫
        (α_ X' Y' Y'ᘁ).hom ≫ (X' ◁ pivEvalFHM hq n Y') := by
          rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp_assoc,
            ← whisker_exchange_assoc (eX.inv),
            ← MonoidalCategory.whiskerLeft_comp_assoc X' (η_ Y Yᘁ),
            ← hcoev, MonoidalCategory.whiskerLeft_comp_assoc,
            associator_inv_naturality_right_assoc, associator_inv_naturality_left_assoc,
            associator_inv_naturality_middle_assoc, whisker_exchange_assoc]
          rw [← associator_naturality_left_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc]
          have hlast : (X' ◁ (Y ◁ (eY.hom)ᘁ)) ≫ (X' ◁ pivEvalFHM hq n Y) =
              (X' ◁ (eY.hom ▷ Y'ᘁ)) ≫ (X' ◁ pivEvalFHM hq n Y') := by
            rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hev]
          rw [hlast, ← associator_naturality_middle_assoc]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
            MonoidalCategory.tensorHom_def]
          rw [← MonoidalCategory.comp_whiskerRight_assoc (X' ◁ eY.inv), whisker_exchange,
            MonoidalCategory.comp_whiskerRight_assoc]

/-- Left antiparallel bigon identity on `fundObj`. -/
theorem bigon2_left_rep (hq : IsGenericQuantumParameter q) {n k l : ℕ} (hkl : k + l ≤ n) :
    leftPartialTraceFHM hq.sub_inv_ne_zero n
        (fundObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n k)
        (qExtMul hq.sub_inv_ne_zero n l k ≫ qExtComul hq.sub_inv_ne_zero n l k) =
      qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 (fundObj hq.sub_inv_ne_zero n k) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hsub := hq.sub_inv_ne_zero
  apply fundObj_ext; intro S
  unfold leftPartialTraceFHM
  simp only [hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.leftUnitor_inv_apply, FiniteHopfModuleCat.whiskerRight_tmul]
  have hcoev :
      (pivCoevFHM hsub n (fundObj hsub n l)).hom.hom
        ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1) =
      ∑ T : SubsetCard n l,
        q ^ ((l : ℤ) * ((n : ℤ) - l) - 2 * (invCount T.1 (univ \ T.1) : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hsub) T) (fundVec T) :=
    pivotalCoeval_fundObj_apply (hq := hsub) n l
  rw [hcoev, BialgebraModule.sum_tmul, map_sum, map_sum, map_sum, map_sum, map_sum]
  -- Evaluate each summand `T : SubsetCard n l`
  have hterm : ∀ T : SubsetCard n l,
      (λ_ (fundObj hsub n k)).hom.hom.hom
        ((ε_ (fundObj hsub n l) (fundObj hsub n l)ᘁ ▷ fundObj hsub n k).hom.hom
          ((α_ (fundObj hsub n l)ᘁ (fundObj hsub n l) (fundObj hsub n k)).inv.hom.hom
            (((fundObj hsub n l)ᘁ ◁ (qExtMul hsub n l k ≫ qExtComul hsub n l k)).hom.hom
              ((α_ (fundObj hsub n l)ᘁ (fundObj hsub n l) (fundObj hsub n k)).hom.hom.hom
                (BialgebraModule.tmul K (UqSl K q n)
                  (q ^ ((l : ℤ) * ((n : ℤ) - l) - 2 * (invCount T.1 (univ \ T.1) : ℤ)) •
                    BialgebraModule.tmul K (UqSl K q n)
                      (fundDualVec (hq := hsub) T) (fundVec T))
                  (fundVec S)))))) =
      if Disjoint T.1 S.1 then
        q ^ ((l : ℤ) * (((n - k : ℕ) : ℤ) - l) - 2 * (invCount T.1 ((univ \ S.1) \ T.1) : ℤ)) •
          fundVec (hq := hsub) S
      else 0 := by
    intro T
    erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
      hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
      FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [hom_hom_comp_apply, qExtMul_fundVec]
    by_cases hd : Disjoint T.1 S.1
    · simp only [hd, ↓reduceDIte, ↓reduceIte]
      rw [hom_hom_smul, qExtComul_fundVec]
      erw [BialgebraModule.tmul_smul, BialgebraModule.tmul_smul, BialgebraModule.tmul_sum,
        hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
        hom_hom_tensor_smul, hom_hom_tensor_smul, map_sum, map_sum, map_sum]
      have hTmem : (⟨T.1, mem_powersetCard.mpr ⟨subset_union_left, T.2⟩⟩ :
          ↥(powersetCard l (T.1 ∪ S.1))) ∈ (powersetCard l (T.1 ∪ S.1)).attach :=
        mem_attach _ _
      rw [sum_eq_single_of_mem ⟨T.1, mem_powersetCard.mpr ⟨subset_union_left, T.2⟩⟩ hTmem]
      · erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, FiniteHopfModuleCat.associator_inv_tmul,
          FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.evaluation_tmul,
          dualEquiv_fundDualVec_apply, FiniteHopfModuleCat.leftUnitor_hom_tmul]
        simp only [↓reduceIte, LinearEquiv.apply_symm_apply, one_smul]
        have hsdiff : (T.1 ∪ S.1) \ T.1 = S.1 := union_sdiff_cancel_left hd
        have hvec : (⟨(T.1 ∪ S.1) \ T.1, by
            rw [hsdiff]; exact S.2⟩ : SubsetCard n k) = S := Subtype.ext hsdiff
        have hinv_eq : invCount ((T.1 ∪ S.1) \ T.1) T.1 = invCount S.1 T.1 := by rw [hsdiff]
        rw [hinv_eq, hvec, smul_smul, smul_smul, smul_smul]
        congr 1
        have hswap : invCount T.1 S.1 + invCount S.1 T.1 = l * k := by
          have h := invCount_add_swap hd; rw [T.2, S.2] at h; exact h
        have hswapZ : (invCount T.1 S.1 : ℤ) + invCount S.1 T.1 = (l : ℤ) * k := by
          exact_mod_cast hswap
        have hcompl := invCount_compl_decomp hd.symm
        have hcomplZ : (invCount T.1 (univ \ T.1) : ℤ) =
            (invCount T.1 S.1 : ℤ) + invCount T.1 ((univ \ S.1) \ T.1) := by
          exact_mod_cast hcompl
        rw [show (-q : K) = (-1 : K) * q by ring, mul_pow, mul_zpow]
        have hneg : (-1 : K) ^ invCount T.1 S.1 * ((-1 : K) ^ (l * k) *
            (-1 : K) ^ (-(invCount S.1 T.1 : ℤ))) = 1 := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
            ← zpow_add₀ (by norm_num),
            show (invCount T.1 S.1 : ℤ) + (((l * k : ℕ) : ℤ) + -(invCount S.1 T.1 : ℤ)) =
              2 * (invCount T.1 S.1 : ℤ) by push_cast; linarith,
            zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
        have hqpow : q ^ ((l : ℤ) * ((n : ℤ) - l) - 2 * (invCount T.1 (univ \ T.1) : ℤ)) *
            (q ^ invCount T.1 S.1 * q ^ (-(invCount S.1 T.1 : ℤ))) =
            q ^ ((l : ℤ) * (((n - k : ℕ) : ℤ) - l) -
              2 * (invCount T.1 ((univ \ S.1) \ T.1) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1
          have hkn : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
          rw [hkn, hcomplZ]; linarith
        calc _ = ((-1 : K) ^ invCount T.1 S.1 * ((-1 : K) ^ (l * k) *
                (-1 : K) ^ (-(invCount S.1 T.1 : ℤ)))) *
              (q ^ ((l : ℤ) * ((n : ℤ) - l) - 2 * (invCount T.1 (univ \ T.1) : ℤ)) *
                (q ^ invCount T.1 S.1 * q ^ (-(invCount S.1 T.1 : ℤ)))) := by ring
          _ = _ := by rw [hneg, one_mul, hqpow]
      · intro U _ hne
        erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, FiniteHopfModuleCat.associator_inv_tmul,
          FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.evaluation_tmul,
          dualEquiv_fundDualVec_apply]
        have hne' : (⟨U.1, (mem_powersetCard.mp U.2).2⟩ : SubsetCard n l) ≠ T := fun h ↦
          hne (Subtype.ext (congrArg (Subtype.val : SubsetCard n l → Finset (Fin n)) h))
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne'), map_zero,
          BialgebraModule.zero_tmul, map_zero, smul_zero]
    · simp only [hd, ↓reduceDIte, ↓reduceIte, map_zero, BialgebraModule.tmul_zero, smul_zero]
  rw [sum_congr rfl fun T _ ↦ hterm T]
  change ∑ T : SubsetCard n l, _ = qBinom q ((n - k : ℕ) : ℤ) l • fundVec S
  rw [← sum_filter, ← sum_smul]
  congr 1
  -- Reindex `univ.filter (fun T : SubsetCard n l ↦ Disjoint T.1 S.1)` to
  -- `powersetCard l (univ \ S.1)`
  have hsum :
      ∑ T ∈ univ.filter (fun T : SubsetCard n l ↦ Disjoint T.1 S.1),
        q ^ ((l : ℤ) * (((n - k : ℕ) : ℤ) - l) - 2 * (invCount T.1 ((univ \ S.1) \ T.1) : ℤ)) =
      q ^ ((l : ℤ) * (((n - k : ℕ) : ℤ) - l)) *
        ∑ T ∈ powersetCard l (univ \ S.1), q ^ (-(2 * (invCount T ((univ \ S.1) \ T) : ℤ))) := by
    rw [mul_sum]
    refine Finset.sum_nbij (fun T : SubsetCard n l ↦ T.1) ?_ ?_ ?_ ?_
    · intro T hT
      have hd : Disjoint T.1 S.1 := (mem_filter.mp hT).2
      exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, hd⟩, T.2⟩
    · intro T₁ _ T₂ _ h; exact Subtype.ext h
    · intro A hA
      have hAm := mem_powersetCard.mp hA
      exact ⟨⟨A, hAm.2⟩, mem_filter.mpr ⟨mem_univ _, (subset_sdiff.mp hAm.1).2⟩, rfl⟩
    · intro T _
      rw [← zpow_add₀ hq0]
      congr 1
  rw [hsum]
  have hcard : (univ \ S.1).card = n - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.2]
  have hbin := qBinom_eq_sum_invCount_neg_subset hq0 (univ \ S.1) l
  rw [hcard] at hbin
  rw [← hbin, ← qBinom_natCast hq]

/-- **Relation (2.5) (`eq:bigon2`)** holds under `gammaFree`. -/
theorem gammaFree_bigon2_left (hq : IsGenericQuantumParameter q) {n k l : ℕ} (hkl : k + l ≤ n) :
    (gammaFree hq.sub_inv_ne_zero n).map
      (FreeSpider.bigonLeft K n k l hkl -
        qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 (FreeSpider.strandObj K n k .up)) = 0 := by
  let F := gammaFree hq.sub_inv_ne_zero n
  let hsub := hq.sub_inv_ne_zero
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (strandIso hsub n k (by omega)).inv).mp
  apply (cancel_mono (strandIso hsub n k (by omega)).hom).mp
  simp only [Category.assoc]
  have hbig : FreeSpider.bigonLeft K n k l hkl =
      leftPartialTrace (FreeSpider.strandObj K n l .up) (FreeSpider.strandObj K n k .up)
        (FreeSpider.merge0n K n l k (by omega) ≫ FreeSpider.split0n K n l k (by omega)) := rfl
  rw [hbig, pivotalFunctor_map_leftPartialTrace, leftPartialTrace_repSLn_hom,
    leftPartialTraceFHM_congr hsub n (strandIso hsub n l (by omega))
      (strandIso hsub n k (by omega))]
  have hinner :
      ((strandIso hsub n l (by omega)).inv ⊗ₘ (strandIso hsub n k (by omega)).inv) ≫
        (μ F (FreeSpider.strandObj K n l .up) (FreeSpider.strandObj K n k .up) ≫
          F.map (FreeSpider.merge0n K n l k (by omega) ≫ FreeSpider.split0n K n l k (by omega)) ≫
          δ F (FreeSpider.strandObj K n l .up) (FreeSpider.strandObj K n k .up)).hom ≫
        ((strandIso hsub n l (by omega)).hom ⊗ₘ (strandIso hsub n k (by omega)).hom) =
      qExtMul hsub n l k ≫ qExtComul hsub n l k := by
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hm := gammaFree_map_merge0n hsub (n := n) (k := l) (l := k) (by omega)
    have hs := gammaFree_map_split0n hsub (n := n) (k := l) (l := k) (by omega)
    have hm' : ((strandIso hsub n l (by omega)).inv ⊗ₘ (strandIso hsub n k (by omega)).inv) ≫
        (μ F (FreeSpider.strandObj K n l .up) (FreeSpider.strandObj K n k .up)).hom ≫
        (F.map (FreeSpider.merge0n K n l k (by omega))).hom =
        qExtMul hsub n l k ≫ (strandIso hsub n (l + k) (by omega)).inv := by
      apply (cancel_mono (strandIso hsub n (l + k) (by omega)).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hm, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [reassoc_of% hm', hs]
  rw [hinner, bigon2_left_rep hq hkl]
  change _ = (strandIso hsub n k (by omega)).inv ≫
    (qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 _) ≫ (strandIso hsub n k (by omega)).hom
  simp [Linear.comp_smul, Linear.smul_comp]

/-- Right antiparallel bigon identity on `fundObj`. -/
theorem bigon2_right_rep (hq : IsGenericQuantumParameter q) {n k l : ℕ} (hkl : k + l ≤ n) :
    rightPartialTraceFHM hq.sub_inv_ne_zero n
        (fundObj hq.sub_inv_ne_zero n k) (fundObj hq.sub_inv_ne_zero n l)
        (qExtMul hq.sub_inv_ne_zero n k l ≫ qExtComul hq.sub_inv_ne_zero n k l) =
      qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 (fundObj hq.sub_inv_ne_zero n k) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hsub := hq.sub_inv_ne_zero
  apply fundObj_ext; intro S
  unfold rightPartialTraceFHM
  simp only [hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.rightUnitor_inv_apply, FiniteHopfModuleCat.whiskerLeft_tmul]
  rw [coeval_fundObj_apply (hq := hsub) n l, BialgebraModule.tmul_sum, map_sum, map_sum, map_sum,
    map_sum, map_sum]
  have hterm : ∀ T : SubsetCard n l,
      (ρ_ (fundObj hsub n k)).hom.hom.hom
        ((fundObj hsub n k ◁ pivEvalFHM hsub n (fundObj hsub n l)).hom.hom
          ((α_ (fundObj hsub n k) (fundObj hsub n l) (fundObj hsub n l)ᘁ).hom.hom.hom
            (((qExtMul hsub n k l ≫ qExtComul hsub n k l) ▷ (fundObj hsub n l)ᘁ).hom.hom
              ((α_ (fundObj hsub n k) (fundObj hsub n l) (fundObj hsub n l)ᘁ).inv.hom.hom
                (BialgebraModule.tmul K (UqSl K q n) (fundVec S)
                  (BialgebraModule.tmul K (UqSl K q n)
                    (fundVec T) (fundDualVec (hq := hsub) T))))))) =
      if Disjoint S.1 T.1 then
        q ^ (2 * (invCount T.1 ((univ \ S.1) \ T.1) : ℤ) - (l : ℤ) * (((n - k : ℕ) : ℤ) - l)) •
          fundVec (hq := hsub) S
      else 0 := by
    intro T
    erw [FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul]
    rw [hom_hom_comp_apply, qExtMul_fundVec]
    by_cases hd : Disjoint S.1 T.1
    · simp only [hd, ↓reduceDIte, ↓reduceIte]
      rw [hom_hom_smul, qExtComul_fundVec]
      erw [← BialgebraModule.smul_tmul', ← BialgebraModule.smul_tmul', BialgebraModule.sum_tmul,
        hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
        hom_hom_tensor_smul, hom_hom_tensor_smul, map_sum, map_sum, map_sum]
      have hSmem : (⟨S.1, mem_powersetCard.mpr ⟨subset_union_left, S.2⟩⟩ :
          ↥(powersetCard k (S.1 ∪ T.1))) ∈ (powersetCard k (S.1 ∪ T.1)).attach :=
        mem_attach _ _
      rw [sum_eq_single_of_mem ⟨S.1, mem_powersetCard.mpr ⟨subset_union_left, S.2⟩⟩ hSmem]
      · erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, FiniteHopfModuleCat.associator_hom_tmul,
          FiniteHopfModuleCat.whiskerLeft_tmul]
        have hsdiff : (S.1 ∪ T.1) \ S.1 = T.1 := union_sdiff_cancel_left hd
        have hTvec : (⟨(S.1 ∪ T.1) \ S.1, by
            rw [hsdiff]; exact T.2⟩ : SubsetCard n l) = T := Subtype.ext hsdiff
        have hSvec : (⟨S.1, S.2⟩ : SubsetCard n k) = S := Subtype.ext rfl
        have hinv_eq : invCount ((S.1 ∪ T.1) \ S.1) S.1 = invCount T.1 S.1 := by rw [hsdiff]
        rw [hinv_eq, hTvec]
        have heval :
            (pivEvalFHM hsub n (fundObj hsub n l)).hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundVec T) (fundDualVec (hq := hsub) T)) =
            (BialgebraModule.trivialEquiv K (UqSl K q n)).symm
              (q ^ (2 * (invCount T.1 (univ \ T.1) : ℤ) - (l : ℤ) * ((n : ℤ) - l))) := by
          unfold pivEvalFHM
          rw [pivotalEval_fundObj_tmul (hq := hsub) (fundVec T) (fundDualVec T),
            fundObj_pivotal_smul, map_smul, smul_eq_mul, dualEquiv_fundDualVec_apply]
          simp only [↓reduceIte, mul_one]
        rw [heval]
        erw [FiniteHopfModuleCat.rightUnitor_hom_tmul]
        rw [LinearEquiv.apply_symm_apply, hSvec, smul_smul, smul_smul, smul_smul]
        congr 1
        have hswap : invCount S.1 T.1 + invCount T.1 S.1 = k * l := by
          have h := invCount_add_swap hd; rw [S.2, T.2] at h; exact h
        have hswapZ : (invCount S.1 T.1 : ℤ) + invCount T.1 S.1 = (k : ℤ) * l := by
          exact_mod_cast hswap
        have hcompl := invCount_compl_decomp hd
        have hcomplZ : (invCount T.1 (univ \ T.1) : ℤ) =
            (invCount T.1 S.1 : ℤ) + invCount T.1 ((univ \ S.1) \ T.1) := by
          exact_mod_cast hcompl
        rw [show (-q : K) = (-1 : K) * q by ring, mul_pow, mul_zpow]
        have hneg : (-1 : K) ^ invCount S.1 T.1 * ((-1 : K) ^ (k * l) *
            (-1 : K) ^ (-(invCount T.1 S.1 : ℤ))) = 1 := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
            ← zpow_add₀ (by norm_num),
            show (invCount S.1 T.1 : ℤ) + (((k * l : ℕ) : ℤ) + -(invCount T.1 S.1 : ℤ)) =
              2 * (invCount S.1 T.1 : ℤ) by push_cast; linarith,
            zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
        have hqpow : (q ^ invCount S.1 T.1 * q ^ (-(invCount T.1 S.1 : ℤ))) *
            q ^ (2 * (invCount T.1 (univ \ T.1) : ℤ) - (l : ℤ) * ((n : ℤ) - l)) =
            q ^ (2 * (invCount T.1 ((univ \ S.1) \ T.1) : ℤ) -
              (l : ℤ) * (((n - k : ℕ) : ℤ) - l)) := by
          rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1
          have hkn : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
          rw [hkn, hcomplZ]; linarith
        calc _ = ((-1 : K) ^ invCount S.1 T.1 * ((-1 : K) ^ (k * l) *
                (-1 : K) ^ (-(invCount T.1 S.1 : ℤ)))) *
              ((q ^ invCount S.1 T.1 * q ^ (-(invCount T.1 S.1 : ℤ))) *
                q ^ (2 * (invCount T.1 (univ \ T.1) : ℤ) - (l : ℤ) * ((n : ℤ) - l))) := by ring
          _ = _ := by rw [hneg, one_mul, hqpow]
      · intro U _ hne
        erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, FiniteHopfModuleCat.associator_hom_tmul,
          FiniteHopfModuleCat.whiskerLeft_tmul]
        have hne' : (⟨(S.1 ∪ T.1) \ U.1, by
            have h := mem_powersetCard.mp U.2
            rw [card_sdiff_of_subset h.1, card_union_of_disjoint hd, S.2, T.2, h.2]; omega⟩ :
            SubsetCard n l) ≠ T := by
          intro heq
          have hU := mem_powersetCard.mp U.2
          have hval : (S.1 ∪ T.1) \ U.1 = T.1 := congrArg Subtype.val heq
          apply hne; apply Subtype.ext
          have h1 : U.1 = (S.1 ∪ T.1) \ ((S.1 ∪ T.1) \ U.1) :=
            (Finset.sdiff_sdiff_eq_self hU.1).symm
          rw [h1, hval, union_sdiff_cancel_right hd]
        have hev0 :
            (pivEvalFHM hsub n (fundObj hsub n l)).hom.hom
              (BialgebraModule.tmul K (UqSl K q n)
                (fundVec (hq := hsub) ⟨(S.1 ∪ T.1) \ U.1, by
                  have h := mem_powersetCard.mp U.2
                  rw [card_sdiff_of_subset h.1, card_union_of_disjoint hd, S.2, T.2, h.2]; omega⟩)
                (fundDualVec (hq := hsub) T)) = 0 := by
          unfold pivEvalFHM
          rw [pivotalEval_fundObj_tmul, fundObj_pivotal_smul, map_smul, smul_eq_mul,
            dualEquiv_fundDualVec_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne'),
            mul_zero, map_zero]
        rw [hev0, BialgebraModule.tmul_zero, map_zero, smul_zero]
    · simp only [hd, ↓reduceDIte, ↓reduceIte, map_zero, BialgebraModule.zero_tmul]
  rw [sum_congr rfl fun T _ ↦ hterm T]
  change ∑ T : SubsetCard n l, _ = qBinom q ((n - k : ℕ) : ℤ) l • fundVec S
  rw [← sum_filter, ← sum_smul]
  congr 1
  have hsum :
      ∑ T ∈ univ.filter (fun T : SubsetCard n l ↦ Disjoint S.1 T.1),
        q ^ (2 * (invCount T.1 ((univ \ S.1) \ T.1) : ℤ) - (l : ℤ) * (((n - k : ℕ) : ℤ) - l)) =
      q ^ (-((l : ℤ) * (((n - k : ℕ) : ℤ) - l))) *
        ∑ T ∈ powersetCard l (univ \ S.1), q ^ (2 * (invCount T ((univ \ S.1) \ T) : ℤ)) := by
    rw [mul_sum]
    refine Finset.sum_nbij (fun T : SubsetCard n l ↦ T.1) ?_ ?_ ?_ ?_
    · intro T hT
      have hd : Disjoint T.1 S.1 := (mem_filter.mp hT).2.symm
      exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, hd⟩, T.2⟩
    · intro T₁ _ T₂ _ h; exact Subtype.ext h
    · intro A hA
      have hAm := mem_powersetCard.mp hA
      exact ⟨⟨A, hAm.2⟩, mem_filter.mpr ⟨mem_univ _, (subset_sdiff.mp hAm.1).2.symm⟩, rfl⟩
    · intro T _
      rw [← zpow_add₀ hq0]
      congr 1; ring
  rw [hsum]
  have hcard : (univ \ S.1).card = n - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.2]
  have hbin := qBinom_eq_sum_invCount_subset hq0 (univ \ S.1) l
  rw [hcard] at hbin
  rw [← hbin, ← qBinom_natCast hq]

/-- Mirror of **Relation (2.5) (`eq:bigon2`)** holds under `gammaFree`. -/
theorem gammaFree_bigon2_right (hq : IsGenericQuantumParameter q) {n k l : ℕ} (hkl : k + l ≤ n) :
    (gammaFree hq.sub_inv_ne_zero n).map
      (FreeSpider.bigonRight K n k l hkl -
        qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 (FreeSpider.strandObj K n k .up)) = 0 := by
  let F := gammaFree hq.sub_inv_ne_zero n
  let hsub := hq.sub_inv_ne_zero
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (strandIso hsub n k (by omega)).inv).mp
  apply (cancel_mono (strandIso hsub n k (by omega)).hom).mp
  simp only [Category.assoc]
  have hbig : FreeSpider.bigonRight K n k l hkl =
      rightPartialTrace (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)
        (FreeSpider.merge0n K n k l hkl ≫ FreeSpider.split0n K n k l hkl) := rfl
  rw [hbig, pivotalFunctor_map_rightPartialTrace, rightPartialTrace_repSLn_hom,
    rightPartialTraceFHM_congr hsub n (strandIso hsub n k (by omega))
      (strandIso hsub n l (by omega))]
  have hinner :
      ((strandIso hsub n k (by omega)).inv ⊗ₘ (strandIso hsub n l (by omega)).inv) ≫
        (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up) ≫
          F.map (FreeSpider.merge0n K n k l hkl ≫ FreeSpider.split0n K n k l hkl) ≫
          δ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
        ((strandIso hsub n k (by omega)).hom ⊗ₘ (strandIso hsub n l (by omega)).hom) =
      qExtMul hsub n k l ≫ qExtComul hsub n k l := by
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hm := gammaFree_map_merge0n hsub (n := n) (k := k) (l := l) hkl
    have hs := gammaFree_map_split0n hsub (n := n) (k := k) (l := l) hkl
    have hm' : ((strandIso hsub n k (by omega)).inv ⊗ₘ (strandIso hsub n l (by omega)).inv) ≫
        (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
        (F.map (FreeSpider.merge0n K n k l hkl)).hom =
        qExtMul hsub n k l ≫ (strandIso hsub n (k + l) hkl).inv := by
      apply (cancel_mono (strandIso hsub n (k + l) hkl).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hm, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [reassoc_of% hm', hs]
  rw [hinner, bigon2_right_rep hq hkl]
  change _ = (strandIso hsub n k (by omega)).inv ≫
    (qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 _) ≫ (strandIso hsub n k (by omega)).hom
  simp [Linear.comp_smul, Linear.smul_comp]

end AntiparallelBigons

section Helpers

variable {K : Type u} [Field K] {q : K}

/-- Transport `eqToIso` under `gammaFree` to the underlying `FiniteHopfModuleCat` morphism. -/
theorem eqToIso_hom_obj_hom {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X Y : FreeSpider K n} (h : X = Y) :
    ((gammaFree hq n).map (eqToIso h).hom).hom =
      (eqToIso (congrArg (fun Z ↦ ((gammaFree hq n).obj Z).obj) h)).hom := by
  subst h; rfl

/-- Extensionality on `M ⊗ N ⟶ P` in `FiniteHopfModuleCat` via `BialgebraModule.tmul`. -/
theorem tensor_hom_ext_tmul {n : ℕ}
    {M N P : FiniteHopfModuleCat K (UqSl K q n)} {f g : M ⊗ N ⟶ P}
    (h : ∀ (v : M) (w : N), f.hom.hom (BialgebraModule.tmul K (UqSl K q n) v w) =
      g.hom.hom (BialgebraModule.tmul K (UqSl K q n) v w)) : f = g := by
  apply FiniteHopfModuleCat.hom_ext
  ext x
  let e := BialgebraModule.tensorEquiv K (UqSl K q n) M N
  have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
  rw [hx]
  refine TensorProduct.inductionOn (motive := fun y ↦
    f.hom.hom (e.symm y) = g.hom.hom (e.symm y)) (e x) ?_ ?_
  · intro v w
    have htm : e.symm (v ⊗ₜ[K] w) = BialgebraModule.tmul K (UqSl K q n) v w := by
      apply e.injective; rw [e.apply_symm_apply, BialgebraModule.tensorEquiv_tmul]
    rw [htm]; exact h v w
  · intro y₁ y₂ h₁ h₂; simp [map_add, h₁, h₂]

end Helpers

end Papers.arxiv_1210_6437

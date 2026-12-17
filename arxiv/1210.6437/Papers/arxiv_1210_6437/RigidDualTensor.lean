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

/-!
# Right duals of tensor products

In a right rigid monoidal category the right dual of `X ⊗ Y` is `Yᘁ ⊗ Xᘁ`
(`TauCeti.rightDualTensorIso`). This file records how right adjoint mates and the dual and bidual
comparisons of a monoidal functor behave on tensor products.

## Main results

* `tensor_evaluation_rightDual`: the evaluation of the tensor product of two exact pairings.
* `rightAdjointMate_tensorHom`: the mate of `f ⊗ₘ g` is `gᘁ ⊗ₘ fᘁ` conjugated by
  `rightDualTensorIso`.
* `mapRightDualIso_tensor`, `mapDoubleRightDualIso_tensor`: the dual and bidual comparisons of a
  monoidal functor on a tensor product.
* `map_comp_iso_eq_map_iso_comp_of_pivotal`, `map_iso_tensor_comp_mapDoubleRightDualIso`: a
  monoidal functor carrying a family `φ X : X ≅ Xᘁᘁ` to the pivotal isomorphism of its target
  identifies the two sides of every naturality square of `φ`, and the condition is stable under
  tensor products.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

/-! ### Mates and dual comparisons on tensor products -/

/-- The evaluation of the tensor product pairing of `X ⊗ Y` with `Yᘁ ⊗ Xᘁ`, with all associators
and unitors written out. -/
theorem tensor_evaluation_rightDual {C : Type*} [Category* C] [MonoidalCategory C]
    {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]; monoidal


/-- The right adjoint mate of a tensor product of morphisms `f ⊗ₘ g` is the reversed tensor
product `gᘁ ⊗ₘ fᘁ`, conjugated by `rightDualTensorIso`. -/
theorem rightAdjointMate_tensorHom {D : Type*} [Category* D] [MonoidalCategory D]
    [RightRigidCategory D] {A₁ B₁ A₂ B₂ : D} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (f ⊗ₘ g)ᘁ =
      (rightDualTensorIso B₁ B₂).hom ≫ (gᘁ ⊗ₘ fᘁ) ≫ (rightDualTensorIso A₁ A₂).inv := by
  rw [← rightDualTensorIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Right-dual comparison of a strong monoidal functor `F` on a tensor product `X ⊗ Y`. -/
theorem mapRightDualIso_tensor {C' D' : Type*} [Category* C'] [MonoidalCategory C']
    [RightRigidCategory C'] [Category* D'] [MonoidalCategory D'] [RightRigidCategory D']
    (F : C' ⥤ D') [F.Monoidal] (X Y : C') :
    (F.mapRightDualIso (X ⊗ Y)).hom =
      F.map (rightDualTensorIso X Y).hom ≫
        Functor.OplaxMonoidal.δ F Yᘁ Xᘁ ≫
        ((F.mapRightDualIso Y).hom ⊗ₘ (F.mapRightDualIso X).hom) ≫
        (rightDualTensorIso (F.obj X) (F.obj Y)).inv ≫
        (Functor.OplaxMonoidal.δ F X Y)ᘁ := by
  apply ExactPairing.rightHom_ext (X := F.obj (X ⊗ Y))
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    ← rightDualTensorIso_hom_whiskerRight_evaluation X Y, tensor_evaluation_rightDual]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
    tensor_evaluation_rightDual]
  -- Both sides are compared after evaluation against `F.obj (X ⊗ Y)`; the image under `F` of the
  -- evaluation of the tensor product pairing is expanded through the comparisons of `F`.
  have hX := congrArg (fun f ↦ F.obj Yᘁ ◁ f ▷ F.obj Y)
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) X)
  have hY := Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Y
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp] at hX
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    ← hY, ← reassoc_of% hX]
  -- Move the comparison of `Y` to the left of the evaluation of `X`, and `δ F X Y` to the front.
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]
  conv_rhs => rw [← whisker_exchange_assoc, tensorHom_def]
  monoidal

/-- Bidual comparison of a strong monoidal functor `F` on a tensor product `X ⊗ Y`. -/
theorem mapDoubleRightDualIso_tensor {C' D' : Type*} [Category* C'] [MonoidalCategory C']
    [RightRigidCategory C'] [Category* D'] [MonoidalCategory D'] [RightRigidCategory D']
    (F : C' ⥤ D') [F.Monoidal] (X Y : C') :
    F.map (Functor.LaxMonoidal.μ (doubleRightDualFunctor C') X Y) ≫
        (F.mapDoubleRightDualIso (X ⊗ Y)).hom =
      Functor.OplaxMonoidal.δ F Xᘁᘁ Yᘁᘁ ≫
        ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor D') (F.obj X) (F.obj Y) ≫
        (Functor.LaxMonoidal.μ F X Y)ᘁᘁ := by
  rw [Functor.mapDoubleRightDualIso_hom, doubleRightDualFunctor_μ, doubleRightDualFunctor_μ]
  -- Unfold `mapDoubleRightDualIso` and `doubleRightDualFunctor_μ` into `rightDualTensorIso`.
  change F.map ((rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ) ≫
      (F.mapRightDualIso (X ⊗ Y)ᘁ).hom ≫ ((F.mapRightDualIso (X ⊗ Y)).inv)ᘁ =
    Functor.OplaxMonoidal.δ F Xᘁᘁ Yᘁᘁ ≫
      ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ≫
      ((rightDualTensorIso (F.obj Y)ᘁ (F.obj X)ᘁ).inv ≫
        ((rightDualTensorIso (F.obj X) (F.obj Y)).hom)ᘁ) ≫
      (Functor.LaxMonoidal.μ F X Y)ᘁᘁ
  rw [Functor.map_comp, Category.assoc]
  have h1 := mapRightDualIso_tensor F X Y
  have h2 := mapRightDualIso_tensor F Yᘁ Xᘁ
  have h1inv : (F.mapRightDualIso (X ⊗ Y)).inv =
      (Functor.LaxMonoidal.μ F X Y)ᘁ ≫
        (rightDualTensorIso (F.obj X) (F.obj Y)).hom ≫
        ((F.mapRightDualIso Y).inv ⊗ₘ (F.mapRightDualIso X).inv) ≫
        Functor.LaxMonoidal.μ F Yᘁ Xᘁ ≫
        F.map (rightDualTensorIso X Y).inv := by
    apply (cancel_epi (F.mapRightDualIso (X ⊗ Y)).hom).mp
    rw [Iso.hom_inv_id, h1]
    simp only [Category.assoc, ← comp_rightAdjointMate_assoc, Functor.Monoidal.μ_δ,
      rightAdjointMate_id, Category.id_comp, Iso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id,
      Functor.Monoidal.δ_μ_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id]
    rw [CategoryTheory.Functor.map_id]
  have hnat := Functor.mapRightDualIso_hom_naturality (F := F) (rightDualTensorIso X Y).hom
  rw [← Category.assoc _ (F.mapRightDualIso (X ⊗ Y)ᘁ).hom, hnat]
  simp only [Category.assoc, h2, h1inv, comp_rightAdjointMate]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  have hcancel1 : (F.map (rightDualTensorIso X Y).hom)ᘁ ≫
      (F.map (rightDualTensorIso X Y).inv)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, rightAdjointMate_id]
  have hcancel2 : (Functor.OplaxMonoidal.δ F Yᘁ Xᘁ)ᘁ ≫
      (Functor.LaxMonoidal.μ F Yᘁ Xᘁ)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, Functor.Monoidal.μ_δ, rightAdjointMate_id]
  rw [← Category.assoc (rightAdjointMate (F.map (rightDualTensorIso X Y).hom)),
    hcancel1, Category.id_comp]
  rw [← Category.assoc (rightAdjointMate (Functor.OplaxMonoidal.δ F Yᘁ Xᘁ)),
    hcancel2, Category.id_comp]
  rw [rightAdjointMate_tensorHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc,
    ← Functor.mapDoubleRightDualIso_hom]

/-! ### Families of isomorphisms `X ≅ Xᘁᘁ` carried to a pivotal structure -/

section MapIso

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
  (F : C ⥤ D) [F.Monoidal] (φ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))

/-- If a monoidal functor `F` into a pivotal category carries the isomorphisms `φ X : X ≅ Xᘁᘁ`
to the pivotal isomorphism at `X` and at `Y`, then it identifies the two sides
`f ≫ φ Y` and `φ X ≫ fᘁᘁ` of the naturality square of `φ` at `f : X ⟶ Y`. -/
theorem map_comp_iso_eq_map_iso_comp_of_pivotal {X Y : C} (f : X ⟶ Y)
    (hX : F.map (φ X).hom ≫ (F.mapDoubleRightDualIso X).hom = (pivotalIsoApp (F.obj X)).hom)
    (hY : F.map (φ Y).hom ≫ (F.mapDoubleRightDualIso Y).hom = (pivotalIsoApp (F.obj Y)).hom) :
    F.map (f ≫ (φ Y).hom) = F.map ((φ X).hom ≫ fᘁᘁ) := by
  apply (cancel_mono (F.mapDoubleRightDualIso Y).hom).mp
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hY,
    Functor.mapDoubleRightDualIso_hom_naturality, ← Category.assoc, hX,
    pivotalIsoApp_hom_naturality]

/-- If a monoidal functor `F` into a pivotal category carries `φ X` and `φ Y` to the pivotal
isomorphisms, and `φ (X ⊗ Y)` is the tensor product of `φ X` and `φ Y`, then `F` carries
`φ (X ⊗ Y)` to the pivotal isomorphism. -/
theorem map_iso_tensor_comp_mapDoubleRightDualIso {X Y : C}
    (htensor : (φ (X ⊗ Y)).hom =
      ((φ X).hom ⊗ₘ (φ Y).hom) ≫ Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X Y)
    (hX : F.map (φ X).hom ≫ (F.mapDoubleRightDualIso X).hom = (pivotalIsoApp (F.obj X)).hom)
    (hY : F.map (φ Y).hom ≫ (F.mapDoubleRightDualIso Y).hom = (pivotalIsoApp (F.obj Y)).hom) :
    F.map (φ (X ⊗ Y)).hom ≫ (F.mapDoubleRightDualIso (X ⊗ Y)).hom =
      (pivotalIsoApp (F.obj (X ⊗ Y))).hom := by
  have hnat : F.map ((φ X).hom ⊗ₘ (φ Y).hom) ≫ Functor.OplaxMonoidal.δ F Xᘁᘁ Yᘁᘁ =
      Functor.OplaxMonoidal.δ F X Y ≫ (F.map (φ X).hom ⊗ₘ F.map (φ Y).hom) :=
    (Functor.OplaxMonoidal.δ_natural ..).symm
  have hpiv : (pivotalIsoApp (F.obj (X ⊗ Y))).hom =
      Functor.OplaxMonoidal.δ F X Y ≫
        ((pivotalIsoApp (F.obj X)).hom ⊗ₘ (pivotalIsoApp (F.obj Y)).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor D) (F.obj X) (F.obj Y) ≫
        (Functor.LaxMonoidal.μ F X Y)ᘁᘁ := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ F X Y), pivotalIsoApp_hom_naturality,
      pivotalIsoApp_tensor_hom, Functor.Monoidal.μ_δ_assoc]
    exact Category.assoc _ _ _
  calc F.map (φ (X ⊗ Y)).hom ≫ (F.mapDoubleRightDualIso (X ⊗ Y)).hom
      = (F.map ((φ X).hom ⊗ₘ (φ Y).hom) ≫
          F.map (Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X Y)) ≫
          (F.mapDoubleRightDualIso (X ⊗ Y)).hom :=
        congrArg (· ≫ (F.mapDoubleRightDualIso (X ⊗ Y)).hom)
          ((congrArg F.map htensor).trans (F.map_comp _ _))
    _ = F.map ((φ X).hom ⊗ₘ (φ Y).hom) ≫ Functor.OplaxMonoidal.δ F Xᘁᘁ Yᘁᘁ ≫
          ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ≫
          Functor.LaxMonoidal.μ (doubleRightDualFunctor D) (F.obj X) (F.obj Y) ≫
          (Functor.LaxMonoidal.μ F X Y)ᘁᘁ :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (mapDoubleRightDualIso_tensor F X Y))
    _ = (pivotalIsoApp (F.obj (X ⊗ Y))).hom := by
        rw [← Category.assoc, hnat, Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc, hX, hY, hpiv]

end MapIso

end Papers.arxiv_1210_6437

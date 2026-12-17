/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.PivotalRotation
public import Papers.arxiv_1210_6437.RigidDualTensor
public import PaperLib.AlgebraicGeometry.Motives.NegligibleIdeal
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Rigid
public import TauCeti.CategoryTheory.Quotient.Monoidal

/-!
# Pivotal structures on monoidal quotients

Let `C` be a preadditive rigid monoidal category and `I` a tensor ideal of `C`
(`TauCeti.MonoidalIdeal`), with quotient `TauCeti.MonoidalQuotient I`. This file shows that the
quotient functor commutes with the structure maps of the double right dual functor, uses this to
put pivotal structures on the quotient, and shows that the quotient functor commutes with cups,
caps, partial traces and rotations.

## Main definitions

* `monoidalQuotientPivotalCategoryOfIso`: a family of isomorphisms `φ X : X ≅ Xᘁᘁ` on a rigid
  category `C` that is compatible with the unit and the tensor product, and natural modulo `I`,
  induces a pivotal structure on `MonoidalQuotient I`. The category `C` itself need not be
  pivotal.

When `C` is itself pivotal, the pivotal structure on the quotient and the pivotality of the quotient
functor are the scoped instances `PaperLib.CategoryTheory.MonoidalQuotient.instPivotalCategory` and
`instIsPivotalToMonoidalQuotient`; `monoidalQuotientPivotalCategoryOfIso_pivotalIsoApp_eq` shows
that `monoidalQuotientPivotalCategoryOfIso` applied to the pivotal isomorphism of `C` is that
instance. The comparison lemmas for `rightDualTensorIso` and `doubleRightDualFunctor` below are
needed for the rigid case. They are the private lemmas `map_rightDualIso_unit_hom`,
`map_rightDualTensorIso_hom`, `doubleRightDualFunctor_ε_eq_map` and
`doubleRightDualFunctor_μ_eq_map` of `PaperLib.AlgebraicGeometry.Motives.NegligibleIdeal`, which
hold for a right rigid `C`, and are reproved here from the public
`MonoidalQuotient.evaluation_rightDual` and `MonoidalQuotient.rightAdjointMate_map`.

## Main results

* `monoidalQuotient_rightDualTensorIso_hom`, `monoidalQuotient_doubleRightDualFunctor_ε`,
  `monoidalQuotient_doubleRightDualFunctor_μ`: the quotient functor commutes with
  `rightDualTensorIso` and with the unit and tensor comparisons of `doubleRightDualFunctor`.
* `monoidalQuotient_lift_mapDoubleRightDualIso_hom`: the bidual comparison of a functor lifted
  to the quotient is that of the original functor.
* `monoidalQuotient_lift_isPivotal`, `monoidalQuotient_lift_isPivotal_of_iso`: pivotal functors
  descend to the quotient.
* `toMonoidalQuotient_map_rotateClockwise`, `toMonoidalQuotient_map_rotateCounterclockwise`,
  `toMonoidalQuotient_map_pullLeftDown`, `toMonoidalQuotient_map_pullRightDown`,
  `toMonoidalQuotient_map_partialTraceLeft`, `toMonoidalQuotient_map_partialTraceRight`: the
  quotient functor of a pivotal category by a tensor ideal commutes with rotations and partial
  traces.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti
open PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.MonoidalQuotient

namespace Papers.arxiv_1210_6437

universe v₁ u₁

/-! ### Duals in the quotient -/

section QuotientDuals

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] (I : TauCeti.MonoidalIdeal C)

/-- The quotient functor sends the evaluation of the tensor product pairing of `A ⊗ B` with
`Bᘁ ⊗ Aᘁ` to the corresponding evaluation in the quotient. -/
private theorem monoidalQuotient_map_tensor_evaluation (A B : C) :
    (toMonoidalQuotient I).map (ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ)) =
      ε_ ((toMonoidalQuotient I).obj A ⊗ (toMonoidalQuotient I).obj B)
        (((toMonoidalQuotient I).obj B)ᘁ ⊗ ((toMonoidalQuotient I).obj A)ᘁ) := by
  rw [tensor_evaluation_rightDual, tensor_evaluation_rightDual,
    MonoidalQuotient.evaluation_rightDual_obj, MonoidalQuotient.evaluation_rightDual_obj]
  simp only [CategoryTheory.Functor.map_comp]
  rfl

/-- The quotient functor commutes with the comparison `(A ⊗ B)ᘁ ≅ Bᘁ ⊗ Aᘁ`. -/
theorem monoidalQuotient_rightDualTensorIso_hom (A B : C) :
    (rightDualTensorIso ((toMonoidalQuotient I).obj A) ((toMonoidalQuotient I).obj B)).hom =
      (toMonoidalQuotient I).map (rightDualTensorIso A B).hom := by
  refine @ExactPairing.rightHom_ext _ _ _
    ((toMonoidalQuotient I).obj A ⊗ (toMonoidalQuotient I).obj B)
    (((toMonoidalQuotient I).obj B)ᘁ ⊗ ((toMonoidalQuotient I).obj A)ᘁ)
    ((toMonoidalQuotient I).obj A ⊗ (toMonoidalQuotient I).obj B)ᘁ inferInstance _ _ ?_
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  refine (MonoidalQuotient.evaluation_rightDual_obj (I := I) (A ⊗ B)).trans ?_
  rw [← rightDualTensorIso_hom_whiskerRight_evaluation A B, CategoryTheory.Functor.map_comp,
    monoidalQuotient_map_tensor_evaluation]
  rfl

/-- The quotient functor commutes with the comparison `Bᘁ ⊗ Aᘁ ≅ (A ⊗ B)ᘁ`. -/
theorem monoidalQuotient_rightDualTensorIso_inv (A B : C) :
    (rightDualTensorIso ((toMonoidalQuotient I).obj A) ((toMonoidalQuotient I).obj B)).inv =
      (toMonoidalQuotient I).map (rightDualTensorIso A B).inv :=
  congrArg Iso.inv (Iso.ext (monoidalQuotient_rightDualTensorIso_hom I A B) :
    _ = (toMonoidalQuotient I).mapIso (rightDualTensorIso A B))

/-- The quotient functor commutes with right adjoint mates taken with respect to the duals
chosen by the rigid structures. -/
private theorem monoidalQuotient_rightAdjointMate_map {A B : C} (f : A ⟶ B) :
    @rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual ((toMonoidalQuotient I).obj A))
        (RightRigidCategory.rightDual ((toMonoidalQuotient I).obj B))
        ((toMonoidalQuotient I).map f) =
      (toMonoidalQuotient I).map (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual A)
        (RightRigidCategory.rightDual B) f) :=
  MonoidalQuotient.rightAdjointMate_map f

/-- The quotient functor commutes with the comparison `(𝟙_ C)ᘁ ≅ 𝟙_ C`. -/
private theorem monoidalQuotient_rightDualIso_unit_hom :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact
        exactPairingUnit).hom =
      (toMonoidalQuotient I).map
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  refine @ExactPairing.rightHom_ext _ _ _ _ _ _ exactPairingUnit _ _ ?_
  have hev : @ExactPairing.evaluation _ _ _ (𝟙_ (MonoidalQuotient I))
      (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).rightDual
      (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact =
      (toMonoidalQuotient I).map
        (@ExactPairing.evaluation _ _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual
          (RightRigidCategory.rightDual (𝟙_ C)).exact) :=
    @MonoidalQuotient.evaluation_rightDual _ _ _ _ _ I (𝟙_ (MonoidalQuotient I))
      (RightRigidCategory.rightDual (𝟙_ C))
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, hev,
    ← ExactPairing.rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit,
    CategoryTheory.Functor.map_comp]
  rfl

/-- The quotient functor commutes with the comparison `𝟙_ C ≅ (𝟙_ C)ᘁ`. -/
private theorem monoidalQuotient_rightDualIso_unit_inv :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact
        exactPairingUnit).inv =
      (toMonoidalQuotient I).map
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv :=
  congrArg Iso.inv (Iso.ext (monoidalQuotient_rightDualIso_unit_hom I) :
    _ = (toMonoidalQuotient I).mapIso
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit))

/-- The quotient functor sends the unit comparison of the double right dual functor of `C` to
that of the quotient. -/
theorem monoidalQuotient_doubleRightDualFunctor_ε :
    Functor.LaxMonoidal.ε (doubleRightDualFunctor (MonoidalQuotient I)) =
      (toMonoidalQuotient I).map (Functor.LaxMonoidal.ε (doubleRightDualFunctor C)) := by
  have hmate : @rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I)))
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact
        exactPairingUnit).hom =
      (toMonoidalQuotient I).map (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (𝟙_ C))
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom) := by
    rw [monoidalQuotient_rightDualIso_unit_hom]
    exact monoidalQuotient_rightAdjointMate_map I _
  exact (doubleRightDualFunctor_ε_eq_rightAdjointMate _).trans
    ((congrArg₂ (· ≫ ·) (monoidalQuotient_rightDualIso_unit_inv I) hmate).trans
      ((((toMonoidalQuotient I).map_comp _ _).symm).trans
        (congrArg (toMonoidalQuotient I).map
          (doubleRightDualFunctor_ε_eq_rightAdjointMate C).symm)))

/-- The quotient functor sends the tensor comparison of the double right dual functor of `C` to
that of the quotient. -/
theorem monoidalQuotient_doubleRightDualFunctor_μ (X Y : C) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor (MonoidalQuotient I))
        ((toMonoidalQuotient I).obj X) ((toMonoidalQuotient I).obj Y) =
      (toMonoidalQuotient I).map (Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X Y) := by
  have hmate : rightAdjointMate (rightDualTensorIso ((toMonoidalQuotient I).obj X)
      ((toMonoidalQuotient I).obj Y)).hom =
      (toMonoidalQuotient I).map (rightAdjointMate (rightDualTensorIso X Y).hom) := by
    rw [monoidalQuotient_rightDualTensorIso_hom]
    exact monoidalQuotient_rightAdjointMate_map I _
  exact (doubleRightDualFunctor_μ ..).trans
    ((congrArg₂ (· ≫ ·) (monoidalQuotient_rightDualTensorIso_inv I Yᘁ Xᘁ) hmate).trans
      ((((toMonoidalQuotient I).map_comp _ _).symm).trans
        (congrArg (toMonoidalQuotient I).map (doubleRightDualFunctor_μ ..).symm)))

/-- The right-dual comparison of a functor lifted to the quotient is that of the original
functor. -/
private theorem monoidalQuotient_lift_mapRightDualIso_hom {D : Type*} [Category* D]
    [MonoidalCategory D] [RigidCategory D] (F : C ⥤ D) [F.Monoidal]
    (hF : ∀ (X Y : C) (f₁ f₂ : X ⟶ Y), I.rel f₁ f₂ → F.map f₁ = F.map f₂) (Z : C) :
    ((CategoryTheory.Quotient.lift I.rel F hF).mapRightDualIso
        ((toMonoidalQuotient I).obj Z)).hom = (F.mapRightDualIso Z).hom := by
  apply ExactPairing.rightHom_ext
    (X := (CategoryTheory.Quotient.lift I.rel F hF).obj ((toMonoidalQuotient I).obj Z))
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation
    (F := CategoryTheory.Quotient.lift I.rel F hF) ((toMonoidalQuotient I).obj Z),
    MonoidalQuotient.evaluation_rightDual_obj]
  exact (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Z).symm

/-- The inverse right-dual comparison of a functor lifted to the quotient is that of the original
functor. -/
private theorem monoidalQuotient_lift_mapRightDualIso_inv {D : Type*} [Category* D]
    [MonoidalCategory D] [RigidCategory D] (F : C ⥤ D) [F.Monoidal]
    (hF : ∀ (X Y : C) (f₁ f₂ : X ⟶ Y), I.rel f₁ f₂ → F.map f₁ = F.map f₂) (Z : C) :
    ((CategoryTheory.Quotient.lift I.rel F hF).mapRightDualIso
        ((toMonoidalQuotient I).obj Z)).inv = (F.mapRightDualIso Z).inv := by
  apply (cancel_epi ((CategoryTheory.Quotient.lift I.rel F hF).mapRightDualIso
    ((toMonoidalQuotient I).obj Z)).hom).mp
  rw [Iso.hom_inv_id, monoidalQuotient_lift_mapRightDualIso_hom]
  exact (F.mapRightDualIso Z).hom_inv_id.symm

/-- The bidual comparison of a functor lifted to the quotient is that of the original functor. -/
theorem monoidalQuotient_lift_mapDoubleRightDualIso_hom {D : Type*} [Category* D]
    [MonoidalCategory D] [RigidCategory D] (F : C ⥤ D) [F.Monoidal]
    (hF : ∀ (X Y : C) (f₁ f₂ : X ⟶ Y), I.rel f₁ f₂ → F.map f₁ = F.map f₂) (X : C) :
    ((CategoryTheory.Quotient.lift I.rel F hF).mapDoubleRightDualIso
        ((toMonoidalQuotient I).obj X)).hom = (F.mapDoubleRightDualIso X).hom := by
  rw [Functor.mapDoubleRightDualIso_hom, Functor.mapDoubleRightDualIso_hom,
    ← monoidalQuotient_lift_mapRightDualIso_hom I F hF Xᘁ,
    ← monoidalQuotient_lift_mapRightDualIso_inv I F hF X]
  rfl

end QuotientDuals

/-! ### Pivotal structures on the quotient -/

section PivotalOfIso

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] (I : TauCeti.MonoidalIdeal C)
  (φ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
  (hnat : ∀ {X Y : C} (f : X ⟶ Y), I.rel (f ≫ (φ Y).hom) ((φ X).hom ≫ fᘁᘁ))
  (hunit : (φ (𝟙_ C)).hom = Functor.LaxMonoidal.ε (doubleRightDualFunctor C))
  (htensor : ∀ X Y : C, (φ (X ⊗ Y)).hom =
    ((φ X).hom ⊗ₘ (φ Y).hom) ≫ Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X Y)

include hnat in
/-- A family of isomorphisms `φ X : X ≅ Xᘁᘁ` that is natural modulo the tensor ideal `I` becomes
natural in the quotient. -/
private theorem monoidalQuotient_map_iso_naturality {X Y : MonoidalQuotient I} (f : X ⟶ Y) :
    f ≫ (toMonoidalQuotient I).map (φ Y.as).hom =
      (toMonoidalQuotient I).map (φ X.as).hom ≫ fᘁᘁ := by
  obtain ⟨f, rfl⟩ := (toMonoidalQuotient I).map_surjective f
  rw [MonoidalQuotient.rightAdjointMate_map, MonoidalQuotient.rightAdjointMate_map,
    ← Functor.map_comp, ← Functor.map_comp]
  exact CategoryTheory.Quotient.sound _ (hnat f)

include hunit in
/-- The image of `φ` at the unit object is the unit comparison of the double right dual functor
of the quotient. -/
private theorem monoidalQuotient_map_iso_unit :
    (toMonoidalQuotient I).map (φ (𝟙_ C)).hom =
      Functor.LaxMonoidal.ε (doubleRightDualFunctor (MonoidalQuotient I)) :=
  (congrArg (toMonoidalQuotient I).map hunit).trans
    (monoidalQuotient_doubleRightDualFunctor_ε I).symm

include htensor in
/-- The image of `φ` is compatible with the tensor comparison of the double right dual functor
of the quotient. -/
private theorem monoidalQuotient_map_iso_tensor (X Y : C) :
    (toMonoidalQuotient I).map (φ (X ⊗ Y)).hom =
      ((toMonoidalQuotient I).map (φ X).hom ⊗ₘ (toMonoidalQuotient I).map (φ Y).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor (MonoidalQuotient I))
          ((toMonoidalQuotient I).obj X) ((toMonoidalQuotient I).obj Y) := by
  refine (congrArg (toMonoidalQuotient I).map (htensor X Y)).trans
    (((toMonoidalQuotient I).map_comp _ _).trans ?_)
  rw [CategoryTheory.Quotient.map_tensorHom_map]
  exact congrArg (fun g ↦ (toMonoidalQuotient I).map ((φ X).hom ⊗ₘ (φ Y).hom) ≫ g)
    (monoidalQuotient_doubleRightDualFunctor_μ I X Y).symm

/-- A family of isomorphisms `φ X : X ≅ Xᘁᘁ` on a rigid category `C` that is natural modulo the
tensor ideal `I` and compatible with the unit and the tensor product induces a pivotal structure
on `TauCeti.MonoidalQuotient I`, with pivotal isomorphism the image of `φ`. -/
@[instance_reducible]
def monoidalQuotientPivotalCategoryOfIso : PivotalCategory (MonoidalQuotient I) where
  pivotalIso := NatIso.ofComponents (fun X ↦ (toMonoidalQuotient I).mapIso (φ X.as))
    (monoidalQuotient_map_iso_naturality I φ hnat)
  pivotalIso_isMonoidal :=
    { unit := (Category.id_comp _).trans (monoidalQuotient_map_iso_unit I φ hunit)
      tensor := fun ⟨X⟩ ⟨Y⟩ ↦
        (Category.id_comp _).trans (monoidalQuotient_map_iso_tensor I φ htensor X Y) }

/-- The pivotal isomorphism of `monoidalQuotientPivotalCategoryOfIso` is the image of `φ`. -/
theorem monoidalQuotientPivotalCategoryOfIso_pivotalIsoApp (X : C) :
    letI := monoidalQuotientPivotalCategoryOfIso I φ hnat hunit htensor
    (pivotalIsoApp ((toMonoidalQuotient I).obj X)).hom = (toMonoidalQuotient I).map (φ X).hom := by
  let := monoidalQuotientPivotalCategoryOfIso I φ hnat hunit htensor
  rw [← pivotalIso_hom_app]
  rfl

/-- A monoidal functor `F` that kills the tensor ideal `I` and carries `φ` to the pivotal
isomorphism of its target descends to a pivotal functor on the quotient. -/
theorem monoidalQuotient_lift_isPivotal_of_iso
    {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
    (F : C ⥤ D) [F.Monoidal]
    (hF : ∀ (X Y : C) (f₁ f₂ : X ⟶ Y), I.rel f₁ f₂ → F.map f₁ = F.map f₂)
    (hφ : ∀ X : C, F.map (φ X).hom ≫ (F.mapDoubleRightDualIso X).hom =
      (pivotalIsoApp (F.obj X)).hom) :
    letI := monoidalQuotientPivotalCategoryOfIso I φ hnat hunit htensor
    (CategoryTheory.Quotient.lift I.rel F hF).IsPivotal := by
  let := monoidalQuotientPivotalCategoryOfIso I φ hnat hunit htensor
  rw [Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom]
  rintro ⟨X⟩
  refine Eq.trans ?_ (hφ X)
  rw [← monoidalQuotient_lift_mapDoubleRightDualIso_hom I F hF X]
  exact congrArg (fun g ↦ (CategoryTheory.Quotient.lift I.rel F hF).map g ≫ _)
    (monoidalQuotientPivotalCategoryOfIso_pivotalIsoApp I φ hnat hunit htensor X)

end PivotalOfIso

section PivotalQuotient

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]

omit [MonoidalPreadditive C] in
/-- The pivotal isomorphism of `C` is natural modulo any tensor ideal. -/
theorem monoidalIdeal_rel_pivotalIsoApp_naturality (I : TauCeti.MonoidalIdeal C) {X Y : C}
    (f : X ⟶ Y) : I.rel (f ≫ (pivotalIsoApp Y).hom) ((pivotalIsoApp X).hom ≫ fᘁᘁ) :=
  I.rel_iff.mpr (by rw [pivotalIsoApp_hom_naturality, sub_self]; exact zero_mem _)

/-- When `C` is pivotal and `φ` is its pivotal isomorphism, the pivotal structure
`monoidalQuotientPivotalCategoryOfIso` on the quotient is the instance
`PaperLib.CategoryTheory.MonoidalQuotient.instPivotalCategory`. -/
theorem monoidalQuotientPivotalCategoryOfIso_pivotalIsoApp_eq (I : TauCeti.MonoidalIdeal C) :
    monoidalQuotientPivotalCategoryOfIso I pivotalIsoApp
        (monoidalIdeal_rel_pivotalIsoApp_naturality I) pivotalIsoApp_unit_hom
        pivotalIsoApp_tensor_hom =
      MonoidalQuotient.instPivotalCategory I := by
  refine PivotalCategory.ext (Iso.ext (NatTrans.ext (funext fun ⟨X⟩ ↦ ?_)))
  exact ((@pivotalIso_hom_app _ _ _ _ (monoidalQuotientPivotalCategoryOfIso I pivotalIsoApp
      (monoidalIdeal_rel_pivotalIsoApp_naturality I) pivotalIsoApp_unit_hom
      pivotalIsoApp_tensor_hom) _).trans
    (monoidalQuotientPivotalCategoryOfIso_pivotalIsoApp I pivotalIsoApp
      (monoidalIdeal_rel_pivotalIsoApp_naturality I) pivotalIsoApp_unit_hom
      pivotalIsoApp_tensor_hom X)).trans
    ((pivotalIso_hom_app _).trans (congrArg Iso.hom (MonoidalQuotient.pivotalIsoApp_obj I X))).symm

/-- A pivotal functor killing a tensor ideal `I` descends to a pivotal functor on the quotient. -/
theorem monoidalQuotient_lift_isPivotal (I : TauCeti.MonoidalIdeal C)
    {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (hF : ∀ (X Y : C) (f₁ f₂ : X ⟶ Y), I.rel f₁ f₂ → F.map f₁ = F.map f₂) :
    (CategoryTheory.Quotient.lift I.rel F hF).IsPivotal := by
  rw [Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom]
  rintro ⟨X⟩
  refine Eq.trans ?_ (Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mp
    inferInstance X)
  rw [← monoidalQuotient_lift_mapDoubleRightDualIso_hom I F hF X]
  exact congrArg (fun g ↦ (CategoryTheory.Quotient.lift I.rel F hF).map g ≫ _)
    (congrArg Iso.hom (MonoidalQuotient.pivotalIsoApp_obj I X))

end PivotalQuotient

/-! ### The quotient functor commutes with cups, caps and rotations

The quotient functor `toMonoidalQuotient I` is strict monoidal and sends the chosen duals,
evaluations, coevaluations and the pivotal isomorphism of `C` to those of the quotient, so it
commutes with every operation built from them. -/

section QuotientRotations

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] (I : TauCeti.MonoidalIdeal C)

/-- The quotient functor preserves left cups. -/
theorem toMonoidalQuotient_map_leftCup (X : C) :
    (toMonoidalQuotient I).map (leftCup X) = leftCup ((toMonoidalQuotient I).obj X) := by
  simp only [leftCup, pivotalExactPairing_coevaluation,
    MonoidalQuotient.pivotalIsoApp_obj, Functor.mapIso_inv,
    MonoidalQuotient.coevaluation_rightDual]
  rfl

/-- The quotient functor preserves right caps. -/
theorem toMonoidalQuotient_map_rightCap (X : C) :
    (toMonoidalQuotient I).map (rightCap X) = rightCap ((toMonoidalQuotient I).obj X) := by
  simp only [rightCap, pivotalExactPairing_evaluation,
    MonoidalQuotient.pivotalIsoApp_obj, Functor.mapIso_hom,
    MonoidalQuotient.evaluation_rightDual]
  rfl

omit [PivotalCategory C] in
/-- The quotient functor commutes with pulling the leftmost output strand down. -/
theorem toMonoidalQuotient_map_pullLeftDown {A B X : C} (f : A ⟶ X ⊗ B) :
    (toMonoidalQuotient I).map (pullLeftDown f) =
      pullLeftDown (A := (toMonoidalQuotient I).obj A) (B := (toMonoidalQuotient I).obj B)
        (X := (toMonoidalQuotient I).obj X) ((toMonoidalQuotient I).map f) := by
  simp only [pullLeftDown, MonoidalQuotient.evaluation_rightDual_obj]
  rfl

/-- The quotient functor commutes with pulling the rightmost output strand down. -/
theorem toMonoidalQuotient_map_pullRightDown {A B X : C} (f : A ⟶ B ⊗ X) :
    (toMonoidalQuotient I).map (pullRightDown f) =
      pullRightDown (A := (toMonoidalQuotient I).obj A) (B := (toMonoidalQuotient I).obj B)
        (X := (toMonoidalQuotient I).obj X) ((toMonoidalQuotient I).map f) := by
  simp only [pullRightDown, ← toMonoidalQuotient_map_rightCap]
  rfl

/-- The quotient functor commutes with the clockwise rotation of a morphism. -/
theorem toMonoidalQuotient_map_rotateClockwise {A X B : C} (f : A ⊗ X ⟶ B) :
    (toMonoidalQuotient I).map (rotateClockwise f) =
      rotateClockwise (A := (toMonoidalQuotient I).obj A) (X := (toMonoidalQuotient I).obj X)
        (B := (toMonoidalQuotient I).obj B) ((toMonoidalQuotient I).map f) := by
  simp only [rotateClockwise, ← toMonoidalQuotient_map_rightCap,
    ← toMonoidalQuotient_map_leftCup]
  rfl

omit [PivotalCategory C] in
/-- The quotient functor commutes with the counterclockwise rotation of a morphism. -/
theorem toMonoidalQuotient_map_rotateCounterclockwise {A X B : C} (f : X ⊗ A ⟶ B) :
    (toMonoidalQuotient I).map (rotateCounterclockwise f) =
      rotateCounterclockwise (A := (toMonoidalQuotient I).obj A)
        (X := (toMonoidalQuotient I).obj X) (B := (toMonoidalQuotient I).obj B)
        ((toMonoidalQuotient I).map f) := by
  simp only [rotateCounterclockwise, MonoidalQuotient.evaluation_rightDual_obj,
    MonoidalQuotient.coevaluation_rightDual_obj]
  rfl

/-- The quotient functor commutes with the left partial trace. -/
theorem toMonoidalQuotient_map_partialTraceLeft {A X Y : C} (f : A ⊗ X ⟶ A ⊗ Y) :
    (toMonoidalQuotient I).map (partialTraceLeft f) =
      partialTraceLeft (A := (toMonoidalQuotient I).obj A) (X := (toMonoidalQuotient I).obj X)
        (Y := (toMonoidalQuotient I).obj Y) ((toMonoidalQuotient I).map f) := by
  simp only [partialTraceLeft, ← toMonoidalQuotient_map_leftCup,
    MonoidalQuotient.evaluation_rightDual_obj]
  rfl

/-- The quotient functor commutes with the right partial trace. -/
theorem toMonoidalQuotient_map_partialTraceRight {A X Y : C} (f : X ⊗ A ⟶ Y ⊗ A) :
    (toMonoidalQuotient I).map (partialTraceRight f) =
      partialTraceRight (A := (toMonoidalQuotient I).obj A) (X := (toMonoidalQuotient I).obj X)
        (Y := (toMonoidalQuotient I).obj Y) ((toMonoidalQuotient I).map f) := by
  simp only [partialTraceRight, ← toMonoidalQuotient_map_rightCap,
    MonoidalQuotient.coevaluation_rightDual_obj]
  rfl

end QuotientRotations

end Papers.arxiv_1210_6437

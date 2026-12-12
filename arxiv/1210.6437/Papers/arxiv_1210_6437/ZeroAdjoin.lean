/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Module.PUnit
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Adjoining a Formal Zero Object to a $K$-Linear Category

Defines `ZeroAdjoin C`, adjoining a formal zero object `ZeroAdjoin.zeroObj` to a preadditive
($K$-linear) category `C`, together with `ZeroAdjoin.restrictFull` to restrict a functor
`F : A ⥤ ZeroAdjoin C` to any full subcategory `P.FullSubcategory` on which `F` lands in
`ZeroAdjoin.of`.

This is used in §§5.1–5.2 of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`) to factor functors
out of `DotUqGlTrunc K q m n` (which kills non-$n$-bounded weights) into categories without a
strict zero object on non-$n$-bounded weights.
-/

public noncomputable section

open CategoryTheory

namespace Papers.arxiv_1210_6437

universe u v

/-- Wrapper adjoining a formal zero object `none` to a category `C`. -/
structure ZeroAdjoin (C : Type u) where
  /-- Underlying optional object (`some X` for embedded objects, `none` for the zero object). -/
  val : Option C

namespace ZeroAdjoin

/-- Embed an object of `C` into `ZeroAdjoin C`. -/
@[expose] def of {C : Type u} (X : C) : ZeroAdjoin C := ⟨some X⟩

/-- The adjoined formal zero object of `ZeroAdjoin C`. -/
@[expose] def zeroObj {C : Type u} : ZeroAdjoin C := ⟨none⟩

/-- Hom-type of `ZeroAdjoin C`: `X ⟶ Y` on embedded objects, `PUnit` otherwise. -/
@[expose] def Hom {C : Type u} [Category.{v} C] : ZeroAdjoin C → ZeroAdjoin C → Type v
  | ⟨some X⟩, ⟨some Y⟩ => X ⟶ Y
  | _, _ => PUnit.{v + 1}

/-- Identity morphism in `ZeroAdjoin C`. -/
@[expose] def id {C : Type u} [Category.{v} C] : ∀ X : ZeroAdjoin C, Hom X X
  | ⟨some X⟩ => 𝟙 X
  | ⟨none⟩ => PUnit.unit

/-- Composition in `ZeroAdjoin C` (morphisms factoring through `none` compose to `0`). -/
@[expose] def comp {C : Type u} [Category.{v} C] [Preadditive C] :
    ∀ {X Y Z : ZeroAdjoin C}, Hom X Y → Hom Y Z → Hom X Z
  | ⟨some _⟩, ⟨some _⟩, ⟨some _⟩, f, g => f ≫ g
  | ⟨some X⟩, ⟨none⟩, ⟨some Y⟩, _, _ => (0 : X ⟶ Y)
  | ⟨none⟩, _, _, _, _ => PUnit.unit
  | ⟨some _⟩, _, ⟨none⟩, _, _ => PUnit.unit

/-- Additive group structure on `Hom X Y` in `ZeroAdjoin C`. -/
@[expose, instance_reducible] def homGroup {C : Type u} [Category.{v} C] [Preadditive C] :
    ∀ X Y : ZeroAdjoin C, AddCommGroup (Hom X Y)
  | ⟨some X⟩, ⟨some Y⟩ => inferInstanceAs (AddCommGroup (X ⟶ Y))
  | ⟨none⟩, _ => inferInstanceAs (AddCommGroup PUnit.{v + 1})
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (AddCommGroup PUnit.{v + 1})

/-- `K`-module structure on `Hom X Y` in `ZeroAdjoin C`. -/
@[expose, instance_reducible] def homModule {K : Type*} [Semiring K] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear K C] :
    ∀ X Y : ZeroAdjoin C, @Module K (Hom X Y) _ (homGroup X Y).toAddCommMonoid
  | ⟨some X⟩, ⟨some Y⟩ => inferInstanceAs (Module K (X ⟶ Y))
  | ⟨none⟩, _ => inferInstanceAs (Module K PUnit.{v + 1})
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (Module K PUnit.{v + 1})

instance instCategory {C : Type u} [Category.{v} C] [Preadditive C] :
    Category.{v} (ZeroAdjoin C) where
  Hom := Hom
  id := id
  comp := comp
  id_comp {X Y} f := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;>
      first | rfl | exact Category.id_comp (f : X ⟶ Y)
  comp_id {X Y} f := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;>
      first | rfl | exact Category.comp_id (f : X ⟶ Y)
  assoc {W X Y Z} f g h := by
    rcases W with ⟨_ | W⟩ <;> rcases X with ⟨_ | X⟩ <;>
      rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact Category.assoc _ _ _ | exact Limits.zero_comp |
        exact Limits.comp_zero.symm

instance instPreadditive {C : Type u} [Category.{v} C] [Preadditive C] :
    Preadditive (ZeroAdjoin C) where
  homGroup := homGroup
  add_comp X Y Z f₁ f₂ g := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (add_zero (0 : X ⟶ Z)).symm |
        exact Preadditive.add_comp (C := C) X Y Z f₁ f₂ g
  comp_add X Y Z f g₁ g₂ := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (add_zero (0 : X ⟶ Z)).symm |
        exact Preadditive.comp_add (C := C) X Y Z f g₁ g₂

instance instLinear {K : Type*} [Semiring K] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear K C] : Linear K (ZeroAdjoin C) where
  homModule := homModule
  smul_comp X Y Z r f g := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (smul_zero r : r • (0 : X ⟶ Z) = 0).symm |
        exact Linear.smul_comp (C := C) X Y Z r f g
  comp_smul X Y Z f r g := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (smul_zero r : r • (0 : X ⟶ Z) = 0).symm |
        exact Linear.comp_smul (C := C) X Y Z f r g

@[simp]
theorem id_zeroObj {C : Type u} [Category.{v} C] [Preadditive C] :
    𝟙 (zeroObj : ZeroAdjoin C) = 0 := rfl

theorem hom_eq_zero_of_none_left {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : ZeroAdjoin C} (hX : X = zeroObj) (f : X ⟶ Y) : f = 0 := by
  subst hX; rcases Y with ⟨_ | Y⟩ <;> rfl

theorem hom_eq_zero_of_none_right {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : ZeroAdjoin C} (hY : Y = zeroObj) (f : X ⟶ Y) : f = 0 := by
  subst hY; rcases X with ⟨_ | X⟩ <;> rfl

/-- Any morphism between `of X` and `of Y` in `ZeroAdjoin C` is a morphism `X ⟶ Y` in `C`. -/
@[expose] def unofHom {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C}
    (f : (of X : ZeroAdjoin C) ⟶ of Y) : X ⟶ Y := f

/-- Embed a morphism `X ⟶ Y` in `C` as a morphism `of X ⟶ of Y` in `ZeroAdjoin C`. -/
@[expose] def ofHom {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C}
    (f : X ⟶ Y) : (of X : ZeroAdjoin C) ⟶ of Y := f

@[simp]
theorem ofHom_id {C : Type u} [Category.{v} C] [Preadditive C] (X : C) :
    ofHom (𝟙 X) = 𝟙 (of X) := rfl

@[simp]
theorem ofHom_comp {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofHom (f ≫ g) = ofHom f ≫ ofHom g := rfl

@[simp]
theorem ofHom_zero {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C} :
    ofHom (0 : X ⟶ Y) = (0 : (of X : ZeroAdjoin C) ⟶ of Y) := rfl

@[simp]
theorem ofHom_add {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : C} (f g : X ⟶ Y) : ofHom (f + g) = ofHom f + ofHom g := rfl

@[simp]
theorem ofHom_sub {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : C} (f g : X ⟶ Y) : ofHom (f - g) = ofHom f - ofHom g := rfl

@[simp]
theorem ofHom_smul {K : Type*} [Semiring K] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear K C] {X Y : C} (c : K) (f : X ⟶ Y) :
    ofHom (c • f) = c • ofHom f := rfl

theorem eq_zero_of_conj {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = of X') (hY : Y = of Y')
    {f : X ⟶ Y} (h : eqToHom hX.symm ≫ f ≫ eqToHom hY = 0) : f = 0 := by
  have h' := congrArg (fun g ↦ eqToHom hX ≫ g ≫ eqToHom hY.symm) h
  simpa [Category.assoc] using h'

/-- Restrict a functor `F : A ⥤ ZeroAdjoin C` to a full subcategory `P.FullSubcategory` whose
objects all land in `ZeroAdjoin.of`. -/
@[expose] def restrictFull {A : Type*} [Category* A] {C : Type u} [Category.{v} C] [Preadditive C]
    (F : A ⥤ ZeroAdjoin C) (P : ObjectProperty A)
    (obj : P.FullSubcategory → C) (hobj : ∀ X, F.obj X.obj = of (obj X)) :
    P.FullSubcategory ⥤ C where
  obj := obj
  map {X Y} f := unofHom (eqToHom (hobj X).symm ≫ F.map f.hom ≫ eqToHom (hobj Y))
  map_id X := by
    dsimp only [CategoryTheory.ObjectProperty.FullSubcategory.id_hom]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  map_comp {X Y Z} f g := by
    -- Unfold FullSubcategory composition and ZeroAdjoin.of composition on unofHom
    change unofHom (eqToHom (hobj X).symm ≫ F.map (f.hom ≫ g.hom) ≫ eqToHom (hobj Z)) =
      unofHom ((eqToHom (hobj X).symm ≫ F.map f.hom ≫ eqToHom (hobj Y)) ≫
        (eqToHom (hobj Y).symm ≫ F.map g.hom ≫ eqToHom (hobj Z)))
    congr 1
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

instance restrictFull_additive {A : Type*} [Category* A] [Preadditive A]
    {C : Type u} [Category.{v} C] [Preadditive C]
    (F : A ⥤ ZeroAdjoin C) [F.Additive] (P : ObjectProperty A)
    (obj : P.FullSubcategory → C) (hobj : ∀ X, F.obj X.obj = of (obj X)) :
    (restrictFull F P obj hobj).Additive where
  map_add {X Y} {f g} := by
    -- Unfold restrictFull.map and FullSubcategory addition on unofHom
    change unofHom (eqToHom (hobj X).symm ≫ F.map (f.hom + g.hom) ≫ eqToHom (hobj Y)) = _
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl

instance restrictFull_linear {K : Type*} [Semiring K] {A : Type*} [Category* A] [Preadditive A]
    [Linear K A] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
    (F : A ⥤ ZeroAdjoin C) [F.Linear K] (P : ObjectProperty A)
    (obj : P.FullSubcategory → C) (hobj : ∀ X, F.obj X.obj = of (obj X)) :
    (restrictFull F P obj hobj).Linear K where
  map_smul {X Y} f c := by
    -- Unfold restrictFull.map and FullSubcategory scalar multiplication on unofHom
    change unofHom (eqToHom (hobj X).symm ≫ F.map (c • f.hom) ≫ eqToHom (hobj Y)) = _
    rw [F.map_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

end ZeroAdjoin

end Papers.arxiv_1210_6437

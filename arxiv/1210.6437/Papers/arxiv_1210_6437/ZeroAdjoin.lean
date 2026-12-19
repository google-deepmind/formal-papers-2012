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
# Adjoining a formal zero object to a preadditive category

For a preadditive category `C`, the category `ZeroAdjoin C` has the objects of `C` together with
one extra object `ZeroAdjoin.zeroObj`. Morphisms between objects of `C` are those of `C`, and every
hom-type with `zeroObj` as source or target is a singleton, so that `zeroObj` is a zero object. A
composite through `zeroObj` is the zero morphism of `C`, which is why `C` has to be preadditive.

A functor out of a category in which some objects are zero can take values in `ZeroAdjoin C` even
when `C` itself has no zero object, sending those objects to `zeroObj`.

## Main definitions

* `ZeroAdjoin C`: the category `C` with a zero object adjoined. It is preadditive, and `K`-linear
  when `C` is.
* `ZeroAdjoin.of`, `ZeroAdjoin.ofHom`, `ZeroAdjoin.unofHom`: the inclusion of `C` on objects and
  the identification of `of X ⟶ of Y` with `X ⟶ Y`.
* `ZeroAdjoin.incl`: the inclusion as a fully faithful `K`-linear functor `C ⥤ ZeroAdjoin C`.
* `ZeroAdjoin.restrictFull`: a functor `F : A ⥤ ZeroAdjoin C` restricts to a functor into `C` on
  any full subcategory of `A` whose objects `F` sends into the image of `of`.

## Main results

* `ZeroAdjoin.isZero_zeroObj`: the adjoined object is a zero object.
* `ZeroAdjoin.restrictFull_additive`, `ZeroAdjoin.restrictFull_linear`: the restriction of an
  additive or `K`-linear functor is additive or `K`-linear.
-/

public noncomputable section

open CategoryTheory

namespace Papers.arxiv_1210_6437

universe u v

/-- The objects of a category `C` together with one extra object, which becomes a zero object of
the category structure defined below when `C` is preadditive. -/
@[ext]
structure ZeroAdjoin (C : Type u) where
  /-- The underlying optional object: `some X` for an object `X` of `C`, and `none` for the
  adjoined object. -/
  val : Option C

namespace ZeroAdjoin

variable {C : Type u}

/-- The object of `ZeroAdjoin C` given by an object of `C`. -/
@[expose] def of (X : C) : ZeroAdjoin C := ⟨some X⟩

/-- The adjoined object of `ZeroAdjoin C`. -/
@[expose] def zeroObj : ZeroAdjoin C := ⟨none⟩

variable [Category.{v} C]

/-- The morphisms of `ZeroAdjoin C`: those of `C` between two objects of `C`, and a single
morphism whenever the source or the target is the adjoined object. -/
@[expose] def Hom : ZeroAdjoin C → ZeroAdjoin C → Type v
  | ⟨some X⟩, ⟨some Y⟩ => X ⟶ Y
  | _, _ => PUnit.{v + 1}

/-- The identity morphisms of `ZeroAdjoin C`. -/
@[expose] def id : ∀ X : ZeroAdjoin C, Hom X X
  | ⟨some X⟩ => 𝟙 X
  | ⟨none⟩ => PUnit.unit

variable [Preadditive C]

/-- Composition in `ZeroAdjoin C`: that of `C` when all three objects lie in `C`, and zero when
two objects of `C` are joined through the adjoined object. -/
@[expose] def comp : ∀ {X Y Z : ZeroAdjoin C}, Hom X Y → Hom Y Z → Hom X Z
  | ⟨some _⟩, ⟨some _⟩, ⟨some _⟩, f, g => f ≫ g
  | ⟨some X⟩, ⟨none⟩, ⟨some Y⟩, _, _ => (0 : X ⟶ Y)
  | ⟨none⟩, _, _, _, _ => PUnit.unit
  | ⟨some _⟩, _, ⟨none⟩, _, _ => PUnit.unit

/-- The additive group structure on the morphisms of `ZeroAdjoin C`. -/
@[expose, instance_reducible] def homGroup : ∀ X Y : ZeroAdjoin C, AddCommGroup (Hom X Y)
  | ⟨some X⟩, ⟨some Y⟩ => inferInstanceAs (AddCommGroup (X ⟶ Y))
  | ⟨none⟩, _ => inferInstanceAs (AddCommGroup PUnit.{v + 1})
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (AddCommGroup PUnit.{v + 1})

variable {K : Type*} [Semiring K]

/-- The `K`-module structure on the morphisms of `ZeroAdjoin C`, for `C` a `K`-linear category. -/
@[expose, instance_reducible] def homModule [Linear K C] :
    ∀ X Y : ZeroAdjoin C, @Module K (Hom X Y) _ (homGroup X Y).toAddCommMonoid
  | ⟨some X⟩, ⟨some Y⟩ => inferInstanceAs (Module K (X ⟶ Y))
  | ⟨none⟩, _ => inferInstanceAs (Module K PUnit.{v + 1})
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (Module K PUnit.{v + 1})

/-- The category structure on `ZeroAdjoin C`. -/
instance instCategory : Category.{v} (ZeroAdjoin C) where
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

/-- The category `ZeroAdjoin C` is preadditive. -/
instance instPreadditive : Preadditive (ZeroAdjoin C) where
  homGroup := homGroup
  add_comp X Y Z f₁ f₂ g := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (add_zero (0 : X ⟶ Z)).symm |
        exact Preadditive.add_comp (C := C) X Y Z f₁ f₂ g
  comp_add X Y Z f g₁ g₂ := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (add_zero (0 : X ⟶ Z)).symm |
        exact Preadditive.comp_add (C := C) X Y Z f g₁ g₂

/-- The category `ZeroAdjoin C` is `K`-linear when `C` is. -/
instance instLinear [Linear K C] : Linear K (ZeroAdjoin C) where
  homModule := homModule
  smul_comp X Y Z r f g := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (smul_zero r : r • (0 : X ⟶ Z) = 0).symm |
        exact Linear.smul_comp (C := C) X Y Z r f g
  comp_smul X Y Z f r g := by
    rcases X with ⟨_ | X⟩ <;> rcases Y with ⟨_ | Y⟩ <;> rcases Z with ⟨_ | Z⟩ <;>
      first | rfl | exact (smul_zero r : r • (0 : X ⟶ Z) = 0).symm |
        exact Linear.comp_smul (C := C) X Y Z f r g

/-! ### The zero object -/

/-- The identity of the adjoined object is zero. -/
@[simp]
theorem id_zeroObj : 𝟙 (zeroObj : ZeroAdjoin C) = 0 := rfl

/-- The adjoined object is a zero object of `ZeroAdjoin C`. -/
theorem isZero_zeroObj : Limits.IsZero (zeroObj : ZeroAdjoin C) :=
  (Limits.IsZero.iff_id_eq_zero _).mpr id_zeroObj

/-- The category `ZeroAdjoin C` has a zero object. -/
instance : Limits.HasZeroObject (ZeroAdjoin C) := ⟨zeroObj, isZero_zeroObj⟩

/-- A morphism of `ZeroAdjoin C` whose source is the adjoined object is zero. -/
theorem eq_zero_of_src {X Y : ZeroAdjoin C} (hX : X = zeroObj) (f : X ⟶ Y) : f = 0 :=
  (hX ▸ isZero_zeroObj).eq_of_src f 0

/-- A morphism of `ZeroAdjoin C` whose target is the adjoined object is zero. -/
theorem eq_zero_of_tgt {X Y : ZeroAdjoin C} (hY : Y = zeroObj) (f : X ⟶ Y) : f = 0 :=
  (hY ▸ isZero_zeroObj).eq_of_tgt f 0

/-! ### The inclusion of `C` -/

/-- A morphism `of X ⟶ of Y` of `ZeroAdjoin C`, regarded as a morphism `X ⟶ Y` of `C`. -/
@[expose] def unofHom {X Y : C} (f : (of X : ZeroAdjoin C) ⟶ of Y) : X ⟶ Y := f

/-- A morphism `X ⟶ Y` of `C`, regarded as a morphism `of X ⟶ of Y` of `ZeroAdjoin C`. -/
@[expose] def ofHom {X Y : C} (f : X ⟶ Y) : (of X : ZeroAdjoin C) ⟶ of Y := f

/-- `unofHom` is a left inverse of `ofHom`. -/
@[simp]
theorem unofHom_ofHom {X Y : C} (f : X ⟶ Y) : unofHom (ofHom f) = f := rfl

/-- `unofHom` is a right inverse of `ofHom`. -/
@[simp]
theorem ofHom_unofHom {X Y : C} (f : (of X : ZeroAdjoin C) ⟶ of Y) : ofHom (unofHom f) = f := rfl

/-- `ofHom` preserves identities. -/
@[simp]
theorem ofHom_id (X : C) : ofHom (𝟙 X) = 𝟙 (of X) := rfl

/-- `ofHom` preserves composition. -/
@[simp]
theorem ofHom_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : ofHom (f ≫ g) = ofHom f ≫ ofHom g := rfl

/-- `ofHom` preserves zero morphisms. -/
@[simp]
theorem ofHom_zero {X Y : C} : ofHom (0 : X ⟶ Y) = (0 : (of X : ZeroAdjoin C) ⟶ of Y) := rfl

/-- `ofHom` preserves sums. -/
@[simp]
theorem ofHom_add {X Y : C} (f g : X ⟶ Y) : ofHom (f + g) = ofHom f + ofHom g := rfl

/-- `ofHom` preserves differences. -/
@[simp]
theorem ofHom_sub {X Y : C} (f g : X ⟶ Y) : ofHom (f - g) = ofHom f - ofHom g := rfl

/-- `ofHom` preserves scalar multiples. -/
@[simp]
theorem ofHom_smul [Linear K C] {X Y : C} (c : K) (f : X ⟶ Y) : ofHom (c • f) = c • ofHom f := rfl

variable (C) in
/-- The inclusion of `C` into `ZeroAdjoin C`, as a functor. -/
@[expose, simps] def incl : C ⥤ ZeroAdjoin C where
  obj := of
  map := ofHom

variable (C) in
/-- The inclusion `C ⥤ ZeroAdjoin C` is fully faithful. -/
@[expose] def inclFullyFaithful : (incl C).FullyFaithful where
  preimage := unofHom

/-- The inclusion `C ⥤ ZeroAdjoin C` is full. -/
instance : (incl C).Full := (inclFullyFaithful C).full

/-- The inclusion `C ⥤ ZeroAdjoin C` is faithful. -/
instance : (incl C).Faithful := (inclFullyFaithful C).faithful

/-- The inclusion `C ⥤ ZeroAdjoin C` is additive. -/
instance : (incl C).Additive where

/-- The inclusion `C ⥤ ZeroAdjoin C` is `K`-linear. -/
instance [Linear K C] : (incl C).Linear K where

/-! ### Restricting a functor into `ZeroAdjoin C` -/

section restrictFull

variable {A : Type*} [Category* A] (F : A ⥤ ZeroAdjoin C) (P : ObjectProperty A)
  (obj : P.FullSubcategory → C) (hobj : ∀ X, F.obj X.obj = of (obj X))

/-- The restriction of a functor `F : A ⥤ ZeroAdjoin C` to a full subcategory of `A` on which the
values of `F` are objects of `C`, as a functor into `C`. The object `obj X` of `C` with
`F.obj X.obj = of (obj X)` is part of the data. -/
@[expose, simps obj] def restrictFull : P.FullSubcategory ⥤ C where
  obj := obj
  map {X Y} f := unofHom (eqToHom (hobj X).symm ≫ F.map f.hom ≫ eqToHom (hobj Y))
  map_id X := by
    rw [ObjectProperty.FullSubcategory.id_hom, F.map_id, Category.id_comp, eqToHom_trans,
      eqToHom_refl]
    rfl
  map_comp {X Y Z} f g := by
    -- Composition of morphisms `of X ⟶ of Y` in `ZeroAdjoin C` is composition in `C`.
    change unofHom (eqToHom (hobj X).symm ≫ F.map (f.hom ≫ g.hom) ≫ eqToHom (hobj Z)) =
      unofHom ((eqToHom (hobj X).symm ≫ F.map f.hom ≫ eqToHom (hobj Y)) ≫
        (eqToHom (hobj Y).symm ≫ F.map g.hom ≫ eqToHom (hobj Z)))
    refine congrArg unofHom ?_
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

/-- The restriction of an additive functor into `ZeroAdjoin C` is additive. -/
instance restrictFull_additive [Preadditive A] [F.Additive] :
    (restrictFull F P obj hobj).Additive where
  map_add {X Y} {f g} := by
    -- Unfold `restrictFull`; the morphism underlying `f + g` is `f.hom + g.hom`.
    change unofHom (eqToHom (hobj X).symm ≫ F.map (f.hom + g.hom) ≫ eqToHom (hobj Y)) = _
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl

/-- The restriction of a `K`-linear functor into `ZeroAdjoin C` is `K`-linear. -/
instance restrictFull_linear [Preadditive A] [Linear K A] [Linear K C] [F.Linear K] :
    (restrictFull F P obj hobj).Linear K where
  map_smul {X Y} f c := by
    -- Unfold `restrictFull`; the morphism underlying `c • f` is `c • f.hom`.
    change unofHom (eqToHom (hobj X).symm ≫ F.map (c • f.hom) ≫ eqToHom (hobj Y)) = _
    rw [F.map_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

end restrictFull

end ZeroAdjoin

end Papers.arxiv_1210_6437

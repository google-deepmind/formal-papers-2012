/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaBigon

/-!
# The functor $\Gamma_n$ on rotated webs

The functor $\Gamma_n^{\mathrm{free}}$ is pivotal, so it commutes with the rotations of webs by
cups and caps. This file records that fact in the form used for the tag relations
(`arXiv:1210.6437v4`, (2.7), (2.8)): if $\Gamma_n(f)$ is identified with a morphism $f'$ of
$U_q(\mathfrak{sl}_n)$-modules, then $\Gamma_n$ of a rotation of $f$ is identified with the same
rotation of $f'$.

- `gammaFree_map_associator_hom_hom`, `gammaFree_map_rightCap_hom`: associators and right caps.
- `rotateClockwise`, `rotateCounterclockwise`: the one-leg rotations of a morphism of
  $U_q(\mathfrak{sl}_n)$-modules, with the pivotal structure given by the pivotal element.
- `gammaFree_map_rotateClockwise_hom`, `gammaFree_map_rotateCounterclockwise_hom`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section Gamma

variable {K : Type u} [Field K] {q : K}

/-- The tensorator of $\Gamma_n$ in terms of the identification `gammaTensorIso`. -/
theorem gammaFree_μ_hom_eq {n : ℕ} {X Y : FreeSpider K n}
    {M N : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ M)
    (eY : ((gammaFree K q n).obj Y).obj ≅ N) :
    (μ (gammaFree K q n) X Y).hom = (eX.hom ⊗ₘ eY.hom) ≫ (gammaTensorIso q eX eY).inv := by
  rw [gammaTensorIso_inv, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id,
    id_tensorHom_id]
  exact (Category.id_comp _).symm

/-- $\Gamma_n$ on an associator, under the identifications `gammaTensorIso`. -/
theorem gammaFree_map_associator_hom_hom {n : ℕ} {X Y Z : FreeSpider K n}
    {L M N : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ L)
    (eY : ((gammaFree K q n).obj Y).obj ≅ M) (eZ : ((gammaFree K q n).obj Z).obj ≅ N) :
    ((gammaFree K q n).map (α_ X Y Z).hom).hom =
      (gammaTensorIso q (gammaTensorIso q eX eY) eZ).hom ≫ (α_ L M N).hom ≫
        (gammaTensorIso q eX (gammaTensorIso q eY eZ)).inv := by
  have key : ((δ (gammaFree K q n) X Y).hom ≫ (eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫ (α_ L M N).hom ≫
      (eX.inv ⊗ₘ (eY.inv ⊗ₘ eZ.inv) ≫ (μ (gammaFree K q n) Y Z).hom) =
      (δ (gammaFree K q n) X Y).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (μ (gammaFree K q n) Y Z).hom := by
    have s1 : ((δ (gammaFree K q n) X Y).hom ≫ (eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) =
        (δ (gammaFree K q n) X Y).hom ▷ _ ≫ ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have s2 : (eX.inv ⊗ₘ (eY.inv ⊗ₘ eZ.inv) ≫ (μ (gammaFree K q n) Y Z).hom) =
        (eX.inv ⊗ₘ (eY.inv ⊗ₘ eZ.inv)) ≫ _ ◁ (μ (gammaFree K q n) Y Z).hom := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [s1, s2, Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, Iso.hom_inv_id,
      id_tensorHom_id, id_tensorHom_id, Category.id_comp]
  rw [Functor.Monoidal.map_associator]
  simp only [ObjectProperty.FullSubcategory.comp_hom, gammaTensorIso_hom, gammaTensorIso_inv,
    Category.assoc]
  rw [reassoc_of% key]
  rfl

/-- $\Gamma_n$ on an inverse associator, under the identifications `gammaTensorIso`. -/
theorem gammaFree_map_associator_inv_hom {n : ℕ} {X Y Z : FreeSpider K n}
    {L M N : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ L)
    (eY : ((gammaFree K q n).obj Y).obj ≅ M) (eZ : ((gammaFree K q n).obj Z).obj ≅ N) :
    ((gammaFree K q n).map (α_ X Y Z).inv).hom =
      (gammaTensorIso q eX (gammaTensorIso q eY eZ)).hom ≫ (α_ L M N).inv ≫
        (gammaTensorIso q (gammaTensorIso q eX eY) eZ).inv := by
  have h : ((gammaFree K q n).map (α_ X Y Z).inv).hom ≫
      ((gammaFree K q n).map (α_ X Y Z).hom).hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [gammaFree_map_associator_hom_hom eX eY eZ] at h
  have h' := congrArg (fun f ↦ f ≫ (gammaTensorIso q eX (gammaTensorIso q eY eZ)).hom ≫
    (α_ L M N).inv ≫ (gammaTensorIso q (gammaTensorIso q eX eY) eZ).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h'

/-- $\Gamma_n$ on the right cap $X \otimes X^* \to \mathbf{1}$ is the pivotal evaluation, under
the identifications `gammaTensorIso` and `gammaDualIso`. -/
theorem gammaFree_map_rightCap_hom {n : ℕ} {X : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (e : ((gammaFree K q n).obj X).obj ≅ M) :
    ((gammaFree K q n).map (rightCap X)).hom =
      (gammaTensorIso q e (gammaDualIso q e)).hom ≫ rightCap M ≫
        (ε (gammaFree K q n)).hom := by
  have h := congrArg (·.hom) (pivotalFunctor_map_rightCap (gammaFree K q n) X)
  have hηε : (η (gammaFree K q n)).hom ≫ (ε (gammaFree K q n)).hom = 𝟙 _ :=
    congrArg (·.hom) (Functor.Monoidal.η_ε (gammaFree K q n))
  have h' := congrArg
    (fun f ↦ (δ (gammaFree K q n) X Xᘁ).hom ≫ f ≫ (ε (gammaFree K q n)).hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    gammaFree_δ_hom_comp_μ_hom_assoc, hηε, Category.comp_id, rightCap_repSLn_hom] at h'
  have hd : (e.hom ⊗ₘ ((gammaFree K q n).mapRightDualIso X).hom.hom ≫ (e.inv)ᘁ) ≫
      rightCap M =
      ((gammaFree K q n).obj X).obj ◁ ((gammaFree K q n).mapRightDualIso X).hom.hom ≫
        rightCap ((gammaFree K q n).obj X).obj := by
    rw [tensorHom_def', Category.assoc, ← rightCap_dinatural e.hom,
      ← whiskerLeft_comp_assoc, Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id]
    exact congrArg (fun t ↦ ((gammaFree K q n).obj X).obj ◁ t ≫
      rightCap ((gammaFree K q n).obj X).obj) (Category.comp_id _)
  rw [gammaTensorIso_hom, gammaDualIso_hom, Category.assoc, reassoc_of% hd]
  exact h'

/-- $\Gamma_n$ commutes with clockwise rotation: if $\Gamma_n(f)$ is identified with $f'$, then
$\Gamma_n$ of the clockwise rotation of $f$ is identified with the clockwise rotation of $f'$. -/
theorem gammaFree_map_rotateClockwise_hom {n : ℕ} {A X B : FreeSpider K n}
    {L M N : FiniteHopfModuleCat K (UqSl K q n)} (eA : ((gammaFree K q n).obj A).obj ≅ L)
    (eX : ((gammaFree K q n).obj X).obj ≅ M) (eB : ((gammaFree K q n).obj B).obj ≅ N)
    {f : A ⊗ X ⟶ B} {f' : L ⊗ M ⟶ N}
    (hf : ((gammaFree K q n).map f).hom = (gammaTensorIso q eA eX).hom ≫ f' ≫ eB.inv) :
    ((gammaFree K q n).map (rotateClockwise f)).hom =
      (gammaTensorIso q eX (gammaDualIso q eB)).hom ≫ rotateClockwise f' ≫
        (gammaDualIso q eA).inv := by
  have h := congrArg (·.hom) (pivotalFunctor_map_pivLeftAdj (gammaFree K q n) A (X ⊗ Bᘁ)
    ((α_ A X Bᘁ).inv ≫ f ▷ Bᘁ ≫ rightCap B))
  have hεη : rightCap N ≫ (ε (gammaFree K q n)).hom ≫ (η (gammaFree K q n)).hom =
      rightCap N := by
    rw [show (ε (gammaFree K q n)).hom ≫ (η (gammaFree K q n)).hom = 𝟙 _ from
      congrArg (·.hom) (Functor.Monoidal.ε_η (gammaFree K q n))]
    exact Category.comp_id _
  have hG : (μ (gammaFree K q n) A (X ⊗ Bᘁ) ≫
      (gammaFree K q n).map ((α_ A X Bᘁ).inv ≫ f ▷ Bᘁ ≫ rightCap B) ≫ η (gammaFree K q n)).hom =
      (eA.hom ⊗ₘ (gammaTensorIso q eX (gammaDualIso q eB)).hom) ≫ (α_ L M Nᘁ).inv ≫
        f' ▷ Nᘁ ≫ rightCap N := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
    rw [gammaFree_map_associator_inv_hom eA eX (gammaDualIso q eB),
      gammaFree_map_whiskerRight_hom (gammaTensorIso q eA eX) eB (gammaDualIso q eB) hf,
      gammaFree_map_rightCap_hom eB,
      gammaFree_μ_hom_eq eA (gammaTensorIso q eX (gammaDualIso q eB))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hεη]
  have hc := pivLeftAdj_congr eA.symm (gammaTensorIso q eX (gammaDualIso q eB)).symm
    ((α_ L M Nᘁ).inv ≫ f' ▷ Nᘁ ≫ rightCap N)
  simp only [Iso.symm_inv] at hc
  rw [pivLeftAdj_repSLn_hom, hG, ← hc] at h
  have hd : ((gammaFree K q n).mapRightDualIso A).hom.hom ≫
      ((gammaFree K q n).mapRightDualIso A).inv.hom = 𝟙 _ :=
    congrArg (·.hom) ((gammaFree K q n).mapRightDualIso A).hom_inv_id
  have h' := congrArg (fun g ↦ g ≫ ((gammaFree K q n).mapRightDualIso A).inv.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hd, Category.comp_id]
    at h'
  rw [gammaDualIso_inv]
  exact h'

/-- $\Gamma_n$ commutes with counterclockwise rotation: if $\Gamma_n(f)$ is identified with
$f'$, then $\Gamma_n$ of the counterclockwise rotation of $f$ is identified with the
counterclockwise rotation of $f'$. -/
theorem gammaFree_map_rotateCounterclockwise_hom {n : ℕ}
    {A X B : FreeSpider K n} {L M N : FiniteHopfModuleCat K (UqSl K q n)}
    (eA : ((gammaFree K q n).obj A).obj ≅ L) (eX : ((gammaFree K q n).obj X).obj ≅ M)
    (eB : ((gammaFree K q n).obj B).obj ≅ N) {f : X ⊗ A ⟶ B} {f' : M ⊗ L ⟶ N}
    (hf : ((gammaFree K q n).map f).hom = (gammaTensorIso q eX eA).hom ≫ f' ≫ eB.inv) :
    ((gammaFree K q n).map (rotateCounterclockwise f)).hom =
      (gammaTensorIso q (gammaDualIso q eB) eX).hom ≫ rotateCounterclockwise f' ≫
        (gammaDualIso q eA).inv := by
  have h := congrArg (·.hom) (functor_map_rightAdj (gammaFree K q n) (Bᘁ ⊗ X) A
    ((α_ Bᘁ X A).hom ≫ Bᘁ ◁ f ≫ ε_ B Bᘁ))
  have hεη : ε_ N Nᘁ ≫ (ε (gammaFree K q n)).hom ≫ (η (gammaFree K q n)).hom = ε_ N Nᘁ := by
    rw [show (ε (gammaFree K q n)).hom ≫ (η (gammaFree K q n)).hom = 𝟙 _ from
      congrArg (·.hom) (Functor.Monoidal.ε_η (gammaFree K q n))]
    exact Category.comp_id _
  have hG : (μ (gammaFree K q n) (Bᘁ ⊗ X) A ≫
      (gammaFree K q n).map ((α_ Bᘁ X A).hom ≫ Bᘁ ◁ f ≫ ε_ B Bᘁ) ≫ η (gammaFree K q n)).hom =
      ((gammaTensorIso q (gammaDualIso q eB) eX).hom ⊗ₘ eA.hom) ≫ (α_ Nᘁ M L).hom ≫
        Nᘁ ◁ f' ≫ ε_ N Nᘁ := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
    rw [gammaFree_map_associator_hom_hom (gammaDualIso q eB) eX eA,
      gammaFree_map_whiskerLeft_hom (gammaDualIso q eB) (gammaTensorIso q eX eA) eB hf,
      gammaFree_map_evaluation_hom eB,
      gammaFree_μ_hom_eq (gammaTensorIso q (gammaDualIso q eB) eX) eA]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hεη]
  have hc := rightAdj_congr (gammaTensorIso q (gammaDualIso q eB) eX).symm eA.symm
    ((α_ Nᘁ M L).hom ≫ Nᘁ ◁ f' ≫ ε_ N Nᘁ)
  simp only [Iso.symm_inv] at hc
  have hr : (rightAdj ((gammaFree K q n).obj (Bᘁ ⊗ X)) ((gammaFree K q n).obj A)
      (μ (gammaFree K q n) (Bᘁ ⊗ X) A ≫
        (gammaFree K q n).map ((α_ Bᘁ X A).hom ≫ Bᘁ ◁ f ≫ ε_ B Bᘁ) ≫ η (gammaFree K q n))).hom =
      rightAdj ((gammaFree K q n).obj (Bᘁ ⊗ X)).obj ((gammaFree K q n).obj A).obj
        (μ (gammaFree K q n) (Bᘁ ⊗ X) A ≫
          (gammaFree K q n).map ((α_ Bᘁ X A).hom ≫ Bᘁ ◁ f ≫ ε_ B Bᘁ) ≫ η (gammaFree K q n)).hom :=
    rfl
  rw [hr, hG, ← hc] at h
  have hd : ((gammaFree K q n).mapRightDualIso A).hom.hom ≫
      ((gammaFree K q n).mapRightDualIso A).inv.hom = 𝟙 _ :=
    congrArg (·.hom) ((gammaFree K q n).mapRightDualIso A).hom_inv_id
  have h' := congrArg (fun g ↦ g ≫ ((gammaFree K q n).mapRightDualIso A).inv.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hd, Category.comp_id]
    at h'
  rw [gammaDualIso_inv]
  exact h'

end Gamma

end Papers.arxiv_1210_6437

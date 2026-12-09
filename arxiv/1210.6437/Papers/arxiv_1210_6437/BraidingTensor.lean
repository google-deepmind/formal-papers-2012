/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingTop
public import Papers.arxiv_1210_6437.SpiderPrepend

/-!
# Tensor-Product Braiding on `fundTensorObj` and Hexagon Identities

Extends `fundBraid` from `BraidingFund` to arbitrary tensor products `fundTensorObj` via
`fundTensorBraidOne`, `fundTensorBraidRight`, and `fundTensorBraid`, and proves both hexagon
identities (`fundTensorBraid_prepend_left` and `fundTensorBraid_prepend_right`) with respect
to `fundTensorPrependIso`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section MonoidalCoherenceHelpers

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Polymorphic middle-four braiding interchange used in both `fundTensorBraid_cons_right` and
`fundTensorBraid_prepend_right`. -/
private theorem monoidal_braid_interchange {A K' B L' : C}
    (bK'B : K' ⊗ B ⟶ B ⊗ K') (bK'L' : K' ⊗ L' ⟶ L' ⊗ K')
    (bAB : A ⊗ B ⟶ B ⊗ A) (bAL' : A ⊗ L' ⟶ L' ⊗ A) :
    (α_ A K' (B ⊗ L')).hom ≫
      (A ◁ ((α_ K' B L').inv ≫ (bK'B ▷ L') ≫ (α_ B K' L').hom ≫
        (B ◁ bK'L') ≫ (α_ B L' K').inv)) ≫
      (α_ A (B ⊗ L') K').inv ≫
      (((α_ A B L').inv ≫ (bAB ▷ L') ≫ (α_ B A L').hom ≫
        (B ◁ bAL') ≫ (α_ B L' A).inv) ▷ K') ≫
      (α_ (B ⊗ L') A K').hom =
    (α_ (A ⊗ K') B L').inv ≫
      (((α_ A K' B).hom ≫ (A ◁ bK'B) ≫ (α_ A B K').inv ≫
        (bAB ▷ K') ≫ (α_ B A K').hom) ▷ L') ≫
      (α_ B (A ⊗ K') L').hom ≫
      (B ◁ ((α_ A K' L').hom ≫ (A ◁ bK'L') ≫ (α_ A L' K').inv ≫
        (bAL' ▷ K') ≫ (α_ L' A K').hom)) ≫
      (α_ B L' (A ⊗ K')).inv := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have h1 : (α_ A K' (B ⊗ L')).hom ≫ (A ◁ (α_ K' B L').inv) ≫ (A ◁ (bK'B ▷ L')) =
      (α_ (A ⊗ K') B L').inv ≫ ((α_ A K' B).hom ▷ L') ≫ ((A ◁ bK'B) ▷ L') ≫
        (α_ A (B ⊗ K') L').hom := by
    rw [associator_naturality_middle, ← Category.assoc (α_ A K' (B ⊗ L')).hom,
      ← Category.assoc (α_ (A ⊗ K') B L').inv, ← Category.assoc _ (α_ A (K' ⊗ B) L').hom]
    congr 1; monoidal_coherence
  have hmid :
      (A ◁ (α_ B K' L').hom) ≫ (A ◁ (B ◁ bK'L')) ≫ (A ◁ (α_ B L' K').inv) ≫
        (α_ A (B ⊗ L') K').inv ≫ ((α_ A B L').inv ▷ K') ≫ ((bAB ▷ L') ▷ K') ≫
        ((α_ B A L').hom ▷ K') =
      (α_ A (B ⊗ K') L').inv ≫ ((α_ A B K').inv ▷ L') ≫ ((bAB ▷ K') ▷ L') ≫
        ((α_ B A K').hom ▷ L') ≫ (α_ B (A ⊗ K') L').hom ≫ (B ◁ (α_ A K' L').hom) ≫
        (B ◁ (A ◁ bK'L')) ≫ (B ◁ (α_ A L' K').inv) ≫ (α_ B (A ⊗ L') K').inv := by
    have hcomm : ((A ⊗ B) ◁ bK'L') ≫ (bAB ▷ (L' ⊗ K')) =
        (bAB ▷ (K' ⊗ L')) ≫ ((B ⊗ A) ◁ bK'L') := by
      rw [← tensorHom_def', ← tensorHom_def]
    calc (A ◁ (α_ B K' L').hom) ≫ (A ◁ (B ◁ bK'L')) ≫ (A ◁ (α_ B L' K').inv) ≫
          (α_ A (B ⊗ L') K').inv ≫ ((α_ A B L').inv ▷ K') ≫ ((bAB ▷ L') ▷ K') ≫
          ((α_ B A L').hom ▷ K')
        = (A ◁ (α_ B K' L').hom) ≫ (α_ A B (K' ⊗ L')).inv ≫
            (((A ⊗ B) ◁ bK'L') ≫ (bAB ▷ (L' ⊗ K'))) ≫
            (α_ B A (L' ⊗ K')).hom ≫ (B ◁ (α_ A L' K').inv) ≫ (α_ B (A ⊗ L') K').inv := by
          simp only [Category.assoc]
          rw [← associator_inv_naturality_right_assoc]
          congr 1; congr 1
          have hc : (A ◁ (α_ B L' K').inv) ≫ (α_ A (B ⊗ L') K').inv ≫
              ((α_ A B L').inv ▷ K') =
              (α_ A B (L' ⊗ K')).inv ≫ (α_ (A ⊗ B) L' K').inv := by monoidal_coherence
          rw [← Category.assoc (A ◁ (α_ B L' K').inv),
            ← Category.assoc _ ((α_ A B L').inv ▷ K'),
            Category.assoc (A ◁ (α_ B L' K').inv), hc, Category.assoc]
          congr 1
          rw [← associator_inv_naturality_left_assoc]
          congr 1; monoidal_coherence
      _ = (A ◁ (α_ B K' L').hom) ≫ (α_ A B (K' ⊗ L')).inv ≫
            ((bAB ▷ (K' ⊗ L')) ≫ ((B ⊗ A) ◁ bK'L')) ≫
            (α_ B A (L' ⊗ K')).hom ≫ (B ◁ (α_ A L' K').inv) ≫ (α_ B (A ⊗ L') K').inv := by
          rw [hcomm]
      _ = _ := by
          have hL : (A ◁ (α_ B K' L').hom) ≫ (α_ A B (K' ⊗ L')).inv ≫ (bAB ▷ (K' ⊗ L')) =
              (α_ A (B ⊗ K') L').inv ≫ ((α_ A B K').inv ▷ L') ≫ ((bAB ▷ K') ▷ L') ≫
                (α_ (B ⊗ A) K' L').hom := by
            rw [associator_naturality_left, ← Category.assoc (A ◁ (α_ B K' L').hom),
              ← Category.assoc (α_ A (B ⊗ K') L').inv, ← Category.assoc _ (α_ (A ⊗ B) K' L').hom]
            congr 1; monoidal_coherence
          have hR : (α_ (B ⊗ A) K' L').hom ≫ ((B ⊗ A) ◁ bK'L') ≫
              (α_ B A (L' ⊗ K')).hom =
              ((α_ B A K').hom ▷ L') ≫ (α_ B (A ⊗ K') L').hom ≫
                (B ◁ (α_ A K' L').hom) ≫ (B ◁ (A ◁ bK'L')) := by
            rw [associator_naturality_right]
            have hc : (α_ (B ⊗ A) K' L').hom ≫ (α_ B A (K' ⊗ L')).hom =
                ((α_ B A K').hom ▷ L') ≫ (α_ B (A ⊗ K') L').hom ≫ (B ◁ (α_ A K' L').hom) := by
              monoidal_coherence
            rw [← Category.assoc (α_ (B ⊗ A) K' L').hom, hc]
            simp only [Category.assoc]
          calc _ = ((A ◁ (α_ B K' L').hom) ≫ (α_ A B (K' ⊗ L')).inv ≫ (bAB ▷ (K' ⊗ L'))) ≫
                ((B ⊗ A) ◁ bK'L') ≫ (α_ B A (L' ⊗ K')).hom ≫
                (B ◁ (α_ A L' K').inv) ≫ (α_ B (A ⊗ L') K').inv := by
                simp only [Category.assoc]
            _ = _ := by
                rw [hL]; simp only [Category.assoc]
                congr 1; congr 1; congr 1
                rw [← Category.assoc (α_ (B ⊗ A) K' L').hom,
                  ← Category.assoc _ (α_ B A (L' ⊗ K')).hom,
                  Category.assoc (α_ (B ⊗ A) K' L').hom, hR]
                simp only [Category.assoc]
  have htail :
      (α_ B (A ⊗ L') K').inv ≫ ((B ◁ bAL') ▷ K') ≫ ((α_ B L' A).inv ▷ K') ≫
        (α_ (B ⊗ L') A K').hom =
      (B ◁ (bAL' ▷ K')) ≫ (B ◁ (α_ L' A K').hom) ≫ (α_ B L' (A ⊗ K')).inv := by
    rw [← associator_inv_naturality_middle_assoc]
    congr 1; monoidal_coherence
  calc _ = ((α_ A K' (B ⊗ L')).hom ≫ (A ◁ (α_ K' B L').inv) ≫ (A ◁ (bK'B ▷ L'))) ≫
          ((A ◁ (α_ B K' L').hom) ≫ (A ◁ (B ◁ bK'L')) ≫ (A ◁ (α_ B L' K').inv) ≫
            (α_ A (B ⊗ L') K').inv ≫ ((α_ A B L').inv ▷ K') ≫ ((bAB ▷ L') ▷ K') ≫
            ((α_ B A L').hom ▷ K')) ≫
          ((B ◁ bAL') ▷ K') ≫ ((α_ B L' A).inv ▷ K') ≫ (α_ (B ⊗ L') A K').hom := by
        simp only [Category.assoc]
    _ = _ := by
        rw [h1, hmid]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [htail]

/-- Polymorphic associator step used in `fundTensorBraidOne_prepend`. -/
private theorem monoidal_braidOne_assoc {A L0 L1 L2 : C}
    (b0 : A ⊗ L0 ⟶ L0 ⊗ A) (b1 : A ⊗ L1 ⟶ L1 ⊗ A) (b2 : A ⊗ L2 ⟶ L2 ⊗ A) :
    (α_ A L0 (L1 ⊗ L2)).inv ≫ (b0 ▷ (L1 ⊗ L2)) ≫ (α_ L0 A (L1 ⊗ L2)).hom ≫
      (L0 ◁ (α_ A L1 L2).inv) ≫ (L0 ◁ (b1 ▷ L2)) ≫ (L0 ◁ (α_ L1 A L2).hom) ≫
      (L0 ◁ (L1 ◁ b2)) ≫ (L0 ◁ (α_ L1 L2 A).inv) ≫ (α_ L0 (L1 ⊗ L2) A).inv =
    (A ◁ (α_ L0 L1 L2).inv) ≫ (α_ A (L0 ⊗ L1) L2).inv ≫
      ((α_ A L0 L1).inv ▷ L2) ≫ ((b0 ▷ L1) ▷ L2) ≫ ((α_ L0 A L1).hom ▷ L2) ≫
      ((L0 ◁ b1) ▷ L2) ≫ ((α_ L0 L1 A).inv ▷ L2) ≫ (α_ (L0 ⊗ L1) A L2).hom ≫
      ((L0 ⊗ L1) ◁ b2) ≫ (α_ (L0 ⊗ L1) L2 A).inv ≫ ((α_ L0 L1 L2).hom ▷ A) := by
  have ha : (α_ A L0 (L1 ⊗ L2)).inv ≫ (b0 ▷ (L1 ⊗ L2)) =
      (A ◁ (α_ L0 L1 L2).inv) ≫ (α_ A (L0 ⊗ L1) L2).inv ≫ ((α_ A L0 L1).inv ▷ L2) ≫
        ((b0 ▷ L1) ▷ L2) ≫ (α_ (L0 ⊗ A) L1 L2).hom := by
    rw [associator_naturality_left, ← Category.assoc (A ◁ (α_ L0 L1 L2).inv),
      ← Category.assoc _ ((α_ A L0 L1).inv ▷ L2), ← Category.assoc _ (α_ (A ⊗ L0) L1 L2).hom]
    congr 1; monoidal_coherence
  have hb1 : (α_ (L0 ⊗ A) L1 L2).hom ≫ (α_ L0 A (L1 ⊗ L2)).hom ≫ (L0 ◁ (α_ A L1 L2).inv) ≫
      (L0 ◁ (b1 ▷ L2)) =
      ((α_ L0 A L1).hom ▷ L2) ≫ ((L0 ◁ b1) ▷ L2) ≫ (α_ L0 (L1 ⊗ A) L2).hom := by
    rw [associator_naturality_middle, ← Category.assoc (α_ (L0 ⊗ A) L1 L2).hom,
      ← Category.assoc _ (L0 ◁ (α_ A L1 L2).inv), ← Category.assoc ((α_ L0 A L1).hom ▷ L2)]
    congr 1; monoidal_coherence
  have hb2 : (α_ L0 (L1 ⊗ A) L2).hom ≫ (L0 ◁ (α_ L1 A L2).hom) ≫ (L0 ◁ (L1 ◁ b2)) =
      ((α_ L0 L1 A).inv ▷ L2) ≫ (α_ (L0 ⊗ L1) A L2).hom ≫ ((L0 ⊗ L1) ◁ b2) ≫
        (α_ L0 L1 (L2 ⊗ A)).hom := by
    rw [associator_naturality_right, ← Category.assoc (α_ L0 (L1 ⊗ A) L2).hom,
      ← Category.assoc ((α_ L0 L1 A).inv ▷ L2), ← Category.assoc _ (α_ L0 L1 (A ⊗ L2)).hom]
    congr 1; monoidal_coherence
  have hc : (α_ L0 L1 (L2 ⊗ A)).hom ≫ (L0 ◁ (α_ L1 L2 A).inv) ≫ (α_ L0 (L1 ⊗ L2) A).inv =
      (α_ (L0 ⊗ L1) L2 A).inv ≫ ((α_ L0 L1 L2).hom ▷ A) := by monoidal_coherence
  calc _ = ((α_ A L0 (L1 ⊗ L2)).inv ≫ (b0 ▷ (L1 ⊗ L2))) ≫ (α_ L0 A (L1 ⊗ L2)).hom ≫
          (L0 ◁ (α_ A L1 L2).inv) ≫ (L0 ◁ (b1 ▷ L2)) ≫ (L0 ◁ (α_ L1 A L2).hom) ≫
          (L0 ◁ (L1 ◁ b2)) ≫ (L0 ◁ (α_ L1 L2 A).inv) ≫ (α_ L0 (L1 ⊗ L2) A).inv := by
        simp only [Category.assoc]
    _ = (A ◁ (α_ L0 L1 L2).inv) ≫ (α_ A (L0 ⊗ L1) L2).inv ≫ ((α_ A L0 L1).inv ▷ L2) ≫
          ((b0 ▷ L1) ▷ L2) ≫
          ((α_ (L0 ⊗ A) L1 L2).hom ≫ (α_ L0 A (L1 ⊗ L2)).hom ≫ (L0 ◁ (α_ A L1 L2).inv) ≫
            (L0 ◁ (b1 ▷ L2))) ≫
          (L0 ◁ (α_ L1 A L2).hom) ≫ (L0 ◁ (L1 ◁ b2)) ≫ (L0 ◁ (α_ L1 L2 A).inv) ≫
          (α_ L0 (L1 ⊗ L2) A).inv := by
        rw [ha]; simp only [Category.assoc]
    _ = (A ◁ (α_ L0 L1 L2).inv) ≫ (α_ A (L0 ⊗ L1) L2).inv ≫ ((α_ A L0 L1).inv ▷ L2) ≫
          ((b0 ▷ L1) ▷ L2) ≫ ((α_ L0 A L1).hom ▷ L2) ≫ ((L0 ◁ b1) ▷ L2) ≫
          ((α_ L0 (L1 ⊗ A) L2).hom ≫ (L0 ◁ (α_ L1 A L2).hom) ≫ (L0 ◁ (L1 ◁ b2))) ≫
          (L0 ◁ (α_ L1 L2 A).inv) ≫ (α_ L0 (L1 ⊗ L2) A).inv := by
        rw [hb1]; simp only [Category.assoc]
    _ = _ := by
        rw [hb2]; simp only [Category.assoc]
        rw [hc]

/-- Polymorphic associator step used in `fundTensorBraid_prepend_left`. -/
private theorem monoidal_braidLeft_assoc {A K1 K2 L : C}
    (b2 : K2 ⊗ L ⟶ L ⊗ K2) (b1 : K1 ⊗ L ⟶ L ⊗ K1) (bA : A ⊗ L ⟶ L ⊗ A) :
    (α_ A (K1 ⊗ K2) L).hom ≫ (A ◁ (α_ K1 K2 L).hom) ≫ (A ◁ (K1 ◁ b2)) ≫
      (A ◁ (α_ K1 L K2).inv) ≫ (A ◁ (b1 ▷ K2)) ≫ (A ◁ (α_ L K1 K2).hom) ≫
      (α_ A L (K1 ⊗ K2)).inv ≫ (bA ▷ (K1 ⊗ K2)) ≫ (α_ L A (K1 ⊗ K2)).hom =
    ((α_ A K1 K2).inv ▷ L) ≫ (α_ (A ⊗ K1) K2 L).hom ≫ ((A ⊗ K1) ◁ b2) ≫
      (α_ (A ⊗ K1) L K2).inv ≫ ((α_ A K1 L).hom ▷ K2) ≫ ((A ◁ b1) ▷ K2) ≫
      ((α_ A L K1).inv ▷ K2) ≫ ((bA ▷ K1) ▷ K2) ≫ ((α_ L A K1).hom ▷ K2) ≫
      (α_ L (A ⊗ K1) K2).hom ≫ (L ◁ (α_ A K1 K2).hom) := by
  have hb2 : (α_ A (K1 ⊗ K2) L).hom ≫ (A ◁ (α_ K1 K2 L).hom) ≫ (A ◁ (K1 ◁ b2)) =
      ((α_ A K1 K2).inv ▷ L) ≫ (α_ (A ⊗ K1) K2 L).hom ≫ ((A ⊗ K1) ◁ b2) ≫
        (α_ A K1 (L ⊗ K2)).hom := by
    rw [associator_naturality_right, ← Category.assoc (α_ A (K1 ⊗ K2) L).hom,
      ← Category.assoc ((α_ A K1 K2).inv ▷ L), ← Category.assoc _ (α_ A K1 (K2 ⊗ L)).hom]
    congr 1; monoidal_coherence
  have hb1 : (α_ A K1 (L ⊗ K2)).hom ≫ (A ◁ (α_ K1 L K2).inv) ≫ (A ◁ (b1 ▷ K2)) =
      (α_ (A ⊗ K1) L K2).inv ≫ ((α_ A K1 L).hom ▷ K2) ≫ ((A ◁ b1) ▷ K2) ≫
        (α_ A (L ⊗ K1) K2).hom := by
    rw [associator_naturality_middle, ← Category.assoc (α_ A K1 (L ⊗ K2)).hom,
      ← Category.assoc (α_ (A ⊗ K1) L K2).inv, ← Category.assoc _ (α_ A (K1 ⊗ L) K2).hom]
    congr 1; monoidal_coherence
  have hbA : (α_ A (L ⊗ K1) K2).hom ≫ (A ◁ (α_ L K1 K2).hom) ≫ (α_ A L (K1 ⊗ K2)).inv ≫
      (bA ▷ (K1 ⊗ K2)) =
      ((α_ A L K1).inv ▷ K2) ≫ ((bA ▷ K1) ▷ K2) ≫ (α_ (L ⊗ A) K1 K2).hom := by
    rw [associator_naturality_left, ← Category.assoc (α_ A (L ⊗ K1) K2).hom,
      ← Category.assoc _ (α_ A L (K1 ⊗ K2)).inv, ← Category.assoc ((α_ A L K1).inv ▷ K2)]
    congr 1; monoidal_coherence
  have hc : (α_ (L ⊗ A) K1 K2).hom ≫ (α_ L A (K1 ⊗ K2)).hom =
      ((α_ L A K1).hom ▷ K2) ≫ (α_ L (A ⊗ K1) K2).hom ≫ (L ◁ (α_ A K1 K2).hom) := by
    monoidal_coherence
  calc _ = ((α_ A (K1 ⊗ K2) L).hom ≫ (A ◁ (α_ K1 K2 L).hom) ≫ (A ◁ (K1 ◁ b2))) ≫
          (A ◁ (α_ K1 L K2).inv) ≫ (A ◁ (b1 ▷ K2)) ≫ (A ◁ (α_ L K1 K2).hom) ≫
          (α_ A L (K1 ⊗ K2)).inv ≫ (bA ▷ (K1 ⊗ K2)) ≫ (α_ L A (K1 ⊗ K2)).hom := by
        simp only [Category.assoc]
    _ = ((α_ A K1 K2).inv ▷ L) ≫ (α_ (A ⊗ K1) K2 L).hom ≫ ((A ⊗ K1) ◁ b2) ≫
          ((α_ A K1 (L ⊗ K2)).hom ≫ (A ◁ (α_ K1 L K2).inv) ≫ (A ◁ (b1 ▷ K2))) ≫
          (A ◁ (α_ L K1 K2).hom) ≫ (α_ A L (K1 ⊗ K2)).inv ≫ (bA ▷ (K1 ⊗ K2)) ≫
          (α_ L A (K1 ⊗ K2)).hom := by
        rw [hb2]; simp only [Category.assoc]
    _ = ((α_ A K1 K2).inv ▷ L) ≫ (α_ (A ⊗ K1) K2 L).hom ≫ ((A ⊗ K1) ◁ b2) ≫
          (α_ (A ⊗ K1) L K2).inv ≫ ((α_ A K1 L).hom ▷ K2) ≫ ((A ◁ b1) ▷ K2) ≫
          ((α_ A (L ⊗ K1) K2).hom ≫ (A ◁ (α_ L K1 K2).hom) ≫ (α_ A L (K1 ⊗ K2)).inv ≫
            (bA ▷ (K1 ⊗ K2))) ≫
          (α_ L A (K1 ⊗ K2)).hom := by
        rw [hb1]; simp only [Category.assoc]
    _ = _ := by
        rw [hbA]; simp only [Category.assoc]
        rw [hc]

end MonoidalCoherenceHelpers

section FundTensorBraiding

variable {K : Type u} [Field K] {q : K}

/-! ### 1. Prepend and cast isomorphisms for `fundTensorObj` -/

/-- Cast-free associativity isomorphism
`fundTensorObj hq n (finPrepend k l) ≅ fundTensorObj hq n k ⊗ fundTensorObj hq n l`. -/
def fundTensorPrependIso (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ),
      fundTensorObj hq n (finPrepend k l) ≅
        fundTensorObj hq n k ⊗ fundTensorObj hq n l
  | 0, _, _, l => (λ_ (fundTensorObj hq n l)).symm
  | m₁ + 1, _, k, l =>
    (Iso.refl (fundObj hq n (k 0)) ⊗ᵢ
      fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l) ≪≫
    (α_ (fundObj hq n (k 0))
      (fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ))
      (fundTensorObj hq n l)).symm

theorem fundTensorPrependIso_zero_hom (hq : q - q⁻¹ ≠ 0) {n m₂ : ℕ}
    (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso hq n k l).hom = (λ_ (fundTensorObj hq n l)).inv := by rfl

theorem fundTensorPrependIso_zero_inv (hq : q - q⁻¹ ≠ 0) {n m₂ : ℕ}
    (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso hq n k l).inv = (λ_ (fundTensorObj hq n l)).hom := by rfl

theorem fundTensorPrependIso_succ_hom (hq : q - q⁻¹ ≠ 0) {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso hq n k l).hom =
      (fundObj hq n (k 0) ◁
        (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫
      (α_ (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ))
        (fundTensorObj hq n l)).inv := by
  change (𝟙 (fundObj hq n (k 0)) ⊗ₘ
      (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫ _ = _
  rw [id_tensorHom]; rfl

theorem fundTensorPrependIso_succ_inv (hq : q - q⁻¹ ≠ 0) {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso hq n k l).inv =
      (α_ (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ))
        (fundTensorObj hq n l)).hom ≫
      (fundObj hq n (k 0) ◁
        (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l).inv) := by
  change _ ≫ (𝟙 (fundObj hq n (k 0)) ⊗ₘ
      (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l).inv) = _
  rw [id_tensorHom]; rfl

/-- Equality of `fundTensorObj` under reindexing equal lengths. -/
theorem fundTensorObj_cast (hq : q - q⁻¹ ≠ 0) {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (hkl : ∀ i : Fin m₁, k i = l ⟨i.1, h ▸ i.2⟩) :
    fundTensorObj hq n k = fundTensorObj hq n l := by
  subst h
  congr 1
  funext i
  exact hkl i

/-! ### 2. Recursive braiding on `fundTensorObj` and hexagon identities -/

/-- Braiding a single fundamental representation $\bigwedge_q^a \mathbb{C}_q^n$ on the left
past a tensor product `fundTensorObj hq' n l`. -/
def fundTensorBraidOne (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a : ℕ) :
    ∀ {m : ℕ} (l : Fin m → ℕ),
      fundObj hq.sub_inv_ne_zero n a ⊗ fundTensorObj hq.sub_inv_ne_zero n l ≅
        fundTensorObj hq.sub_inv_ne_zero n l ⊗ fundObj hq.sub_inv_ne_zero n a
  | 0, _ => ρ_ (fundObj hq.sub_inv_ne_zero n a) ≪≫ (λ_ (fundObj hq.sub_inv_ne_zero n a)).symm
  | m + 1, l =>
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n (l 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ))).symm ≪≫
    (fundBraid hq v n a (l 0) ⊗ᵢ
      Iso.refl (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ))) ≪≫
    (α_ (fundObj hq.sub_inv_ne_zero n (l 0)) (fundObj hq.sub_inv_ne_zero n a)
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ))) ≪≫
    (Iso.refl (fundObj hq.sub_inv_ne_zero n (l 0)) ⊗ᵢ
      fundTensorBraidOne hq v n a (fun j : Fin m ↦ l j.succ)) ≪≫
    (α_ (fundObj hq.sub_inv_ne_zero n (l 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ))
      (fundObj hq.sub_inv_ne_zero n a)).symm

/-- Braiding a tensor product `fundTensorObj hq' n k` past a single fundamental representation
$\bigwedge_q^b \mathbb{C}_q^n$ on the right. -/
def fundTensorBraidRight (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (b : ℕ),
      fundTensorObj hq.sub_inv_ne_zero n k ⊗ fundObj hq.sub_inv_ne_zero n b ≅
        fundObj hq.sub_inv_ne_zero n b ⊗ fundTensorObj hq.sub_inv_ne_zero n k
  | 0, _, b => λ_ (fundObj hq.sub_inv_ne_zero n b) ≪≫ (ρ_ (fundObj hq.sub_inv_ne_zero n b)).symm
  | m + 1, k, b =>
    (α_ (fundObj hq.sub_inv_ne_zero n (k 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ))
      (fundObj hq.sub_inv_ne_zero n b)) ≪≫
    (Iso.refl (fundObj hq.sub_inv_ne_zero n (k 0)) ⊗ᵢ
      fundTensorBraidRight hq v n (fun j : Fin m ↦ k j.succ) b) ≪≫
    (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n b)
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ))).symm ≪≫
    (fundBraid hq v n (k 0) b ⊗ᵢ
      Iso.refl (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ))) ≪≫
    (α_ (fundObj hq.sub_inv_ne_zero n b) (fundObj hq.sub_inv_ne_zero n (k 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ)))

/-- Braiding between arbitrary tensor products of fundamental representations
`fundTensorObj hq' n k` and `fundTensorObj hq' n l`. -/
def fundTensorBraid (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ),
      fundTensorObj hq.sub_inv_ne_zero n k ⊗ fundTensorObj hq.sub_inv_ne_zero n l ≅
        fundTensorObj hq.sub_inv_ne_zero n l ⊗ fundTensorObj hq.sub_inv_ne_zero n k
  | 0, _, _, l =>
    λ_ (fundTensorObj hq.sub_inv_ne_zero n l) ≪≫
      (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l)).symm
  | m₁ + 1, _, k, l =>
    (α_ (fundObj hq.sub_inv_ne_zero n (k 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ))
      (fundTensorObj hq.sub_inv_ne_zero n l)) ≪≫
    (Iso.refl (fundObj hq.sub_inv_ne_zero n (k 0)) ⊗ᵢ
      fundTensorBraid hq v n (fun j : Fin m₁ ↦ k j.succ) l) ≪≫
    (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundTensorObj hq.sub_inv_ne_zero n l)
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ))).symm ≪≫
    (fundTensorBraidOne hq v n (k 0) l ⊗ᵢ
      Iso.refl (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ))) ≪≫
    (α_ (fundTensorObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n (k 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ)))

theorem fundTensorBraidOne_zero_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a : ℕ)
    (l : Fin 0 → ℕ) :
    (fundTensorBraidOne hq v n a l).hom =
      (ρ_ (fundObj hq.sub_inv_ne_zero n a)).hom ≫
        (λ_ (fundObj hq.sub_inv_ne_zero n a)).inv := by rfl

theorem fundTensorBraidOne_succ_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m : ℕ}
    (a : ℕ) (l : Fin (m + 1) → ℕ) :
    (fundTensorBraidOne hq v n a l).hom =
      (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n (l 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ))).inv ≫
      ((fundBraid hq v n a (l 0)).hom ▷
        fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (l 0)) (fundObj hq.sub_inv_ne_zero n a)
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ))).hom ≫
      (fundObj hq.sub_inv_ne_zero n (l 0) ◁
        (fundTensorBraidOne hq v n a (fun j : Fin m ↦ l j.succ)).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (l 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l j.succ))
        (fundObj hq.sub_inv_ne_zero n a)).inv := by
  change _ ≫ ((fundBraid hq v n a (l 0)).hom ⊗ₘ 𝟙 _) ≫ _ ≫
      (𝟙 _ ⊗ₘ (fundTensorBraidOne hq v n a (fun j : Fin m ↦ l j.succ)).hom) ≫ _ = _
  rw [tensorHom_id, id_tensorHom]; rfl

theorem fundTensorBraidRight_zero_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    (k : Fin 0 → ℕ) (b : ℕ) :
    (fundTensorBraidRight hq v n k b).hom =
      (λ_ (fundObj hq.sub_inv_ne_zero n b)).hom ≫
        (ρ_ (fundObj hq.sub_inv_ne_zero n b)).inv := by rfl

theorem fundTensorBraidRight_succ_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m : ℕ}
    (k : Fin (m + 1) → ℕ) (b : ℕ) :
    (fundTensorBraidRight hq v n k b).hom =
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ))
        (fundObj hq.sub_inv_ne_zero n b)).hom ≫
      (fundObj hq.sub_inv_ne_zero n (k 0) ◁
        (fundTensorBraidRight hq v n (fun j : Fin m ↦ k j.succ) b).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n b)
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ))).inv ≫
      ((fundBraid hq v n (k 0) b).hom ▷
        fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n b) (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ))).hom := by
  change _ ≫ (𝟙 _ ⊗ₘ (fundTensorBraidRight hq v n (fun j : Fin m ↦ k j.succ) b).hom) ≫ _ ≫
      ((fundBraid hq v n (k 0) b).hom ⊗ₘ 𝟙 _) ≫ _ = _
  rw [tensorHom_id, id_tensorHom]; rfl

theorem fundTensorBraid_zero_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m₂ : ℕ}
    (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorBraid hq v n k l).hom =
      (λ_ (fundTensorObj hq.sub_inv_ne_zero n l)).hom ≫
        (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l)).inv := by rfl

theorem fundTensorBraid_succ_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorBraid hq v n k l).hom =
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ))
        (fundTensorObj hq.sub_inv_ne_zero n l)).hom ≫
      (fundObj hq.sub_inv_ne_zero n (k 0) ◁
        (fundTensorBraid hq v n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundTensorObj hq.sub_inv_ne_zero n l)
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ))).inv ≫
      ((fundTensorBraidOne hq v n (k 0) l).hom ▷
        fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ)) ≫
      (α_ (fundTensorObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₁ ↦ k j.succ))).hom := by
  change _ ≫ (𝟙 _ ⊗ₘ (fundTensorBraid hq v n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫ _ ≫
      ((fundTensorBraidOne hq v n (k 0) l).hom ⊗ₘ 𝟙 _) ≫ _ = _
  rw [tensorHom_id, id_tensorHom]; rfl

theorem fundTensorBraid_nil_right (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} :
    ∀ {m₁ : ℕ} (k : Fin m₁ → ℕ) (l : Fin 0 → ℕ),
      (fundTensorBraid hq v n k l).hom =
        (ρ_ (fundTensorObj hq.sub_inv_ne_zero n k)).hom ≫
          (λ_ (fundTensorObj hq.sub_inv_ne_zero n k)).inv
  | 0, k, l => by
    rw [fundTensorBraid_zero_hom]
    change (λ_ (𝟙_ _)).hom ≫ (ρ_ (𝟙_ _)).inv = (ρ_ (𝟙_ _)).hom ≫ (λ_ (𝟙_ _)).inv
    monoidal_coherence
  | m₁ + 1, k, l => by
    rw [fundTensorBraid_succ_hom, fundTensorBraid_nil_right hq v (fun j ↦ k j.succ) l,
      fundTensorBraidOne_zero_hom]
    monoidal_coherence

theorem fundTensorBraid_cons_right (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin (m₂ + 1) → ℕ),
      (fundTensorBraid hq v n k l).hom =
        (α_ (fundTensorObj hq.sub_inv_ne_zero n k) (fundObj hq.sub_inv_ne_zero n (l 0))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₂ ↦ l j.succ))).inv ≫
        ((fundTensorBraidRight hq v n k (l 0)).hom ▷
          fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₂ ↦ l j.succ)) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n (l 0)) (fundTensorObj hq.sub_inv_ne_zero n k)
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₂ ↦ l j.succ))).hom ≫
        (fundObj hq.sub_inv_ne_zero n (l 0) ◁
          (fundTensorBraid hq v n k (fun j : Fin m₂ ↦ l j.succ)).hom) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n (l 0))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m₂ ↦ l j.succ))
          (fundTensorObj hq.sub_inv_ne_zero n k)).inv
  | 0, _, _, l => by
    rw [fundTensorBraid_zero_hom, fundTensorBraidRight_zero_hom, fundTensorBraid_zero_hom]
    monoidal_coherence
  | m₁ + 1, m₂, k, l => by
    rw [fundTensorBraid_succ_hom,
      fundTensorBraid_cons_right hq v (fun j : Fin m₁ ↦ k j.succ) l,
      fundTensorBraidOne_succ_hom, fundTensorBraidRight_succ_hom,
      fundTensorBraid_succ_hom]
    exact monoidal_braid_interchange
      (fundTensorBraidRight hq v n (fun j : Fin m₁ ↦ k j.succ) (l 0)).hom
      (fundTensorBraid hq v n (fun j : Fin m₁ ↦ k j.succ) (fun j : Fin m₂ ↦ l j.succ)).hom
      (fundBraid hq v n (k 0) (l 0)).hom
      (fundTensorBraidOne hq v n (k 0) (fun j : Fin m₂ ↦ l j.succ)).hom

theorem fundTensorBraidOne_prepend (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} (a : ℕ) :
    ∀ {m₁ m₂ : ℕ} (l₁ : Fin m₁ → ℕ) (l₂ : Fin m₂ → ℕ),
      (fundTensorBraidOne hq v n a (finPrepend l₁ l₂)).hom =
        (fundObj hq.sub_inv_ne_zero n a ◁ (fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).hom) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n a) (fundTensorObj hq.sub_inv_ne_zero n l₁)
          (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv ≫
        ((fundTensorBraidOne hq v n a l₁).hom ▷ fundTensorObj hq.sub_inv_ne_zero n l₂) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (fundObj hq.sub_inv_ne_zero n a)
          (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
        (fundTensorObj hq.sub_inv_ne_zero n l₁ ◁ (fundTensorBraidOne hq v n a l₂).hom) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (fundTensorObj hq.sub_inv_ne_zero n l₂)
          (fundObj hq.sub_inv_ne_zero n a)).inv ≫
        ((fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).inv ▷
          fundObj hq.sub_inv_ne_zero n a)
  | 0, _, _, l₂ => by
    rw [fundTensorPrependIso_zero_hom, fundTensorPrependIso_zero_inv, fundTensorBraidOne_zero_hom]
    have h1 : (fundObj hq.sub_inv_ne_zero n a ◁ (λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n a) (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv ≫
        (((ρ_ (fundObj hq.sub_inv_ne_zero n a)).hom ≫
            (λ_ (fundObj hq.sub_inv_ne_zero n a)).inv) ▷
          fundTensorObj hq.sub_inv_ne_zero n l₂) ≫
        (α_ (𝟙_ _) (fundObj hq.sub_inv_ne_zero n a) (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom =
        (λ_ (fundObj hq.sub_inv_ne_zero n a ⊗ fundTensorObj hq.sub_inv_ne_zero n l₂)).inv := by
      monoidal_coherence
    have h2 : (λ_ (fundObj hq.sub_inv_ne_zero n a ⊗ fundTensorObj hq.sub_inv_ne_zero n l₂)).inv ≫
        (𝟙_ _ ◁ (fundTensorBraidOne hq v n a l₂).hom) ≫
        (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l₂) (fundObj hq.sub_inv_ne_zero n a)).inv ≫
        ((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ▷ fundObj hq.sub_inv_ne_zero n a) =
        (fundTensorBraidOne hq v n a l₂).hom := by
      rw [← leftUnitor_inv_naturality_assoc]
      have hc : (λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂ ⊗ fundObj hq.sub_inv_ne_zero n a)).inv ≫
          (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l₂) (fundObj hq.sub_inv_ne_zero n a)).inv ≫
          ((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ▷ fundObj hq.sub_inv_ne_zero n a) =
          𝟙 _ := by monoidal_coherence
      rw [hc, Category.comp_id]
    have hfin := congrArg (· ≫ (𝟙_ _ ◁ (fundTensorBraidOne hq v n a l₂).hom) ≫
      (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l₂) (fundObj hq.sub_inv_ne_zero n a)).inv ≫
      ((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ▷ fundObj hq.sub_inv_ne_zero n a)) h1
    simp only [Category.assoc] at hfin
    exact (hfin.trans h2).symm
  | m₁ + 1, _, l₁, l₂ => by
    let hq' := hq.sub_inv_ne_zero
    let A := fundObj hq' n a
    let L0 := fundObj hq' n (l₁ 0)
    let L1 := fundTensorObj hq' n (fun j : Fin m₁ ↦ l₁ j.succ)
    let L2 := fundTensorObj hq' n l₂
    let L12 := fundTensorObj hq' n (finPrepend (fun j : Fin m₁ ↦ l₁ j.succ) l₂)
    let e := fundTensorPrependIso hq' n (fun j : Fin m₁ ↦ l₁ j.succ) l₂
    let b0 := (fundBraid hq v n a (l₁ 0)).hom
    let b1 := (fundTensorBraidOne hq v n a (fun j : Fin m₁ ↦ l₁ j.succ)).hom
    let b2 := (fundTensorBraidOne hq v n a l₂).hom
    rw [fundTensorBraidOne_succ_hom,
      fundTensorPrependIso_succ_hom, fundTensorPrependIso_succ_inv,
      fundTensorBraidOne_succ_hom]
    have ih := fundTensorBraidOne_prepend hq v (n := n) a (fun j : Fin m₁ ↦ l₁ j.succ) l₂
    change (α_ A L0 L12).inv ≫ (b0 ▷ L12) ≫ (α_ L0 A L12).hom ≫
        (L0 ◁ (fundTensorBraidOne hq v n a (finPrepend (fun j : Fin m₁ ↦ l₁ j.succ) l₂)).hom) ≫
        (α_ L0 L12 A).inv =
      (A ◁ ((L0 ◁ e.hom) ≫ (α_ L0 L1 L2).inv)) ≫
      (α_ A (L0 ⊗ L1) L2).inv ≫
      (((α_ A L0 L1).inv ≫ (b0 ▷ L1) ≫ (α_ L0 A L1).hom ≫ (L0 ◁ b1) ≫ (α_ L0 L1 A).inv) ▷ L2) ≫
      (α_ (L0 ⊗ L1) A L2).hom ≫ ((L0 ⊗ L1) ◁ b2) ≫ (α_ (L0 ⊗ L1) L2 A).inv ≫
      (((α_ L0 L1 L2).hom ≫ (L0 ◁ e.inv)) ▷ A)
    rw [ih]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have hL : (α_ A L0 L12).inv ≫ (b0 ▷ L12) ≫ (α_ L0 A L12).hom ≫ (L0 ◁ (A ◁ e.hom)) =
        (A ◁ (L0 ◁ e.hom)) ≫ (α_ A L0 (L1 ⊗ L2)).inv ≫ (b0 ▷ (L1 ⊗ L2)) ≫
          (α_ L0 A (L1 ⊗ L2)).hom := by
      rw [← associator_naturality_right, ← Category.assoc (b0 ▷ L12),
        ← whisker_exchange, Category.assoc, ← associator_inv_naturality_right_assoc]
    have hR : (L0 ◁ (e.inv ▷ A)) ≫ (α_ L0 L12 A).inv =
        (α_ L0 (L1 ⊗ L2) A).inv ≫ ((L0 ◁ e.inv) ▷ A) := by
      rw [associator_inv_naturality_middle]
    have hL' := congrArg (· ≫ (L0 ◁ (α_ A L1 L2).inv) ≫ (L0 ◁ (b1 ▷ L2)) ≫
      (L0 ◁ (α_ L1 A L2).hom) ≫ (L0 ◁ (L1 ◁ b2)) ≫ (L0 ◁ (α_ L1 L2 A).inv) ≫
      (L0 ◁ (e.inv ▷ A)) ≫ (α_ L0 L12 A).inv) hL
    simp only [Category.assoc] at hL'
    change (α_ A L0 L12).inv ≫ (b0 ▷ L12) ≫ (α_ L0 A L12).hom ≫ (L0 ◁ (A ◁ e.hom)) ≫
        (L0 ◁ (α_ A L1 L2).inv) ≫ (L0 ◁ (b1 ▷ L2)) ≫ (L0 ◁ (α_ L1 A L2).hom) ≫
        (L0 ◁ (L1 ◁ b2)) ≫ (L0 ◁ (α_ L1 L2 A).inv) ≫ (L0 ◁ (e.inv ▷ A)) ≫ (α_ L0 L12 A).inv = _
    rw [hL', hR]
    have hcore := congrArg (fun φ ↦ (A ◁ (L0 ◁ e.hom)) ≫ φ ≫ ((L0 ◁ e.inv) ▷ A))
      (monoidal_braidOne_assoc b0 b1 b2)
    simpa only [Category.assoc] using hcore

/-- **Hexagon 2** for `fundTensorBraid`: braiding `finPrepend k₁ k₂` past `l` equals braiding `k₂`
past `l` and then `k₁` past `l`. -/
theorem fundTensorBraid_prepend_left (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} :
    ∀ {m₁ m₂ m₃ : ℕ} (k₁ : Fin m₁ → ℕ) (k₂ : Fin m₂ → ℕ) (l : Fin m₃ → ℕ),
      (fundTensorBraid hq v n (finPrepend k₁ k₂) l).hom =
        ((fundTensorPrependIso hq.sub_inv_ne_zero n k₁ k₂).hom ▷
          fundTensorObj hq.sub_inv_ne_zero n l) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n k₁) (fundTensorObj hq.sub_inv_ne_zero n k₂)
          (fundTensorObj hq.sub_inv_ne_zero n l)).hom ≫
        (fundTensorObj hq.sub_inv_ne_zero n k₁ ◁ (fundTensorBraid hq v n k₂ l).hom) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n k₁) (fundTensorObj hq.sub_inv_ne_zero n l)
          (fundTensorObj hq.sub_inv_ne_zero n k₂)).inv ≫
        ((fundTensorBraid hq v n k₁ l).hom ▷ fundTensorObj hq.sub_inv_ne_zero n k₂) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l) (fundTensorObj hq.sub_inv_ne_zero n k₁)
          (fundTensorObj hq.sub_inv_ne_zero n k₂)).hom ≫
        (fundTensorObj hq.sub_inv_ne_zero n l ◁
          (fundTensorPrependIso hq.sub_inv_ne_zero n k₁ k₂).inv)
  | 0, _, _, _, k₂, l => by
    rw [fundTensorPrependIso_zero_hom, fundTensorPrependIso_zero_inv, fundTensorBraid_zero_hom]
    have h1 : ((λ_ (fundTensorObj hq.sub_inv_ne_zero n k₂)).inv ▷
          fundTensorObj hq.sub_inv_ne_zero n l) ≫
        (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n k₂)
          (fundTensorObj hq.sub_inv_ne_zero n l)).hom =
        (λ_ (fundTensorObj hq.sub_inv_ne_zero n k₂ ⊗
          fundTensorObj hq.sub_inv_ne_zero n l)).inv := by
      monoidal_coherence
    have hfin : ((λ_ (fundTensorObj hq.sub_inv_ne_zero n k₂)).inv ▷
          fundTensorObj hq.sub_inv_ne_zero n l) ≫
        (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n k₂)
          (fundTensorObj hq.sub_inv_ne_zero n l)).hom ≫
        (𝟙_ _ ◁ (fundTensorBraid hq v n k₂ l).hom) ≫
        (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l)
          (fundTensorObj hq.sub_inv_ne_zero n k₂)).inv ≫
        (((λ_ (fundTensorObj hq.sub_inv_ne_zero n l)).hom ≫
            (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l)).inv) ▷
          fundTensorObj hq.sub_inv_ne_zero n k₂) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l) (𝟙_ _)
          (fundTensorObj hq.sub_inv_ne_zero n k₂)).hom ≫
        (fundTensorObj hq.sub_inv_ne_zero n l ◁
          (λ_ (fundTensorObj hq.sub_inv_ne_zero n k₂)).hom) =
        (fundTensorBraid hq v n k₂ l).hom := by
      rw [← Category.assoc ((λ_ (fundTensorObj hq.sub_inv_ne_zero n k₂)).inv ▷ _), h1,
        ← leftUnitor_inv_naturality_assoc]
      have h2 : (λ_ (fundTensorObj hq.sub_inv_ne_zero n l ⊗
            fundTensorObj hq.sub_inv_ne_zero n k₂)).inv ≫
          (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l)
            (fundTensorObj hq.sub_inv_ne_zero n k₂)).inv ≫
          (((λ_ (fundTensorObj hq.sub_inv_ne_zero n l)).hom ≫
              (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l)).inv) ▷
            fundTensorObj hq.sub_inv_ne_zero n k₂) ≫
          (α_ (fundTensorObj hq.sub_inv_ne_zero n l) (𝟙_ _)
            (fundTensorObj hq.sub_inv_ne_zero n k₂)).hom ≫
          (fundTensorObj hq.sub_inv_ne_zero n l ◁
            (λ_ (fundTensorObj hq.sub_inv_ne_zero n k₂)).hom) =
          𝟙 (fundTensorObj hq.sub_inv_ne_zero n l ⊗
            fundTensorObj hq.sub_inv_ne_zero n k₂) := by
        monoidal_coherence
      rw [h2, Category.comp_id]
    exact hfin.symm
  | m₁ + 1, _, _, k₁, k₂, l => by
    let hq' := hq.sub_inv_ne_zero
    let A := fundObj hq' n (k₁ 0)
    let K1 := fundTensorObj hq' n (fun j : Fin m₁ ↦ k₁ j.succ)
    let K2 := fundTensorObj hq' n k₂
    let K12 := fundTensorObj hq' n (finPrepend (fun j : Fin m₁ ↦ k₁ j.succ) k₂)
    let L := fundTensorObj hq' n l
    let e := fundTensorPrependIso hq' n (fun j : Fin m₁ ↦ k₁ j.succ) k₂
    let b2 := (fundTensorBraid hq v n k₂ l).hom
    let b1 := (fundTensorBraid hq v n (fun j : Fin m₁ ↦ k₁ j.succ) l).hom
    let bA := (fundTensorBraidOne hq v n (k₁ 0) l).hom
    rw [fundTensorBraid_succ_hom, fundTensorPrependIso_succ_hom, fundTensorPrependIso_succ_inv,
      fundTensorBraid_succ_hom]
    have ih := fundTensorBraid_prepend_left hq v (n := n) (fun j : Fin m₁ ↦ k₁ j.succ) k₂ l
    change (α_ A K12 L).hom ≫
        (A ◁ (fundTensorBraid hq v n (finPrepend (fun j : Fin m₁ ↦ k₁ j.succ) k₂) l).hom) ≫
        (α_ A L K12).inv ≫ (bA ▷ K12) ≫ (α_ L A K12).hom =
      (((A ◁ e.hom) ≫ (α_ A K1 K2).inv) ▷ L) ≫ (α_ (A ⊗ K1) K2 L).hom ≫
      ((A ⊗ K1) ◁ b2) ≫ (α_ (A ⊗ K1) L K2).inv ≫
      (((α_ A K1 L).hom ≫ (A ◁ b1) ≫ (α_ A L K1).inv ≫ (bA ▷ K1) ≫ (α_ L A K1).hom) ▷ K2) ≫
      (α_ L (A ⊗ K1) K2).hom ≫ (L ◁ ((α_ A K1 K2).hom ≫ (A ◁ e.inv)))
    rw [ih]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have hstart : (α_ A K12 L).hom ≫ (A ◁ (e.hom ▷ L)) =
        ((A ◁ e.hom) ▷ L) ≫ (α_ A (K1 ⊗ K2) L).hom := by
      rw [associator_naturality_middle]
    have he : (A ◁ (L ◁ e.inv)) ≫ (α_ A L K12).inv ≫ (bA ▷ K12) ≫ (α_ L A K12).hom =
        (α_ A L (K1 ⊗ K2)).inv ≫ (bA ▷ (K1 ⊗ K2)) ≫ (α_ L A (K1 ⊗ K2)).hom ≫
          (L ◁ (A ◁ e.inv)) := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right]
    change (α_ A K12 L).hom ≫ (A ◁ (e.hom ▷ L)) ≫ (A ◁ (α_ K1 K2 L).hom) ≫ (A ◁ (K1 ◁ b2)) ≫
        (A ◁ (α_ K1 L K2).inv) ≫ (A ◁ (b1 ▷ K2)) ≫ (A ◁ (α_ L K1 K2).hom) ≫
        (A ◁ (L ◁ e.inv)) ≫ (α_ A L K12).inv ≫ (bA ▷ K12) ≫ (α_ L A K12).hom = _
    rw [← Category.assoc (α_ A K12 L).hom, hstart, Category.assoc, he]
    have hcore := congrArg (fun φ ↦ ((A ◁ e.hom) ▷ L) ≫ φ ≫ (L ◁ (A ◁ e.inv)))
      (monoidal_braidLeft_assoc b2 b1 bA)
    simpa only [Category.assoc] using hcore

/-- **Hexagon 1** for `fundTensorBraid`: braiding `k` past `finPrepend l₁ l₂` equals braiding `k`
past `l₁` and then `k` past `l₂`. -/
theorem fundTensorBraid_prepend_right (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} :
    ∀ {m₁ m₂ m₃ : ℕ} (k : Fin m₁ → ℕ) (l₁ : Fin m₂ → ℕ) (l₂ : Fin m₃ → ℕ),
      (fundTensorBraid hq v n k (finPrepend l₁ l₂)).hom =
        (fundTensorObj hq.sub_inv_ne_zero n k ◁
          (fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).hom) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n k) (fundTensorObj hq.sub_inv_ne_zero n l₁)
          (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv ≫
        ((fundTensorBraid hq v n k l₁).hom ▷ fundTensorObj hq.sub_inv_ne_zero n l₂) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (fundTensorObj hq.sub_inv_ne_zero n k)
          (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
        (fundTensorObj hq.sub_inv_ne_zero n l₁ ◁ (fundTensorBraid hq v n k l₂).hom) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (fundTensorObj hq.sub_inv_ne_zero n l₂)
          (fundTensorObj hq.sub_inv_ne_zero n k)).inv ≫
        ((fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).inv ▷
          fundTensorObj hq.sub_inv_ne_zero n k)
  | 0, _, _, _, l₁, l₂ => by
    rw [fundTensorBraid_zero_hom, fundTensorBraid_zero_hom, fundTensorBraid_zero_hom]
    change (λ_ (fundTensorObj hq.sub_inv_ne_zero n (finPrepend l₁ l₂))).hom ≫
        (ρ_ (fundTensorObj hq.sub_inv_ne_zero n (finPrepend l₁ l₂))).inv =
      (𝟙_ _ ◁ (fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).hom) ≫
      (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l₁)
        (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv ≫
      (((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₁)).hom ≫
          (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l₁)).inv) ▷
        fundTensorObj hq.sub_inv_ne_zero n l₂) ≫
      (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (𝟙_ _)
        (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
      (fundTensorObj hq.sub_inv_ne_zero n l₁ ◁
        ((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
          (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv)) ≫
      (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (fundTensorObj hq.sub_inv_ne_zero n l₂)
        (𝟙_ _)).inv ≫
      ((fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).inv ▷ 𝟙_ _)
    have h1 : (𝟙_ _ ◁ (fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).hom) ≫
        (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l₁)
          (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv ≫
        (((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₁)).hom ≫
            (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l₁)).inv) ▷
          fundTensorObj hq.sub_inv_ne_zero n l₂) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (𝟙_ _)
          (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
        (fundTensorObj hq.sub_inv_ne_zero n l₁ ◁
          ((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
            (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv)) ≫
        (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (fundTensorObj hq.sub_inv_ne_zero n l₂)
          (𝟙_ _)).inv =
        (λ_ _).hom ≫ (fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).hom ≫ (ρ_ _).inv := by
      have hc : (α_ (𝟙_ _) (fundTensorObj hq.sub_inv_ne_zero n l₁)
            (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv ≫
          (((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₁)).hom ≫
              (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l₁)).inv) ▷
            fundTensorObj hq.sub_inv_ne_zero n l₂) ≫
          (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (𝟙_ _)
            (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
          (fundTensorObj hq.sub_inv_ne_zero n l₁ ◁
            ((λ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
              (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l₂)).inv)) ≫
          (α_ (fundTensorObj hq.sub_inv_ne_zero n l₁) (fundTensorObj hq.sub_inv_ne_zero n l₂)
            (𝟙_ _)).inv =
          (λ_ (fundTensorObj hq.sub_inv_ne_zero n l₁ ⊗
            fundTensorObj hq.sub_inv_ne_zero n l₂)).hom ≫
            (ρ_ (fundTensorObj hq.sub_inv_ne_zero n l₁ ⊗
              fundTensorObj hq.sub_inv_ne_zero n l₂)).inv := by
        monoidal_coherence
      rw [hc, leftUnitor_naturality_assoc]
    have h1' := congrArg (· ≫ ((fundTensorPrependIso hq.sub_inv_ne_zero n l₁ l₂).inv ▷ 𝟙_ _)) h1
    simpa only [Category.assoc, rightUnitor_inv_naturality, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id] using h1'.symm
  | m₁ + 1, _, _, k, l₁, l₂ => by
    let hq' := hq.sub_inv_ne_zero
    let A := fundObj hq' n (k 0)
    let K' := fundTensorObj hq' n (fun j : Fin m₁ ↦ k j.succ)
    let L1 := fundTensorObj hq' n l₁
    let L2 := fundTensorObj hq' n l₂
    let L12 := fundTensorObj hq' n (finPrepend l₁ l₂)
    let e := fundTensorPrependIso hq' n l₁ l₂
    let bK'1 := (fundTensorBraid hq v n (fun j : Fin m₁ ↦ k j.succ) l₁).hom
    let bK'2 := (fundTensorBraid hq v n (fun j : Fin m₁ ↦ k j.succ) l₂).hom
    let bA1 := (fundTensorBraidOne hq v n (k 0) l₁).hom
    let bA2 := (fundTensorBraidOne hq v n (k 0) l₂).hom
    rw [fundTensorBraid_succ_hom,
      fundTensorBraid_prepend_right hq v (fun j : Fin m₁ ↦ k j.succ) l₁ l₂,
      fundTensorBraidOne_prepend hq v (k 0) l₁ l₂,
      fundTensorBraid_succ_hom, fundTensorBraid_succ_hom]
    change (α_ A K' L12).hom ≫
        (A ◁ ((K' ◁ e.hom) ≫ (α_ K' L1 L2).inv ≫ (bK'1 ▷ L2) ≫ (α_ L1 K' L2).hom ≫
          (L1 ◁ bK'2) ≫ (α_ L1 L2 K').inv ≫ (e.inv ▷ K'))) ≫
        (α_ A L12 K').inv ≫
        (((A ◁ e.hom) ≫ (α_ A L1 L2).inv ≫ (bA1 ▷ L2) ≫ (α_ L1 A L2).hom ≫
          (L1 ◁ bA2) ≫ (α_ L1 L2 A).inv ≫ (e.inv ▷ A)) ▷ K') ≫
        (α_ L12 A K').hom =
      ((A ⊗ K') ◁ e.hom) ≫ (α_ (A ⊗ K') L1 L2).inv ≫
        (((α_ A K' L1).hom ≫ (A ◁ bK'1) ≫ (α_ A L1 K').inv ≫
          (bA1 ▷ K') ≫ (α_ L1 A K').hom) ▷ L2) ≫
        (α_ L1 (A ⊗ K') L2).hom ≫
        (L1 ◁ ((α_ A K' L2).hom ≫ (A ◁ bK'2) ≫ (α_ A L2 K').inv ≫
          (bA2 ▷ K') ≫ (α_ L2 A K').hom)) ≫
        (α_ L1 L2 (A ⊗ K')).inv ≫ (e.inv ▷ (A ⊗ K'))
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have hL : (α_ A K' L12).hom ≫ (A ◁ (K' ◁ e.hom)) =
        ((A ⊗ K') ◁ e.hom) ≫ (α_ A K' (L1 ⊗ L2)).hom := by
      rw [associator_naturality_right]
    have hcancel : (A ◁ (e.inv ▷ K')) ≫ (α_ A L12 K').inv ≫ ((A ◁ e.hom) ▷ K') =
        (α_ A (L1 ⊗ L2) K').inv := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← whiskerLeft_comp,
        Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.comp_id]
    have hR : ((e.inv ▷ A) ▷ K') ≫ (α_ L12 A K').hom =
        (α_ (L1 ⊗ L2) A K').hom ≫ (e.inv ▷ (A ⊗ K')) := by
      rw [associator_naturality_left]
    rw [← Category.assoc (α_ A K' L12).hom, hL, Category.assoc]
    rw [← Category.assoc (A ◁ (e.inv ▷ K')), ← Category.assoc _ ((A ◁ e.hom) ▷ K'),
      Category.assoc (A ◁ (e.inv ▷ K')), hcancel, hR]
    have hcore := congrArg (fun φ ↦ ((A ⊗ K') ◁ e.hom) ≫ φ ≫ (e.inv ▷ (A ⊗ K')))
      (monoidal_braid_interchange bK'1 bK'2 bA1 bA2)
    simpa only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] using hcore

end FundTensorBraiding

end Papers.arxiv_1210_6437
